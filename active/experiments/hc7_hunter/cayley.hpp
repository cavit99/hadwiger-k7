#pragma once

#include "campaign.hpp"

#include <tuple>

enum class Family { cyclic, product, dihedral };
inline const char* family_name(Family family) {
    switch (family) {
        case Family::cyclic: return "cyclic";
        case Family::product: return "product";
        case Family::dihedral: return "dihedral";
    }
    throw std::runtime_error("invalid group");
}

inline Mask rotate(Mask s, int shift, int n) {
    return shift ? ((s << shift) | (s >> (n-shift))) & low(n) : s;
}

struct Group {
    Family family;
    int n, a, b;
    std::vector<Mask> singles, doubles;
    std::array<std::array<Mask, 64>, 64> translation{};

    Group(Family f, int order, int a_factor = 1)
        : family(f), n(order), a(a_factor), b(order / a_factor) {
        Mask accounted = 1;
        for (int g = 1; g < n; ++g) {
            if (accounted & bit(g)) continue;
            int inv;
            switch (family) {
                case Family::cyclic: inv = n-g; break;
                case Family::product: inv = ((a-g/b)%a)*b + (b-g%b)%b; break;
                case Family::dihedral: inv = g < n/2 ? n/2-g : g; break;
            }
            Mask orbit = bit(g) | bit(inv);
            accounted |= orbit;
            if (inv == g) singles.push_back(orbit);
            else doubles.push_back(orbit);
        }
        if (family == Family::product)
            for (int u = 0; u < n; ++u)
                for (int g = 1; g < n; ++g)
                    translation[u][g] = bit(((u/b + g/b)%a)*b + (u%b + g%b)%b);
    }

    Graph graph(Mask generators, Mask reflected = 0) const {
        Graph g(n);
        if (family == Family::cyclic) {
            for (int v = 0; v < n; ++v) g.adj[v] = rotate(generators, v, n);
        } else if (family == Family::dihedral) {
            int m = n/2;
            Mask rotations = generators & low(m), reflections = generators >> m;
            for (int v = 0; v < m; ++v) {
                Mask same = rotate(rotations, v, m);
                g.adj[v] = same | (rotate(reflections, v, m) << m);
                g.adj[m+v] = rotate(reflected, v, m) | (same << m);
            }
        } else {
            for (int v = 0; v < n; ++v)
                for (Mask row = generators; row;) g.adj[v] |= translation[v][pop(row)];
        }
        return g;
    }
};

template<class F>
void choose_masks(const std::vector<Mask>& pool, int count, F emit) {
    auto extend = [&](auto&& self, std::size_t start, int left, Mask partial) -> void {
        if (!left) { emit(partial); return; }
        for (std::size_t i = start; i + left <= pool.size(); ++i)
            self(self, i+1, left-1, partial | pool[i]);
    };
    if (count >= 0) extend(extend, 0, count, 0);
}

struct SingleChoice { Mask set, reflected; std::uint32_t weight; };
inline std::vector<SingleChoice> singleton_choices(const Group& group, int count) {
    std::vector<SingleChoice> choices;
    if (group.family != Family::dihedral) {
        choose_masks(group.singles, count, [&](Mask set) { choices.push_back({set,0,1}); });
        return choices;
    }

    // s -> r^j s rotates the reflection subset and fixes the rotations.
    // The least integer in every nonempty orbit has bit zero set.
    const int m = group.n / 2;
    std::vector<Mask> reflections;
    for (int v = 1; v < m; ++v) reflections.push_back(bit(v));
    for (int half_turn = 0; half_turn <= (m%2 == 0); ++half_turn) {
        int k = count-half_turn;
        if (k < 0) continue;
        Mask extra = half_turn ? bit(m/2) : 0;
        if (!k) {
            choices.push_back({extra,0,1});
            continue;
        }
        choose_masks(reflections,k-1,[&](Mask set) {
            set |= 1;
            int stabilizer = 1;
            Mask sign = 1;
            for (Mask row = set & ~Mask{1}; row;) {
                int j = pop(row);
                Mask transformed = rotate(set,m-j,m);
                if (transformed < set) return;
                stabilizer += transformed == set;
                sign |= bit(m-j);
            }
            choices.push_back({extra | (set << m), sign, static_cast<std::uint32_t>(m/stabilizer)});
        });
    }
    return choices;
}

struct SweepCount {
    std::uint64_t raw = 0, representatives = 0, density = 0, connected = 0, shape = 0,
                  colour_calls = 0, hard = 0, colour_unknown = 0, nonapex = 0, enough_conn = 0,
                  heuristic = 0, sat_yes = 0, sat_no = 0, minor_unknown = 0,
                  colour_unknown_minor_yes = 0, connected_hard = 0;
    SweepCount& operator+=(const SweepCount& r) {
        raw += r.raw; representatives += r.representatives; density += r.density;
        connected += r.connected; shape += r.shape; colour_calls += r.colour_calls; hard += r.hard;
        colour_unknown += r.colour_unknown; nonapex += r.nonapex; enough_conn += r.enough_conn;
        heuristic += r.heuristic; sat_yes += r.sat_yes; sat_no += r.sat_no; minor_unknown += r.minor_unknown;
        colour_unknown_minor_yes += r.colour_unknown_minor_yes;
        connected_hard += r.connected_hard;
        return *this;
    }
};

enum class Hunt { jorgensen, two_apex, hadwiger };
inline const char* hunt_name(Hunt h) {
    return h == Hunt::jorgensen ? "J" : h == Hunt::two_apex ? "KT" : "HC7";
}

inline void count_line(const char* label, const char* hunt, const char* family,
                       const SweepCount& count, std::uint64_t expected, std::uint64_t expected_reps) {
    std::cout << label << " hunt=" << hunt << " family=" << family
              << " raw=" << count.raw << " expected_raw=" << expected
              << " reps=" << count.representatives << " expected_reps=" << expected_reps
              << " density=" << count.density << " connected=" << count.connected
              << " shape=" << count.shape << " colour_calls=" << count.colour_calls << " hard=" << count.hard
              << " colour_unknown=" << count.colour_unknown << " nonapex=" << count.nonapex
              << " enough_conn=" << count.enough_conn << " heuristic=" << count.heuristic
              << " sat_yes=" << count.sat_yes << " sat_no=" << count.sat_no
              << " minor_unknown=" << count.minor_unknown
              << " colour_unknown_minor_yes=" << count.colour_unknown_minor_yes
              << " connected_hard=" << count.connected_hard << '\n';
}

inline void save_candidate(Run& run, Hunt hunt, const Graph& g, const std::string& id,
                           const std::string& detail) {
    std::string name = std::string(hunt_name(hunt)) + "_" + id;
    std::lock_guard guard(run.output);
    auto file = run.dir / (name + ".graph");
    std::ofstream out(file);
    require(bool(out), "cannot write candidate graph");
    write_graph(out,g);
    std::cout << detail << " hunt=" << hunt_name(hunt) << " graph=" << file.filename().string()
              << " n=" << g.n << " m=" << g.edges() << '\n';
}

inline bool density_window(Hunt hunt, int n, int e) {
    if (hunt == Hunt::jorgensen) return 3*n <= e && e <= 4*n-10;
    if (hunt == Hunt::hadwiger) return 4*n-2 <= e && e <= 5*n-15;
    return true;
}

inline bool direct_shape(const Graph& g) {
    return size(clique(g,6)) < 6 && size(clique(g.complement(),3)) >= 3;
}

inline void save_verified_model(Run& run, const Graph& g, const std::string& id, const Bags& bags) {
    std::lock_guard guard(run.output);
    std::ofstream out(run.dir/"direct_models.txt",std::ios::app);
    require(bool(out), "cannot append verified direct minor");
    out << id << '\n';
    write_graph(out,g);
    out << bags.size();
    for (Mask bag : bags) out << ' ' << bag;
    out << '\n';
}

inline void classify_minor(Run& run, Hunt hunt, const Graph& g, Rng& rng, SweepCount& count,
                           const std::string& id, std::uint64_t weight, Clock::time_point end,
                           int trials = 64) {
    int t = hunt == Hunt::jorgensen ? 6 : 7;
    // A short, independent per-instance cap keeps a single hard formula from
    // consuming the sweep. Unknowns are case files, never negative results.
    auto cap = std::min(end, Clock::now() + std::chrono::milliseconds(450));
    auto result = minor(g, t, rng, trials, cap, 6500, {}, hunt == Hunt::hadwiger);
    if (result.verdict == Verdict::yes) {
        if (std::string_view(result.method) == "contraction") count.heuristic += weight;
        else count.sat_yes += weight;
        if (hunt == Hunt::hadwiger) save_verified_model(run,g,id,result.bags);
    } else if (result.verdict == Verdict::no) {
        count.sat_no += weight;
        save_candidate(run,hunt,g,id,"SAT_UNSAT_CANDIDATE");
    } else {
        count.minor_unknown += weight;
        save_candidate(run,hunt,g,id,"UNRESOLVED_MINOR");
    }
}

struct WorkGroup {
    Group group;
    Hunt hunt;
    int degree;
    std::vector<Mask> pairs;
    std::vector<SingleChoice> choices;
    WorkGroup(const Group& input, Hunt target, int d, int pairs_count)
        : group(input), hunt(target), degree(d), choices(singleton_choices(group,d-2*pairs_count)) {
        choose_masks(group.doubles,pairs_count,[&](Mask set) { pairs.push_back(set); });
    }
    std::uint64_t count() const { return pairs.size() * choices.size(); }
};

inline Verdict retry_colour(const Graph& g, Colours& word, Rng& rng, Clock::time_point end) {
    for (int trial = 0; trial < 256; ++trial) {
        Colours priorities{};
        for (int v = 0; v < g.n; ++v) priorities[v] = rng.at(1000000);
        if (dsatur(g,word,&priorities) <= 6) {
            require(valid_colour(g,word,6), "invalid randomised DSATUR colouring");
            return Verdict::yes;
        }
    }
    return colourable(g,6,word,std::min(end,Clock::now()+std::chrono::seconds(60)),true);
}

inline void sweep(Run& run, const std::vector<Hunt>& hunts, Clock::time_point end,
                  bool refine_colour = false) {
    std::vector<WorkGroup> work;
    struct Tile { std::size_t job; std::uint64_t begin, end; };
    std::vector<Tile> tiles;
    std::array<std::array<SweepCount,3>,3> totals{};
    std::array<std::array<std::uint64_t,3>,3> expected{}, expected_reps{};
    for (auto hunt : hunts) {
        int from = hunt == Hunt::hadwiger ? 19 : 14;
        int to = hunt == Hunt::jorgensen ? 30 : hunt == Hunt::two_apex ? 36 : 55;
        int d_min = hunt == Hunt::jorgensen ? 6 : 7;
        int d_max = hunt == Hunt::jorgensen ? 7 : hunt == Hunt::two_apex ? 9 : 10;
        for (int n = from; n <= to; ++n) {
            std::vector<Group> groups;
            groups.emplace_back(Family::cyclic,n);
            for (int a = 2; a*a <= n; ++a)
                if (n % a == 0 && std::gcd(a,n/a) > 1) groups.emplace_back(Family::product,n,a);
            if (n % 2 == 0) groups.emplace_back(Family::dihedral,n);
            for (const auto& group : groups)
                for (int d = d_min; d <= d_max; ++d)
                    for (int p = 0; p <= d/2; ++p) {
                        if (d - 2*p > static_cast<int>(group.singles.size())) continue;
                        if (p > static_cast<int>(group.doubles.size())) continue;
                        auto& job = work.emplace_back(group,hunt,d,p);
                        auto h = static_cast<int>(hunt), f = static_cast<int>(group.family);
                        expected_reps[h][f] += job.count();
                        std::uint64_t weighted = 0;
                        for (const auto& choice : job.choices) weighted += choice.weight;
                        expected[h][f] += weighted * job.pairs.size();
                        for (std::uint64_t i = 0; i < job.count(); i += 256)
                            tiles.push_back({work.size()-1,i,std::min(i+256,job.count())});
                    }
        }
    }
    // Interleave families and orders reproducibly even when a deadline binds.
    Rng shuffle(0x1a1b);
    for (std::size_t i = tiles.size(); i > 1; --i) std::swap(tiles[i-1],tiles[shuffle.at(static_cast<int>(i))]);

    run.parallel(tiles.size(),[&](std::size_t index) {
        const auto tile = tiles[index];
        const auto& job = work[tile.job];
        const auto& group = job.group;
        const auto hunt = job.hunt;
        SweepCount count;
        for (auto i = tile.begin; i < tile.end && Clock::now() < end; ++i) {
            const auto choice = job.choices[i % job.choices.size()];
            const auto weight = choice.weight;
            Mask set = job.pairs[i / job.choices.size()] | choice.set;
            count.raw += weight;
            ++count.representatives;
            if (!density_window(hunt,group.n,group.n*job.degree/2)) continue;
            count.density += weight;
            Graph g = group.graph(set, choice.reflected);
            bool connected = g.connected();
            if (connected) count.connected += weight;
            else if (hunt != Hunt::hadwiger) continue;
            auto identifier = [&] {
                return std::string(family_name(group.family)) + "_" + std::to_string(group.n) +
                       "_" + std::to_string(group.a) + "_" + std::to_string(set);
            };
            if (hunt == Hunt::hadwiger) {
                // Greedy rejection is exact: the output is a proper colouring.
                Colours word{};
                int greedy = dsatur(g,word);
                if (!direct_shape(g)) continue;
                count.shape += weight;
                if (greedy <= 6) continue;
                ++count.colour_calls;
                auto colour = colourable(g,6,word,std::min(end,Clock::now()+std::chrono::seconds(1)),true);
                if (colour == Verdict::unknown && refine_colour) {
                    Rng rng(set ^ (bit(group.n-1)));
                    colour = retry_colour(g,word,rng,end);
                    std::lock_guard guard(run.output);
                    std::cout << "COLOUR_RETRY " << identifier() << " status=" << static_cast<int>(colour) << '\n';
                }
                if (colour == Verdict::unknown) {
                    count.colour_unknown += weight;
                    Rng rng(set ^ bit(group.n-1));
                    auto attempt = minor(g,7,rng,64,std::min(end,Clock::now()+std::chrono::seconds(1)));
                    if (attempt.verdict == Verdict::yes) {
                        count.colour_unknown_minor_yes += weight;
                        save_verified_model(run,g,"colour_unknown_"+identifier(),attempt.bags);
                    } else {
                        save_candidate(run,hunt,g,identifier(),"UNRESOLVED_COLOUR");
                    }
                }
                if (colour != Verdict::no) continue;
                count.hard += weight;
                if (connected) count.connected_hard += weight;
            } else {
                count.shape += weight;
                if (apex_set(g,hunt == Hunt::jorgensen ? 1 : 2,true)) continue;
                count.nonapex += weight;
                int k = hunt == Hunt::jorgensen ? 6 : 7;
                if (connectivity(g,k) < k) continue;
                count.enough_conn += weight;
            }
            std::string id = identifier();
            Rng rng(set ^ (bit(group.n-1)));
            classify_minor(run,hunt,g,rng,count,id,weight,end);
        }
        std::lock_guard guard(run.output);
        totals[static_cast<int>(hunt)][static_cast<int>(group.family)] += count;
    });
    for (auto hunt : hunts)
        for (int f = 0; f < 3; ++f) {
            auto h = static_cast<int>(hunt);
            count_line("SWEEP_SUMMARY",hunt_name(hunt),family_name(static_cast<Family>(f)),
                       totals[h][f],expected[h][f],expected_reps[h][f]);
        }
}
