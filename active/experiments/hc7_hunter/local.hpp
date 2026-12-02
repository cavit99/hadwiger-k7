#pragma once

#include "cayley.hpp"

#include <cmath>
#include <unordered_set>

inline Graph cone(const Graph& base, int apices) {
    Graph g = append(base,apices);
    for (int a = base.n; a < g.n; ++a)
        for (int v = 0; v < a; ++v) g.add(a,v);
    return g;
}

inline Graph sphere(int order, Rng& rng) {
    Graph base = rings(std::max(2,(order-2)/5));
    while (base.n < order) {
        auto rotation = planar_rotation(base);
        require(rotation.has_value(), "seed split requires a plane triangulation");
        int v = -1;
        for (int offset = rng.at(base.n), i = 0; i < base.n; ++i) {
            int u = (offset+i)%base.n;
            if (base.degree(u) >= 6) { v = u; break; }
        }
        const int split = base.n;
        Graph grown = append(base,1);
        if (v >= 0) {
            auto neighbours = (*rotation)[v];
            std::rotate(neighbours.begin(), neighbours.begin()+rng.at(static_cast<int>(neighbours.size())),
                        neighbours.end());
            int middle = static_cast<int>(neighbours.size())/2;
            grown.add(v,split);
            for (int i = 0; i <= middle; ++i) {
                grown.add(split,neighbours[i]);
                if (i > 0 && i < middle) grown.erase(v,neighbours[i]);
            }
        } else {
            v = rng.at(base.n);
            grown.add(split,v);
            grown.add(split,(*rotation)[v][0]);
            grown.add(split,(*rotation)[v][1]);
        }
        base = grown;
    }
    require(planar(base,base.all()) && base.edges() == 3*base.n-6, "invalid sphere seed");
    return base;
}

inline std::uint64_t fingerprint(const Graph& g) {
    std::uint64_t h = 0x12345ULL + g.n;
    for (int v = 0; v < g.n; ++v) h = (h ^ g.adj[v]) * 0x100000001b3ULL;
    return h;
}

inline bool mutate(Graph& g, Rng& rng, int centre = -1) {
    const auto allowed = [&](int u, int v) {
        return u != v && (centre < 0 || (u != centre && v != centre &&
               !(g.edge(centre,u) && g.edge(centre,v))));
    };
    for (int i = 0; i < 36; ++i) {
        int a = rng.at(g.n), b = rng.at(g.n), c = rng.at(g.n), d = rng.at(g.n);
        if (!allowed(a,b) || !allowed(c,d) || !g.edge(a,b) || g.edge(c,d)) continue;
        g.erase(a,b);
        g.add(c,d);
        return true;
    }
    return false;
}

inline bool switch_edges(Graph& g, Rng& rng, int centre = -1) {
    auto allowed = [&](int u, int v) {
        return u != v && (centre < 0 || (u != centre && v != centre &&
               !(g.edge(centre,u) && g.edge(centre,v))));
    };
    for (int i = 0; i < 36; ++i) {
        int a = rng.at(g.n), b = rng.at(g.n), c = rng.at(g.n), d = rng.at(g.n);
        if (!allowed(a,b) || !allowed(c,d) || !g.edge(a,b) || !g.edge(c,d)) continue;
        if (a == c || a == d || b == c || b == d || !allowed(a,c) ||
            !allowed(b,d) || g.edge(a,c) || g.edge(b,d)) continue;
        g.erase(a,b); g.erase(c,d); g.add(a,c); g.add(b,d);
        return true;
    }
    return false;
}

inline int six_conflicts(const Graph& g, Colours& word, Rng& rng, int greedy) {
    if (greedy <= 6) return 0;
    int defects = 0;
    for (int v = 0; v < g.n; ++v) if (word[v] >= 6) word[v] = rng.at(6);
    for (int iteration = 0; iteration < 3; ++iteration)
        for (int v = 0; v < g.n; ++v) {
            std::array<int,6> conflicts{};
            for (Mask row = g.adj[v]; row;) ++conflicts[word[pop(row)]];
            auto best = std::min_element(conflicts.begin(),conflicts.end());
            if (*best < conflicts[word[v]]) word[v] = static_cast<int>(best-conflicts.begin());
        }
    for (int v = 0; v < g.n; ++v)
        for (Mask row = g.adj[v] & low(v); row;) defects += (word[v] == word[pop(row)]);
    return defects;
}

inline void save_coverage(Run& run, const Graph& g, int centre, const std::string& id,
                          const std::vector<PairResult>& pairs) {
    std::lock_guard lock(run.output);
    std::ofstream out(run.dir / ("coverage_" + id + ".txt"));
    write_graph(out,g);
    out << "centre " << centre << '\n';
    for (const auto& pair : pairs) {
        out << pair.x << ' ' << pair.y << ' ' << static_cast<int>(pair.minor.verdict);
        print_bags(out,pair.minor.bags);
        out << '\n';
    }
}

inline void local(Run& run, const Fixtures& graphs, Hunt hunt, Clock::time_point end,
                  bool rooted = false) {
    std::cout << "LOCAL_START hunt=" << hunt_name(hunt) << " rooted=" << rooted << '\n';
    SweepCount totals;
    std::uint64_t proposals = 0, accepted = 0, minor_free = 0, coverage_checked = 0, coverage_unknown = 0;
    int best_coverage = 0, max_defects = 0;
    run.parallel(run.threads,[&](std::size_t id) {
        Rng rng(0x5ea292ULL+id+100*static_cast<unsigned>(hunt)+1000*rooted);
        int min_k = hunt == Hunt::jorgensen ? 6 : 7;
        int t = min_k;
        SweepCount count;
        std::uint64_t made = 0, taken = 0, without = 0, covered = 0, partial = 0;
        int best = 0, high_defects = 0, current_score = -10000;
        Graph current;
        std::unordered_set<std::uint64_t> tabu;
        std::queue<std::uint64_t> order;
        int centre = rooted ? 7 : -1;
        for (std::uint64_t iteration = 0; Clock::now() < end; ++iteration) {
            if (iteration % 128 == 0 || current.n == 0) {
                if (rooted) {
                    current = graphs.at((id + iteration/128) % 2 ? "H2" : "H3");
                } else {
                    const int lo = hunt == Hunt::hadwiger ? 19 : 14;
                    const int hi = hunt == Hunt::hadwiger ? 30 : hunt == Hunt::jorgensen ? 22 : 36;
                    int n = lo + (static_cast<int>(id) + static_cast<int>(iteration/128)) % (hi-lo+1);
                    const int apices = hunt == Hunt::jorgensen ? 1 : 2;
                    current = cone(sphere(n-apices,rng),apices);
                    if ((iteration/128 + id) % 4 == 0) {
                        // Regular seeds explore a region away from apex joins.
                        Group group(Family::cyclic,n);
                        int pairs = hunt == Hunt::jorgensen ? 3 : 4;
                        Mask set = 0;
                        while (size(set) < 2*pairs)
                            set |= group.doubles[rng.at(static_cast<int>(group.doubles.size()))];
                        current = group.graph(set);
                    }
                }
                tabu.clear();
                order = {};
                current_score = -10000;
            }
            Graph candidate = current;
            bool changed = rng.at(3) == 0 ? switch_edges(candidate,rng,centre)
                                          : mutate(candidate,rng,centre);
            if (!changed) continue;
            ++made;
            auto hash = fingerprint(candidate);
            if (!tabu.insert(hash).second) continue;
            order.push(hash);
            if (order.size() > 64) { tabu.erase(order.front()); order.pop(); }
            if (!density_window(hunt,candidate.n,candidate.edges())) continue;
            ++count.density;
            const int low_degree = candidate.min_degree();
            int score = 12*std::min(low_degree,min_k);
            const std::string label = (rooted ? "rooted_" : "local_") + std::to_string(id) +
                                      "_" + std::to_string(iteration);
            if (low_degree >= min_k && candidate.connected()) {
                ++count.connected;
                if (hunt == Hunt::hadwiger) {
                    if (direct_shape(candidate)) {
                        ++count.shape;
                        Colours word{};
                        int greedy = dsatur(candidate,word);
                        int defects = six_conflicts(candidate,word,rng,greedy);
                        high_defects = std::max(high_defects,defects);
                        score += 10 + 4*greedy + 10*defects;
                        if (greedy > 6) {
                            ++count.colour_calls;
                            auto next = colourable(candidate,6,word,std::min(end,Clock::now()+std::chrono::seconds(1)),true);
                            if (next == Verdict::unknown) ++count.colour_unknown;
                            if (next == Verdict::no) {
                                ++count.hard;
                                score += 100;
                                if (connectivity(candidate,min_k) >= min_k) {
                                    ++count.enough_conn;
                                    auto before = count.sat_no;
                                    classify_minor(run,hunt,candidate,rng,count,label,1,end);
                                    if (count.sat_no > before) ++without;
                                }
                            }
                        } else if (!apex_set(candidate,2)) {
                            score += 7;
                            // Explore heuristic K7 failures inside the HC7
                            // window even when the candidate has a 6-colouring.
                            if (contraction_minor(candidate,t,rng,2).empty()) score += 6;
                        }
                    }
                } else {
                    int apices = hunt == Hunt::jorgensen ? 1 : 2;
                    auto deletion = apex_set(candidate,apices);
                    if (!deletion) { score += 8; ++count.nonapex; }
                    if ((!deletion || rooted) && contraction_minor(candidate,t,rng,4).empty()) {
                        score += 15;
                        if (connectivity(candidate,min_k) >= min_k) {
                            ++count.enough_conn;
                            auto cap = std::min(end,Clock::now()+std::chrono::milliseconds(350));
                            auto result = minor(candidate,t,rng,48,cap,4500,deletion,false);
                            if (result.verdict == Verdict::yes) {
                                if (std::string_view(result.method) == "contraction") ++count.heuristic;
                                else ++count.sat_yes;
                            }
                            if (result.verdict == Verdict::unknown) {
                                ++count.minor_unknown;
                                save_candidate(run,hunt,candidate,label,"UNRESOLVED_MINOR");
                            }
                            if (result.verdict == Verdict::no) {
                                ++without;
                                if (!deletion) {
                                    ++count.sat_no;
                                    save_candidate(run,hunt,candidate,label,"SAT_UNSAT_CANDIDATE");
                                }
                                if (rooted) {
                                    const auto h = candidate.induced(candidate.adj[centre]);
                                    require(isomorphic_small(h,neighbourhood(h2_missing)) ||
                                            isomorphic_small(h,neighbourhood(h3_missing)), "rooted shape lost");
                                    ++covered;
                                    auto pairs = coverage(candidate,centre,deletion,
                                                std::min(end,Clock::now()+std::chrono::milliseconds(400)),4500);
                                    int yes = 0;
                                    for (const auto& pair : pairs) {
                                        yes += pair.minor.verdict == Verdict::yes;
                                        partial += pair.minor.verdict == Verdict::unknown;
                                    }
                                    if (yes > best) {
                                        best = yes;
                                        save_coverage(run,candidate,centre,label,pairs);
                                    }
                                    if (yes > 5) {
                                        save_candidate(run,hunt,candidate,label,"COVERAGE_ABOVE_FIVE");
                                        save_coverage(run,candidate,centre,label,pairs);
                                    }
                                    score += 8*yes;
                                }
                            }
                        }
                    }
                }
            }
            const double temperature = 7.0 - 6.0*double(iteration%128)/128.0;
            if (score >= current_score || rng.unit() < std::exp((score-current_score)/temperature)) {
                current = candidate;
                current_score = score;
                ++taken;
            }
        }
        std::lock_guard guard(run.output);
        totals += count;
        proposals += made; accepted += taken; minor_free += without; coverage_checked += covered;
        coverage_unknown += partial;
        best_coverage = std::max(best_coverage,best);
        max_defects = std::max(max_defects,high_defects);
    });
    count_line("LOCAL_SCREEN",hunt_name(hunt),rooted ? "rooted" : "edge_swap",totals,0,0);
    std::cout << "LOCAL_SUMMARY hunt=" << hunt_name(hunt) << " rooted=" << rooted
              << " proposals=" << proposals << " accepted=" << accepted << " minor_free=" << minor_free
              << " coverage_graphs=" << coverage_checked << " best_coverage=" << best_coverage
              << " coverage_unknown_pair_calls=" << coverage_unknown
              << " max_min_conflicts_estimate=" << max_defects << '\n';
}

// A separate trajectory keeps every accepted state inside the exact HC7
// search class. The first HC7 trajectory also explores outside this class.
inline void local_minor_free(Run& run) {
    std::uint64_t proposals = 0, eligible = 0, accepted = 0, colour_calls = 0,
                  colour_unknown = 0, minor_unknown = 0, minorfree_nonapex = 0, hard = 0;
    int peak = 0;
    run.parallel(run.threads,[&](std::size_t id) {
        Rng rng(0x532e97+id);
        std::uint64_t p = 0, f = 0, a = 0, c = 0, cu = 0, mu = 0, nonapex = 0, h = 0;
        int max_defects = 0, current_score = -1;
        Graph current;
        std::unordered_set<std::uint64_t> tabu;
        std::queue<std::uint64_t> history;
        for (std::uint64_t i = 0; Clock::now() < run.end; ++i) {
            if (current.n == 0 || i % 128 == 0) {
                int n = 19 + (id + i/128)%12;
                current = cone(sphere(n-2,rng),2);
                current_score = -1;
                tabu.clear();
                history = {};
            }
            Graph candidate = current;
            if (!(rng.at(3) ? mutate(candidate,rng) : switch_edges(candidate,rng))) continue;
            ++p;
            if (candidate.min_degree() < 7 || !density_window(Hunt::hadwiger,candidate.n,candidate.edges()) ||
                !direct_shape(candidate)) continue;
            auto hash = fingerprint(candidate);
            if (!tabu.insert(hash).second) continue;
            history.push(hash);
            if (history.size() > 64) { tabu.erase(history.front()); history.pop(); }
            auto apex = apex_set(candidate,2);
            if (!apex) {
                auto cap = std::min(run.end,Clock::now()+std::chrono::milliseconds(200));
                auto result = minor(candidate,7,rng,48,cap,3500,{},false);
                if (result.verdict == Verdict::yes) continue;
                if (result.verdict == Verdict::unknown) {
                    ++mu;
                    continue;
                }
            }
            if (connectivity(candidate,7) != 7) continue;
            ++f;
            nonapex += !apex;
            Colours word{};
            int greedy = dsatur(candidate,word);
            int defects = six_conflicts(candidate,word,rng,greedy);
            max_defects = std::max(max_defects,defects);
            if (greedy > 6) {
                ++c;
                auto colour = colourable(candidate,6,word,
                                         std::min(run.end,Clock::now()+std::chrono::seconds(2)),true);
                cu += colour == Verdict::unknown;
                if (colour != Verdict::yes) {
                    h += colour == Verdict::no;
                    save_candidate(run,Hunt::hadwiger,candidate,"feasible_"+std::to_string(id)+"_"+std::to_string(i),
                                   colour == Verdict::no ? "SAT_UNSAT_CANDIDATE" : "UNRESOLVED_COLOUR");
                }
            }
            int score = greedy + 4*defects;
            double temperature = 3.0 - 2.5*double(i%128)/128.0;
            if (score >= current_score || rng.unit() < std::exp((score-current_score)/temperature)) {
                current = candidate;
                current_score = score;
                ++a;
            }
        }
        std::lock_guard guard(run.output);
        proposals += p; eligible += f; accepted += a; colour_calls += c;
        colour_unknown += cu; minor_unknown += mu; hard += h; minorfree_nonapex += nonapex;
        peak = std::max(peak,max_defects);
    });
    std::cout << "MINOR_FREE_LOCAL proposals=" << proposals << " eligible=" << eligible
              << " accepted=" << accepted << " colour_calls=" << colour_calls << " hard=" << hard
              << " colour_unknown=" << colour_unknown << " minor_unknown=" << minor_unknown
              << " nonapex_minor_free=" << minorfree_nonapex
              << " max_min_conflicts_estimate=" << peak << '\n';
}
