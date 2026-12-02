#pragma once

#include "inspection.hpp"
#include "surface.hpp"

inline Graph annulus(int width, int layers) {
    Graph g(width*layers+2);
    for (int j = 0; j < layers; ++j)
        for (int i = 0; i < width; ++i) {
            const int u = 1 + width*j + i, v = 1 + width*j + (i+1)%width;
            g.add(u,v);
            if (j+1 < layers) { g.add(u,u+width); g.add(u,v+width); }
            if (!j) g.add(0,u);
            if (j+1 == layers) g.add(g.n-1,u);
        }
    return g;
}

inline Triangulation sphere_embedding(const Graph& g) {
    const auto rotation = planar_rotation(g);
    require(rotation.has_value(), "planar seed expected");
    Triangulation result{g.n,{}};
    for (int v = 0; v < g.n; ++v) {
        const auto& row = (*rotation)[v];
        for (std::size_t i = 0; i < row.size(); ++i) {
            int a = row[i], b = row[(i+1)%row.size()];
            if (v < a && v < b) {
                require(g.edge(a,b), "nontriangular face");
                result.faces.push_back({v,a,b});
            }
        }
    }
    require(static_cast<int>(result.faces.size()) == 2*g.n-4, "incorrect spherical faces");
    return result;
}

// Move an interval of the cyclic link to a new vertex. Its two ends
// remain neighbours of both vertices; the two new faces close the links.
inline bool split_vertex(Triangulation& surface, int v, Rng& rng, int minimum) {
    std::array<Mask,64> link{};
    for (auto f : surface.faces) if (Triangulation::contains(f,v)) {
        int a = Triangulation::opposite(f,v,-1), b = Triangulation::opposite(f,v,a);
        link[a] |= bit(b);
        link[b] |= bit(a);
    }
    std::vector<int> cycle;
    for (int a = 0; a < surface.n; ++a) if (link[a]) cycle.push_back(a);
    const int degree = static_cast<int>(cycle.size());
    if (degree < std::max(3,2*minimum-4)) return false;
    int a = cycle[rng.at(degree)], previous = -1;
    for (int i = 0; i < degree; ++i) {
        cycle[i] = a;
        int next = first(link[a] & ~(previous < 0 ? 0 : bit(previous)));
        previous = a;
        a = next;
    }
    const int span = minimum-2+rng.at(degree-2*minimum+5);
    const int left = cycle[0], right = cycle[span], new_vertex = surface.n++;
    for (int i = 0; i < span; ++i) {
        auto [f,h] = surface.incident(cycle[i],cycle[i+1]);
        auto& face = Triangulation::contains(surface.faces[f],v) ? surface.faces[f] : surface.faces[h];
        *std::find(face.begin(),face.end(),v) = new_vertex;
    }
    surface.faces.push_back({v,new_vertex,left});
    surface.faces.push_back({v,right,new_vertex});
    return true;
}

inline std::vector<std::pair<int,int>> edge_list(const Graph& g) {
    std::vector<std::pair<int,int>> result;
    for (int v = 0; v < g.n; ++v)
        for (Mask row = g.adj[v] & low(v); row;)
            result.emplace_back(pop(row),v);
    return result;
}

inline Graph lock_base(int family, Rng& rng, int target_order = 0) {
    const int width = family+5;
    const int order = target_order ? target_order : (family == 0 ? 17+rng.at(26) : 16+rng.at(27));
    int layers = std::min((order-2)/width, (family == 0 ? 3 : 2)+rng.at(6));
    auto surface = sphere_embedding(annulus(width,layers));
    while (surface.n < order) {
        const int n = surface.n, start = rng.at(n);
        for (int i = 0; i < n && surface.n == n; ++i) split_vertex(surface,(start+i)%n,rng,5);
        require(surface.n == n+1, "spherical base has no degree-preserving split");
    }
    for (int i = 0; i < 4+rng.at(24); ++i) {
        auto changed = surface;
        changed.flip(rng);
        if (changed.graph().min_degree() >= 5) surface = std::move(changed);
    }
    return surface.graph();
}

struct LockEdge {
    int x, y, codegree;
    Colours upper;
    LockResult result;
};

inline void write_lock_proof(const Graph& g, int x, int y, const std::string& prefix) {
    require(all_class_lock(g,x,y,Clock::time_point::max(),prefix).locked == Verdict::yes,
            "wave 2 lock did not reproduce");
    std::ofstream out(prefix+".graph");
    require(bool(out), "opening lock certificate");
    write_graph(out,g);
    out << x << ' ' << y << '\n';
    write_apex_embedding(out,g,bit(g.n-2)|bit(g.n-1));
}

inline std::optional<LockEdge> wave2_lock_edge(const Graph& g, int codegree, Rng& rng, Run& run,
                                              std::uint64_t& colour_unknown) {
    auto edges = edge_list(g);
    while (!edges.empty() && Clock::now() < run.end) {
        auto i = rng.at(static_cast<int>(edges.size()));
        auto [x,y] = edges[i];
        edges[i] = edges.back();
        edges.pop_back();
        if (g.degree(x) > g.degree(y)) std::swap(x,y);
        if (g.degree(x) > 9 || size(g.adj[x] & g.adj[y]) != codegree) continue;
        Graph core = g.induced(g.all() & ~(bit(x) | bit(y)));
        auto cap = std::min(run.end,Clock::now()+std::chrono::milliseconds(75));
        Colours lower{}, upper{};
        auto five = colourable(core,5,lower,cap);
        if (five == Verdict::unknown) ++colour_unknown;
        if (five != Verdict::no) continue;
        auto six = colourable(core,6,upper,cap);
        if (six == Verdict::unknown) ++colour_unknown;
        if (six != Verdict::yes) continue;
        // Require a feasible quotient, even if the lock formula is UNSAT.
        Colours quotient{};
        auto feasible = colourable(contract_edge(g,x,y),6,quotient,cap);
        if (feasible == Verdict::unknown) ++colour_unknown;
        if (feasible != Verdict::yes) continue;
        auto outcome = all_class_lock(g,x,y,std::min(run.end,Clock::now()+std::chrono::milliseconds(150)));
        if (outcome.locked == Verdict::yes) {
            auto prefix = (run.dir/("locked_" + std::to_string(fingerprint(g)) + "_" +
                                   std::to_string(x) + "_" + std::to_string(y))).string();
            write_lock_proof(g,x,y,prefix);
        }
        return LockEdge{x,y,codegree,upper,outcome};
    }
    return {};
}

inline void wave2_lock(Run& run) {
    struct Count {
        std::uint64_t recipes{}, plane5{}, host7{}, duplicate{}, eligible{}, colour_unknown{};
        std::array<std::uint64_t,2> unlocked{}, locked{}, unknown{};
    };
    std::array<Count,3> totals{};
    std::set<std::vector<Mask>> seen;
    run.parallel(run.threads,[&](std::size_t worker) {
        Rng rng(0x5210cc+worker);
        const int quota = 10000 / run.threads + (worker < static_cast<unsigned>(10000 % run.threads));
        std::ofstream out(run.dir/("locks_" + std::to_string(worker) + ".txt"));
        require(bool(out), "opening lock sample file");
        std::array<Count,3> counts{};
        for (int saved = 0; saved < quota && Clock::now() < run.end;) {
            int family = (worker+saved)%3;
            auto& count = counts[family];
            ++count.recipes;
            auto base = lock_base(family,rng);
            if (connectivity(base,5) != 5) continue;
            ++count.plane5;
            Graph g = cone(base,2);
            auto edges = edge_list(base);
            auto [a,b] = edges[rng.at(static_cast<int>(edges.size()))];
            if (base.degree(a) < 6 || base.degree(b) < 6 || size(base.adj[a]&base.adj[b]) != 2)
                continue;
            g.erase(base.n,a);
            g.erase(base.n+1,b);
            for (int i = 0, k = rng.at(8); i < k; ++i) {
                int v = rng.at(base.n), apex = base.n+rng.at(2);
                if (g.degree(v) > 7) g.erase(v,apex);
            }
            if (connectivity(g,7) != 7) continue;
            ++count.host7;
            auto tight = wave2_lock_edge(g,2,rng,run,count.colour_unknown);
            if (!tight) continue;
            auto broad = wave2_lock_edge(g,4,rng,run,count.colour_unknown);
            if (!broad) continue;
            {
                std::lock_guard lock(run.output);
                if (!seen.emplace(g.adj.begin(),g.adj.begin()+g.n).second) {
                    ++count.duplicate;
                    continue;
                }
            }
            ++saved;
            ++count.eligible;
            out << "lock " << family << " 2\n";
            write_graph(out,g);
            write_apex_embedding(out,g,bit(base.n)|bit(base.n+1));
            for (std::size_t i = 0; const auto& edge : {*tight,*broad}) {
                out << edge.x << ' ' << edge.y << ' ' << edge.codegree << ' '
                    << static_cast<int>(edge.result.locked) << ' '
                    << colour_word(edge.upper,g.n-2);
                if (edge.result.locked == Verdict::no) {
                    ++count.unlocked[i];
                    out << ' ' << colour_word(edge.result.colours,g.n);
                } else if (edge.result.locked == Verdict::yes) ++count.locked[i];
                else {
                    ++count.unknown[i];
                    std::ofstream pending(run.dir/("locks_"+std::to_string(worker)+"_"+
                        std::to_string(saved-1)+"_"+std::to_string(edge.codegree)+".pending"));
                    write_graph(pending,g);
                    pending << edge.x << ' ' << edge.y << '\n';
                }
                out << '\n';
                ++i;
            }
        }
        require(bool(out), "writing lock samples failed");
        std::lock_guard lock(run.output);
        for (int f = 0; f < 3; ++f) {
            const auto& c = counts[f];
            auto& all = totals[f];
            all.recipes += c.recipes; all.plane5 += c.plane5; all.host7 += c.host7;
            all.duplicate += c.duplicate; all.eligible += c.eligible; all.colour_unknown += c.colour_unknown;
            for (int i = 0; i < 2; ++i) {
                all.unlocked[i] += c.unlocked[i]; all.locked[i] += c.locked[i]; all.unknown[i] += c.unknown[i];
            }
        }
    });
    for (int f = 0; f < 3; ++f) {
        const auto& c = totals[f];
        std::cout << "2E family=" << f+5 << " recipes=" << c.recipes << " plane5=" << c.plane5
                  << " host7=" << c.host7 << " duplicate=" << c.duplicate << " eligible=" << c.eligible
                  << " colour_unknown=" << c.colour_unknown;
        for (int i = 0; i < 2; ++i)
            std::cout << " cd" << 2+2*i << "_unlocked=" << c.unlocked[i]
                      << " cd" << 2+2*i << "_locked=" << c.locked[i]
                      << " cd" << 2+2*i << "_unknown=" << c.unknown[i];
        std::cout << '\n';
    }
}
