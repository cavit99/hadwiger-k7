#pragma once

#include "wave2_groups.hpp"

inline Graph multipartite(int n, int part_size) {
    Graph g(n);
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < a; ++b)
            if (a/part_size != b/part_size) g.add(a,b);
    return g;
}

inline Graph generalized_petersen(int m, int step) {
    Graph g(2*m);
    for (int i = 0; i < m; ++i) {
        g.add(i,(i+1)%m);
        g.add(i,m+i);
        g.add(m+i,m+(i+step)%m);
    }
    return g;
}

inline Graph lift_base(int family, Rng& rng) {
    switch (family) {
        case 0: case 1: case 2: case 3: return complete(5+family);
        case 4: {
            auto g = complete(8);
            for (int i = 0; i < 8; i += 2) g.erase(i,i+1);
            return g;
        }
        case 5: {
            auto g = complete(9);
            for (int i = 0; i < 8; i += 2) g.erase(i,i+1);
            if (rng.at(2)) {
                for (int i = 0; i < 8; i += 2) g.erase(i+1,(i+2)%8);
            } else { g.add(0,1); g.add(2,3); }
            return g;
        }
        case 6: return multipartite(9,3);
        case 7: return multipartite(8,2);
        case 8: return multipartite(8,4);
        case 9: return generalized_petersen(5,2);
        case 10: {
            Graph g(14);
            for (int i = 0; i < 7; ++i)
                for (int d : {0,1,3}) g.add(i,7+(i+d)%7);
            return g;
        }
        case 11: return generalized_petersen(8,3);
        case 12: {
            int n = 6+rng.at(11), d = 2+rng.at(std::min(n-1,8)-1);
            if (n%2 && d%2) --d;
            Graph g(n);
            for (int i = 0; i < n; ++i) {
                for (int j = 1; j <= d/2; ++j) g.add(i,(i+j)%n);
                if (d%2) g.add(i,(i+n/2)%n);
            }
            for (int i = 0; i < 24; ++i) switch_edges(g,rng);
            return g;
        }
        default: {
            const int n = 6+rng.at(11), degree = 4+rng.at(5);
            Graph g(n);
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < u; ++v)
                    if (rng.at(n-1) < degree) g.add(u,v);
            return g;
        }
    }
}

inline constexpr std::array lift_base_names{"K5","K6","K7","K8","K8-M","K9-2M","K333",
    "K2222","K44","Petersen","Heawood","MobiusKantor","regular","dense"};

inline std::vector<TableGroup> voltage_groups() {
    std::vector<TableGroup> groups;
    for (int n = 2; n <= 6; ++n) groups.push_back(cyclic_table(n));
    groups.emplace_back("Z2^2",4,[](int a,int b) { return a^b; });
    groups.emplace_back("Z2^3",8,[](int a,int b) { return a^b; });
    groups.push_back(permutation_table(3,false));
    return groups;
}

struct VoltageEdge { int u, v, voltage; };

inline Graph voltage_lift(int n, const TableGroup& group, const std::vector<VoltageEdge>& edges) {
    Graph g(n*group.n);
    for (auto [u,v,h] : edges)
        for (int a = 0; a < group.n; ++a) {
            const int x = u*group.n+a, y = v*group.n+group.mul[a][h];
            require(x != y && !g.edge(x,y), "repeated voltage produces a parallel lift edge");
            g.add(x,y);
        }
    return g;
}

inline Graph random_lift(const Graph& base, const TableGroup& group, Rng& rng) {
    auto edges = edge_list(base);
    std::vector<Mask> used(edges.size());
    std::vector<VoltageEdge> recipe;
    std::array<int,64> degrees{};
    const int identity_bias = rng.at(5);
    for (std::size_t i = 0; i < edges.size(); ++i) {
        auto [u,v] = edges[i];
        int h = rng.at(5) < identity_bias ? 0 : rng.at(group.n);
        used[i] = bit(h);
        recipe.push_back({u,v,h});
        ++degrees[u]; ++degrees[v];
    }
    const int goal = 7+rng.at(4);
    for (;;) {
        int best = 0;
        std::size_t pick = edges.size();
        for (std::size_t i = 0; i < edges.size(); ++i) {
            auto [u,v] = edges[i];
            if (degrees[u] >= 10 || degrees[v] >= 10 || used[i] == low(group.n)) continue;
            int deficit = std::max(0,goal-degrees[u])+std::max(0,goal-degrees[v]);
            const int score = 5*deficit+rng.at(5);
            if (deficit && score > best) {
                best = score;
                pick = i;
            }
        }
        if (pick == edges.size()) break;
        auto [u,v] = edges[pick];
        Mask unused = low(group.n)&~used[pick];
        int offset = rng.at(size(unused));
        while (offset--) pop(unused);
        int h = first(unused);
        used[pick] |= bit(h);
        recipe.push_back({u,v,h});
        ++degrees[u]; ++degrees[v];
    }
    return voltage_lift(base.n,group,recipe);
}

inline std::ofstream wave2_samples(const Run& run, std::size_t worker) {
    std::ofstream out(run.dir/("models_"+std::to_string(worker)+".txt"));
    require(bool(out), "opening model sample file");
    return out;
}

inline void wave2_lifts(Run& run) {
    auto groups = voltage_groups();
    std::array<std::array<ScreenCount,3>,lift_base_names.size()> totals{};
    std::array<std::uint64_t,8> group_counts{};
    run.parallel(run.threads,[&](std::size_t worker) {
        Rng rng(0x2a7658+worker);
        auto out = wave2_samples(run,worker);
        decltype(totals) counts{};
        decltype(group_counts) used{};
        for (std::uint64_t i = 0; Clock::now() < run.end; ++i) {
            int family = (i+worker)%lift_base_names.size();
            auto base = lift_base(family,rng);
            int h = rng.at(static_cast<int>(groups.size()));
            while (base.n*groups[h].n > 64) h = rng.at(static_cast<int>(groups.size()));
            auto g = random_lift(base,groups[h],rng);
            ++used[h];
            for (int a = 0; a <= 2 && g.n+a <= 64 && Clock::now() < run.end; ++a) {
                if (a && (g.min_degree() < 5 || !direct_shape(g))) break;
                auto host = a ? partial_cone(g,a,rng) : g;
                screen_graph(run,counts[family][a],host,rng,out,
                             "A_"+std::to_string(worker)+"_"+std::to_string(i)+"_"+std::to_string(a));
            }
        }
        require(bool(out), "writing model samples failed");
        std::lock_guard lock(run.output);
        for (std::size_t b = 0; b < counts.size(); ++b)
            for (int a = 0; a < 3; ++a) totals[b][a] += counts[b][a];
        for (std::size_t h = 0; h < used.size(); ++h) group_counts[h] += used[h];
    });
    ScreenCount total;
    for (std::size_t b = 0; b < totals.size(); ++b)
        for (int a = 0; a < 3; ++a) {
            screen_summary("2A base="+std::string(lift_base_names[b])+" apices="+std::to_string(a),totals[b][a]);
            total += totals[b][a];
        }
    for (std::size_t h = 0; h < groups.size(); ++h)
        std::cout << "2A_GROUP group=" << groups[h].name << " lifts=" << group_counts[h] << '\n';
    screen_summary("2A_TOTAL",total);
}

inline std::uint64_t binomial(int n, int k) {
    if (k < 0 || k > n) return 0;
    std::uint64_t result = 1;
    for (int i = 1; i <= k; ++i) result = result*(n-i+1)/i;
    return result;
}

inline std::uint64_t generating_set_count(const TableGroup& group) {
    std::uint64_t result = 0;
    for (int d = 6; d <= 10; ++d)
        for (int p = 0; p <= d/2; ++p)
            result += binomial(static_cast<int>(group.doubles.size()),p)*
                      binomial(static_cast<int>(group.singles.size()),d-2*p);
    return result;
}

inline Mask random_generators(const TableGroup& group, Rng& rng) {
    const int degree = 6+rng.at(5);
    const int singles = static_cast<int>(group.singles.size());
    const int doubles = static_cast<int>(group.doubles.size());
    const int least = std::max(0,(degree-singles+1)/2), most = std::min(doubles,degree/2);
    if (least > most || (degree%2 && !singles)) return 0;
    int pairs = least+rng.at(most-least+1);
    Mask selection = 0;
    for (int have = 0; have < pairs;) {
        auto mask = group.doubles[rng.at(doubles)];
        if (!(selection & mask)) { selection |= mask; ++have; }
    }
    for (int have = 0; have < degree-2*pairs;) {
        auto mask = group.singles[rng.at(singles)];
        if (!(selection & mask)) { selection |= mask; ++have; }
    }
    return group.conjugacy_minimum(selection);
}

inline Graph mycielski(const Graph& base) {
    Graph g(2*base.n+1);
    for (auto [a,b] : edge_list(base)) {
        g.add(a,b); g.add(a,base.n+b); g.add(b,base.n+a);
    }
    for (int v = 0; v < base.n; ++v) g.add(base.n+v,g.n-1);
    return g;
}

inline Graph exotic_graph(int family, Rng& rng) {
    if (family == 0) {
        int m = 7+rng.at(26), step = 1+rng.at((m-1)/2);
        auto g = generalized_petersen(m,step);
        if (rng.at(2))
            for (int i = 0, shift = 1+rng.at(m-1); i < m; ++i) g.add(i,m+(i+shift)%m);
        return rng.at(3) ? g : g.complement();
    }
    if (family == 1) {
        int rows = 2+rng.at(5), width = (14+rows-1)/rows+rng.at(64/rows-(14+rows-1)/rows+1);
        Graph g(rows*width);
        int twist = rng.at(width);
        for (int a = 0; a < rows; ++a) {
            int chords = 1+rng.at(std::min(3,width-1));
            int next = (a+1)%rows, offset = a+1 == rows ? twist : 0;
            for (int b = 0; b < width; ++b) {
                int u = a*width+b;
                for (int d = 1; d <= chords; ++d) g.add(u,a*width+(b+d)%width);
                g.add(u,next*width+(b+offset)%width);
                g.add(u,next*width+(b+offset+1)%width);
            }
        }
        return rng.at(3) ? g : g.complement();
    }
    if (family <= 4) {
        std::vector<Mask> sets;
        do {
            sets.clear();
            int n = 6+rng.at(8), k = 2+rng.at(3);
            for (Mask s = 1; s < bit(n); ++s)
                if (size(s) == k && (family != 3 || !(s & rotate(s,1,n)))) sets.push_back(s);
        } while (sets.size() < 14 || sets.size() > 64);
        Graph g(static_cast<int>(sets.size()));
        for (int a = 0; a < g.n; ++a)
            for (int b = 0; b < a; ++b)
                if (family == 4 ? size(sets[a]^sets[b]) == 2 : !(sets[a]&sets[b])) g.add(a,b);
        return rng.at(4) ? g : g.complement();
    }
    if (family <= 6) {
        Graph g(14+rng.at(51));
        int degree = 2+rng.at(5);
        for (int i = 0; i < 8*g.n; ++i) {
            int a = rng.at(g.n), b = rng.at(g.n);
            if (a == b || g.edge(a,b) || g.degree(a) >= degree || g.degree(b) >= degree ||
                (g.adj[a]&g.adj[b])) continue;
            if (family == 6 && (g.neighbours(g.adj[a])&g.adj[b])) continue;
            g.add(a,b);
        }
        return g.complement();
    }
    int n = 5+2*rng.at(13);
    Graph g(n);
    for (int v = 0; v < n; ++v) g.add(v,(v+1)%n);
    if (rng.at(3) == 0) g = g.complement();
    do { g = mycielski(g); } while (g.n < 14 || (g.n <= 31 && rng.at(2)));
    return g;
}

inline void wave2_cayley(Run& run) {
    auto groups = wave2_groups();
    constexpr std::array exotic_names{"Petersen","cyclic_layers","Kneser","Schrijver","Johnson",
                                     "triangle_free_complement","girth5_complement","Mycielski"};
    std::vector<std::set<Mask>> seen(groups.size());
    std::vector<ScreenCount> totals(groups.size()+exotic_names.size());
    std::vector<std::pair<std::size_t,Mask>> exhaustive;
    std::vector<std::size_t> sampled;
    for (std::size_t h = 0; h < groups.size(); ++h) {
        const auto& group = groups[h];
        auto count = generating_set_count(group);
        if (count > 35000) { sampled.push_back(h); continue; }
        for (int d = 6; d <= 10; ++d)
            for (int p = 0; p <= d/2; ++p)
                choose_masks(group.doubles,p,[&](Mask pairs) {
                    choose_masks(group.singles,d-2*p,[&](Mask singles) {
                        const auto set = pairs|singles;
                        if (group.conjugacy_minimum(set) == set) exhaustive.emplace_back(h,set);
                    });
                });
    }
    std::vector<std::uint64_t> scheduled(groups.size());
    for (auto [h,set] : exhaustive) ++scheduled[h];
    std::atomic<std::size_t> cursor{0};
    run.parallel(run.threads,[&](std::size_t worker) {
        Rng rng(0x2b71a6+worker);
        auto out = wave2_samples(run,worker);
        std::vector<ScreenCount> counts(totals.size());
        for (std::size_t i = 0; Clock::now() < run.end; ++i) {
            std::size_t h;
            Graph g;
            auto j = cursor.fetch_add(1,std::memory_order_relaxed);
            if (j < exhaustive.size()) {
                auto [group,set] = exhaustive[j];
                h = group;
                g = groups[h].cayley(set);
            } else if ((i+worker)%4 != 0) {
                h = sampled[(i+i/4+worker)%sampled.size()];
                Mask set = random_generators(groups[h],rng);
                if (!set) continue;
                {
                    std::lock_guard lock(run.output);
                    if (!seen[h].insert(set).second) continue;
                }
                g = groups[h].cayley(set);
            } else {
                h = groups.size()+(i/4+worker)%exotic_names.size();
                g = exotic_graph(static_cast<int>(h-groups.size()),rng);
            }
            screen_graph(run,counts[h],g,rng,out,
                         "B_"+std::to_string(worker)+"_"+std::to_string(i),h < groups.size());
        }
        require(bool(out), "writing model samples failed");
        std::lock_guard lock(run.output);
        for (std::size_t h = 0; h < counts.size(); ++h) totals[h] += counts[h];
    });
    ScreenCount total, cayley, exotic;
    for (std::size_t h = 0; h < totals.size(); ++h) {
        std::string label;
        if (h < groups.size()) {
            label = groups[h].name+" n="+std::to_string(groups[h].n)+" raw_space="+
                std::to_string(generating_set_count(groups[h]))+" exhaustive_reps="+std::to_string(scheduled[h]);
            cayley += totals[h];
        } else {
            label = exotic_names[h-groups.size()];
            exotic += totals[h];
        }
        screen_summary("2B family="+label,totals[h]);
        total += totals[h];
    }
    screen_summary("2B_CAYLEY",cayley);
    screen_summary("2B_EXOTIC",exotic);
    screen_summary("2B_TOTAL",total);
}
