#pragma once

#include "wave2_surface.hpp"

inline Graph replace_neighbourhood(Graph g, int family) {
    for (int v = 0; v < g.n; ++v) if (g.edge(7,v)) g.erase(7,v);
    const auto h = family == 0 ? neighbourhood(h1_missing) : family == 1 ?
                   neighbourhood(h2_missing) : neighbourhood(h3_missing);
    for (int v = 0; v < 7; ++v) {
        g.add(7,v);
        for (int u = 0; u < v; ++u) {
            if (h.edge(u,v)) g.add(u,v);
            else g.erase(u,v);
        }
    }
    return g;
}

inline Graph cap_rooted_plane(const Graph& base, const Graph& fixture, Mask apices, Rng& rng) {
    Graph g(base.n+2);
    std::vector<int> labels;
    for (Mask row = g.all() & ~apices; row;) labels.push_back(pop(row));
    for (auto [x,y] : edge_list(base)) g.add(labels[x],labels[y]);
    int x = first(apices), y = first(apices & ~bit(x));
    g.add(x,y);
    for (int apex : {x,y}) {
        for (int v : labels) if (v >= 8 || fixture.edge(apex,v)) g.add(apex,v);
        for (int j = 0, amount = rng.at(7); j < amount; ++j) {
            int v = 8+rng.at(g.n-8);
            if (g.degree(v) > 7) g.erase(apex,v);
        }
    }
    return g;
}

inline std::optional<Graph> resize_rooted_plane(const Graph& fixture, Mask apices, int n, Rng& rng) {
    auto base = fixture.induced(fixture.all() & ~apices);
    // The first six vertices of the compact base are the rim and its centre.
    while (base.n+2 > n) {
        auto edges = edge_list(base);
        bool found = false;
        while (!edges.empty()) {
            int i = rng.at(static_cast<int>(edges.size()));
            auto [x,y] = edges[i];
            edges[i] = edges.back(); edges.pop_back();
            if (y < 6 || x == 5 || size(base.adj[x]&base.adj[y]) != 2) continue;
            if (x < 5 && (base.adj[y]&low(6)&~(base.adj[x]|bit(x)))) continue;
            auto next = contract_edge(base,x,y);
            if (next.min_degree() < 5 || connectivity(next,5) < 5) continue;
            auto host = cap_rooted_plane(next,fixture,apices,rng);
            if (host.min_degree() < 7) continue;
            base = next;
            found = true;
            break;
        }
        if (!found) return {};
    }
    auto surface = sphere_embedding(base);
    while (surface.n+2 < n) {
        const int begin = rng.at(surface.n-6), old = surface.n;
        for (int i = 0; i < old-6 && old == surface.n; ++i)
            split_vertex(surface,6+(begin+i)%(old-6),rng,5);
        if (old == surface.n) return {};
    }
    for (int i = 0, attempts = rng.at(24); i < attempts; ++i) {
        auto next = surface;
        next.flip(rng);
        auto g = next.graph(), old = surface.graph();
        bool fixed = true;
        for (int v = 0; v < 6; ++v) fixed &= (g.adj[v]&low(6)) == (old.adj[v]&low(6));
        if (fixed && g.min_degree() >= 5 && cap_rooted_plane(g,fixture,apices,rng).min_degree() >= 7)
            surface = std::move(next);
    }
    return cap_rooted_plane(surface.graph(),fixture,apices,rng);
}

inline Graph nonapex_rooted_seed(const Fixtures& graphs, int family, int order, Rng& rng) {
    Graph g;
    switch (rng.at(4)) {
        case 0: g = flat_torus(order).graph(); break;
        case 1: g = cone(rings(std::max(2,(order-4)/5)),2); break;
        case 2: g = lift_base(12,rng); break;
        default: {
            const auto& fixture = graphs.at(family == 0 ? "H1_4connected" : family == 1 ? "H2" : "H3");
            if (family == 0) {
                std::vector<int> labels{0,1,2,3,4,5,6,28};
                for (int v = 7; v < 30; ++v) if (v != 28) labels.push_back(v);
                g = Graph(30);
                for (int v = 0; v < 30; ++v)
                    for (int u = 0; u < v; ++u)
                        if (fixture.edge(labels[u],labels[v])) g.add(u,v);
            } else g = fixture;
        }
    }
    if (g.n > order) g = g.induced(low(order));
    if (g.n < order) g = append(g,order-g.n);
    g = replace_neighbourhood(g,family);
    const int degree = 7+(rng.at(4) == 0);
    for (int v = 0; v < order; ++v) if (v != 7) {
        Mask allowed = g.all() & ~g.adj[v] & ~(bit(v)|bit(7));
        if (v < 7) allowed &= ~low(7);
        while (g.degree(v) < degree && allowed) {
            int i = rng.at(size(allowed)), u = v;
            Mask picks = allowed;
            do { u = pop(picks); } while (i--);
            g.add(v,u);
            allowed &= ~bit(u);
        }
    }
    return g;
}

inline int count_yes(const std::vector<PairResult>& pairs) {
    return static_cast<int>(std::count_if(pairs.begin(),pairs.end(),[](const auto& pair) {
        return pair.minor.verdict == Verdict::yes;
    }));
}

inline void write_rooted_sample(std::ostream& out, const Graph& g, int centre, int family,
                                 const std::vector<PairResult>& pairs,
                                 std::optional<Mask> apices, const Bags& k7, const std::string& hit = "") {
    out << "rooted " << family+1 << ' ' << centre << ' ' << pairs.size() << '\n';
    write_graph(out,g);
    if (apices) write_apex_embedding(out,g,*apices);
    else if (!hit.empty()) out << "hit " << hit << '\n';
    else {
        out << "K7";
        for (Mask bag : k7) out << ' ' << bag;
        out << '\n';
    }
    for (const auto& pair : pairs) {
        out << pair.x << ' ' << pair.y << ' ' << static_cast<int>(pair.minor.verdict);
        for (Mask bag : pair.minor.bags) out << ' ' << bag;
        out << '\n';
    }
}

inline void wave2_rooted(const Fixtures& fixtures, Run& run) {
    constexpr int orders = 21;
    struct Count {
        std::uint64_t recipes{}, connected{}, plane{}, found{}, excluded{}, unknown{};
        std::uint64_t pair_positive{}, pair_negative{}, pair_unknown{}, eligible{}, controls{};
        int best = -1;
    };
    std::array<std::array<Count,orders>,3> total{};
    std::array<std::array<int,orders>,3> best{};
    std::array<std::array<bool,orders>,3> have_control{};
    for (auto& row : best) row.fill(-1);
    const std::array<Mask,3> apex_masks{0,bit(0)|bit(1),bit(0)|bit(2)};
    run.parallel(run.threads,[&](std::size_t worker) {
        Rng rng(0x2d28be + worker);
        std::ofstream out(run.dir/("rooted_"+std::to_string(worker)+".txt"));
        require(bool(out), "opening rooted samples");
        decltype(total) count{};
        Graph current;
        int previous_family = -1, previous_order = -1;
        for (std::uint64_t i = 0; Clock::now() < run.end; ++i) {
            const int family = (i/4+worker)%3;
            const int index = (i/12+worker)%(family ? 11 : orders), n = 20+(family ? 2 : 1)*index;
            auto& c = count[family][index];
            ++c.recipes;
            std::optional<Mask> known_apices;
            Graph g;
            if (family && i%4 <= 1) {
                const std::string f = family == 1 ? "H2" : "H3";
                auto planar_host = resize_rooted_plane(fixtures.at(f),apex_masks[family],n,rng);
                if (!planar_host) continue;
                g = *planar_host;
                known_apices = apex_masks[family];
            } else if (family == previous_family && index == previous_order && current.n && rng.at(4)) {
                g = current;
                if (!(rng.at(2) ? mutate(g,rng,7) : switch_edges(g,rng,7))) continue;
            } else g = nonapex_rooted_seed(fixtures,family,n,rng);
            if (g.min_degree() < 7 || connectivity(g,7) != 7) continue;
            ++c.connected;
            if ((i%4 > 1 || !family) && g.edges() <= 5*g.n) {
                current = g;
                previous_family = family;
                previous_order = index;
            }
            if (!known_apices) known_apices = wave2_apices(g,2,false);
            Bags k7;
            const std::string label = "D_"+std::to_string(worker)+"_"+std::to_string(i);
            if (known_apices) {
                require(family != 0, "seven-connected two-apex H1 contradicts the Euler obstruction");
                require(planar(g,g.all() & ~*known_apices), "invalid rooted planar core");
                ++c.plane;
            } else {
                auto unrooted = minor(g,7,rng,48,std::min(run.end,Clock::now()+std::chrono::milliseconds(200)),
                                      5500,{},false);
                if (unrooted.verdict == Verdict::unknown && Clock::now() < run.end)
                    unrooted = minor(g,7,rng,256,std::min(run.end,Clock::now()+std::chrono::seconds(3)),
                                     60000,{},false);
                if (unrooted.verdict == Verdict::unknown) {
                    ++c.unknown;
                    std::ofstream pending(run.dir/("pending_"+label+".graph"));
                    write_graph(pending,g);
                    pending << family+1 << " 7\n";
                    continue;
                }
                if (unrooted.verdict == Verdict::yes) {
                    ++c.found;
                    std::lock_guard lock(run.output);
                    if (have_control[family][index]) continue;
                    have_control[family][index] = true;
                    k7 = std::move(unrooted.bags);
                } else {
                    ++c.excluded;
                    wave2_hit(run,g,1,label);
                }
            }
            auto pairs = coverage(g,7,known_apices,std::min(run.end,Clock::now()+std::chrono::milliseconds(650)),25000);
            if (!k7.empty()) {
                ++c.controls;
                write_rooted_sample(out,g,7,family,pairs,{},k7);
                continue;
            }
            ++c.eligible;
            const int yes = count_yes(pairs);
            const int unknown = static_cast<int>(std::count_if(pairs.begin(),pairs.end(),[](const auto& pair) {
                return pair.minor.verdict == Verdict::unknown;
            }));
            c.pair_positive += yes;
            c.pair_unknown += unknown;
            c.pair_negative += pairs.size()-yes-unknown;
            c.best = std::max(c.best,yes);
            if (!known_apices) {
                write_rooted_sample(out,g,7,family,pairs,{},{},"hit_KT_"+label);
                continue;
            }
            // Store a representative when the certified lower bound increases.
            bool save = false;
            {
                std::lock_guard lock(run.output);
                if (yes > best[family][index]) {
                    best[family][index] = yes;
                    save = true;
                }
            }
            if (save) write_rooted_sample(out,g,7,family,pairs,known_apices,{});
        }
        require(bool(out), "writing rooted samples failed");
        std::lock_guard lock(run.output);
        for (int f = 0; f < 3; ++f) for (int n = 0; n < orders; ++n) {
            const auto& c = count[f][n];
            auto& a = total[f][n];
            a.recipes += c.recipes; a.connected += c.connected; a.plane += c.plane;
            a.found += c.found; a.excluded += c.excluded; a.unknown += c.unknown;
            a.pair_positive += c.pair_positive; a.pair_negative += c.pair_negative;
            a.pair_unknown += c.pair_unknown; a.eligible += c.eligible; a.controls += c.controls;
            a.best = std::max(a.best,c.best);
        }
    });
    for (int f = 0; f < 3; ++f) for (int n = 0; n < (f ? 11 : orders); ++n) {
        const auto& c = total[f][n];
        std::cout << "2D family=H" << f+1 << " n=" << 20+(f ? 2 : 1)*n << " recipes=" << c.recipes
                  << " kappa7=" << c.connected << " two_apex=" << c.plane << " K7_yes=" << c.found
                  << " K7_no_nonapex=" << c.excluded << " K7_unknown=" << c.unknown << " eligible=" << c.eligible
                  << " pairs_yes=" << c.pair_positive << " pairs_no=" << c.pair_negative
                  << " pairs_unknown=" << c.pair_unknown << " controls=" << c.controls
                  << " best=" << c.best << '/' << (f ? 9 : 12) << '\n';
    }
    const auto& barrier = fixtures.at("H1_4connected");
    auto control = coverage(barrier,28,bit(28)|bit(29),Clock::time_point::max());
    require(count_yes(control) == 12, "split-clique barrier did not give all 12 rooted models");
    std::ofstream out(run.dir/"rooted_barrier.txt");
    write_rooted_sample(out,barrier,28,0,control,bit(28)|bit(29),{});
    std::cout << "2D_BARRIER n=30 kappa=" << connectivity(barrier) << " coverage=12/12\n";
}

inline void wave2_selftest(const Fixtures& fixtures) {
    for (const auto& g : wave2_groups()) g.check(false);
    auto voltages = voltage_groups();
    for (std::size_t h = 0; h < voltages.size(); ++h) voltages[h].check(h+1 != voltages.size());
    const auto& s3 = voltages.back();
    auto lift = voltage_lift(3,s3,{{0,1,0},{0,1,1},{1,2,2},{0,2,3}});
    require(lift.n == 18 && lift.edges() == 24, "S3 voltage lift order or size");
    for (int a = 0; a < 6; ++a) {
        require(lift.adj[a] == (bit(6+a)|bit(6+s3.mul[a][1])|bit(12+s3.mul[a][3])),
                "voltage lift projection or orientation");
        require(lift.degree(a) == 3 && lift.degree(6+a) == 3 && lift.degree(12+a) == 2,
                "voltage lift sheet valencies");
    }
    Rng rng(0x8923d9);
    auto graph_test = [](const Graph& g) {
        for (int v = 0; v < g.n; ++v) {
            require(!g.edge(v,v) && !(g.adj[v] & ~g.all()), "invalid generator graph");
            for (int u = 0; u < v; ++u)
                require(g.edge(u,v) == g.edge(v,u), "asymmetric generator graph");
        }
    };
    for (int f = 0; f < static_cast<int>(lift_base_names.size()); ++f) {
        auto base = lift_base(f,rng);
        graph_test(base);
        if (f >= 9 && f <= 11) require(base.min_degree() == 3 && base.max_degree() == 3,"cubic base");
        for (const auto& group : voltages) if (base.n*group.n <= 64) {
            auto g = random_lift(base,group,rng);
            require(g.n == base.n*group.n && g.edges()%group.n == 0,"voltage recipe size");
            graph_test(g);
            for (int v = 0; v < base.n; ++v)
                for (int a = 1; a < group.n; ++a)
                    require(g.degree(v*group.n+a) == g.degree(v*group.n),"unequal cover degrees");
        }
    }
    for (const auto& group : wave2_groups()) {
        Mask sample = 0;
        while (!sample) sample = random_generators(group,rng);
        auto g = group.cayley(sample);
        graph_test(g);
        require(g.min_degree() == size(sample) && g.max_degree() == size(sample),"Cayley degree");
        require(group.conjugacy_minimum(sample) == sample,"Cayley conjugacy representative");
    }
    for (int f = 0; f < 8; ++f) for (int i = 0; i < 4; ++i) {
        auto g = exotic_graph(f,rng);
        graph_test(g);
        require(g.n >= 14 && g.n <= 64,"algebraic order bounds");
    }
    for (int width : {5,6,7}) {
        sphere_embedding(annulus(width,3)).check(2,true);
        for (int i = 0; i < 12; ++i) {
            auto g = lock_base(width-5,rng);
            require(g.n >= 16 && g.n <= 42 && g.min_degree() >= 5,"lock generator order or degree");
            sphere_embedding(g).check(2,true);
        }
    }
    for (int n : {14,20,40}) for (bool orientable : {false,true}) {
        for (int j = 0; j < 3; ++j)
            higher_surface(n,orientable,rng).check(orientable ? -2 : -1,orientable);
    }
    auto graph = fixtures.at("H1_4connected");
    require(connectivity(graph) == 4 && graph.adj[28] == low(7) &&
            graph.induced(low(7)).adj == neighbourhood(h1_missing).adj &&
            planar(graph,low(28)), "invalid split-clique coverage fixture");
    auto responses = coverage(graph,28,bit(28)|bit(29),Clock::time_point::max());
    require(responses.size() == h1_missing.size() && count_yes(responses) == 12,
            "split-clique coverage must be 12/12");
    for (std::size_t i = 0; i < responses.size(); ++i)
        require(std::pair{responses[i].x,responses[i].y} == h1_missing[i],"H1 pair enumeration");
    std::cout << "WAVE 2 SELFTEST PASS (groups, lifts, algebraic families, sphere, genus 2, N3, H1 12/12)\n";
}

inline std::optional<Graph> root_order20(const Graph& base, const Graph& fixture,
                                         int family, Rng& rng) {
    const auto rotation = planar_rotation(base);
    require(rotation.has_value(),"order-20 rooted base must be planar");
    const std::array<int,5> rim = family == 1 ? std::array{2,3,5,6,4} : std::array{4,1,3,5,6};
    const Mask apices = bit(0)|bit(family == 1 ? 1 : 2);
    for (int u = 0; u < base.n; ++u) {
        if (base.degree(u) != 5) continue;
        const auto& neighbours = (*rotation)[u];
        for (int r = 0; r < 5; ++r) for (int direction : {1,4}) {
            std::array<int,64> map{};
            bool possible = true;
            int next = 8;
            map[u] = 7;
            for (int j = 0; j < 5; ++j) {
                int v = neighbours[(r+direction*j)%5], label = rim[j];
                map[v] = label;
                possible &= base.degree(v)+size(fixture.adj[label]&apices) >= 7;
            }
            if (!possible) continue;
            Graph g(20);
            for (int v = 0; v < base.n; ++v) if (v != u && !base.edge(u,v)) map[v] = next++;
            for (auto [x,y] : edge_list(base)) g.add(map[x],map[y]);
            for (int a : {0,first(apices & ~bit(0))})
                for (int v = 0; v < g.n; ++v)
                    if (a != v && (v >= 8 || fixture.edge(a,v))) g.add(a,v);
            const int apex = rng.at(2) ? 0 : first(apices & ~bit(0));
            const int v = 8+rng.at(12);
            if (g.degree(v) > 7 && rng.at(3) == 0) g.erase(apex,v);
            if (connectivity(g,7) == 7) return g;
        }
    }
    return {};
}

inline void wave2_rooted_small(const Fixtures& fixtures, Run& run) {
    std::array<std::uint64_t,3> recipes{}, eligible{};
    std::array<int,3> best{-1,-1,-1};
    run.parallel(run.threads,[&](std::size_t worker) {
        Rng rng(0x4f20ac + worker);
        std::ofstream out(run.dir/("rooted_"+std::to_string(worker)+".txt"));
        require(bool(out),"opening order-20 rooted samples");
        std::array<std::uint64_t,3> made{}, found{};
        for (std::uint64_t i = 0; Clock::now() < run.end; ++i) {
            int family = 1+(i+worker)%2;
            ++made[family];
            auto base = lock_base(i%3,rng,18);
            if (connectivity(base,5) < 5) continue;
            auto g = root_order20(base,fixtures.at(family == 1 ? "H2" : "H3"),family,rng);
            if (!g) continue;
            ++found[family];
            const Mask apices = bit(0)|bit(family == 1 ? 1 : 2);
            auto pairs = coverage(*g,7,apices,std::min(run.end,Clock::now()+std::chrono::milliseconds(650)));
            int yes = count_yes(pairs);
            std::lock_guard lock(run.output);
            if (yes > best[family]) {
                best[family] = yes;
                write_rooted_sample(out,*g,7,family,pairs,apices,{});
            }
        }
        require(bool(out),"writing order-20 rooted samples failed");
        std::lock_guard lock(run.output);
        for (int f = 1; f <= 2; ++f) { recipes[f] += made[f]; eligible[f] += found[f]; }
    });
    for (int f = 1; f <= 2; ++f)
        std::cout << "2D_SMALL family=H" << f+1 << " n=20 recipes=" << recipes[f]
                  << " eligible=" << eligible[f] << " best=" << best[f] << "/9\n";
}
