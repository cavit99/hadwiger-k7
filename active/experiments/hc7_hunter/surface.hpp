#pragma once

#include "local.hpp"

struct Triangulation {
    using Face = std::array<int,3>;
    int n;
    std::vector<Face> faces;

    Graph graph() const {
        Graph g(n);
        for (auto [a,b,c] : faces) { g.add(a,b); g.add(b,c); g.add(c,a); }
        return g;
    }
    static bool contains(const Face& face, int a) {
        return std::find(face.begin(),face.end(),a) != face.end();
    }
    static int opposite(const Face& face, int a, int b) {
        for (int c : face) if (c != a && c != b) return c;
        throw std::runtime_error("invalid triangle");
    }
    std::array<std::size_t,2> incident(int a, int b) const {
        std::array<std::size_t,2> found{};
        unsigned count = 0;
        for (std::size_t i = 0; i < faces.size(); ++i)
            if (contains(faces[i],a) && contains(faces[i],b)) {
                require(count < 2, "triangulation has three incident faces");
                found[count++] = i;
            }
        require(count == 2, "triangulation has incorrect edge incidence");
        return found;
    }
    void replace_edge_with_fan(int a, int b) {
        auto [f,h] = incident(a,b);
        int c = opposite(faces[f],a,b), d = opposite(faces[h],a,b), v = n++;
        faces[f] = {a,c,v};
        faces[h] = {c,b,v};
        faces.push_back({b,d,v});
        faces.push_back({d,a,v});
    }
    void subdivide_face(Rng& rng) {
        int f = rng.at(static_cast<int>(faces.size())), v = n++;
        auto [a,b,c] = faces[f];
        faces[f] = {a,b,v};
        faces.push_back({b,c,v});
        faces.push_back({c,a,v});
    }
    void flip(Rng& rng) {
        const auto face = faces[rng.at(static_cast<int>(faces.size()))];
        int k = rng.at(3), a = face[k], b = face[(k+1)%3];
        auto [f,h] = incident(a,b);
        int c = opposite(faces[f],a,b), d = opposite(faces[h],a,b);
        if (c == d || graph().edge(c,d)) return;
        faces[f] = {c,a,d};
        faces[h] = {d,b,c};
    }
    void check(int euler, bool expected_orientable) const {
        Graph g = graph();
        require(g.connected() && n-g.edges()+static_cast<int>(faces.size()) == euler,
                "incorrect surface Euler characteristic");
        // All vertex links must be single cycles.
        for (int v = 0; v < n; ++v) {
            Graph link(n);
            for (const auto& face : faces) if (contains(face,v)) {
                Mask other = 0;
                for (int u : face) if (u != v) other |= bit(u);
                require(size(other) == 2, "repeated face vertex");
                int a = pop(other), b = pop(other);
                require(!link.edge(a,b), "repeated surface face");
                link.add(a,b);
            }
            require(link.reach(g.adj[v],first(g.adj[v])) == g.adj[v], "disconnected vertex link");
            for (Mask rest = g.adj[v]; rest;) require(link.degree(pop(rest)) == 2, "noncyclic link");
        }
        std::vector<int> signs(faces.size());
        signs[0] = 1;
        std::vector<std::size_t> stack{0};
        bool orientable = true;
        while (!stack.empty()) {
            auto f = stack.back();
            stack.pop_back();
            for (int i = 0; i < 3; ++i) {
                int a = faces[f][i], b = faces[f][(i+1)%3];
                auto [fa,fb] = incident(a,b);
                auto h = fa == f ? fb : fa;
                int orientation = signs[f];
                for (int j = 0; j < 3; ++j)
                    if (faces[h][j] == a && faces[h][(j+1)%3] == b) orientation = -orientation;
                if (!signs[h]) { signs[h] = orientation; stack.push_back(h); }
                else if (signs[h] != orientation) orientable = false;
            }
        }
        require(orientable == expected_orientable &&
                std::all_of(signs.begin(),signs.end(),[](int sign) { return sign != 0; }),
                "incorrect surface orientability or disconnected dual");
    }
    void check(bool torus) const { check(torus ? 0 : 1,torus); }
};

inline Triangulation surface_seed(bool torus) {
    Triangulation surface{torus ? 7 : 6, {}};
    if (torus) {
        for (int i = 0; i < 7; ++i) {
            surface.faces.push_back({i,(i+1)%7,(i+3)%7});
            surface.faces.push_back({i,(i+3)%7,(i+2)%7});
        }
        surface.replace_edge_with_fan(0,1);
        surface.replace_edge_with_fan(2,3);
    } else {
        for (int i = 0; i < 5; ++i) {
            surface.faces.push_back({0,1+i,1+(i+1)%5});
            surface.faces.push_back({1+i,1+(i+1)%5,1+(i+3)%5});
        }
        surface.replace_edge_with_fan(0,1);
    }
    return surface;
}

inline std::vector<Mask> five_cliques(const Graph& g) {
    std::vector<Mask> result;
    auto dfs = [&](auto&& self, Mask allowed, Mask chosen, int need) -> void {
        if (!need) { result.push_back(chosen); return; }
        while (size(allowed) >= need) {
            int v = pop(allowed);
            self(self,allowed & g.adj[v],chosen | bit(v),need-1);
        }
    };
    dfs(dfs,g.all(),0,5);
    return result;
}

inline void surface_test() {
    Colours word{};
    for (bool torus : {false,true}) {
        auto surface = surface_seed(torus);
        surface.check(torus);
        auto g = surface.graph();
        require(colourable(g,4,word,Clock::time_point::max(),true) == Verdict::no &&
                colourable(g,5,word,Clock::time_point::max(),true) == Verdict::yes,
                "surface seed is not five-chromatic");
        Rng rng(1);
        for (int i = 0; i < 10; ++i) { surface.subdivide_face(rng); surface.flip(rng); }
        surface.check(torus);
    }
    std::cout << "SURFACE SELFTEST PASS\n";
}

inline void campaign_surface(Run& run, Clock::time_point end) {
    std::array<SweepCount,2> totals{};
    std::array<std::atomic<std::uint64_t>,2> attempted{}, qualified{};
    std::array<std::uint64_t,2> colourable_minorfree{}, other_minor_unknown{}, qualified_omega{};
    std::array<std::set<std::vector<Mask>>,2> seen;
    run.parallel(1080,[&](std::size_t id) {
        if (Clock::now() >= end) return;
        bool torus = id % 2;
        ++attempted[torus];
        int order = 19 + (id/2)%18;
        Rng rng(0x706c81 + id);
        auto original = surface_seed(torus);
        while (original.n < order-2) original.subdivide_face(rng);
        auto changed = original;
        for (int i = 0; i < 4+rng.at(24); ++i) changed.flip(rng);
        changed.check(torus);
        Colours word{};
        SweepCount count;
        auto base = changed.graph();
        auto lower = colourable(base,4,word,end), upper = colourable(base,5,word,end);
        if (lower != Verdict::no || upper != Verdict::yes) {
            base = original.graph();
            lower = colourable(base,4,word,end);
            upper = colourable(base,5,word,end);
        }
        if (lower != Verdict::no || upper != Verdict::yes) return;
        ++qualified[torus];
        Graph host = cone(base,2);
        Mask missed = 0;
        if (id%3 == 0 && !base.edge(0,1)) {
            host.erase(base.n,0);
            host.erase(base.n+1,1);
            missed = bit(0) | bit(1);
        }
        for (Mask clique5 : five_cliques(base)) {
            if (clique5 & missed) continue;
            int v = first(clique5);
            for (Mask row = clique5; row;) {
                int w = pop(row);
                if (base.degree(w) + rng.at(5) > base.degree(v) + 2) v = w;
            }
            host.erase(base.n+rng.at(2),v);
            missed |= bit(v);
        }
        // Additional unequal omissions focus on the high-degree part of the
        // embedding, where contractions most often create new apex contacts.
        for (int i = 0, k = rng.at(2+base.n/3); i < k; ++i) {
            int u = rng.at(base.n), v = rng.at(base.n);
            host.erase(base.n+rng.at(2),base.degree(u) > base.degree(v) ? u : v);
        }
        require(size(clique(host,7)) < 7, "apex omissions missed a literal K7");
        {
            std::lock_guard lock(run.output);
            if (!seen[torus].emplace(host.adj.begin(),host.adj.begin()+host.n).second) return;
        }
        count.representatives = 1;
        bool shape = direct_shape(host);
        if (shape) count.shape = 1;
        int greedy = dsatur(host,word);
        Verdict colour = Verdict::yes;
        if (greedy > 6) {
            count.colour_calls = 1;
            colour = colourable(host,6,word,std::min(end,Clock::now()+std::chrono::seconds(1)),true);
        }
        count.hard = colour == Verdict::no;
        count.colour_unknown = colour == Verdict::unknown;

        auto cap = std::min(end,Clock::now()+std::chrono::milliseconds(450));
        auto minor_result = minor(host,7,rng,64,cap,6500);
        std::string label = (torus ? "torus_" : "projective_") + std::to_string(id);
        if (minor_result.verdict == Verdict::no) {
            if (colour == Verdict::no)
                save_candidate(run,Hunt::hadwiger,host,label,"SAT_UNSAT_CANDIDATE");
            else if (colour == Verdict::unknown)
                save_candidate(run,Hunt::hadwiger,host,label,"UNRESOLVED_COLOUR");
            count.sat_no = 1;
        } else if (minor_result.verdict == Verdict::yes) {
            if (std::string_view(minor_result.method) == "contraction") count.heuristic = 1;
            else count.sat_yes = 1;
            if (colour == Verdict::no) save_verified_model(run,host,label,minor_result.bags);
        } else {
            count.minor_unknown = 1;
            if (colour != Verdict::yes) save_candidate(run,Hunt::hadwiger,host,label,"UNRESOLVED_MINOR");
        }
        std::lock_guard lock(run.output);
        totals[torus] += count;
        qualified_omega[torus] += count.hard && shape;
        colourable_minorfree[torus] += colour == Verdict::yes && count.sat_no;
        other_minor_unknown[torus] += colour == Verdict::yes && count.minor_unknown;
    });
    for (bool torus : {false,true}) {
        totals[torus].raw = attempted[torus];
        count_line("SURFACE_SUMMARY","HC7",torus ? "torus" : "projective",totals[torus],540,0);
        std::cout << "SURFACE_DETAILS family=" << (torus ? "torus" : "projective")
                  << " qualified_bases=" << qualified[torus] << " hard_shape=" << qualified_omega[torus] << " colourable_minorfree="
                  << colourable_minorfree[torus] << " minor_unknown_on_colourable=" << other_minor_unknown[torus] << '\n';
    }
}
