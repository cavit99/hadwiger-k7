#pragma once

#include "wave2_algebra.hpp"

inline Triangulation flat_torus(int n) {
    Triangulation result{n,{}};
    for (int i = 0; i < n; ++i) {
        result.faces.push_back({i,(i+1)%n,(i+3)%n});
        result.faces.push_back({i,(i+3)%n,(i+2)%n});
    }
    return result;
}

inline Triangulation projective_plane() {
    Triangulation result{6,{}};
    for (int i = 0; i < 5; ++i) {
        result.faces.push_back({0,1+i,1+(i+1)%5});
        result.faces.push_back({1+i,1+(i+1)%5,1+(i+3)%5});
    }
    return result;
}

inline Triangulation connected_sum(Triangulation a, const Triangulation& b, Rng& rng) {
    int i = rng.at(static_cast<int>(a.faces.size())), j = rng.at(static_cast<int>(b.faces.size()));
    auto seam = a.faces[i];
    std::rotate(seam.begin(),seam.begin()+rng.at(3),seam.end());
    if (rng.at(2)) std::swap(seam[0],seam[1]);
    std::array<int,64> map;
    map.fill(-1);
    for (int k = 0; k < 3; ++k) map[b.faces[j][k]] = seam[k];
    for (int k = 0; k < b.n; ++k) if (map[k] < 0) map[k] = a.n++;
    a.faces.erase(a.faces.begin()+i);
    for (std::size_t f = 0; f < b.faces.size(); ++f) if (f != static_cast<std::size_t>(j)) {
        auto [x,y,z] = b.faces[f];
        a.faces.push_back({map[x],map[y],map[z]});
    }
    return a;
}

inline int degree_deficit(const Graph& g) {
    int deficit = 0;
    for (int v = 0; v < g.n; ++v) deficit += std::max(0,6-g.degree(v));
    return deficit;
}

inline Triangulation higher_surface(int n, bool orientable, Rng& rng) {
    int split = rng.at(2);
    int a = orientable ? 7+rng.at(n-split-10) : 6;
    auto initial = connected_sum(orientable ? flat_torus(a) : projective_plane(),
                                 flat_torus(n-split+3-a),rng);
    if (split) {
        for (int i = 0, offset = rng.at(initial.n); i < n-1; ++i)
            if (split_vertex(initial,(offset+i)%(n-1),rng,6)) break;
        if (initial.n != n)
            require(split_vertex(initial,rng.at(initial.n),rng,4), "surface split failed");
    }
    auto current = initial, best = initial;
    int score = degree_deficit(current.graph()), lowest = score;
    // Reheat occasionally to move deficits away from the sum seam.
    const int steps = 22+rng.at(150);
    for (int i = 0; i < steps; ++i) {
        auto next = current;
        next.flip(rng);
        int next_score = degree_deficit(next.graph());
        if (next_score <= score || rng.at(i%30 < 8 ? 5 : 24) == 0) {
            current = std::move(next);
            score = next_score;
            if (score <= lowest) { lowest = score; best = current; }
        }
    }
    return best;
}

inline void write_surface(std::ostream& out, const Triangulation& surface, bool orientable) {
    out << "surface " << (orientable ? -2 : -1) << ' ' << orientable << '\n';
    write_graph(out,surface.graph());
    out << surface.faces.size() << '\n';
    for (auto [a,b,c] : surface.faces) out << a << ' ' << b << ' ' << c << '\n';
}

inline void wave2_surface(Run& run) {
    using Counts = std::array<std::array<ScreenCount,2>,2>;
    Counts totals{};
    std::array<std::uint64_t,2> recipes{}, unique{}, delta6{}, delta7{}, saved{};
    std::array<std::set<std::vector<Mask>>,2> seen;
    std::array<std::set<int>,2> recorded;
    run.parallel(run.threads,[&](std::size_t worker) {
        Rng rng(0x2c38fa+worker);
        auto out = wave2_samples(run,worker);
        std::ofstream surfaces(run.dir/("surfaces_"+std::to_string(worker)+".txt"));
        require(bool(surfaces), "opening surface sample file");
        Counts counts{};
        std::array<std::uint64_t,2> made{}, distinct{}, minimum6{}, minimum7{}, samples{};
        for (std::uint64_t i = 0; Clock::now() < run.end; ++i) {
            bool orientable = (i+worker)%2;
            int n = 14+(i/2+worker)%27;
            ++made[orientable];
            auto surface = higher_surface(n,orientable,rng);
            auto base = surface.graph();
            bool record = false;
            {
                std::lock_guard lock(run.output);
                if (!seen[orientable].emplace(base.adj.begin(),base.adj.begin()+base.n).second) continue;
                if (base.min_degree() >= 6) record = recorded[orientable].insert(n).second;
            }
            ++distinct[orientable];
            surface.check(orientable ? -2 : -1,orientable);
            if (record || distinct[orientable]%4096 == 1) {
                ++samples[orientable];
                write_surface(surfaces,surface,orientable);
            }
            const std::string label = "C_"+std::to_string(worker)+"_"+std::to_string(i);
            if (base.min_degree() >= 6) {
                ++minimum6[orientable];
                minimum7[orientable] += base.min_degree() >= 7;
                screen_graph(run,counts[orientable][0],base,rng,out,label+"_bare");
            }
            if (n < 40 && base.min_degree() >= 5 && Clock::now() < run.end)
                screen_graph(run,counts[orientable][1],partial_cone(base,1,rng),rng,out,label+"_apex");
        }
        require(bool(out) && bool(surfaces), "writing surface samples failed");
        std::lock_guard lock(run.output);
        for (int f = 0; f < 2; ++f) {
            recipes[f] += made[f]; unique[f] += distinct[f]; delta6[f] += minimum6[f];
            delta7[f] += minimum7[f]; saved[f] += samples[f];
            for (int a = 0; a < 2; ++a) totals[f][a] += counts[f][a];
        }
    });
    ScreenCount total;
    for (int f = 0; f < 2; ++f) {
        std::string family = f ? "genus2" : "N3";
        std::cout << "2C_BASE family=" << family << " recipes=" << recipes[f] << " distinct=" << unique[f]
                  << " delta6=" << delta6[f] << " delta7=" << delta7[f] << " samples=" << saved[f] << '\n';
        for (int a = 0; a < 2; ++a) {
            screen_summary("2C family="+family+" apices="+std::to_string(a),totals[f][a]);
            total += totals[f][a];
        }
    }
    screen_summary("2C_TOTAL",total);
}
