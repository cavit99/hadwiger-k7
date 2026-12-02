#pragma once

#include "solver.hpp"

inline constexpr std::array<std::pair<int,int>, 12> h1_missing{{
    {0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},{2,3},{2,4},{2,5},{2,6}
}};
inline constexpr std::array<std::pair<int,int>, 9> h2_missing{{
    {0,5},{0,6},{1,5},{1,6},{2,5},{2,6},{3,4},{3,6},{4,5}
}};
inline constexpr std::array<std::pair<int,int>, 9> h3_missing{{
    {0,5},{0,6},{1,5},{1,6},{2,4},{2,6},{3,4},{3,6},{4,5}
}};
inline constexpr std::array<std::pair<int,int>, 10> h4_missing{{
    {0,5},{0,6},{1,3},{1,4},{1,6},{2,3},{2,4},{2,6},{3,5},{4,5}
}};

template<class Pairs> Graph neighbourhood(const Pairs& missing) {
    Graph g(7);
    for (int v = 0; v < 7; ++v) for (int u = 0; u < v; ++u) g.add(u, v);
    for (auto [u,v] : missing) g.erase(u,v);
    return g;
}

inline bool isomorphic_small(const Graph& a, const Graph& b) {
    if (a.n != b.n || a.degrees() != b.degrees()) return false;
    std::array<int, 7> map{}, order{};
    require(a.n <= 7, "small isomorphism order");
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.begin()+a.n, [&](int u, int v) { return a.degree(u) > a.degree(v); });
    auto search = [&](auto&& again, int i, Mask used) -> bool {
        if (i == a.n) return true;
        int u = order[i];
        for (Mask row = b.all() & ~used; row;) {
            int v = pop(row);
            if (a.degree(u) != b.degree(v)) continue;
            int j = 0;
            while (j < i && a.edge(u, order[j]) == b.edge(v, map[order[j]])) ++j;
            if (j == i) {
                map[u] = v;
                if (again(again, i+1, used | bit(v))) return true;
            }
        }
        return false;
    };
    return search(search, 0, 0);
}

struct PairResult {
    int x, y;
    MinorResult minor; // Bag labels refer to the original host.
};

inline std::vector<PairResult> coverage(const Graph& g, int centre,
                                        std::optional<Mask> apex, Clock::time_point deadline,
                                        int conflicts = 0) {
    require(g.degree(centre) == 7, "coverage requires degree seven");
    std::vector<PairResult> result;
    for (Mask row = g.adj[centre]; row;) {
        int x = pop(row);
        for (Mask missing = row & ~g.adj[x]; missing;) {
            int y = pop(missing);
            Mask remaining = g.all() & ~(bit(centre) | bit(x) | bit(y));
            Mask roots = g.adj[centre] & remaining;
            std::vector<int> compact_roots, original;
            Mask compact_apex = 0;
            for (Mask scan = remaining; scan;) {
                int v = pop(scan), i = static_cast<int>(original.size());
                if (roots & bit(v)) compact_roots.push_back(i);
                if (apex && (*apex & bit(v))) compact_apex |= bit(i);
                original.push_back(v);
            }
            auto model = minor_sat(g.induced(remaining), 5, compact_roots, deadline, conflicts,
                                   false, apex ? std::optional<Mask>(compact_apex) : std::nullopt,
                                   "", apex && !(bit(centre) & *apex) ? 4 : 5);
            for (Mask& bag : model.bags) {
                Mask lifted = 0;
                while (bag) lifted |= bit(original[pop(bag)]);
                bag = lifted;
            }
            if (model.verdict == Verdict::yes) {
                std::vector<int> labels;
                while (roots) labels.push_back(pop(roots));
                require(valid_minor(g, model.bags, labels), "invalid lifted rooted witness");
                for (Mask bag : model.bags)
                    require((bag & ~remaining) == 0, "rooted witness uses a deleted vertex");
            }
            result.push_back({x, y, std::move(model)});
        }
    }
    return result;
}
