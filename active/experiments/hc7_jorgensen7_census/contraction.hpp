#pragma once

#include "../hc7_hunter/solver.hpp"

namespace census {
inline constexpr int target = 7;

struct Quotient {
    std::array<Mask, 64> missing{};
    std::array<Mask, 64> bags{};
    Mask active;

    explicit Quotient(const Graph& g) : active(g.all()) {
        for (int v = 0; v < g.n; ++v) {
            missing[v] = g.all() & ~(g.adj[v] | bit(v));
            bags[v] = bit(v);
        }
    }

    void contract(int u, int v) {
        for (Mask row = missing[u] ^ missing[v]; row;) {
            int w = pop(row);
            missing[w] &= ~(bit(u) | bit(v));
        }
        for (Mask row = missing[u] & missing[v]; row;) {
            int w = pop(row);
            missing[w] = (missing[w] & ~bit(v)) | bit(u);
        }
        missing[u] &= missing[v];
        missing[v] = 0;
        bags[u] |= bags[v];
        active &= ~bit(v);
    }

    Bags extract() const {
        Bags result;
        for (Mask row = active; row && result.size() < target;) result.push_back(bags[pop(row)]);
        return result;
    }
};

inline Bags greedy(Quotient q, int shift = 0) {
    while (size(q.active) >= target) {
        int u = -1;
        for (Mask row = q.active; row;) {
            int a = pop(row);
            if (q.missing[a] && (u == -1 || size(q.missing[a]) > size(q.missing[u]) ||
                (shift && size(q.missing[a]) == size(q.missing[u])))) u = a;
        }
        if (u == -1) return q.extract();
        if (size(q.active) == target) break;
        int v = -1, best = -1;
        for (Mask row = q.active & ~(q.missing[u] | bit(u)); row;) {
            int b = pop(row);
            int score = size(q.missing[b] & ~q.missing[u]) * 4 - size(q.missing[b] & q.missing[u]);
            if (v == -1 || score > best || (shift == 2 && score == best)) {
                best = score;
                v = b;
            }
        }
        if (v == -1) break;
        q.contract(u, v);
    }
    return {};
}

inline Bags exact_connected(const Quotient& q, int left, std::uint64_t& nodes) {
    if (!nodes) return {};
    --nodes;
    int u = -1;
    for (Mask row = q.active; row;) {
        int v = pop(row);
        if (q.missing[v] && (u == -1 || size(q.missing[v]) > size(q.missing[u]))) u = v;
    }
    if (u == -1) return q.extract();
    if (left == target) return {};
    int v = first(q.missing[u]);
    for (Mask row = q.missing[u]; row;) {
        int w = pop(row);
        if (size(q.missing[w]) > size(q.missing[v])) v = w;
    }

    // In a spanning model at least one of these two nonadjacent quotient
    // vertices belongs to a nonsingleton bag, with an edge inside that bag.
    for (int a : {u, v}) {
        std::array<std::pair<int, int>, 64> choices{};
        int count = 0;
        for (Mask row = q.active & ~(q.missing[a] | bit(a)); row;) {
            int b = pop(row);
            choices[count++] = {size(q.missing[b] & ~q.missing[a]), b};
        }
        std::sort(choices.begin(), choices.begin() + count, std::greater<>());
        for (int i = 0; i < count && nodes; ++i) {
            Quotient next = q;
            next.contract(a, choices[i].second);
            if (auto model = exact_connected(next, left - 1, nodes); !model.empty()) return model;
        }
    }
    return {};
}

inline MinorResult native_minor(const Graph& g, std::uint64_t nodes) {
    if (g.n < target) return {Verdict::no, {}, "order"};
    if (!g.connected()) {
        bool unknown = false;
        for (Mask todo = g.all(); todo;) {
            Mask component = g.reach(todo, first(todo));
            todo ^= component;
            if (size(component) < target) continue;
            auto result = native_minor(g.induced(component), nodes);
            unknown |= result.verdict == Verdict::unknown;
            if (result.verdict != Verdict::yes) continue;
            std::array<int, 64> labels{};
            int i = 0;
            for (Mask row = component; row;) labels[i++] = pop(row);
            for (Mask& bag : result.bags) {
                Mask lifted = 0;
                while (bag) lifted |= bit(labels[pop(bag)]);
                bag = lifted;
            }
            return result;
        }
        return {unknown ? Verdict::unknown : Verdict::no, {}, "components"};
    }

    Quotient q(g);
    for (int shift = 0; shift < 3; ++shift)
        if (auto bags = greedy(q, shift); !bags.empty())
            return {Verdict::yes, std::move(bags), "greedy-quotient"};
    if (auto bags = exact_connected(q, g.n, nodes); !bags.empty())
        return {Verdict::yes, std::move(bags), "exact-contraction"};
    return {nodes ? Verdict::no : Verdict::unknown, {}, "exact-contraction"};
}

} // namespace census
