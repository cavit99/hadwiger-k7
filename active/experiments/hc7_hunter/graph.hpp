#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <istream>
#include <limits>
#include <optional>
#include <numeric>
#include <ostream>
#include <queue>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
inline Mask bit(int v) { return Mask{1} << v; }
inline Mask low(int n) { return n == 64 ? ~Mask{0} : bit(n) - 1; }
inline int size(Mask set) { return std::popcount(set); }
inline int first(Mask set) { return std::countr_zero(set); }
inline int pop(Mask& set) { int v = first(set); set &= set - 1; return v; }
inline void require(bool ok, const char* reason) { if (!ok) throw std::runtime_error(reason); }

struct Graph {
    int n = 0;
    std::array<Mask, 64> adj{};
    explicit Graph(int order = 0) : n(order) { require(n >= 0 && n <= 64, "invalid order"); }
    Mask all() const { return low(n); }
    void add(int a, int b) { adj[a] |= bit(b); adj[b] |= bit(a); }
    void erase(int a, int b) { adj[a] &= ~bit(b); adj[b] &= ~bit(a); }
    bool edge(int a, int b) const { return adj[a] & bit(b); }
    int degree(int v) const { return size(adj[v]); }
    std::vector<int> degrees() const {
        std::vector<int> result(n);
        for (int v = 0; v < n; ++v) result[v] = degree(v);
        std::sort(result.begin(), result.end());
        return result;
    }
    int min_degree() const {
        int result = n ? n - 1 : 0;
        for (int v = 0; v < n; ++v) result = std::min(result, degree(v));
        return result;
    }
    int max_degree() const {
        int result = 0;
        for (int v = 0; v < n; ++v) result = std::max(result, degree(v));
        return result;
    }
    int edges(Mask keep) const {
        int count = 0;
        for (Mask row = keep; row;) count += size(adj[pop(row)] & keep);
        return count / 2;
    }
    int edges() const { return edges(all()); }
    Mask neighbours(Mask vertices) const {
        Mask seen = 0;
        while (vertices) seen |= adj[pop(vertices)];
        return seen;
    }
    Mask reach(Mask keep, int start) const {
        Mask seen = bit(start), todo = seen;
        while (todo) {
            Mask next = adj[pop(todo)] & keep & ~seen;
            todo |= next;
            seen |= next;
        }
        return seen;
    }
    bool connected() const { return n == 0 || reach(all(), 0) == all(); }
    Graph induced(Mask keep) const {
        Graph result(size(keep));
        std::array<int, 64> index{};
        int i = 0;
        for (Mask row = keep; row;) index[pop(row)] = i++;
        for (Mask row = keep; row;) {
            int v = pop(row);
            for (Mask rest = adj[v] & row; rest;) result.add(index[v], index[pop(rest)]);
        }
        return result;
    }
    Graph complement() const {
        Graph result(n);
        for (int v = 0; v < n; ++v) result.adj[v] = all() & ~(adj[v] | bit(v));
        return result;
    }
};

inline Graph read_graph(std::istream& in) {
    int n, m;
    require(bool(in >> n >> m), "expected graph order and size");
    Graph g(n);
    require(m >= 0 && m <= n * (n - 1) / 2, "invalid graph size");
    for (int i = 0, u, v; i < m; ++i) {
        require(bool(in >> u >> v) && u >= 0 && u < n && v >= 0 && v < n &&
                u != v && !g.edge(u, v), "invalid graph edge");
        g.add(u, v);
    }
    return g;
}
inline void write_graph(std::ostream& out, const Graph& g) {
    out << g.n << ' ' << g.edges() << '\n';
    for (int u = 0; u < g.n; ++u)
        for (Mask row = g.adj[u] & low(u); row;) out << pop(row) << ' ' << u << '\n';
}

// Colour-bound branch-and-bound for a maximum clique, with an optional goal.
inline Mask clique(const Graph& g, int goal = 65) {
    Mask best = 0;
    auto search = [&](auto&& self, Mask todo, Mask chosen, int depth) -> void {
        if (depth > size(best)) best = chosen;
        if (depth >= goal || depth + size(todo) <= size(best)) return;
        std::array<int, 64> order{}, bound{};
        int count = 0;
        Mask avail = todo;
        for (int colour = 1; todo; ++colour) {
            Mask independent = todo;
            while (independent) {
                int v = pop(independent);
                todo &= ~bit(v);
                independent &= ~g.adj[v];
                order[count] = v;
                bound[count++] = colour;
            }
        }
        while (count > 0 && size(best) < goal) {
            --count;
            if (depth + bound[count] <= size(best)) break;
            int v = order[count];
            avail &= ~bit(v);
            self(self, avail & g.adj[v], chosen | bit(v), depth + 1);
        }
    };
    search(search, g.all(), 0, 0);
    return best;
}

class Dinic {
    struct Arc { int to, rev, cap; };
    std::array<std::vector<Arc>, 128> arcs;
    std::array<int, 128> level{}, next{};

    bool levels(int start, int finish) {
        level.fill(-1);
        std::array<int, 128> queue;
        int front = 0, end = 0;
        level[start] = 0;
        queue[end++] = start;
        while (front < end) {
            int v = queue[front++];
            for (const auto& a : arcs[v]) if (a.cap && level[a.to] < 0) {
                level[a.to] = level[v] + 1;
                queue[end++] = a.to;
            }
        }
        return level[finish] >= 0;
    }
    int augment(int v, int finish, int cap) {
        if (v == finish) return cap;
        for (int& i = next[v]; i < static_cast<int>(arcs[v].size()); ++i) {
            auto& a = arcs[v][i];
            if (!a.cap || level[a.to] != level[v] + 1) continue;
            int flow = augment(a.to, finish, std::min(cap, a.cap));
            if (flow) {
                a.cap -= flow;
                arcs[a.to][a.rev].cap += flow;
                return flow;
            }
        }
        return 0;
    }
public:
    void add(int u, int v, int cap) {
        const int i = static_cast<int>(arcs[u].size()), j = static_cast<int>(arcs[v].size());
        arcs[u].push_back({v, j, cap});
        arcs[v].push_back({u, i, 0});
    }
    int flow(int start, int finish, int cap) {
        int total = 0;
        while (total < cap && levels(start, finish)) {
            next.fill(0);
            while (total < cap) {
                int more = augment(start, finish, cap - total);
                if (!more) break;
                total += more;
            }
        }
        return total;
    }
};

// A minimum cut avoiding s separates s from some nonneighbour. A minimal
// cut containing s leaves a neighbour of s in every remaining component.
inline int connectivity(const Graph& g, int limit = 64) {
    if (g.n <= 1) return 0;
    int s = 0;
    for (int v = 1; v < g.n; ++v) if (g.degree(v) < g.degree(s)) s = v;
    int best = std::min(limit, g.degree(s));
    if (!best || g.degree(s) == g.n - 1) return best;
    Dinic network;
    for (int v = 0; v < g.n; ++v) {
        network.add(2*v, 2*v+1, 1);
        for (Mask row = g.adj[v]; row;) network.add(2*v+1, 2*pop(row), 64);
    }
    auto check = [&](int a, int b) {
        Dinic copy = network;
        best = copy.flow(2*a+1, 2*b, best);
    };
    for (Mask row = g.all() & ~(bit(s) | g.adj[s]); row && best;) check(s, pop(row));
    for (Mask row = g.adj[s]; row && best;) {
        int a = pop(row);
        for (Mask other = row & ~g.adj[a]; other && best;) check(a, pop(other));
    }
    return best;
}

bool planar(const Graph& g, Mask keep);
// Returns a deletion set with size at most count, or nullopt.
std::optional<Mask> apex_set(const Graph& g, int count, bool transitive = false);
std::optional<std::vector<std::vector<int>>> planar_rotation(const Graph& g);
std::vector<std::pair<int,int>> kuratowski_edges(const Graph& g, Mask keep);
