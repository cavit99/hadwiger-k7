#pragma once

#include "graph.hpp"
#include "cadical.hpp"

#include <chrono>
#include <fstream>
#include <string>

using Clock = std::chrono::steady_clock;
enum class Verdict { unknown = 0, yes = 10, no = 20 };

class Timeout : public CaDiCaL::Terminator {
    Clock::time_point end;
public:
    explicit Timeout(Clock::time_point deadline) : end(deadline) {}
    bool terminate() override { return Clock::now() >= end; }
};

class Cnf {
    CaDiCaL::Solver solver;
    int variables = 0;
    std::vector<std::vector<int>> recorded;
    std::string proof;
public:
    explicit Cnf(const std::string& prefix = "") : proof(prefix) {
        solver.set("quiet", 1);
        if (!proof.empty()) {
            solver.set("binary", 0);
            solver.set("lrat", 1);
            require(solver.trace_proof((proof+".lrat").c_str()), "opening LRAT proof failed");
        }
    }
    int var() { return ++variables; }
    template<class Range> void add(const Range& clause) {
        if (!proof.empty()) {
            recorded.emplace_back(clause.begin(), clause.end());
            return;
        }
        for (int lit : clause) solver.add(lit);
        solver.add(0);
    }
    void add(std::initializer_list<int> clause) { add<std::initializer_list<int>>(clause); }
    Verdict solve(Clock::time_point deadline, int conflicts = 0) {
        if (!proof.empty()) {
            std::ofstream out(proof+".cnf");
            require(bool(out), "opening DIMACS failed");
            out << "p cnf " << variables << ' ' << recorded.size() << '\n';
            for (const auto& clause : recorded) {
                for (int lit : clause) out << lit << ' ';
                out << "0\n";
            }
            out.close();
            require(bool(out), "writing DIMACS failed");
            // The DIMACS parser reserves all original clause IDs before
            // preprocessing can assign IDs to derived clauses.
            int read_variables = 0;
            require(!solver.read_dimacs((proof+".cnf").c_str(),read_variables) &&
                    read_variables == variables,"reading proof DIMACS failed");
        }
        if (conflicts) solver.limit("conflicts", conflicts);
        if (deadline == Clock::time_point::max()) return static_cast<Verdict>(solver.solve());
        Timeout timeout(deadline);
        solver.connect_terminator(&timeout);
        auto result = static_cast<Verdict>(solver.solve());
        solver.disconnect_terminator();
        return result;
    }
    bool val(int v) { return solver.val(v) == v; }
};

using Colours = std::array<int, 64>;
inline bool valid_colour(const Graph& g, const Colours& colours, int k) {
    for (int v = 0; v < g.n; ++v) {
        if (colours[v] < 0 || colours[v] >= k) return false;
        for (Mask row = g.adj[v] & low(v); row;)
            if (colours[v] == colours[pop(row)]) return false;
    }
    return true;
}

// Greedy DSATUR. Ties use degree and then the vertex index.
inline int dsatur(const Graph& g, Colours& colours, const Colours* priority = nullptr) {
    std::array<Mask, 64> used{};
    int count = 0;
    for (Mask remaining = g.all(); remaining;) {
        int v = first(remaining);
        for (Mask row = remaining & ~bit(v); row;) {
            int u = pop(row);
            if (size(used[u]) > size(used[v]) ||
                (size(used[u]) == size(used[v]) && (g.degree(u) > g.degree(v) ||
                 (g.degree(u) == g.degree(v) && priority && (*priority)[u] > (*priority)[v]))))
                v = u;
        }
        int c = first(~used[v]);
        colours[v] = c;
        count = std::max(count, c+1);
        remaining ^= bit(v);
        for (Mask row = g.adj[v] & remaining; row;) used[pop(row)] |= bit(c);
    }
    return count;
}

using ColourVars = std::array<std::array<int, 6>, 64>;
inline ColourVars colour_cnf(Cnf& cnf, const Graph& g, int k) {
    ColourVars x{};
    for (int u = 0; u < g.n; ++u) {
        for (int i = 0; i < k; ++i) x[u][i] = cnf.var();
        cnf.add(std::vector<int>(x[u].begin(), x[u].begin() + k));
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < i; ++j) cnf.add({-x[u][i], -x[u][j]});
        for (Mask row = g.adj[u] & low(u); row;) {
            int v = pop(row);
            for (int i = 0; i < k; ++i) cnf.add({-x[u][i], -x[v][i]});
        }
    }
    return x;
}

inline Verdict colourable(const Graph& g, int k, Colours& colours,
                         Clock::time_point deadline = Clock::time_point::max(),
                         bool force_sat = false, const std::string& proof = "") {
    require(k >= 1 && k <= 6, "colour count outside 1..6");
    if (!force_sat && proof.empty() && dsatur(g, colours) <= k) return Verdict::yes;
    if (proof.empty() && !g.connected()) {
        bool unknown = false;
        for (Mask unseen = g.all(); unseen;) {
            Mask component = g.reach(unseen, first(unseen));
            unseen ^= component;
            Colours local{};
            auto verdict = colourable(g.induced(component),k,local,deadline,force_sat);
            if (verdict == Verdict::no) return Verdict::no;
            unknown |= verdict == Verdict::unknown;
            for (int i = 0; component; ++i) colours[pop(component)] = local[i];
        }
        return unknown ? Verdict::unknown : Verdict::yes;
    }
    Mask omega = proof.empty() ? clique(g, k+1) : 0;
    if (!force_sat && proof.empty() && size(omega) > k) return Verdict::no;
    Cnf cnf(proof);
    auto x = colour_cnf(cnf, g, k);
    for (int i = 0; omega && i < k; ++i) cnf.add({x[pop(omega)][i]});
    auto verdict = cnf.solve(deadline);
    if (verdict == Verdict::yes) {
        for (int v = 0; v < g.n; ++v)
            for (int i = 0; i < k; ++i) if (cnf.val(x[v][i])) colours[v] = i;
        require(valid_colour(g, colours, k), "invalid SAT colour witness");
    }
    return verdict;
}

using Bags = std::vector<Mask>;
inline bool valid_minor(const Graph& g, const Bags& bags,
                        const std::vector<int>& roots = {}, bool missing = false) {
    Mask used = 0;
    int t = static_cast<int>(bags.size());
    if (t < 1 || (!roots.empty() && static_cast<int>(roots.size()) != t)) return false;
    for (int c = 0; c < t; ++c) {
        Mask bag = bags[c];
        if (!bag || (bag & (used | ~g.all()))) return false;
        if (!roots.empty() && !(bag & bit(roots[c]))) return false;
        if (g.reach(bag, first(bag)) != bag) return false;
        Mask adjacent = g.neighbours(bag);
        for (int d = 0; d < c; ++d)
            if (!(missing && c == t-1 && d == t-2) && !(adjacent & bags[d])) return false;
        used |= bag;
    }
    return true;
}

class Rng {
    std::uint64_t state;
public:
    explicit Rng(std::uint64_t seed) : state(seed + 0x9e3779b97f4a7c15ULL) {}
    std::uint64_t next() {
        std::uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    int at(int n) { return static_cast<int>(next() % static_cast<unsigned>(n)); }
    double unit() { return (next() >> 11) * 0x1.0p-53; }
};

struct MinorResult {
    Verdict verdict;
    Bags bags;
    const char* method;
};

Bags contraction_minor(const Graph& g, int t, Rng& rng, int attempts);
MinorResult minor_sat(const Graph& g, int t, const std::vector<int>& roots,
                      Clock::time_point deadline, int conflicts = 0,
                      bool missing = false, std::optional<Mask> planar_deletion = {},
                      const std::string& proof = "", int planar_clique = 5);
MinorResult minor(const Graph& g, int t, Rng& rng, int attempts,
                  Clock::time_point deadline = Clock::time_point::max(),
                  int conflicts = 0, std::optional<Mask> planar_deletion = {},
                  bool check_apex = true);

struct LockResult {
    Verdict locked;
    Colours colours{};
};
LockResult all_class_lock(const Graph& g, int x, int y, Clock::time_point deadline,
                          const std::string& proof = "");
bool verify_unlocked(const Graph& g, int x, int y, const Colours& colours);
