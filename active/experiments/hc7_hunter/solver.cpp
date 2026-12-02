#include "solver.hpp"

Bags contraction_minor(const Graph& g, int t, Rng& rng, int attempts) {
    if (g.n < t) return {};
    if (Mask found = clique(g, t); size(found) == t) {
        Bags bags;
        while (found) bags.push_back(bit(pop(found)));
        require(valid_minor(g, bags), "invalid clique witness");
        return bags;
    }
    for (int trial = 0; trial < attempts; ++trial) {
        auto row = g.adj;
        std::array<Mask, 64> bag{};
        std::array<int, 64> active{};
        std::array<int, 64> location{};
        for (int v = 0; v < g.n; ++v) {
            bag[v] = bit(v);
            active[v] = location[v] = v;
        }
        int left = g.n;
        while (left > t) {
            int u = -1, v = -1, best = std::numeric_limits<int>::min();
            const int samples = trial == 0 ? 8 : 12;
            for (int sample = 0; sample < samples; ++sample) {
                int a = active[rng.at(left)];
                if (!row[a]) continue;
                Mask choices = row[a];
                int offset = rng.at(size(choices));
                while (offset--) pop(choices);
                int b = first(choices);
                int overlap = size(row[a] & row[b]);
                int degree = size(row[a] | row[b]) - 2;
                int small = std::min(size(row[a]), size(row[b]));
                int score;
                switch (trial % 4) {
                    case 0: score = 4*degree - 5*overlap; break;
                    case 1: score = degree - 4*overlap - 3*small; break;
                    case 2: score = 4*degree - 2*overlap; break;
                    default: score = -4*overlap - 2*small; break;
                }
                score += rng.at(trial ? 13 : 5);
                if (score > best) { u = a; v = b; best = score; }
            }
            if (u < 0) break;
            row[u] = (row[u] | row[v]) & ~(bit(u) | bit(v));
            for (Mask other = row[v] & ~bit(u); other;) {
                int w = pop(other);
                row[w] = (row[w] & ~bit(v)) | bit(u);
            }
            row[v] = 0;
            bag[u] |= bag[v];
            active[location[v]] = active[--left];
            location[active[location[v]]] = location[v];

            // A complete quotient, or a clique of size t in its dense core.
            if (left <= t+3) {
                Graph core(left);
                for (int i = 0; i < left; ++i)
                    for (int j = 0; j < i; ++j)
                        if (row[active[i]] & bit(active[j])) core.add(i, j);
                auto found = clique(core, t);
                if (size(found) == t) {
                    Bags bags;
                    while (found) bags.push_back(bag[active[pop(found)]]);
                    require(valid_minor(g, bags), "invalid contraction witness");
                    return bags;
                }
            }
        }
    }
    return {};
}

MinorResult minor_sat(const Graph& g, int t, const std::vector<int>& roots,
                      Clock::time_point deadline, int conflicts, bool missing,
                      std::optional<Mask> planar_deletion, const std::string& proof, int planar_clique) {
    require(t >= 2 && t <= 8, "minor order outside 2..8");
    require(roots.empty() || static_cast<int>(roots.size()) == t, "wrong number of roots");
    Mask root_set = 0;
    for (int r : roots) {
        require(r >= 0 && r < g.n && !(root_set & bit(r)), "invalid minor roots");
        root_set |= bit(r);
    }
    if (t > g.n) return {Verdict::no, {}, "order"};
    Cnf cnf(proof);
    std::array<std::array<int, 8>, 64> x{}, root_seen{}, touch{};
    std::array<std::array<int, 64>, 64> rank{};
    std::array<int, 64> root{};
    std::array<std::vector<int>, 64> outgoing;
    const int max_depth = g.n - t;
    bool spanning = g.connected();
    for (int v = 0; v < g.n; ++v) {
        for (int c = 0; c < t; ++c) x[v][c] = cnf.var();
        root[v] = cnf.var();
        for (int i = 0; i < max_depth; ++i) rank[v][i] = cnf.var();
    }
    for (int v = 0; v < g.n; ++v) {
        if (spanning) cnf.add(std::vector<int>(x[v].begin(), x[v].begin()+t));
        for (int c = 0; c < t; ++c)
            for (int d = 0; d < c; ++d) cnf.add({-x[v][c], -x[v][d]});
        if (max_depth) cnf.add({-root[v], -rank[v][0]});
        for (int i = 1; i < max_depth; ++i) cnf.add({-rank[v][i], rank[v][i-1]});
        if (!max_depth) continue;
        for (Mask row = g.adj[v]; row;) {
            int w = pop(row);
            int parent = cnf.var();
            outgoing[v].push_back(parent);
            for (int c = 0; c < t; ++c) cnf.add({-parent, -x[v][c], x[w][c]});
            cnf.add({-parent, rank[v][0]});
            for (int i = 0; i+1 < max_depth; ++i)
                cnf.add({-parent, -rank[w][i], rank[v][i+1]});
            cnf.add({-parent, -rank[w][max_depth-1]});
        }
    }
    for (int v = 0; v < g.n; ++v) {
        auto clause = outgoing[v];
        clause.push_back(root[v]);
        for (int c = 0; c < t; ++c) {
            clause.push_back(-x[v][c]);
            cnf.add(clause);
            clause.pop_back();
        }
    }
    for (int c = 0; c < t; ++c) {
        if (!roots.empty()) {
            int v = roots[c];
            cnf.add({x[v][c]});
            cnf.add({root[v]});
            Mask reachable = g.reach(g.all() & ~(root_set ^ bit(v)), v);
            for (int u = 0; u < g.n; ++u)
                if (u != v) {
                    cnf.add({-x[u][c], -root[u]});
                    if (!(reachable & bit(u))) cnf.add({-x[u][c]});
                }
            continue;
        }
        // Root is the first member in vertex order. Order interchangeable bags
        // by that member, preserving the two orbits when one contact is omitted.
        for (int v = 0; v < g.n; ++v) {
            int seen = root_seen[v][c] = cnf.var();
            cnf.add({-x[v][c], seen});
            if (!v) {
                cnf.add({-seen, x[v][c]});
                cnf.add({-x[v][c], root[v]});
            } else {
                int previous = root_seen[v-1][c];
                cnf.add({-previous, seen});
                cnf.add({-seen, previous, x[v][c]});
                cnf.add({-x[v][c], previous, root[v]});
                cnf.add({-x[v][c], -previous, -root[v]});
            }
            if (c && !(missing && c == t-2)) {
                if (v) cnf.add({-seen, root_seen[v-1][c-1]});
                else cnf.add({-seen});
            }
        }
        cnf.add({root_seen[g.n-1][c]});
    }

    for (int v = 0; v < g.n; ++v)
        for (int c = 1; c < t; ++c) {
            int lit = touch[v][c] = cnf.var();
            std::vector<int> clause{-lit};
            for (Mask row = g.adj[v]; row;) clause.push_back(x[pop(row)][c]);
            // Only the forward implication is needed for witness variables.
            cnf.add(clause);
        }
    for (int c = 0; c < t; ++c)
        for (int d = c+1; d < t; ++d) {
            if (missing && c == t-2 && d == t-1) continue;
            std::vector<int> clause;
            for (int u = 0; u < g.n; ++u) {
                if (!g.adj[u]) continue;
                int contact = cnf.var();
                cnf.add({-contact, x[u][c]});
                cnf.add({-contact, touch[u][d]});
                clause.push_back(contact);
            }
            cnf.add(clause);
        }
    if (planar_deletion) {
        // Every specified subset of bags must meet the planar deletion set.
        // Four bags are enough when a deleted planar vertex sees their roots.
        for (Mask set = 0; set <= low(t); ++set) {
            if (size(set) != planar_clique || (missing && (set & (Mask{3} << (t-2))) == (Mask{3} << (t-2))))
                continue;
            std::vector<int> clause;
            for (Mask row = *planar_deletion; row;) {
                int v = pop(row);
                for (Mask cols = set; cols;) clause.push_back(x[v][pop(cols)]);
            }
            cnf.add(clause);
        }
    }

    auto verdict = cnf.solve(deadline, conflicts);
    Bags bags;
    if (verdict == Verdict::yes) {
        bags.resize(t);
        for (int u = 0; u < g.n; ++u)
            for (int c = 0; c < t; ++c) if (cnf.val(x[u][c])) bags[c] |= bit(u);
        require(valid_minor(g, bags, roots, missing), "invalid minor SAT witness");
    }
    return {verdict, std::move(bags), planar_deletion ? "sat+planar-clauses" : "sat"};
}

MinorResult minor(const Graph& g, int t, Rng& rng, int attempts,
                  Clock::time_point deadline, int conflicts,
                  std::optional<Mask> planar_deletion, bool check_apex) {
    if (auto bags = contraction_minor(g, t, rng, attempts); !bags.empty())
        return {Verdict::yes, std::move(bags), "contraction"};
    if (check_apex && !planar_deletion && t >= 5 && t <= 7)
        planar_deletion = apex_set(g, t-5);
    return minor_sat(g, t, {}, deadline, conflicts, false, planar_deletion);
}

bool verify_unlocked(const Graph& g, int x, int y, const Colours& colours) {
    Graph cut = g;
    cut.erase(x, y);
    if (colours[x] != 0 || colours[y] != 0 || !valid_colour(cut, colours, 6))
        return false;
    Mask allowed = 0;
    for (int v = 0; v < g.n; ++v)
        if (colours[v] == 0 || colours[v] == 1) allowed |= bit(v);
    return !(cut.reach(allowed, x) & bit(y));
}

LockResult all_class_lock(const Graph& g, int x, int y, Clock::time_point deadline,
                         const std::string& proof) {
    require(g.edge(x, y), "lock endpoints must be adjacent");
    Graph cut = g;
    cut.erase(x, y);
    Cnf cnf(proof);
    auto c = colour_cnf(cnf, cut, 6);
    cnf.add({c[x][0]});
    cnf.add({c[y][0]});
    std::array<int, 64> side{};
    for (int v = 0; v < g.n; ++v) side[v] = cnf.var();
    cnf.add({-side[x]});
    cnf.add({side[y]});
    for (int v = 0; v < g.n; ++v)
        for (Mask row = cut.adj[v] & low(v); row;) {
            int u = pop(row);
            for (int i = 0; i <= 1; ++i) {
                cnf.add({-c[v][i], -c[u][1-i], -side[v], side[u]});
                cnf.add({-c[v][i], -c[u][1-i], side[v], -side[u]});
            }
        }
    auto verdict = cnf.solve(deadline);
    LockResult result{verdict == Verdict::yes ? Verdict::no :
                      verdict == Verdict::no ? Verdict::yes : Verdict::unknown};
    if (result.locked == Verdict::no) {
        for (int v = 0; v < g.n; ++v)
            for (int i = 0; i < 6; ++i)
                if (cnf.val(c[v][i])) result.colours[v] = i;
        require(verify_unlocked(g, x, y, result.colours), "invalid unlocked colouring");
    }
    return result;
}
