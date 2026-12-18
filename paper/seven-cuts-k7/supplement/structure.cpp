#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

using Mask = unsigned;
using Adj = std::array<Mask, 11>;
constexpr Mask T = 127;
int size(Mask mask) { return std::popcount(mask); }
int first(Mask mask) { return std::countr_zero(mask); }
Mask bit(int v) { return 1u << v; }
Mask low(Mask mask) { return mask & -mask; }
void edge(Adj &adj, int u, int v) { adj[u] |= bit(v); adj[v] |= bit(u); }

Mask neighbors(const Adj &adj, Mask set) {
    Mask out = 0;
    for (; set; set ^= low(set)) out |= adj[first(set)];
    return out;
}

bool connected(const Adj &adj, Mask set) {
    Mask frontier = low(set);
    set ^= frontier;
    while (frontier && set) {
        frontier = neighbors(adj, frontier) & set;
        set ^= frontier;
    }
    return set == 0;
}

struct Model {
    const Adj &adj;
    std::array<Mask, 7> bag{}, contacts{};
    Mask degreeBelowSix;

    explicit Model(const Adj &graph, int n) : adj(graph), degreeBelowSix(0) {
        for (int i = 0; i < n; ++i) if (size(adj[i]) < 6) degreeBelowSix |= bit(i);
    }

    bool add(Mask set, Mask unused, int depth, int maxBag) {
        Mask nb = neighbors(adj, set);
        Mask rest = unused ^ set;
        int need = 6 - depth;
        if (size(nb & rest) < need) return false;
        for (int i = 0; i < depth; ++i) if (!(contacts[i] & set)) return false;
        if (!connected(adj, set)) return false;
        bag[depth] = set;
        contacts[depth] = nb;
        return need == 0 || search(rest, depth + 1, maxBag);
    }

    bool search(Mask unused, int depth, int maxBag) {
        int need = 7 - depth;
        int excess = size(unused) - need;
        if (need == 1) return size(unused) <= maxBag && add(unused, unused, depth, maxBag);
        if (size(unused) > maxBag * need) return false;
        if (excess == 0) {
            for (Mask rem = unused; rem; rem ^= low(rem))
                if ((unused & ~low(rem) & ~adj[first(rem)]) != 0) return false;
            for (int i = 0; i < depth; ++i) if (unused & ~contacts[i]) return false;
            for (Mask rem = unused; rem; rem ^= low(rem)) bag[depth++] = low(rem);
            return true;
        }
        Mask forced = degreeBelowSix & unused;
        for (int i = 0; i < depth; ++i) {
            if (size(contacts[i] & unused) < need) return false;
            forced |= unused & ~contacts[i];
        }
        if (size(forced) > 2 * excess) return false;
        Mask root = low(forced ? forced : unused);
        if (!(root & forced) && add(root, unused, depth, maxBag)) return true;
        Mask rest = unused ^ root;
        if (maxBag == 2) {
            for (Mask choices = rest & adj[first(root)]; choices; choices ^= low(choices))
                if (add(root | low(choices), unused, depth, maxBag)) return true;
        } else {
            for (Mask subset = rest; subset; subset = (subset - 1) & rest)
                if (size(subset) <= excess && add(root | subset, unused, depth, maxBag)) return true;
        }
        return false;
    }
};

long fast_hits, fallback_hits, misses, low_edge_misses;
int minor(const Adj &adj, int n, std::array<Mask, 7> *witness = nullptr) {
    int edges = 0;
    for (int i = 0; i < n; ++i) edges += size(adj[i]);
    if (edges / 2 < 21 + n - 7) { ++low_edge_misses; return 0; }
    Model model(adj, n);
    Mask all = bit(n) - 1;
    int kind = model.search(all, 0, 2) ? 1 : model.search(all, 0, n - 6) ? 2 : 0;
    if (kind) {
        Mask covered = 0;
        for (int i = 0; i < 7; ++i) {
            auto bag = model.bag[i];
            assert(bag && connected(adj, bag) && !(covered & bag));
            covered |= bag;
            for (int j = 0; j < i; ++j) assert(neighbors(adj, bag) & model.bag[j]);
        }
        assert(covered == all);
        if (witness) *witness = model.bag;
    }
    if (kind == 1) ++fast_hits;
    else if (kind == 2) ++fallback_hits;
    else ++misses;
    return kind;
}

using Relabel = std::array<Mask, 128>;
std::vector<Relabel> relabels;
std::array<std::array<int, 7>, 7> indexOf{};
std::vector<std::array<Mask, 21>> edgeRelabels;

void prepare_permutations() {
    std::array<int, 7> perm{};
    std::iota(perm.begin(), perm.end(), 0);
    do {
        Relabel relabel{};
        for (Mask s = 1; s <= T; ++s) relabel[s] = relabel[s ^ low(s)] | bit(perm[first(s)]);
        relabels.push_back(relabel);
        std::array<Mask, 21> edges{};
        int e = 0;
        for (int j = 1; j < 7; ++j)
            for (int i = 0; i < j; ++i)
                edges[e++] = bit(indexOf[perm[i]][perm[j]]);
        edgeRelabels.push_back(edges);
    } while (std::next_permutation(perm.begin(), perm.end()));
}

struct Attachment { Mask d, a; };  // a contains the W-labels choosing the first hub.

std::vector<Attachment> attachments(Mask d) {
    std::vector<Attachment> out;
    Mask w = T ^ d;
    for (Mask a = w;; a = (a - 1) & w) {
        if (a & low(w)) out.push_back({d, a});
        if (!a) break;
    }
    return out;
}

void attach(Adj &graph, Attachment x, int hub) {
    edge(graph, hub, hub + 1);
    for (Mask rem = T; rem; rem ^= low(rem)) {
        if (low(rem) & (x.d | x.a)) edge(graph, first(rem), hub);
        if (low(rem) & ~x.a) edge(graph, first(rem), hub + 1);
    }
}

Mask normalize(Mask a, Mask d) {
    Mask w = T ^ d;
    return (a & low(w)) ? a : w ^ a;
}

struct SplitSearch {
    Adj base;
    std::vector<const Relabel *> automorphisms;

    bool representative(Mask d, Mask e) const {
        for (const auto *p : automorphisms) {
            auto image = std::minmax((*p)[d], (*p)[e]);
            if (image.first < d || (image.first == d && image.second < e)) return false;
        }
        return true;
    }

    bool kills_pair(Mask d, Mask e) const {
        auto left = attachments(d), right = attachments(e);
        std::vector<std::pair<const Relabel *, bool>> stabilizer;
        for (const auto *p : automorphisms) {
            if ((*p)[d] == d && (*p)[e] == e) stabilizer.emplace_back(p, false);
            if ((*p)[d] == e && (*p)[e] == d) stabilizer.emplace_back(p, true);
        }
        for (auto a : left) for (auto b : right) {
            bool canonical = true;
            for (auto [p, swap] : stabilizer) {
                Mask x = normalize((*p)[swap ? b.a : a.a], d);
                Mask y = normalize((*p)[swap ? a.a : b.a], e);
                if (std::pair(x, y) > std::pair(a.a, b.a)) { canonical = false; break; }
            }
            if (!canonical) continue;
            Adj graph = base;
            attach(graph, a, 7);
            attach(graph, b, 9);
            if (!minor(graph, 11)) return false;
        }
        return true;
    }

    bool kills_one(Mask d) const {
        for (auto a : attachments(d)) {
            bool canonical = true;
            for (const auto *p : automorphisms)
                if ((*p)[d] == d && normalize((*p)[a.a], d) > a.a) { canonical = false; break; }
            if (!canonical) continue;
            Adj graph = base;
            attach(graph, a, 7);
            for (int i = 0; i < 7; ++i) edge(graph, i, 9);
            if (!minor(graph, 10)) return false;
        }
        return true;
    }
};

Adj decode(Mask graph) {
    Adj adj{};
    for (int j = 1; j < 7; ++j)
        for (int i = 0; i < j; ++i) if (graph & bit(indexOf[i][j])) edge(adj, i, j);
    return adj;
}

bool independent(const Adj &adj, Mask set) { return !(neighbors(adj, set) & set); }
bool bipartite(Mask set, const std::array<bool, 128> &stable) {
    assert(set);
    for (Mask group = set; group; group = (group - 1) & set)
        if ((group & low(set)) && stable[group] && stable[set ^ group]) return true;
    return false;
}

void certificate(std::ostream &out, Mask g, const Adj &base, Mask d, Mask e) {
    const auto left = attachments(d);
    const auto right = e ? attachments(e) : std::vector<Attachment>{{0, 0}};
    for (auto a : left) for (auto b : right) {
        Adj graph = base;
        attach(graph, a, 7);
        if (e) attach(graph, b, 9);
        else for (int i = 0; i < 7; ++i) edge(graph, i, 9);
        std::array<Mask, 7> bags{};
        const int found = minor(graph, e ? 11 : 10, &bags);
        assert(found);
        out << g << '\t' << d << '\t' << e << '\t' << a.a << '\t' << b.a;
        for (Mask bag : bags) out << '\t' << bag;
        out << '\n';
    }
}

int main() {
    int e = 0;
    for (int j = 1; j < 7; ++j)
        for (int i = 0; i < j; ++i) indexOf[i][j] = indexOf[j][i] = e++;
    prepare_permutations();
    std::vector<bool> seen(bit(21));
    int graphs = 0;
    std::ofstream certificates("minors.tsv");
    assert(certificates);
    certificates << "mask\td\te\ta\tb\tbag1\tbag2\tbag3\tbag4\tbag5\tbag6\tbag7\n";
    std::cout << "mask,alpha,m,stage2,one,same,different,trials_one,trials_same,trials_different\n";
    for (Mask g = 0; g < bit(21); ++g) {
        if (seen[g]) continue;
        ++graphs;
        SplitSearch test{decode(g), {}};
        const auto &adj = test.base;
        for (std::size_t i = 0; i < relabels.size(); ++i) {
            Mask image = 0;
            for (Mask rem = g; rem; rem ^= low(rem)) image |= edgeRelabels[i][first(rem)];
            seen[image] = true;
            if (image == g) test.automorphisms.push_back(&relabels[i]);
        }
        std::array<bool, 128> stable{};
        unsigned alpha = 0;
        bool k5 = false, palette = true;
        for (Mask s = 0; s <= T; ++s) {
            stable[s] = independent(adj, s);
            if (stable[s]) alpha = std::max(alpha, unsigned(size(s)));
            if (size(s) != 5) continue;
            bool clique = true;
            for (Mask rem = s; rem; rem ^= low(rem))
                if ((adj[first(rem)] & s) != (s ^ low(rem))) { clique = false; break; }
            k5 |= clique;
        }
        for (Mask u = 0; u <= T; ++u) if (size(u) == 4 && stable[u]) {
            int low_degree = 0;
            for (Mask rem = T ^ u; rem; rem ^= low(rem)) low_degree += size(adj[first(rem)]) <= 2;
            if (!stable[T ^ u] || low_degree < 2) palette = false;
        }
        int stage2 = k5 ? -1 : alpha >= 5 || (alpha == 4 && !palette) ? 0 : 1;
        int counts[3]{}, trials[3]{};
        std::pair<Mask, Mask> proof[3]{};
        if (stage2 == 1) {
            std::vector<Mask> triples;
            for (Mask d = 0; d <= T; ++d)
                if (size(d) == 3 && bipartite(T ^ d, stable)) triples.push_back(d);
            for (Mask d : triples) {
                if (test.representative(d, d)) {
                    ++trials[0];
                    ++trials[1];
                    if (test.kills_one(d)) { ++counts[0]; proof[0] = {d, 0}; }
                    if (test.kills_pair(d, d)) { ++counts[1]; proof[1] = {d, d}; }
                }
                for (Mask f : triples) if (d < f && test.representative(d, f)) {
                    ++trials[2];
                    if (test.kills_pair(d, f)) { ++counts[2]; proof[2] = {d, f}; }
                }
            }
        }
        std::cout << g << ',' << alpha << ',' << size(g) << ',' << stage2;
        for (auto x : counts) std::cout << ',' << x;
        for (auto x : trials) std::cout << ',' << x;
        std::cout << '\n';
        for (auto [d, f] : proof) if (d) {
            auto saved = std::array{fast_hits, fallback_hits, misses, low_edge_misses};
            certificate(certificates, g, adj, d, f);
            fast_hits = saved[0]; fallback_hits = saved[1];
            misses = saved[2]; low_edge_misses = saved[3];
            break;
        }
    }
    assert(graphs == 1044 && std::all_of(seen.begin(), seen.end(), [](bool x) { return x; }));
    std::cerr << "Attachment representatives probed: " << fast_hits << " pair-only hits, "
              << fallback_hits << " larger-bag hits, " << misses << " full-search misses, "
              << low_edge_misses << " edge-bound misses.\n";
}
