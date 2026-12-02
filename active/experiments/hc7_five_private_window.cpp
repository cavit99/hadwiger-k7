// Exhaustive finite step of the five-private-neighbour proof. See the working draft.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>

using Set = unsigned;
// Five private vertices, three shore vertices, up to four row vertices and the exterior.
using Graph = std::array<Set, 13>;
constexpr int hub = 5, left_end = 6, right_end = 7, first_row = 8;
constexpr Set private_set = 31;
Set bit(int i) { return 1u << i; }
int size(Set s) { return __builtin_popcount(s); }

Set neighbours(const Graph& g, Set s) {
    Set result = 0;
    for (; s; s &= s - 1) result |= g[__builtin_ctz(s)];
    return result;
}
void join(Graph& g, int x, int y) {
    g[x] |= bit(y);
    g[y] |= bit(x);
}
// The five ordinary bags need only be single vertices or edges in the minor.
// Enumerate disjoint candidates in increasing order, retaining every contact.
bool ordinary_bags(const Graph& g, const std::vector<Set>& candidates,
                   int start, Set occupied, std::array<Set, 5>& bags, int count) {
    if (count == 5) return true;
    int last = static_cast<int>(candidates.size()) - (5 - count);
    for (int i = start; i <= last; ++i) {
        Set bag = candidates[i];
        if (bag & occupied) continue;
        Set contacts = neighbours(g, bag);
        bool fits = true;
        for (int j = 0; j < count; ++j)
            if (!(contacts & bags[j])) fits = false;
        if (!fits) continue;
        bags[count] = bag;
        if (ordinary_bags(g, candidates, i + 1, occupied | bag, bags, count + 1))
            return true;
    }
    return false;
}
bool singleton_model(const Graph& g, int core) {
    Set all = bit(core + 1) - 1;
    for (int x = 0; x < core; ++x) {
        for (int y = 0; y < x; ++y) {
            if ((g[x] & bit(y)) || size(g[x]) < 5 || size(g[y]) < 5) continue;
            Set available = all ^ bit(x) ^ bit(y);
            std::vector<Set> candidates;
            for (int i = 0; i <= core; ++i) {
                if (!(available & bit(i))) continue;
                for (int j = i; j <= core; ++j) {
                    if (!(available & bit(j)) || (i != j && !(g[i] & bit(j)))) continue;
                    Set bag = bit(i) | bit(j);
                    Set contacts = neighbours(g, bag);
                    if ((contacts & bit(x)) && (contacts & bit(y))) candidates.push_back(bag);
                }
            }
            std::array<Set, 5> bags{};
            if (ordinary_bags(g, candidates, 0, 0, bags, 0)) return true;
        }
    }
    return false;
}
bool independent_exceeds(const Graph& g, Set set, int bound) {
    for (Set s = set; s; s = (s - 1) & set)
        if (size(s) > bound && !(neighbours(g, s) & s)) return true;
    return false;
}

Graph boundary(int edges, Set endpoint_contacts) {
    Graph g{};
    int edge = 0;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j, ++edge)
            if (edges & bit(edge)) join(g, i, j);
    for (int i = 0; i < 5; ++i)
        if (endpoint_contacts & bit(i)) join(g, left_end, i);
    join(g, hub, left_end);
    join(g, hub, right_end);
    return g;
}
std::vector<Set> row_types(const Graph& g, int endpoint, bool needs_hub) {
    std::vector<Set> result;
    // Every row vertex has its two path neighbours. This test uses only
    // its private and shore neighbours, whose induced edges are known.
    for (Set s = 0; s < bit(first_row); ++s) {
        if (s & ~(private_set | bit(hub) | bit(endpoint))) continue;
        if (needs_hub && !(s & bit(hub))) continue;
        if (size(s) >= 5 && !independent_exceeds(g, s, size(s) - 3))
            result.push_back(s);
    }
    return result;
}
bool forbidden_triple(const Graph& g, int core) {
    Set real = bit(core) - 1;
    for (int x = 0; x < core; ++x) {
        for (int y = 0; y < x; ++y) {
            for (int z = 0; z < y; ++z) {
                Set triple = bit(x) | bit(y) | bit(z);
                if ((triple & bit(hub)) && (triple & private_set)) continue;
                int degree_sum = size(g[x] & triple) + size(g[y] & triple) + size(g[z] & triple);
                if (degree_sum >= 4 && size(g[x] & g[y] & g[z] & real) >= 4)
                    return true;
            }
        }
    }
    return false;
}
bool survives(const Graph& boundary_graph, const std::vector<Set>& rows) {
    int width = static_cast<int>(rows.size()), core = first_row + width;
    Graph g = boundary_graph;
    for (int j = 0; j < width; ++j) {
        int w = first_row + j;
        if (j) join(g, w - 1, w);
        for (int i = 0; i < first_row; ++i)
            if (rows[j] & bit(i)) join(g, w, i);
    }
    for (int j = 1; j + 1 < width; ++j) {
        Set n = g[first_row + j];
        if (independent_exceeds(g, n, size(n) - 5)) return false;
    }
    if (forbidden_triple(g, core)) return false;
    for (int i : {hub, left_end, right_end, first_row, core - 1}) join(g, core, i);
    for (int i = 0; i < 5; ++i)
        if (size(g[i]) < 7) join(g, core, i);
    return !singleton_model(g, core);
}
bool has_window(const Graph& g, int width, int endpoint, bool opposed = false) {
    // Orient a pure window with the second row vertex in T. In an opposed
    // four-window all four see the hub, and only the extremes see endpoints.
    std::array<std::vector<Set>, 4> types;
    for (int i = 0; i < width; ++i) {
        int allowed_end = opposed && i == 3 ? right_end : endpoint;
        types[i] = row_types(g, allowed_end, opposed || i == 1);
        if (opposed && (i == 1 || i == 2)) {
            auto& list = types[i];
            list.erase(std::remove_if(list.begin(), list.end(),
                       [&](Set s) { return (s & bit(allowed_end)) != 0; }), list.end());
        }
    }
    for (Set a : types[0])
        for (Set b : types[1])
            for (Set c : types[2]) {
                if (width == 3 && survives(g, {a,b,c})) return true;
                if (width == 4)
                    for (Set d : types[3])
                        if (survives(g, {a,b,c,d})) return true;
            }
    return false;
}

// One representative per orbit of the five private labels; minimize the pair
// (private edge mask, x0-contact mask) in that order over all 120 permutations.
bool representative(int edges, Set contacts, const Graph& g) {
    std::array<int, 5> perm{0,1,2,3,4};
    do {
        int relabelled = 0, edge = 0;
        Set attached = 0;
        for (int i = 0; i < 5; ++i) {
            if (contacts & bit(perm[i])) attached |= bit(i);
            for (int j = i + 1; j < 5; ++j, ++edge)
                if (g[perm[i]] & bit(perm[j])) relabelled |= bit(edge);
        }
        if (relabelled < edges || (relabelled == edges && attached < contacts)) return false;
    } while (std::next_permutation(perm.begin(), perm.end()));
    return true;
}
int main() {
    // Start with K7 minus 01. Subdivide the independent edge 23; its
    // restoration now needs an edge bag. Removing the final half-edge
    // leaves K7 missing two edges plus a pendant vertex, a negative control.
    Graph check{};
    for (int i = 0; i < 7; ++i)
        for (int j = 0; j < i; ++j)
            if (i != 1 || j != 0) join(check, i, j);
    if (!singleton_model(check, 6) || singleton_model(check, 5)) return EXIT_FAILURE;
    check[2] ^= bit(3);
    check[3] ^= bit(2);
    join(check, 2, 7);
    if (singleton_model(check, 7)) return EXIT_FAILURE;
    join(check, 3, 7);
    if (!singleton_model(check, 7)) return EXIT_FAILURE;
    int cases = 0, threes = 0, pure = 0, mixed = 0;
    for (int edges = 0; edges < 1024; ++edges) {
        for (Set contacts = 0; contacts <= private_set; ++contacts) {
            Graph g = boundary(edges, contacts);
            if (!representative(edges, contacts, g)) continue;
            ++cases;
            bool left = has_window(g, 3, left_end);
            bool right = has_window(g, 3, right_end);
            for (int end : {left_end, right_end}) {
                if (!(end == left_end ? left : right)) continue;
                ++threes;
                if (has_window(g, 4, end)) ++pure;
            }
            if (left && right && has_window(g, 4, left_end, true)) ++mixed;
        }
    }
    std::cout << "Boundary types " << cases << ", three-row types " << threes
              << ", four-row types (one endpoint / opposed) " << pure << " / " << mixed << "\n";
    return cases == 544 && threes == 46 && pure == 0 && mixed == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
