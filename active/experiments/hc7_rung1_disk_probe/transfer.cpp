// Exact list-colouring relations for repeated plane pieces, using CaDiCaL.
#include "cadical.hpp"

#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
using Trace = std::vector<int>;
using Word = std::vector<std::uint64_t>;
using Relation = std::vector<Word>;

struct Graph {
    std::vector<int> lists;
    std::set<Edge> edges;
    void link(int u, int v) {
        if (u == v) throw std::runtime_error("loop at glued seam");
        edges.emplace(std::minmax(u, v));
    }
};

class Colouring {
    CaDiCaL::Solver sat;
    std::vector<Edge> edges;
    bool editable;
    int order;
    static int literal(int v, int c) { return 6 * v + c + 1; }
public:
    explicit Colouring(const Graph& g, bool editable = false)
        : edges(g.edges.begin(), g.edges.end()), editable(editable), order(g.lists.size()) {
        sat.set("quiet", 1);
        for (int v = 0; v < order; ++v) {
            for (int c = 0; c < 6; ++c) {
                if (g.lists[v] & (1 << c)) sat.add(literal(v, c));
            }
            sat.add(0);
            for (int c = 0; c < 6; ++c) {
                if (!(g.lists[v] & (1 << c))) {
                    sat.add(-literal(v, c));
                    sat.add(0);
                }
                for (int d = c + 1; d < 6; ++d) {
                    sat.add(-literal(v, c));
                    sat.add(-literal(v, d));
                    sat.add(0);
                }
            }
        }
        for (int i = 0; i < static_cast<int>(edges.size()); ++i) {
            const auto [u, v] = edges[i];
            for (int c = 0; c < 6; ++c) {
                if (editable) sat.add(-(6 * order + i + 1));
                sat.add(-literal(u, c));
                sat.add(-literal(v, c));
                sat.add(0);
            }
        }
    }

    bool solve(const Trace& vertices, const Trace& colours, int deleted = -1,
               Edge omitted = {-1, -1}) {
        for (std::size_t i = 0; i < vertices.size(); ++i)
            sat.assume(literal(vertices[i], colours[i]));
        if (editable) {
            for (int i = 0; i < static_cast<int>(edges.size()); ++i) {
                const auto [u, v] = edges[i];
                const int selector = 6 * order + i + 1;
                sat.assume(u == deleted || v == deleted || edges[i] == omitted
                           ? -selector : selector);
            }
        }
        const int status = sat.solve();
        if (status != 10 && status != 20) throw std::runtime_error("incomplete SAT call");
        return status == 10;
    }

    Trace model() {
        Trace result(order, -1);
        for (int v = 0; v < order; ++v)
            for (int c = 0; c < 6; ++c)
                if (sat.val(literal(v, c)) > 0) result[v] = c;
        return result;
    }
};

static int canonical(const Trace& word) {
    int key = 0, next = 0;
    int names[] = {-1, -1, -1, -1, 4, 5};
    for (int c : word) {
        if (names[c] < 0) names[c] = next++;
        key = 6 * key + names[c];
    }
    return key;
}

static int word_key(const Trace& word) {
    int key = 0;
    for (int c : word) key = 6 * key + c;
    return key;
}

static Trace joined(Trace first, const Trace& second) {
    first.insert(first.end(), second.begin(), second.end());
    return first;
}

static bool proper_on(const Graph& graph, const Trace& vertices, const Trace& colours) {
    for (std::size_t i = 0; i < vertices.size(); ++i)
        for (std::size_t j = 0; j < i; ++j) {
            const bool same_vertex = vertices[i] == vertices[j];
            const bool same_colour = colours[i] == colours[j];
            if (same_vertex && !same_colour) return false;
            if (same_colour && graph.edges.contains(std::minmax(vertices[i], vertices[j])))
                return false;
        }
    return true;
}

static std::vector<Trace> traces(const Graph& graph, const Trace& vertices) {
    std::vector<Trace> words(1);
    for (std::size_t j = 0; j < vertices.size(); ++j) {
        std::vector<Trace> next;
        for (const auto& word : words) {
            for (int c = 0; c < 6; ++c) {
                if (!(graph.lists[vertices[j]] & (1 << c))) continue;
                bool allowed = true;
                for (std::size_t i = 0; i < j; ++i)
                    if (word[i] == c && graph.edges.contains(std::minmax(vertices[i], vertices[j])))
                        allowed = false;
                if (allowed) {
                    next.push_back(word);
                    next.back().push_back(c);
                }
            }
        }
        words = std::move(next);
    }
    return words;
}

static bool in(const Word& word, std::size_t j) { return word[j / 64] >> (j % 64) & 1; }
static void put(Word& word, std::size_t j) { word[j / 64] |= std::uint64_t(1) << (j % 64); }

static Relation compose(const Relation& a, const Relation& b) {
    Relation result(a.size(), Word(a.front().size()));
    for (std::size_t i = 0; i < a.size(); ++i) {
        for (std::size_t j = 0; j < a[i].size(); ++j) {
            auto bits = a[i][j];
            while (bits) {
                const auto k = 64 * j + std::countr_zero(bits);
                for (std::size_t w = 0; w < result[i].size(); ++w)
                    result[i][w] |= b[k][w];
                bits &= bits - 1;
            }
        }
    }
    return result;
}

struct Piece {
    std::string name;
    Graph graph;
    Trace left, right;
    Trace rails;  // Other vertices on the two long sides, if present.
    std::set<Edge> rail_edges;
};

struct Chain {
    Graph graph;
    Trace ports;
    std::set<int> boundary;
    std::set<Edge> frame;
};

static Chain chain(const Piece& t, int length) {
    Chain out;
    Trace previous;
    auto add_frame = [&](const Trace& vs) {
        out.boundary.insert(vs.begin(), vs.end());
        for (auto u : vs)
            for (auto v : vs)
                if (out.graph.edges.contains(std::minmax(u, v)))
                    out.frame.emplace(std::minmax(u, v));
    };
    const int width = t.left.size();
    for (int step = 0; step < length; ++step) {
        Trace label(t.graph.lists.size(), -1);
        if (step > 0)
            for (int j = 0; j < width; ++j) label[t.left[j]] = previous[j];
        for (std::size_t i = 0; i < label.size(); ++i) {
            if (label[i] == -1) {
                label[i] = out.graph.lists.size();
                out.graph.lists.push_back(t.graph.lists[i]);
            } else if (out.graph.lists[label[i]] != t.graph.lists[i]) {
                throw std::runtime_error("list disagreement across a seam");
            }
        }
        for (const auto& [u, v] : t.graph.edges) out.graph.link(label[u], label[v]);
        for (int u : t.rails) out.boundary.insert(label[u]);
        for (const auto& [u, v] : t.rail_edges) out.frame.emplace(std::minmax(label[u], label[v]));
        if (!step) {
            for (int v : t.left) out.ports.push_back(label[v]);
            add_frame(out.ports);
        }
        previous.clear();
        for (int v : t.right) previous.push_back(label[v]);
    }
    add_frame(previous);
    out.ports = joined(out.ports, previous);
    return out;
}

static std::pair<bool, bool> degree_tests(const Chain& c) {
    std::vector<int> degree(c.graph.lists.size()), in_d(c.graph.lists.size());
    auto is_d = [&](int v) { return !c.boundary.contains(v) && c.graph.lists[v] == 15; };
    std::vector<std::set<int>> dn(c.graph.lists.size());
    for (const auto& [u, v] : c.graph.edges) {
        ++degree[u];
        ++degree[v];
        if (is_d(u) && is_d(v)) {
            ++in_d[u];
            ++in_d[v];
            dn[u].insert(v);
            dn[v].insert(u);
        }
    }
    bool classes = true, host = true;
    for (std::size_t v = 0; v < degree.size(); ++v) {
        if (c.boundary.contains(v)) continue;
        const int list_size = std::popcount(static_cast<unsigned>(c.graph.lists[v]));
        if (degree[v] < list_size + 1) host = false;
        if (in_d[v] > 3) classes = false;
        if (dn[v].size() != 3) continue;
        const Trace nbr(dn[v].begin(), dn[v].end());
        if (dn[nbr[0]].contains(nbr[1]) && dn[nbr[0]].contains(nbr[2])
            && dn[nbr[1]].contains(nbr[2])) classes = false;
    }
    return {classes, host};
}

static bool critical(const Chain& c, Colouring& colour, const Trace& word) {
    if (colour.solve(c.ports, word)) throw std::runtime_error("composition mismatch");
    for (int v = 0; v < static_cast<int>(c.graph.lists.size()); ++v)
        if (!c.boundary.contains(v) && !colour.solve(c.ports, word, v)) return false;
    for (const auto& edge : c.graph.edges)
        if (!c.frame.contains(edge) && !colour.solve(c.ports, word, -1, edge)) return false;
    return true;
}

static void run_chain(const Piece& t, int max_length) {
    const auto states = traces(t.graph, t.left);
    if (states != traces(t.graph, t.right)) throw std::runtime_error("different port domains");
    const auto ports = joined(t.left, t.right);
    Relation base(states.size(), Word((states.size() + 63) / 64));
    Colouring colour(t.graph);
    std::map<int, bool> solved;
    std::size_t extensions = 0;
    std::vector<Trace> words;
    for (std::size_t i = 0; i < states.size(); ++i) {
        for (std::size_t j = 0; j < states.size(); ++j) {
            const auto word = joined(states[i], states[j]);
            const auto key = canonical(word);
            const auto [it, inserted] = solved.try_emplace(key, false);
            if (inserted && proper_on(t.graph, ports, word))
                it->second = colour.solve(ports, word);
            if (it->second) {
                put(base[i], j);
                ++extensions;
            }
            if (word_key(word) == key) words.push_back(word);
        }
    }
    std::map<Trace, std::size_t> state_index;
    for (std::size_t i = 0; i < states.size(); ++i) state_index.emplace(states[i], i);
    auto power = base;
    const auto width = t.left.size();
    std::cout << "REL " << t.name << ' ' << states.size() << ' ' << solved.size()
              << ' ' << extensions << '\n';
    bool stable = false;
    for (int k = 1; k <= max_length; ++k) {
        const auto c = chain(t, k);
        const auto [classes, host] = degree_tests(c);
        int bad = 0, minimal = 0, failures_checked = 0;
        if (classes) {
            Colouring edit(c.graph, true);
            for (const auto& word : words) {
                const auto i = state_index.at(Trace(word.begin(), word.begin() + width));
                const auto j = state_index.at(Trace(word.begin() + width, word.end()));
                if (in(power[i], j) || !proper_on(c.graph, c.ports, word)) continue;
                ++bad;
                if (minimal > 0) continue;
                ++failures_checked;
                if (critical(c, edit, word)) {
                    ++minimal;
                    std::cout << "WITNESS " << t.name << ' ' << k << ' ';
                    for (int x : word) std::cout << x + 1;
                    std::cout << '\n';
                }
            }
        }
        std::cout << "CHAIN " << t.name << ' ' << k << ' ' << c.graph.lists.size()
                  << ' ' << classes << ' ' << host << ' ' << bad << ' ' << failures_checked
                  << ' ' << minimal << '\n';
        if (!stable && k < max_length) {
            auto next = compose(power, base);
            stable = next == power;
            power = std::move(next);
        }
    }
}

static void read_graph(Graph& g, int n, int m) {
    g.lists.resize(n);
    for (auto& mask : g.lists) {
        std::cin >> mask;
        if (mask != 15 && mask != 31 && mask != 47 && mask != 63)
            throw std::runtime_error("invalid list mask");
    }
    for (int i = 0, u, v; i < m; ++i) {
        std::cin >> u >> v;
        g.link(u, v);
    }
}

static void run_disk(const std::string& name, Graph g, const Trace& cycle,
                     const std::vector<Trace>& fixed) {
    Chain disk{std::move(g), cycle, {cycle.begin(), cycle.end()}, {}};
    for (std::size_t j = 0; j < cycle.size(); ++j)
        disk.frame.emplace(std::minmax(cycle[j], cycle[(j + 1) % cycle.size()]));
    const auto [classes, host] = degree_tests(disk);
    std::size_t checked = 0, bad = 0, critical_found = 0, inspected = 0;
    if (classes) {
        Colouring solver(disk.graph);
        Colouring edit(disk.graph, true);
        const auto words = fixed.empty() ? traces(disk.graph, cycle) : fixed;
        for (const auto& word : words) {
            if (fixed.empty() && word_key(word) != canonical(word)) continue;
            if (!proper_on(disk.graph, cycle, word)) throw std::runtime_error("improper cycle trace");
            ++checked;
            if (solver.solve(cycle, word)) continue;
            ++bad;
            if (critical_found) continue;
            ++inspected;
            if (critical(disk, edit, word)) {
                ++critical_found;
                std::cout << "DISKWITNESS " << name << ' ';
                for (int x : word) std::cout << x + 1;
                std::cout << '\n';
            }
        }
    }
    std::cout << "DISK " << name << ' ' << disk.graph.lists.size() << ' ' << classes
              << ' ' << host << ' ' << checked << ' ' << bad << ' ' << inspected
              << ' ' << critical_found << '\n';
}

static void fan_followup() {
    for (int tiles = 1; tiles <= 20; ++tiles) {
        const int k = 2 * tiles;
        Graph fan;
        fan.lists.assign(k + 3, 15);  // hubs 0,1 and path 2,...,k+2
        for (int v = 2; v <= k + 2; ++v) {
            fan.link(0, v);
            fan.link(1, v);
            if (v > 2) fan.link(v - 1, v);
        }
        const Trace terminals{0, 1, 2, k + 2};
        const Trace bad{0, 1, 2, k % 2 ? 2 : 3};
        Trace good = bad;
        good.back() = good.back() == 2 ? 3 : 2;
        Colouring solver(fan);
        if (solver.solve(terminals, bad) || !solver.solve(terminals, good))
            throw std::runtime_error("fan parity control failed");
        const auto model = solver.model();
        std::set<int> reached{2};
        bool changed;
        do {
            changed = false;
            for (const auto& [u, v] : fan.edges) {
                if (model[u] < 2 || model[v] < 2) continue;
                if (reached.contains(u)) changed |= reached.insert(v).second;
                if (reached.contains(v)) changed |= reached.insert(u).second;
            }
        } while (changed);
        if (!reached.contains(k + 2)) throw std::runtime_error("fan Kempe path lost");

        int quotients = 0, interior_quotients = 0;
        for (int i = 2; i < k + 2; ++i) {
            auto identify = [&](int v) { return v > i ? v - 1 : v; };
            Graph quotient;
            quotient.lists.assign(k + 2, 15);
            for (const auto& [u, v] : fan.edges)
                if (identify(u) != identify(v)) quotient.link(identify(u), identify(v));
            Colouring qs(quotient);
            if (!qs.solve({0, 1, 2, k + 1}, bad))
                throw std::runtime_error("fan parity quotient should extend");
            const auto qm = qs.model();
            if (qm[identify(i)] != qm[identify(i + 1)])
                throw std::runtime_error("contraction lift sanity check");
            ++quotients;
            if (i > 2 && i + 1 < k + 2) ++interior_quotients;
        }
        std::cout << "FAN " << tiles << " parity=blocked contraction_extensions=" << quotients
                  << " interior_contractions=" << interior_quotients
                  << " two_colour_component=" << reached.size()
                  << " apex_join_degree=6\n";
    }
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "fan") {
        fan_followup();
        return 0;
    }
    std::string kind, name;
    int n, m, w;
    while (std::cin >> kind >> name >> n >> m >> w) {
        Graph graph;
        read_graph(graph, n, m);
        Trace left(w);
        for (int& v : left) std::cin >> v;
        if (kind == "disk" || kind == "sample") {
            std::vector<Trace> words;
            if (kind == "sample") {
                int count;
                std::cin >> count;
                if (count < 1) throw std::runtime_error("no sample traces");
                words.assign(count, Trace(w));
                for (auto& word : words)
                    for (int& colour : word) {
                        std::cin >> colour;
                        if (colour < 1 || colour > 6) throw std::runtime_error("invalid colour");
                        --colour;
                    }
            }
            run_disk(name, std::move(graph), left, words);
        } else if (kind == "chain") {
            Trace right(w), rails;
            for (int& v : right) std::cin >> v;
            int length, n_rails, n_rail_edges;
            std::cin >> length >> n_rails >> n_rail_edges;
            rails.resize(n_rails);
            for (int& v : rails) std::cin >> v;
            std::set<Edge> rail_edges;
            for (int i = 0, u, v; i < n_rail_edges; ++i) {
                std::cin >> u >> v;
                rail_edges.emplace(std::minmax(u, v));
            }
            run_chain({name, std::move(graph), left, right, rails, rail_edges}, length);
        } else {
            throw std::runtime_error("expected disk or chain");
        }
    }
}
