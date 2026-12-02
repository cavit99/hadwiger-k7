#pragma once

#include "coverage.hpp"

#include <iomanip>
#include <iostream>
#include <map>
#include <sstream>

using Fixtures = std::map<std::string, Graph>;

inline Graph complete(int n) {
    Graph g(n);
    for (int u = 0; u < n; ++u) g.adj[u] = g.all() ^ bit(u);
    return g;
}
inline Fixtures fixtures(const std::string& path) {
    std::ifstream in(path);
    require(bool(in), "cannot open fixtures");
    Fixtures result;
    std::string name;
    while (in >> name) require(result.emplace(name, read_graph(in)).second, "duplicate fixture");
    require(in.eof() && (result.size() == 7 || result.size() == 8), "incomplete fixture file");
    return result;
}

inline void print_bags(std::ostream& out, const Bags& bags) {
    for (Mask bag : bags) {
        out << " {";
        const char* sep = "";
        while (bag) {
            out << sep << pop(bag);
            sep = ",";
        }
        out << '}';
    }
}

template<class F> auto timed(F&& run) {
    const auto start = Clock::now();
    auto value = run();
    auto ms = std::chrono::duration<double, std::milli>(Clock::now() - start).count();
    return std::pair{std::move(value), ms};
}

inline std::string colour_word(const Colours& colours, int n) {
    std::string word;
    for (int v = 0; v < n; ++v) word += static_cast<char>('0' + colours[v]);
    return word;
}

inline void selftest(const Fixtures& graphs) {
    std::cout << std::fixed << std::setprecision(3) << std::unitbuf;
    const auto forever = Clock::time_point::max();
    Rng rng(7);
    Colours colours;
    auto test = [&](const std::string& name, const Graph& g, int kappa, int chi,
                    int t, bool has_minor, int apex_count, bool force = false) {
        auto [clique_pair, shape_ms] = timed([&] {
            return std::pair{size(clique(g)), size(clique(g.complement()))};
        });
        auto [k, k_ms] = timed([&] { return connectivity(g); });
        auto [apex, a_ms] = timed([&] {
            return apex_count >= 0 ? apex_set(g, apex_count) : std::optional<Mask>{};
        });
        auto [c, c_ms] = timed([&] {
            if (chi >= 0) {
                if (chi > 1 && colourable(g, chi-1, colours, forever, true) != Verdict::no) return false;
                if (chi <= 6 && colourable(g, chi, colours, forever, true) != Verdict::yes) return false;
            }
            return true;
        });
        auto [model, m_ms] = timed([&] {
            if (force) return minor_sat(g, t, {}, forever);
            return minor(g, t, rng, 12, forever, 0, !has_minor ? apex : std::nullopt, !has_minor);
        });
        std::cout << name << " n=" << g.n << " m=" << g.edges() << " delta=" << g.min_degree()
                  << " Delta=" << g.max_degree() << " omega=" << clique_pair.first
                  << " alpha=" << clique_pair.second << " shape_ms=" << shape_ms
                  << " kappa=" << k << " kappa_ms=" << k_ms << " chi=" << chi
                  << " colour_ms=" << c_ms << " apex_bound=" << apex_count
                  << " apex_exists=" << bool(apex) << " apex_ms=" << a_ms
                  << " K" << t << '=' << static_cast<int>(model.verdict)
                  << " minor_ms=" << m_ms << " method=" << model.method;
        if (!model.bags.empty()) print_bags(std::cout, model.bags);
        std::cout << '\n';
        require(k == kappa && c && (apex_count < 0 || apex.has_value()) &&
                model.verdict == (has_minor ? Verdict::yes : Verdict::no), "fixture expectation failed");
    };

    const Graph k7 = complete(7);
    test("K7", k7, 6, 7, 7, true, -1, true);
    Graph subdivision(8);
    for (int v = 0; v < k7.n; ++v) subdivision.adj[v] = k7.adj[v];
    subdivision.erase(0, 1);
    subdivision.add(0, 7);
    subdivision.add(1, 7);
    test("K7_subdivided_edge", subdivision, 2, 6, 7, true, -1, true);
    Graph multipartite = complete(8);
    for (int u = 0; u < 8; u += 2) multipartite.erase(u, u+1);
    test("K2222", multipartite, 6, 4, 7, false, -1, true);
    auto [near, near_ms] = timed([&] { return minor_sat(multipartite, 7, {}, forever, 0, true); });
    require(near.verdict == Verdict::no, "K2222 contains K7-minus");
    std::cout << "K2222 K7-minus=20 minor_ms=" << near_ms << '\n';

    Graph join(15);
    for (int u = 0; u < 3; ++u) for (int v = u+1; v < join.n; ++v) join.add(u,v);
    for (int u = 0; u < 12; ++u) join.add(3+u, 3+(u+1)%12);
    test("K3_join_C12", join, 5, 5, 7, false, 2);
    test("K6", complete(6), 5, 6, 6, true, -1, true);
    test("apex_icosahedron_13", graphs.at("apex_icosahedron_13"), 6, 5, 6, false, 1);
    Graph octahedron = complete(6);
    for (int u = 0; u < 6; u += 2) octahedron.erase(u, u+1);
    test("octahedron", octahedron, 4, 3, 5, false, 0, true);
    require(!planar(complete(5), low(5)) && planar(octahedron, octahedron.all()),
            "planarity guardrails failed");
    Graph nearly = complete(5);
    nearly.erase(0,1);
    const std::vector<int> roots{0,1,2,3,4};
    require(minor_sat(nearly,5,roots,forever).verdict == Verdict::no,
            "negative raw rooted minor guardrail failed");
    Graph routed(6);
    routed.adj = nearly.adj;
    routed.add(0,5);
    routed.add(1,5);
    require(minor_sat(routed,5,roots,forever).verdict == Verdict::yes,
            "positive raw rooted minor guardrail failed");
    Graph k33(6);
    for (int u = 0; u < 3; ++u) for (int v = 3; v < 6; ++v) k33.add(u,v);
    require(!planar(k33, k33.all()), "Boyer-Myrvold K3,3 guardrail failed");
    require(!apex_set(complete(6), 1) && !apex_set(complete(7), 2), "negative apex guardrail failed");
    Graph disconnected(9);
    for (int v = 0; v < 6; ++v)
        for (int u = 0; u < v; ++u) disconnected.add(u,v);
    disconnected.add(6,7);
    disconnected.add(7,8);
    disconnected.add(6,8);
    require(colourable(disconnected,5,colours,forever,true) == Verdict::no &&
            colourable(disconnected,6,colours,forever,true) == Verdict::yes &&
            valid_colour(disconnected,colours,6), "component colouring guardrail failed");
    auto [locked, lock_ms] = timed([&] { return all_class_lock(k7, 0, 1, forever); });
    auto [unlocked, unlock_ms] = timed([&] { return all_class_lock(complete(4), 0, 1, forever); });
    require(locked.locked == Verdict::yes && unlocked.locked == Verdict::no, "lock guardrails failed");
    std::cout << "lock_guardrails K7=" << lock_ms << "ms K4=" << unlock_ms << "ms\n";

    for (const char* name : {"H2", "H3", "H4"}) {
        const auto& g = graphs.at(name);
        test(name, g, 7, std::string_view(name) == "H4" ? 5 : 6, 7, false, 2);
        auto a = apex_set(g, 2);
        const auto& word = std::string(name);
        auto pattern = word == "H2" ? neighbourhood(h2_missing) :
                       word == "H3" ? neighbourhood(h3_missing) : neighbourhood(h4_missing);
        require(g.adj[7] == low(7) && g.induced(g.adj[7]).adj == pattern.adj,
                "neighbourhood fixture mismatch");
        auto [pairs, ms] = timed([&] { return coverage(g, 7, a, forever); });
        int count = 0;
        std::cout << name << " coverage";
        for (const auto& result : pairs) {
            require(result.minor.verdict != Verdict::unknown, "unresolved fixture pair");
            if (result.minor.verdict == Verdict::yes) {
                ++count;
                std::cout << ' ' << result.x << '-' << result.y;
            }
        }
        std::cout << " count=" << count << '/' << pairs.size() << " rooted_ms=" << ms << '\n';
        require(count == 5, "unexpected coverage count");
    }
    test("two_root_34", graphs.at("two_root_34"), 7, 6, 7, false, 2);
    test("fixed_edge_36", graphs.at("fixed_edge_36"), 7, 6, 7, false, 2);
    const auto& glued = graphs.at("H2_H3_gluing_47");
    const Bags model{bit(0), bit(1), bit(2)|bit(9), bit(3)|bit(10)|bit(19)|bit(18),
                    bit(4)|bit(8), bit(5)|bit(11)|bit(27), bit(6)|bit(13)|bit(14)|bit(29), bit(7)};
    require(valid_minor(glued, model), "documented K8 gluing witness failed");
    test("H2_H3_gluing_47", glued, 7, -1, 7, true, -1);
    auto [eight, eight_ms] = timed([&] { return contraction_minor(glued, 8, rng, 64); });
    std::cout << "H2_H3_gluing_47 K8=10 heuristic_ms=" << eight_ms
              << " witness=" << (eight.empty() ? "repository" : "contraction");
    print_bags(std::cout, eight.empty() ? model : eight);
    std::cout << "\nSELFTEST PASS\n";
}
