#pragma once

#include "campaign.hpp"

#include <filesystem>

inline void write_apex_embedding(std::ostream& out, const Graph& g, Mask apices) {
    out << "apices";
    for (Mask row = apices; row;) out << ' ' << pop(row);
    out << '\n';
    Mask keep = g.all() & ~apices;
    std::vector<int> labels;
    for (Mask row = keep; row;) labels.push_back(pop(row));
    const auto embedding = planar_rotation(g.induced(keep));
    require(embedding.has_value(), "planar embedding construction failed");
    for (std::size_t i = 0; i < labels.size(); ++i) {
        out << labels[i];
        for (int v : (*embedding)[i]) out << ' ' << labels[v];
        out << '\n';
    }
}

inline void fixture_certificates(const Fixtures& graphs, const std::filesystem::path& out) {
    const auto forever = Clock::time_point::max();
    std::filesystem::create_directories(out);
    const auto& fixed = graphs.at("fixed_edge_36");
    auto unlocked = all_class_lock(fixed, 3, 20, forever);
    require(unlocked.locked == Verdict::no, "missing fixed edge certificate");
    std::ofstream f(out/"fixed_edge_36_unlocked.txt");
    require(bool(f), "cannot write fixed edge certificate");
    write_graph(f,fixed);
    f << "edge 3 20\n" << colour_word(unlocked.colours,fixed.n) << '\n';
    write_apex_embedding(f,fixed,bit(34)|bit(35));

    const auto& h4 = graphs.at("H4");
    Colours word{};
    require(colourable(h4,5,word,forever,true) == Verdict::yes, "missing H4 colouring");
    auto apices = bit(1) | bit(3);
    require(planar(h4,h4.all()^apices), "wrong H4 apex set");
    std::ofstream h(out/"H4_certificates.txt");
    require(bool(h), "cannot write H4 certificates");
    write_graph(h,h4);
    h << "centre 7\n" << colour_word(word,h4.n) << '\n';
    write_apex_embedding(h,h4,apices);
    for (const auto& pair : coverage(h4,7,apices,forever))
        if (pair.minor.verdict == Verdict::yes) {
            h << pair.x << ' ' << pair.y;
            for (Mask bag : pair.minor.bags) h << ' ' << bag;
            h << '\n';
        }
}

inline void inspect(const std::string& path, int seconds) {
    require(seconds > 0, "inspect time must be positive");
    std::ifstream in(path);
    require(bool(in), "cannot open input graph");
    Graph g = read_graph(in);
    auto end = Clock::now() + std::chrono::seconds(seconds);
    auto one_apex = apex_set(g,1), two_apex = apex_set(g,2);
    std::cout << "n=" << g.n << " m=" << g.edges() << " vertex_connectivity=" << connectivity(g)
              << " clique=" << size(clique(g)) << " independence=" << size(clique(g.complement()))
              << " apex=" << bool(one_apex) << " two_apex=" << bool(two_apex) << " degrees=";
    for (int d : g.degrees()) std::cout << ' ' << d;
    std::cout << '\n';
    Colours word{};
    for (int k = 4; k <= 6; ++k) {
        auto colour = colourable(g,k,word,end);
        std::cout << k << "-colourable=" << static_cast<int>(colour);
        if (colour == Verdict::yes) std::cout << ' ' << colour_word(word,g.n);
        std::cout << '\n';
    }
    Rng rng(7);
    for (int t = 5; t <= 7; ++t) {
        auto result = minor(g,t,rng,64,end,0,t == 7 ? two_apex : t == 6 ? one_apex : std::nullopt);
        std::cout << 'K' << t << '=' << static_cast<int>(result.verdict) << " method=" << result.method;
        print_bags(std::cout,result.bags);
        std::cout << '\n';
    }
    for (int centre = 0; centre < g.n; ++centre) {
        if (g.degree(centre) != 7) continue;
        Graph h = g.induced(g.adj[centre]);
        auto family = isomorphic_small(h,neighbourhood(h2_missing)) ? "H2" :
                      isomorphic_small(h,neighbourhood(h3_missing)) ? "H3" :
                      isomorphic_small(h,neighbourhood(h4_missing)) ? "H4" : nullptr;
        if (!family) continue;
        std::cout << "centre=" << centre << " neighbourhood=" << family << '\n';
        for (const auto& result : coverage(g,centre,two_apex,end)) {
            std::cout << result.x << '-' << result.y << '=' << static_cast<int>(result.minor.verdict);
            print_bags(std::cout,result.minor.bags);
            std::cout << '\n';
        }
    }
}

inline Bags lift_bags(Bags bags, const std::vector<Mask>& original) {
    for (Mask& bag : bags) {
        Mask lifted = 0;
        while (bag) lifted |= original[pop(bag)];
        bag = lifted;
    }
    return bags;
}

inline Bags near_apex_minor(const Graph& g, int t, Rng& rng, Clock::time_point end) {
    std::vector<int> by_degree(g.n);
    std::iota(by_degree.begin(),by_degree.end(),0);
    std::sort(by_degree.begin(),by_degree.end(),[&](int a, int b) { return g.degree(a) > g.degree(b); });
    for (int removed : {2,1}) {
        if (t-removed < 5 || g.n <= removed || Clock::now() >= end) continue;
        Mask high = bit(by_degree[0]) | (removed == 2 ? bit(by_degree[1]) : 0);
        if (g.degree(by_degree[removed-1]) < g.n-4) continue;
        Graph core = g.induced(g.all() ^ high);
        if (planar(core,core.all())) continue;
        auto model = contraction_minor(core,t-removed,rng,4096);
        if (model.empty()) {
            auto cap = std::min(end,Clock::now()+std::chrono::seconds(4));
            model = minor_sat(core,t-removed,{},cap).bags;
        }
        if (model.empty()) continue;
        std::vector<Mask> labels;
        for (Mask row = g.all() ^ high; row;) labels.push_back(bit(pop(row)));
        model = lift_bags(std::move(model), labels);
        while (high) model.push_back(bit(pop(high)));
        if (valid_minor(g,model)) return model;
    }
    return {};
}

inline void resolve(const std::string& path, const std::string& prefix, int t, int seconds) {
    require(t >= 5 && t <= 7 && seconds > 0, "invalid resolve parameters");
    std::ifstream in(path);
    require(bool(in), "cannot open candidate graph");
    Graph g = read_graph(in);
    auto end = Clock::now() + std::chrono::seconds(seconds);
    Rng rng(0xbac712ULL);
    Bags bags = near_apex_minor(g,t,rng,end);
    const char* method = "near-apex-minor";
    if (bags.empty()) {
        // Test first contractions with few common neighbours.
        std::vector<std::tuple<int,int,int>> edges;
        for (int u = 0; u < g.n; ++u)
            for (Mask row = g.adj[u] & low(u); row;) {
                int v = pop(row);
                edges.emplace_back(size(g.adj[u] & g.adj[v]),v,u);
            }
        std::sort(edges.begin(),edges.end());
        int tried = 0;
        for (auto [codegree,u,v] : edges) {
            if (Clock::now() >= end || ++tried > 64) break;
            Graph h = contract_edge(g,u,v);
            auto found = contraction_minor(h,t,rng,1024);
            if (found.empty()) continue;
            std::vector<Mask> labels;
            for (int w = 0; w < g.n; ++w) if (w != v)
                labels.push_back(bit(w) | (w == u ? bit(v) : 0));
            bags = lift_bags(std::move(found),labels);
            method = "low-codegree-contraction";
            break;
        }
    }
    Verdict answer = Verdict::yes;
    if (bags.empty()) {
        auto result = minor_sat(g,t,{},end,0,false,{},prefix);
        bags = std::move(result.bags);
        answer = result.verdict;
        method = result.method;
    }
    if (answer == Verdict::yes) {
        require(valid_minor(g,bags), "invalid rechecked minor witness");
        std::ofstream out(prefix+".model");
        require(bool(out), "cannot write rechecked witness");
        write_graph(out,g);
        out << t;
        for (Mask bag : bags) out << ' ' << bag;
        out << '\n';
    }
    std::cout << path << " K" << t << '=' << static_cast<int>(answer) << " method=" << method;
    print_bags(std::cout,bags);
    std::cout << '\n';
}
