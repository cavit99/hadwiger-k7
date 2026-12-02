#include "graph.hpp"

#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#include <boost/graph/is_kuratowski_subgraph.hpp>

bool planar(const Graph& g, Mask keep) {
    int n = size(keep);
    if (n < 5) return true;
    if (g.edges(keep) > 3*n - 6) return false;
    using BoostGraph = boost::adjacency_list<boost::vecS, boost::vecS, boost::undirectedS>;
    BoostGraph b(n);
    std::array<int, 64> map{};
    int i = 0;
    for (Mask row = keep; row;) map[pop(row)] = i++;
    for (Mask row = keep; row;) {
        int u = pop(row);
        for (Mask candidates = g.adj[u] & row; candidates;)
            boost::add_edge(map[u], map[pop(candidates)], b);
    }
    return boost::boyer_myrvold_planarity_test(b);
}

std::optional<Mask> apex_set(const Graph& g, int count, bool transitive) {
    if (count <= 0 || g.n <= count)
        return planar(g, g.all()) ? std::optional<Mask>(0) :
               (g.n <= count ? std::optional<Mask>(g.all()) : std::nullopt);
    // A deletion set of size at most count can be extended to exactly count.
    int edges = g.edges();
    std::array<int, 64> order{};
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.begin() + g.n,
              [&](int a, int b) { return g.degree(a) > g.degree(b); });
    for (int i = 0; i < (transitive ? 1 : g.n); ++i) {
        int x = order[i];
        if (count == 1) {
            if (edges - g.degree(x) <= 3*(g.n-1) - 6 || g.n-1 < 5)
                if (planar(g, g.all() ^ bit(x))) return bit(x);
            continue;
        }
        for (int j = i+1; j < g.n; ++j) {
            int y = order[j];
            if (g.n-2 >= 5 && edges - g.degree(x) - g.degree(y) + g.edge(x,y) > 3*(g.n-2)-6)
                continue;
            if (planar(g, g.all() ^ (bit(x) | bit(y)))) return bit(x) | bit(y);
        }
    }
    return std::nullopt;
}

std::optional<std::vector<std::vector<int>>> planar_rotation(const Graph& g) {
    using BoostGraph = boost::adjacency_list<boost::vecS, boost::vecS, boost::undirectedS>;
    BoostGraph b(g.n);
    for (int v = 0; v < g.n; ++v)
        for (Mask row = g.adj[v] & low(v); row;) boost::add_edge(v, pop(row), b);
    std::vector<std::vector<BoostGraph::edge_descriptor>> embedding(g.n);
    if (!boost::boyer_myrvold_planarity_test(
            boost::boyer_myrvold_params::graph = b,
            boost::boyer_myrvold_params::embedding = embedding.data())) return {};
    std::vector<std::vector<int>> result(g.n);
    for (int v = 0; v < g.n; ++v)
        for (auto edge : embedding[v]) {
            int u = static_cast<int>(boost::source(edge,b));
            int w = static_cast<int>(boost::target(edge,b));
            result[v].push_back(v == u ? w : u);
        }
    return result;
}

std::vector<std::pair<int,int>> kuratowski_edges(const Graph& g, Mask keep) {
    using BoostGraph = boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS,
                                            boost::no_property,boost::property<boost::edge_index_t,int>>;
    using Edge = boost::graph_traits<BoostGraph>::edge_descriptor;
    std::vector<int> labels;
    std::array<int,64> compact{};
    for (Mask row = keep; row;) {
        int v = pop(row);
        compact[v] = static_cast<int>(labels.size());
        labels.push_back(v);
    }
    BoostGraph b(labels.size());
    int index = 0;
    for (int v : labels)
        for (Mask row = g.adj[v] & keep & low(v); row;) {
            auto [edge,inserted] = boost::add_edge(compact[pop(row)],compact[v],b);
            require(inserted,"cannot insert Kuratowski input edge");
            boost::put(boost::edge_index,b,edge,index++);
        }
    std::vector<Edge> obstruction;
    const bool is_planar = boost::boyer_myrvold_planarity_test(
        boost::boyer_myrvold_params::graph = b,
        boost::boyer_myrvold_params::kuratowski_subgraph = std::back_inserter(obstruction));
    require(!is_planar && boost::is_kuratowski_subgraph(b,obstruction.begin(),obstruction.end()),
            "no verifiable Kuratowski obstruction");
    std::vector<std::pair<int,int>> result;
    for (auto edge : obstruction)
        result.emplace_back(labels[boost::source(edge,b)],labels[boost::target(edge,b)]);
    return result;
}
