#pragma once

#include "../hc7_hunter/graph.hpp"
#include <string>

inline Graph decode(const std::string& word) {
    require(!word.empty() && word.front() >= '?' && word.front() <= '}', "unsupported graph6 order");
    int n = word.front() - '?';
    require(word.size() == static_cast<unsigned>(1 + (n * (n - 1) / 2 + 5) / 6), "bad graph6 length");
    require(std::all_of(word.begin() + 1, word.end(),
                        [](char value) { return value >= '?' && value <= '~'; }),
            "bad graph6 payload");
    Graph graph(n);
    int index = 0;
    for (int v = 1; v < n; ++v)
        for (int u = 0; u < v; ++u, ++index)
            if ((word[1 + index / 6] - '?') & (1 << (5 - index % 6)))
                graph.add(u, v);
    return graph;
}

inline std::string encode(const Graph& g) {
    require(g.n <= 62, "unsupported graph6 order");
    std::string word(1, static_cast<char>('?' + g.n));
    int payload = 0, bits = 0;
    for (int v = 1; v < g.n; ++v) {
        for (int u = 0; u < v; ++u) {
            payload = (payload << 1) | g.edge(u, v);
            if (++bits != 6) continue;
            word += static_cast<char>('?' + payload);
            payload = bits = 0;
        }
    }
    if (bits) word += static_cast<char>('?' + (payload << (6 - bits)));
    return word;
}
