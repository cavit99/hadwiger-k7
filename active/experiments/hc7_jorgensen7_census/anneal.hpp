#pragma once

#include "contraction.hpp"
#include "graph6.hpp"

#include <atomic>
#include <cmath>
#include <iostream>
#include <mutex>
#include <map>

#include <set>
#include <thread>

namespace {
struct Seed {
    std::string group, label, word;
    int degree, left;
};

bool legal_edge(int a, int b, int left) {
    if (a == b) return false;
    if (!left) return true;
    if (a > b) std::swap(a, b);
    return a < 7 || a >= 7 + left || b < 7 + left;
}

bool proposal(Graph& graph, const Seed& seed, Rng& rng) {
    for (int trial = 0; trial < 28; ++trial) {
        int a = rng.at(graph.n), c = rng.at(graph.n);
        Mask neighbours = graph.adj[a];
        if (!neighbours) continue;
        int skip = rng.at(size(neighbours));
        while (skip--) pop(neighbours);
        int b = first(neighbours);
        if (trial % 2 == 0) {
            if (!graph.adj[c]) continue;
            int offset = rng.at(graph.degree(c));
            Mask row = graph.adj[c];
            while (offset--) pop(row);
            int d = first(row);
            if (a == d || b == c || !legal_edge(a, c, seed.left) ||
                !legal_edge(b, d, seed.left) || graph.edge(a, c) || graph.edge(b, d)) continue;
            graph.erase(a, b);
            graph.erase(c, d);
            graph.add(a, c);
            graph.add(b, d);
        } else {
            if (graph.degree(b) <= seed.degree || !legal_edge(a, c, seed.left) ||
                graph.edge(a, c)) continue;
            graph.erase(a, b);
            graph.add(a, c);
        }
        return true;
    }
    return false;
}

int witness_score(const Graph& graph) {
    int witnesses = 0;
    for (int i = 0; i < 3; ++i)
        witnesses += !census::greedy(census::Quotient(graph), i).empty();
    for (int i = 0; i < 8; ++i) {
        Rng rng(402983ULL + 4051 * i);
        witnesses += !contraction_minor(graph, 7, rng, 1).empty();
    }
    return witnesses;
}

void anneal(int threads, int steps) {
    require(threads > 0 && steps > 0, "positive annealing parameters required");
    std::vector<Seed> seeds;
    for (Seed s; std::cin >> s.group >> s.label >> s.degree >> s.left >> s.word;)
        seeds.push_back(std::move(s));
    require(std::cin.eof() && !seeds.empty(), "bad or empty annealing seed list");
    std::atomic<std::size_t> head{0};
    std::mutex output;
    struct Statistics {
        std::uint64_t starts = 0, proposed = 0, accepted = 0, sent = 0, zero = 0;
    };
    std::map<std::string, Statistics> totals;
    auto run = [&] {
        while (true) {
            size_t index = head++;
            if (index >= seeds.size()) break;
            const Seed& seed = seeds[index];
            Graph current = decode(seed.word);
            require(current.min_degree() >= seed.degree && current.edges() <= 5*current.n-15,
                    "bad annealing seed");
            for (int a = 0; a < current.n; ++a)
                for (Mask row = current.adj[a] & low(a); row;)
                    require(legal_edge(a, pop(row), seed.left), "seed crosses its prescribed cut");
            Rng rng(0x5ea292ULL + index);
            Statistics stats;
            stats.starts = 1;
            int score = witness_score(current), best_score = 12;
            std::set<std::string> emitted;
            auto send = [&](const Graph& graph, int step, int hits) {
                if (hits > best_score && step % 64 != 0) return;
                auto encoded = encode(graph);
                if (!emitted.insert(encoded).second) return;
                best_score = std::min(best_score, hits);
                ++stats.sent;
                stats.zero += hits == 0;
                std::lock_guard lock(output);
                std::cout << "anneal_" << seed.group << ' ' << seed.label << '_' << step << ' '
                          << encoded << '\n';
            };
            send(current, 0, score);
            for (int step = 1; step <= steps; ++step) {
                Graph next = current;
                if (!proposal(next, seed, rng)) continue;
                require(next.min_degree() >= seed.degree && next.edges() == current.edges(),
                        "annealing proposal violated degree or size constraint");
                ++stats.proposed;
                const int hits = witness_score(next);
                if (hits < best_score || step % 64 == 0 || hits == 0) send(next, step, hits);
                const double temperature = 0.15 + 2.3 * (1.0 - double(step - 1) / steps);
                if (hits <= score || rng.unit() < std::exp((score - hits) / temperature)) {
                    current = next;
                    score = hits;
                    ++stats.accepted;
                }
            }
            std::lock_guard lock(output);
            auto& total = totals[seed.group];
            total.starts += stats.starts;
            total.proposed += stats.proposed;
            total.accepted += stats.accepted;
            total.sent += stats.sent;
            total.zero += stats.zero;
        }
    };
    std::vector<std::jthread> workers;
    for (int i = 0; i < threads; ++i) workers.emplace_back(run);
    workers.clear();
    for (const auto& [group, total] : totals)
        std::cerr << "ANNEAL " << group << " starts=" << total.starts << " proposals=" << total.proposed
                  << " accepted=" << total.accepted << " emitted=" << total.sent
                  << " zero_hits=" << total.zero << '\n';
}
} // namespace
