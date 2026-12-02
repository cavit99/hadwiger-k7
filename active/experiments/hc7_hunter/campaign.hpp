#pragma once

#include "selftest.hpp"

#include <atomic>
#include <filesystem>
#include <mutex>
#include <set>
#include <thread>

struct Run {
    std::filesystem::path dir;
    Clock::time_point end;
    int threads;
    std::mutex output;
    Run(const std::string& folder, int seconds, int workers)
        : dir(folder), end(Clock::now() + std::chrono::seconds(seconds)), threads(workers) {
        require(seconds > 0 && workers >= 1 && workers <= 16, "invalid runtime or workers");
        require(!std::filesystem::exists(dir), "campaign output directory already exists");
        std::filesystem::create_directories(dir);
    }
    template<class F> void parallel(std::size_t jobs, F run) {
        std::atomic<std::size_t> cursor{0};
        std::atomic<bool> stop{false};
        std::exception_ptr error;
        std::vector<std::jthread> workers;
        for (int w = 0; w < threads; ++w) workers.emplace_back([&] {
            try {
                while (!stop && Clock::now() < end) {
                    auto index = cursor.fetch_add(1, std::memory_order_relaxed);
                    if (index >= jobs) return;
                    run(index);
                }
            } catch (...) {
                std::lock_guard lock(output);
                if (!error) error = std::current_exception();
                stop = true;
            }
        });
        workers.clear();
        if (error) std::rethrow_exception(error);
    }
};

inline void cycle(Graph& g, const std::vector<int>& ring) {
    for (std::size_t i = 0; i < ring.size(); ++i) g.add(ring[i], ring[(i+1) % ring.size()]);
}

// A sphere triangulation with two pentagonal caps and m annular rings.
inline Graph rings(int m) {
    Graph g(5*m + 2);
    for (int j = 0; j < m; ++j) {
        int start = 1 + 5*j;
        for (int i = 0; i < 5; ++i) {
            int u = start+i, v = start+(i+1)%5;
            g.add(u, v);
            if (j+1 < m) { g.add(u, u+5); g.add(u, v+5); }
            if (!j) g.add(0,u);
            if (j+1 == m) g.add(g.n-1,u);
        }
    }
    return g;
}

inline Graph append(const Graph& g, int count) {
    Graph bigger(g.n+count);
    bigger.adj = g.adj;
    return bigger;
}

inline Graph contract_edge(const Graph& graph, int x, int y) {
    Graph g = graph;
    for (Mask scan = g.adj[y] & ~bit(x); scan;) g.add(x, pop(scan));
    return g.induced(g.all() & ~bit(y));
}

inline std::optional<std::pair<int,int>> sparse_edge(const Graph& g, Rng& rng,
                                                    Clock::time_point end) {
    std::vector<std::pair<int,int>> edges;
    for (int x = 0; x < g.n; ++x)
        for (Mask scan = g.adj[x] & low(x); scan;) {
            int y = pop(scan);
            if (std::min(g.degree(x),g.degree(y)) <= 9 && size(g.adj[x] & g.adj[y]) <= 4)
                edges.emplace_back(x,y);
        }
    std::size_t remaining = edges.size();
    while (remaining && Clock::now() < end) {
        auto i = rng.at(static_cast<int>(remaining));
        auto [x,y] = edges[i];
        edges[i] = edges[--remaining];
        auto core = g.induced(g.all() & ~(bit(x) | bit(y)));
        Colours word{};
        if (colourable(core, 5, word, end) == Verdict::no &&
            colourable(core, 6, word, end) == Verdict::yes)
            return g.degree(x) <= g.degree(y) ? std::pair{x,y} : std::pair{y,x};
    }
    return {};
}

inline Graph lock_family(const Graph& fixed, std::size_t index, Rng& rng) {
    if (index % 2 == 0) {
        Graph g = fixed.induced(low(34));
        g = append(g, 2);
        g.add(34,35);
        for (int v = 0; v < 34; ++v) {
            g.add(34,v);
            g.add(35,v);
        }
        // Vary omissions on planar vertices of degree at least six.
        for (int apex : {34,35}) {
            for (int i = 0, tries = 0; i < 5 && tries++ < 24;) {
                int v = rng.at(34);
                if (g.edge(apex,v) && g.degree(v) > 7) {
                    g.erase(apex,v);
                    ++i;
                }
            }
        }
        return g;
    }
    Graph base = rings(3 + rng.at(4));
    // A flip whose two opposite vertices are nonadjacent keeps this family
    // planar, checked again before eligibility in case a 3-cycle is separating.
    for (int tries = 0, changes = 0; tries < 50 && changes < 8; ++tries) {
        int a = rng.at(base.n);
        Mask candidates = base.adj[a];
        if (!candidates || base.degree(a) <= 5) continue;
        int step = rng.at(size(candidates));
        while (step--) pop(candidates);
        int b = first(candidates);
        if (base.degree(b) <= 5) continue;
        Mask common = base.adj[a] & base.adj[b];
        if (size(common) != 2) continue;
        int c = pop(common), d = pop(common);
        if (base.edge(c,d)) continue;
        base.erase(a,b);
        base.add(c,d);
        if (planar(base, base.all())) ++changes;
        else { base.erase(c,d); base.add(a,b); }
    }
    Graph g = append(base,2);
    g.add(base.n, base.n+1);
    for (int v = 0; v < base.n; ++v) {
        g.add(base.n, v);
        g.add(base.n+1, v);
    }
    for (int i = 0; i < 7; ++i) {
        int v = rng.at(base.n), a = base.n + rng.at(2);
        if (g.degree(v) > 7) g.erase(a,v);
    }
    return g;
}

inline void campaign_c(const Fixtures& graphs, Run& run) {
    auto& fixture = graphs.at("fixed_edge_36");
    std::cout << std::unitbuf;
    auto analyse = [&](const Graph& g, int x, int y, const std::string& id) {
        require(g.degree(x) <= 9 && size(g.adj[x] & g.adj[y]) <= 4, "ineligible edge");
        Colours words{};
        require(colourable(contract_edge(g,x,y), 6, words, run.end) == Verdict::yes,
                "quotient colourability failed");
        auto [lock, ms] = timed([&] { return all_class_lock(g,x,y,run.end); });
        std::lock_guard guard(run.output);
        if (lock.locked == Verdict::yes) {
            auto prefix = (run.dir / ("lock_" + id)).string();
            const auto rebuilt = all_class_lock(g, x, y, Clock::time_point::max(), prefix);
            require(rebuilt.locked == Verdict::yes, "lock did not reproduce with LRAT");
            std::ofstream hit(prefix + ".graph");
            write_graph(hit, g);
            hit << x << ' ' << y << '\n';
        }
        std::cout << "1C " << id << " n=" << g.n << " m=" << g.edges()
                  << " endpoints=" << x << ',' << y << " lock=" << static_cast<int>(lock.locked)
                  << " ms=" << ms;
        if (lock.locked == Verdict::no) std::cout << " colouring=" << colour_word(lock.colours,g.n);
        std::cout << '\n';
        if (id != "fixed_edge_36") {
            std::ofstream assessed(run.dir/"tested.txt", std::ios::app);
            assessed << id << ' ' << x << ' ' << y << ' ' << static_cast<int>(lock.locked) << '\n';
            write_graph(assessed, g);
            if (lock.locked == Verdict::no) assessed << colour_word(lock.colours,g.n) << '\n';
        }
        return lock.locked;
    };
    auto fixed = analyse(fixture, 3, 20, "fixed_edge_36");
    std::mutex seen_mutex;
    std::set<std::vector<Mask>> seen;
    seen.emplace(fixture.adj.begin(), fixture.adj.begin()+fixture.n);
    std::array<std::atomic<int>, 2> screened{}, eligible{}, locked{}, unlocked{}, unknown{};
    run.parallel(768, [&](std::size_t id) {
        auto family = id % 2;
        Rng rng(0x713eedULL + id);
        Graph g = lock_family(fixture, id, rng);
        ++screened[family];
        if (!apex_set(g,2) || connectivity(g,7) != 7) return;
        auto edge = sparse_edge(g,rng,run.end);
        if (!edge) return;
        {
            std::lock_guard guard(seen_mutex);
            if (!seen.emplace(g.adj.begin(),g.adj.begin()+g.n).second) return;
        }
        ++eligible[family];
        auto outcome = analyse(g, edge->first, edge->second, std::to_string(id));
        if (outcome == Verdict::yes) ++locked[family];
        if (outcome == Verdict::no) ++unlocked[family];
        if (outcome == Verdict::unknown) ++unknown[family];
    });
    for (int f = 0; f < 2; ++f)
        std::cout << "1C_SUMMARY family=" << (f ? "pentagonal_rings" : "fixed_plane")
                  << " screened=" << screened[f] << " eligible=" << eligible[f] << " locked=" << locked[f]
                  << " unlocked=" << unlocked[f] << " unknown=" << unknown[f] << '\n';
    std::cout << "1C_FIXED lock=" << static_cast<int>(fixed) << '\n';
    require(eligible[0] + eligible[1] >= 200, "fewer than 200 eligible generated graphs were reached");
}
