#include "contraction.hpp"
#include <cstdio>

extern "C" {
#define bit nauty_bit

#include "nauty.h"
#undef bit

}

static_assert(WORDSIZE == 32);

namespace {
std::array<std::uint64_t, 64> visited{}, rejected{};
}

extern "C" int census_prune(graph* rows, int n, int maxn) {
    ++visited[n];
    if (n < 7) return 0;
    Graph g(n);
    for (int v = 0; v < n; ++v) {
        // Nauty's single-word rows number vertices from the most-significant bit.
        Mask complement_row = __builtin_bitreverse32(rows[v]);
        g.adj[v] = g.all() & ~(complement_row | bit(v));
    }

    // Middle levels offer the best return from also branching on failed
    // greedy contractions. Every rejection still needs a checked model.
    const std::uint64_t budget = n <= maxn - 2 ? 48 : 0;
    const auto result = census::native_minor(g, budget);
    if (result.verdict != Verdict::yes) return 0;
    require(result.bags.size() == 7 && valid_minor(g, result.bags), "invalid pruning certificate");
    ++rejected[n];
    return 1;
}

extern "C" void census_summary(nauty_counter, double) {
    for (unsigned n = 1; n < visited.size(); ++n)
        if (visited[n])
            std::fprintf(stderr, "PRUNE order=%u visited=%llu rejected=%llu\n", n,
                         static_cast<unsigned long long>(visited[n]),
                         static_cast<unsigned long long>(rejected[n]));
}
