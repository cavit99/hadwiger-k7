#include "contraction.hpp"
#include "graph6.hpp"
#include "anneal.hpp"

#include <atomic>
#include <iostream>
#include <map>
#include <mutex>
#include <sstream>
#include <thread>

namespace {
using census::native_minor;
using census::target;
constexpr std::array<const char*, 7> outcomes{
    "degree", "density", "minor", "lowconn", "apex", "candidate", "unknown"
};

Clock::time_point deadline(int milliseconds) {
    return milliseconds ? Clock::now() + std::chrono::milliseconds(milliseconds) :
                          Clock::time_point::max();
}

void print_model(const Bags& bags) {
    for (Mask bag : bags) std::cout << ' ' << bag;
}

struct Job {
    std::string group, id, graph;
};

using Counts = std::array<std::array<std::uint64_t, 7>, 2>;

void scan(int threads, bool complement, int timeout_ms, bool transitive, bool shape_first) {
    std::mutex input_lock, output_lock;
    std::map<std::string, Counts> totals;
    std::atomic<bool> failed{false};
    auto work = [&] {
        try {
            std::map<std::string, Counts> local;
            std::uint64_t ordinal = 0;
            for (;;) {
                std::vector<Job> jobs;
                {
                    std::lock_guard lock(input_lock);
                    for (std::string line; jobs.size() < (complement ? 128 : 16) &&
                            !failed && std::getline(std::cin, line);) {
                        if (line.empty()) continue;
                        if (complement) jobs.push_back({"small", std::to_string(ordinal++), line});
                        else {
                            Job job;
                            std::istringstream row(line);
                            require(bool(row >> job.group >> job.id >> job.graph), "bad campaign record");
                            jobs.push_back(std::move(job));
                        }
                    }
                }
                if (jobs.empty()) break;
                for (const auto& job : jobs) {
                    Graph g = decode(job.graph);
                    if (complement) g = g.complement();
                    const int delta = g.min_degree();
                    int outcome = 0;
                    MinorResult result{Verdict::unknown, {}, ""};
                    if (delta >= target) {
                        const int edges = g.edges();
                        if (edges > 5*g.n-15) outcome = 1;
                        else if (shape_first && connectivity(g, target) < target) outcome = 3;
                        else if (shape_first && apex_set(g, 2)) outcome = 4;
                        else {
                            result = native_minor(g, complement ? 4000 : 0);
                            if (!complement && result.verdict == Verdict::unknown) {
                                Rng rng(7);
                                if (auto bags = contraction_minor(g, target, rng, 48); !bags.empty())
                                    result = {Verdict::yes, std::move(bags), "hunter-greedy"};
                            }
                            if (result.verdict == Verdict::yes) outcome = 2;
                            else if (!shape_first && connectivity(g, target) < target) outcome = 3;
                            else if (!shape_first && apex_set(g, 2, transitive)) outcome = 4;
                            else {
                                if (result.verdict == Verdict::unknown)
                                    result = minor_sat(g, target, {}, deadline(timeout_ms));
                                outcome = result.verdict == Verdict::yes ? 2 :
                                          (result.verdict == Verdict::no ? 5 : 6);
                            }
                        }
                    }
                    if (outcome == 2)
                        require(result.bags.size() == target && valid_minor(g, result.bags),
                                "invalid seven-bag certificate");
                    ++local[job.group][delta >= 8][outcome];
                    if (outcome >= 5 || (!complement && outcome == 2 && job.id.starts_with("cert_"))) {
                        std::lock_guard lock(output_lock);
                        std::cout << "RECORD " << job.group << ' ' << job.id << ' ' << job.graph << ' '
                                  << outcomes[outcome] << ' ' << delta;
                        print_model(result.bags);
                        std::cout << std::endl;
                    }
                }
            }
            std::lock_guard lock(output_lock);
            for (const auto& [group, counts] : local)
                for (int d = 0; d < 2; ++d)
                    for (unsigned i = 0; i < outcomes.size(); ++i) totals[group][d][i] += counts[d][i];
        } catch (const std::exception& error) {
            std::lock_guard lock(output_lock);
            std::cerr << error.what() << '\n';
            failed = true;
        }
    };

    std::vector<std::jthread> workers;
    for (int i = 0; i < threads; ++i) workers.emplace_back(work);
    workers.clear();
    require(!failed && std::cin.eof(), "campaign did not finish");
    for (const auto& [group, counts] : totals)
        for (int d = 0; d < 2; ++d) {
            std::cout << "TOTAL " << group << ' ' << (d ? "degree8+" : "degree<8");
            for (unsigned i = 0; i < outcomes.size(); ++i)
                std::cout << ' ' << outcomes[i] << '=' << counts[d][i];
            std::cout << '\n';
        }
}

void inspect(bool use_sat, int timeout_ms) {
    for (std::string name, word; std::cin >> name >> word;) {
        Graph g = decode(word);
        require(g.n >= 2, "inspection requires at least two vertices");
        std::string pairs;
        for (int v = 1; v < g.n; ++v)
            for (int u = 0; u < v; ++u)
                pairs += planar(g, g.all() & ~(bit(u) | bit(v))) ? '1' : '0';
        auto result = use_sat ?
            minor_sat(g, target, {}, deadline(timeout_ms)) :
            native_minor(g, 2'000'000);
        if (result.verdict == Verdict::unknown && !use_sat && pairs.find('1') != std::string::npos)
            result = {Verdict::no, {}, "two-apex-bound"};
        if (result.verdict == Verdict::yes)
            require(result.bags.size() == target && valid_minor(g, result.bags), "invalid inspected minor");
        std::cout << name << ' ' << connectivity(g) << ' ' << pairs << ' '
                  << static_cast<int>(result.verdict) << ' ' << result.method;
        print_model(result.bags);
        std::cout << std::endl;
    }
    require(std::cin.eof(), "invalid inspection input");
}
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const std::string mode = argc > 1 ? argv[1] : "";
    if ((mode == "scan" || mode == "shape" || mode == "cyclic" || mode == "complements") && argc == 4) {
        const int threads = std::stoi(argv[2]), timeout_ms = std::stoi(argv[3]);
        require(threads > 0 && timeout_ms >= 0, "invalid thread count or timeout");
        scan(threads, mode == "complements", timeout_ms, mode == "cyclic", mode == "shape");
    } else if (mode == "anneal" && argc == 4) {
        anneal(std::stoi(argv[2]), std::stoi(argv[3]));
    } else if ((mode == "inspect" || mode == "sat") && argc == 3) {
        const int timeout_ms = std::stoi(argv[2]);
        require(timeout_ms >= 0, "invalid timeout");
        inspect(mode == "sat", timeout_ms);
    } else {
        throw std::runtime_error("usage: census {scan|shape|cyclic|complements} THREADS SAT_MS | anneal THREADS STEPS | {inspect|sat} SAT_MS");
    }
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
