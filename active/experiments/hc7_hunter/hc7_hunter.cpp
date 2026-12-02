#include "surface.hpp"
#include "inspection.hpp"
#include "wave2_focus.hpp"

void group_selftest() {
    for (auto [family,n,a] : {std::tuple{Family::cyclic,14,1},
                             std::tuple{Family::product,16,4},
                             std::tuple{Family::dihedral,16,1}}) {
        Group group(family,n,a);
        for (int d = 0; d <= 8; ++d) {
            std::uint64_t weighted = 0, direct = 0;
            choose_masks(group.singles,d,[&](Mask) { ++direct; });
            for (auto choice : singleton_choices(group,d)) {
                weighted += choice.weight;
                Graph g = group.graph(choice.set, choice.reflected);
                require(g.adj[0] == choice.set, "Cayley identity row");
                for (int v = 0; v < g.n; ++v) {
                    require(g.degree(v) == d && !g.edge(v,v), "Cayley valency");
                    for (int u = 0; u < v; ++u) require(g.edge(u,v) == g.edge(v,u), "Cayley reciprocity");
                }
            }
            require(weighted == direct, "Cayley orbit multiplicity");
        }
    }
    require(!connectivity(Graph(4)), "isolated graph connectivity");
    std::cout << "CAYLEY SELFTEST PASS\n";
}

int main(int argc, char** argv) try {
    if (argc == 4 && std::string_view(argv[1]) == "--2-resolve-lock")
        return resolve_lock(argv[2],std::stoi(argv[3]));
    if (argc == 3 && std::string_view(argv[1]) == "--2-proof-selftest") {
        proof_selftest(argv[2]);
        return 0;
    }
    if (argc == 6 && std::string_view(argv[1]) == "--2-replay") {
        Run run(argv[3],std::stoi(argv[4]),std::stoi(argv[5]));
        replay_wave2(run,argv[2]);
        return 0;
    }
    if (argc == 6 && std::string_view(argv[1]) == "--resolve") {
        resolve(argv[2],argv[3],std::stoi(argv[4]),std::stoi(argv[5]));
        return 0;
    }

    if (argc == 4 && std::string_view(argv[1]) == "--certificates") {
        fixture_certificates(fixtures(argv[2]),argv[3]);
        return 0;
    }
    if (argc == 4 && std::string_view(argv[1]) == "--inspect") {
        std::cout << std::unitbuf;
        inspect(argv[2],std::stoi(argv[3]));
        return 0;
    }
    if ((argc == 2 || argc == 3) && std::string_view(argv[1]) == "--selftest") {
        group_selftest();
        surface_test();
        const auto defaults = std::filesystem::path(argv[0]).parent_path() / "src/fixtures.txt";
        const auto graphs = fixtures(argc == 3 ? argv[2] : defaults.string());
        selftest(graphs);
        wave2_selftest(graphs);
        return 0;
    }
    if (argc == 6) {
        std::cout << std::unitbuf;
        auto graphs = fixtures(argv[2]);
        int seconds = std::stoi(argv[4]);
        Run run(argv[3], seconds, std::stoi(argv[5]));
        std::string_view mode(argv[1]);
        if (mode == "--2a-omissions") { wave2_focus(run,true); return 0; }
        if (mode == "--2b-metacirculant") { wave2_focus(run,false); return 0; }
        if (mode == "--2a") { wave2_lifts(run); return 0; }
        if (mode == "--2b") { wave2_cayley(run); return 0; }
        if (mode == "--2c") { wave2_surface(run); return 0; }
        if (mode == "--2d-small") { wave2_rooted_small(graphs,run); return 0; }
        if (mode == "--2d") { wave2_rooted(graphs,run); return 0; }
        if (mode == "--2e") { wave2_lock(run); return 0; }
        if (mode == "--1c") {
            campaign_c(graphs, run);
            return 0;
        }
        if (mode == "--1a-surface") {
            campaign_surface(run,run.end);
            return 0;
        }
        if (mode == "--1a-minor-free") {
            local_minor_free(run);
            return 0;
        }
        if (mode == "--1a-sweep") {
            sweep(run,{Hunt::hadwiger},run.end,true);
            return 0;
        }
        if (mode == "--1a") {
            auto start = Clock::now();
            auto phase = [&](int percent) { return start + std::chrono::seconds(seconds*percent/100); };
            sweep(run,{Hunt::hadwiger},phase(42));
            campaign_surface(run,phase(57));
            local(run,graphs,Hunt::hadwiger,run.end);
            return 0;
        }
        if (mode == "--1b") {
            auto start = Clock::now();
            auto phase = [&](int percent) { return start + std::chrono::seconds(seconds*percent/100); };
            sweep(run,{Hunt::jorgensen,Hunt::two_apex},phase(35));
            local(run,graphs,Hunt::jorgensen,phase(57));
            local(run,graphs,Hunt::two_apex,phase(78));
            local(run,graphs,Hunt::two_apex,run.end,true);
            return 0;
        }
    }
    std::cerr << "usage: hc7_hunter --selftest [FIXTURES] | (--2a|--2b|--2a-omissions|--2b-metacirculant|--2c|--2d|--2d-small|--2e|--1c|--1b|--1a|--1a-sweep|--1a-minor-free|--1a-surface) FIXTURES OUT SECONDS THREADS | --2-replay PENDING_DIR OUT SECONDS THREADS | --2-resolve-lock PENDING SECONDS | --2-proof-selftest OUT | --certificates FIXTURES OUT | --inspect GRAPH SECONDS | --resolve GRAPH PREFIX T SECONDS\n";
    return 2;
} catch (const std::exception& e) {
    std::cerr << "hc7_hunter: " << e.what() << '\n';
    return 1;
}
