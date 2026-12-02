#pragma once

#include "wave2_replay.hpp"

// Break a contact in a particular K7 model by deleting at most two
// apex--base edges. Leave models that already live entirely in the lift.
inline bool break_apex_contact(Graph& g, int base_order, const Bags& bags) {
    const Mask apices = g.all() & ~low(base_order);
    std::vector<std::pair<int,int>> best;
    for (std::size_t i = 0; i < bags.size(); ++i)
        for (std::size_t j = 0; j < i; ++j) {
            std::vector<std::pair<int,int>> contacts;
            bool base_contact = false;
            for (Mask left = bags[i]; left && !base_contact;) {
                const int v = pop(left);
                for (Mask right = g.adj[v] & bags[j]; right;) {
                    const int w = pop(right);
                    if (!!(apices & bit(v)) == !!(apices & bit(w))) {
                        base_contact = true;
                        break;
                    }
                    contacts.emplace_back(v,w);
                }
            }
            if (base_contact || contacts.empty() || contacts.size() > 2) continue;
            if (std::any_of(contacts.begin(),contacts.end(),[&](auto edge) {
                    int v = std::min(edge.first,edge.second);
                    return g.degree(v) < 7+static_cast<int>(contacts.size());
                })) continue;
            if (best.empty() || contacts.size() < best.size()) best = std::move(contacts);
        }
    for (auto [u,v] : best) g.erase(u,v);
    if (!best.empty()) require(!valid_minor(g,bags),"omissions left the selected minor model intact");
    return !best.empty();
}

inline Graph metacirculant(int rows, int width, int multiplier, int twist, int chords) {
    Graph g(rows*width);
    for (int a = 0, scale = 1; a < rows; ++a, scale = scale*multiplier%width) {
        const int next = (a+1)%rows, offset = a+1 == rows ? twist : 0;
        for (int b = 0; b < width; ++b) {
            int u = a*width+b;
            for (int d = 1; d <= chords; ++d) g.add(u,a*width+(b+d*scale)%width);
            g.add(u,next*width+(b+offset)%width);
            g.add(u,next*width+(b+offset+scale)%width);
        }
    }
    // Translation within the layers and (a,b)->(a+1,multiplier*b),
    // with the twist at wraparound, are transitive automorphisms.
    require(g.min_degree() == g.max_degree(),"metacirculant degree mismatch");
    return g;
}

inline void wave2_focus(Run& run, bool voltages) {
    ScreenCount total;
    std::array<std::uint64_t,3> broken{};
    std::vector<Graph> sweep;
    if (!voltages) {
        std::set<std::vector<Mask>> seen;
        auto add = [&](Graph g) {
            if (seen.emplace(g.adj.begin(),g.adj.begin()+g.n).second) sweep.push_back(std::move(g));
        };
        for (int rows = 2; rows <= 6; ++rows)
            for (int width = (14+rows-1)/rows; width <= 64/rows; ++width)
                for (int a = 1; a < width; ++a) {
                    int power = 1;
                    for (int i = 0; i < rows; ++i) power = power*a%width;
                    if (power != 1) continue;
                    for (int twist = 0; twist < width; ++twist) if ((a-1)*twist%width == 0)
                        for (int d = 1; d <= std::min(3,width-1); ++d) {
                            auto g = metacirculant(rows,width,a,twist,d);
                            add(g);
                            add(g.complement());
                        }
                }
    }
    std::atomic<std::size_t> next{0};
    auto groups = voltage_groups();
    run.parallel(run.threads,[&](std::size_t worker) {
        Rng rng(0xfa2caf + worker);
        auto records = wave2_samples(run,worker);
        ScreenCount count;
        std::array<std::uint64_t,3> changed{};
        for (std::uint64_t i = 0; Clock::now() < run.end; ++i) {
            const auto label = std::to_string(worker)+"_"+std::to_string(i);
            if (!voltages) {
                auto index = next.fetch_add(1,std::memory_order_relaxed);
                if (index >= sweep.size()) break;
                screen_graph(run,count,sweep[index],rng,records,"BM_"+label,true);
                continue;
            }
            auto base = lift_base((i+worker)%lift_base_names.size(),rng);
            int h = rng.at(static_cast<int>(groups.size()));
            while (base.n*groups[h].n > 63) h = rng.at(static_cast<int>(groups.size()));
            auto lifted = random_lift(base,groups[h],rng);
            if (!direct_shape(lifted) || lifted.min_degree() < 6) continue;
            for (int a = 1; a <= 2 && lifted.n+a <= 64; ++a) {
                auto g = partial_cone(lifted,a,rng);
                bool useful = false;
                for (int j = 0; j < 3; ++j) {
                    auto model = contraction_minor(g,7,rng,3);
                    if (model.empty() || !break_apex_contact(g,lifted.n,model)) break;
                    useful = true;
                }
                if (!useful) continue;
                ++changed[a];
                screen_graph(run,count,g,rng,records,"AO_"+label+"_"+std::to_string(a));
            }
        }
        require(bool(records),"writing focused samples failed");
        std::lock_guard lock(run.output);
        total += count;
        for (int a = 1; a <= 2; ++a) broken[a] += changed[a];
    });
    if (voltages) std::cout << "2A_OMISSIONS_TARGETED one_apex=" << broken[1]
                            << " two_apex=" << broken[2] << '\n';
    else require(sweep.size() == total.graphs,"metacirculant sweep reached its deadline");
    screen_summary(voltages ? "2A_OMISSIONS" : "2B_METACIRCULANT",total);
}
