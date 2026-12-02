#pragma once

#include "wave2_rooted.hpp"

inline int resolve_lock(const std::filesystem::path& pending, int seconds) {
    std::ifstream in(pending);
    const auto g = read_graph(in);
    int x, y;
    require(bool(in >> x >> y), "missing lock edge");
    auto word_path = pending;
    word_path.replace_extension(".resolved");
    const auto end = Clock::now()+std::chrono::seconds(seconds);
    const auto result = all_class_lock(g,x,y,end);
    if (result.locked == Verdict::no) {
        std::ofstream out(word_path);
        require(bool(out),"opening replayed lock witness");
        out << colour_word(result.colours,g.n) << '\n';
    } else if (result.locked == Verdict::yes) {
        auto prefix = pending.parent_path()/("locked_"+pending.stem().string()+"_"+
                      std::to_string(x)+"_"+std::to_string(y));
        write_lock_proof(g,x,y,prefix.string());
        std::ofstream out(word_path);
        require(bool(out),"opening replayed lock marker");
        out << "locked\n";
    }
    std::cout << pending.filename() << " lock=" << static_cast<int>(result.locked) << '\n';
    return result.locked == Verdict::unknown ? 1 : 0;
}

inline void replay_wave2(Run& run, const std::filesystem::path& from) {
    std::vector<std::filesystem::path> pending;
    for (const auto& file : std::filesystem::directory_iterator(from))
        if (file.path().filename().string().starts_with("pending_")) pending.push_back(file.path());
    std::sort(pending.begin(),pending.end());
    std::atomic<unsigned> completed{0};
    run.parallel(pending.size(),[&](std::size_t i) {
        const auto& path = pending[i];
        const auto name = path.stem().string();
        std::ifstream in(path);
        const auto g = read_graph(in);
        const bool rooted = name.starts_with("pending_D_");
        int original_six = -1, original7 = -1, original6 = -1;
        bool kt = rooted, j = false;
        if (!rooted) {
            require(bool(in >> original_six >> kt >> j),"missing unfinished predicates");
            in >> original7 >> original6;
        }
        const auto end = std::min(run.end,Clock::now()+std::chrono::seconds(25));
        Rng rng(0x2e5eed+i);
        Colours word{};
        int six = original_six;
        if (original_six == 0)
            six = static_cast<int>(colourable(g,6,word,end,true));
        const bool replay7 = (kt || six == 20) &&
                             (original7 != 10 || (original_six == 0 && six == 20));
        const bool replay6 = j && original6 != 10;
        std::array<int,2> values{original7,original6};
        std::ofstream samples(run.dir/("models_"+name+".txt"));
        for (int t : {7,6}) if (t == 7 ? replay7 : replay6) {
            auto result = minor(g,t,rng,1024,end,0,{},false);
            values[7-t] = static_cast<int>(result.verdict);
            if (result.verdict == Verdict::yes) write_model(samples,name,g,t,result.bags);
            else if (result.verdict == Verdict::no) {
                if (t == 6) wave2_hit(run,g,2,name);
                else {
                    if (six == 20) wave2_hit(run,g,0,name);
                    if (kt) wave2_hit(run,g,1,name);
                }
            }
        }
        if (!rooted && original_six == 0 && six == 10) {
            std::ofstream colour(run.dir/("colour_"+name+".txt"));
            write_graph(colour,g);
            colour << colour_word(word,g.n) << '\n';
        }
        std::lock_guard lock(run.output);
        std::cout << "2_REPLAY " << name << " six=" << original_six << ':' << six
                  << " KT=" << kt << " J=" << j << " K7=" << values[0] << " K6=" << values[1] << '\n';
        ++completed;
    });
    std::cout << "2_REPLAY_TOTAL pending=" << pending.size() << " replayed=" << completed << '\n';
}

inline void proof_selftest(const std::filesystem::path& dir) {
    std::filesystem::create_directories(dir);
    const auto full = complete(7);
    const auto minus = multipartite(8,2);
    std::ofstream a(dir/"clique.graph"), b(dir/"multipartite.graph");
    write_graph(a,full);
    write_graph(b,minus);
    const auto end = Clock::time_point::max();
    Colours word{};
    require(colourable(full,6,word,end,true,(dir/"colour").string()) == Verdict::no,
            "proof test did not exclude six colours");
    require(minor_sat(minus,7,{},end,0,false,{},(dir/"minor").string()).verdict == Verdict::no,
            "proof test did not exclude K7");
    require(all_class_lock(full,0,1,end,(dir/"lock").string()).locked == Verdict::yes,
            "proof test did not certify the lock");
    auto nonplanar = kuratowski_edges(minus,minus.all());
    std::ofstream witness(dir/"kuratowski.txt");
    for (auto [x,y] : nonplanar) witness << x << ' ' << y << '\n';
}
