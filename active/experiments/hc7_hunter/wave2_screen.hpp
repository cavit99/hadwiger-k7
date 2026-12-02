#pragma once

#include "wave2_lock.hpp"

inline constexpr std::array wave2_targets{"HC7","KT","J"};

struct ScreenCount {
    std::uint64_t graphs{}, shape{}, colour_sat{}, colour_no{}, colour_unknown{};
    std::array<std::uint64_t,3> qualified{}, yes{}, no{}, unknown{};
    ScreenCount& operator+=(const ScreenCount& other) {
        graphs += other.graphs; shape += other.shape; colour_sat += other.colour_sat;
        colour_no += other.colour_no; colour_unknown += other.colour_unknown;
        for (int i = 0; i < 3; ++i) {
            qualified[i] += other.qualified[i]; yes[i] += other.yes[i];
            no[i] += other.no[i]; unknown[i] += other.unknown[i];
        }
        return *this;
    }
};

inline void screen_summary(const std::string& label, const ScreenCount& count) {
    std::cout << label << " graphs=" << count.graphs << " shape=" << count.shape
              << " colour_sat=" << count.colour_sat << " colour_no=" << count.colour_no
              << " colour_unknown=" << count.colour_unknown;
    for (int i = 0; i < 3; ++i)
        std::cout << ' ' << wave2_targets[i] << '=' << count.qualified[i] << ':'
                  << count.yes[i] << ':' << count.no[i] << ':' << count.unknown[i];
    std::cout << '\n';
}

inline std::optional<Mask> wave2_apices(const Graph& g, int count, bool transitive) {
    int a = 0, b = 0;
    for (int v = 0; v < g.n; ++v) {
        int d = g.degree(v);
        if (d > a) { b = a; a = d; }
        else b = std::max(b,d);
    }
    if (g.n-count >= 5 && g.edges()-a-(count == 2 ? b : 0) > 3*(g.n-count)-6)
        return std::nullopt;
    return apex_set(g,count,transitive);
}

inline void write_model(std::ostream& out, const std::string& name, const Graph& g,
                        int t, const Bags& bags) {
    require(static_cast<int>(bags.size()) == t && valid_minor(g,bags), "invalid recorded model");
    out << name << '\n';
    write_graph(out,g);
    out << t;
    for (Mask bag : bags) out << ' ' << bag;
    out << '\n';
}

inline void wave2_hit(Run& run, const Graph& g, int target, const std::string& label) {
    const auto prefix = (run.dir / ("hit_" + std::string(wave2_targets[target]) + "_" + label)).string();
    const int t = target == 2 ? 6 : 7;
    std::ofstream out(prefix+".graph");
    require(bool(out), "opening hit file");
    out << wave2_targets[target] << '\n';
    write_graph(out,g);
    if (target != 0) {
        for (int x = 0; x < g.n; ++x)
            for (int y = (target == 1 ? x+1 : x); y < (target == 1 ? g.n : x+1); ++y) {
                const Mask keep = g.all() & ~(bit(x)|bit(y));
                if (g.edges(keep) > 3*size(keep)-6) out << x << ' ' << y << " bound\n";
                else {
                    auto obstruction = kuratowski_edges(g,keep);
                    out << x << ' ' << y << ' ' << obstruction.size();
                    for (auto [u,v] : obstruction) out << ' ' << u << ' ' << v;
                    out << '\n';
                }
            }
    }
    out.close();
    if (target == 0) {
        Colours word{};
        require(colourable(g,6,word,Clock::time_point::max(),true,prefix+"_colour") == Verdict::no,
                "hit did not reproduce six-colouring UNSAT");
    }
    require(minor_sat(g,t,{},Clock::time_point::max(),0,false,{},prefix+"_minor").verdict == Verdict::no,
            "hit did not reproduce minor UNSAT");
    std::lock_guard lock(run.output);
    std::cout << "2_HIT target=" << wave2_targets[target] << " " << label << '\n';
}

inline void screen_graph(Run& run, ScreenCount& count, const Graph& g, Rng& rng,
                         std::ostream& samples, const std::string& label, bool transitive = false) {
    ++count.graphs;
    count.shape += direct_shape(g);
    Colours colours{};
    Verdict six = Verdict::yes;
    if (dsatur(g,colours) > 6) {
        ++count.colour_sat;
        six = colourable(g,6,colours,std::min(run.end,Clock::now()+std::chrono::milliseconds(200)),true);
    }
    count.colour_no += six == Verdict::no;
    count.colour_unknown += six == Verdict::unknown;
    const int k = g.min_degree() >= 6 ? connectivity(g,7) : 0;
    const bool kt = k >= 7 && !wave2_apices(g,2,transitive);
    const bool j = k >= 6 && !wave2_apices(g,1,transitive);
    const std::array qualified{six == Verdict::no,kt,j};
    std::array<MinorResult,2> results{{{Verdict::unknown,{},"unrun"},{Verdict::unknown,{},"unrun"}}};
    auto get_minor = [&](int t) {
        auto cap = std::min(run.end,Clock::now()+std::chrono::milliseconds(160));
        auto result = minor(g,t,rng,20,cap,3500,{},false);
        if (result.verdict == Verdict::unknown && Clock::now() < run.end)
            result = minor(g,t,rng,192,std::min(run.end,Clock::now()+std::chrono::seconds(2)),45000,{},false);
        return result;
    };
    if (qualified[0] || qualified[1]) results[0] = get_minor(7);
    if (qualified[2]) {
        if (results[0].verdict == Verdict::yes) {
            auto bags = results[0].bags;
            bags.pop_back();
            results[1] = {Verdict::yes,std::move(bags),"submodel"};
        } else results[1] = get_minor(6);
    }
    for (int i = 0; i < 3; ++i) if (qualified[i]) {
        const auto& answer = results[i == 2];
        ++count.qualified[i];
        if (answer.verdict == Verdict::yes) {
            ++count.yes[i];
            if (i == 0 || count.yes[i] <= 2 || count.yes[i]%8192 == 0)
                write_model(samples,label+"_"+wave2_targets[i],g,i == 2 ? 6 : 7,answer.bags);
        } else if (answer.verdict == Verdict::no) {
            ++count.no[i];
            wave2_hit(run,g,i,label);
        } else ++count.unknown[i];
    }
    if (six == Verdict::unknown || std::any_of(results.begin(),results.end(),[](const auto& r) {
            return r.verdict == Verdict::unknown && std::string_view(r.method) != "unrun";
        })) {
        std::ofstream out(run.dir/("pending_"+label+".graph"));
        require(bool(out), "opening pending candidate");
        write_graph(out,g);
        out << static_cast<int>(six) << ' ' << kt << ' ' << j
            << ' ' << (qualified[0] || qualified[1] ? static_cast<int>(results[0].verdict) : -1)
            << ' ' << (qualified[2] ? static_cast<int>(results[1].verdict) : -1) << '\n';
    }
}

inline Graph partial_cone(const Graph& base, int apices, Rng& rng) {
    Graph g = append(base,apices);
    for (int a = base.n; a < g.n; ++a) {
        int start = rng.at(base.n), mode = rng.at(4), omissions = 1+rng.at(std::max(1,base.n/3));
        Mask skip = bit(start);
        while (size(skip) < omissions) {
            int v = rng.at(base.n);
            if (mode == 0 && base.edge(start,v) && size(skip) < base.degree(start)+1) skip |= bit(v);
            else if (mode != 0 || size(skip) >= base.degree(start)+1) skip |= bit(v);
        }
        for (Mask rest = base.all() & ~skip; rest;) g.add(a,pop(rest));
        if (a > base.n && rng.at(4)) g.add(base.n,a);
    }
    return g;
}
