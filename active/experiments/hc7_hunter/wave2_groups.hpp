#pragma once

#include "wave2_screen.hpp"

struct TableGroup {
    std::string name;
    int n;
    std::array<std::array<int,64>,64> mul{};
    std::array<int,64> inverse{};
    std::vector<Mask> singles, doubles;

    template<class Product> TableGroup(std::string label, int order, Product product)
        : name(std::move(label)), n(order) {
        require(n > 0 && n <= 64, "invalid table order");
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < n; ++b) mul[a][b] = product(a,b);
        for (int a = 0; a < n; ++a) {
            auto i = std::find(mul[a].begin(),mul[a].begin()+n,0);
            require(i != mul[a].begin()+n, "missing group inverse");
            inverse[a] = static_cast<int>(i-mul[a].begin());
            if (a == 0 || a > inverse[a]) continue;
            (a == inverse[a] ? singles : doubles).push_back(bit(a)|bit(inverse[a]));
        }
    }

    void check(bool abelian) const {
        bool commutes = true;
        for (int a = 0; a < n; ++a) {
            require(mul[a][0] == a && mul[0][a] == a && mul[inverse[a]][a] == 0,
                    "table identity or inverse failed");
            for (int b = 0; b < n; ++b) {
                require(mul[a][b] >= 0 && mul[a][b] < n, "table product out of range");
                commutes &= mul[a][b] == mul[b][a];
                for (int c = 0; c < n; ++c)
                    require(mul[mul[a][b]][c] == mul[a][mul[b][c]], "table is nonassociative");
            }
        }
        require(commutes == abelian, "incorrect table commutativity");
    }

    Graph cayley(Mask generators) const {
        Graph g(n);
        for (int u = 0; u < n; ++u)
            for (Mask row = generators; row;) g.adj[u] |= bit(mul[u][pop(row)]);
        return g;
    }

    Mask conjugacy_minimum(Mask generators) const {
        Mask best = generators;
        for (int a = 1; a < n; ++a) {
            Mask changed = 0;
            for (Mask row = generators; row;) changed |= bit(mul[mul[a][pop(row)]][inverse[a]]);
            best = std::min(best,changed);
        }
        return best;
    }
};

inline TableGroup cyclic_table(int n) {
    return {"Z"+std::to_string(n),n,[=](int a,int b) { return (a+b)%n; }};
}

inline TableGroup product_table(const TableGroup& group, int q) {
    return {group.name+"xZ"+std::to_string(q), group.n*q, [&](int a,int b) {
        return group.mul[a/q][b/q]*q+(a%q+b%q)%q;
    }};
}

inline TableGroup semidirect_table(std::string label, int p, int q, int multiplier) {
    std::vector<int> power(q+1,1);
    for (int i = 1; i <= q; ++i) power[i] = power[i-1]*multiplier%p;
    require(power[q] == 1 && multiplier != 1, "invalid semidirect action");
    return {std::move(label),p*q,[&](int a,int b) {
        return ((a/q+power[a%q]*(b/q))%p)*q+(a%q+b%q)%q;
    }};
}

inline TableGroup permutation_table(int degree, bool even) {
    using Perm = std::array<int,5>;
    Perm p{0,1,2,3,4};
    std::vector<Perm> elements;
    do {
        int inversions = 0;
        for (int i = 0; i < degree; ++i)
            for (int j = 0; j < i; ++j) inversions += p[j] > p[i];
        if (!even || inversions%2 == 0) elements.push_back(p);
    } while (std::next_permutation(p.begin(),p.begin()+degree));
    return {std::string(even ? "A" : "S")+std::to_string(degree),
            static_cast<int>(elements.size()),[&](int a,int b) {
        Perm product{0,1,2,3,4};
        for (int i = 0; i < degree; ++i) product[i] = elements[a][elements[b][i]];
        return static_cast<int>(std::lower_bound(elements.begin(),elements.end(),product)-elements.begin());
    }};
}

inline TableGroup matrix_table(bool special) {
    using Matrix = std::array<int,4>;
    std::vector<Matrix> elements{{1,0,0,1}};
    for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b)
        for (int c = 0; c < 3; ++c) for (int d = 0; d < 3; ++d) {
            const int det = (a*d-b*c+9)%3;
            Matrix m{a,b,c,d};
            if (det && (!special || det == 1) && m != elements[0]) elements.push_back(m);
        }
    return {special ? "SL23" : "GL23",static_cast<int>(elements.size()),[&](int x,int y) {
        auto [a,b,c,d] = elements[x];
        auto [e,f,g,h] = elements[y];
        Matrix product{(a*e+b*g)%3,(a*f+b*h)%3,(c*e+d*g)%3,(c*f+d*h)%3};
        return static_cast<int>(std::find(elements.begin(),elements.end(),product)-elements.begin());
    }};
}

inline std::vector<TableGroup> wave2_groups() {
    auto a4 = permutation_table(4,true), s4 = permutation_table(4,false);
    TableGroup quaternion("Q8",8,[](int a,int b) {
        return ((a/2 + (a%2 ? 4-b/2 : b/2) + 2*(a%2)*(b%2))%4)*2+(a+b)%2;
    });
    std::vector<TableGroup> groups{product_table(a4,2),s4,matrix_table(true),
        TableGroup("Extra27_exp3",27,[](int a,int b) {
            return ((a/9+b/9)%3)*9+((a/3+b/3)%3)*3+(a%3+b%3+(a/9)*(b/3%3))%3;
        }),
        semidirect_table("Extra27_exp9",9,3,4),product_table(a4,3),product_table(s4,2),
        matrix_table(false),permutation_table(5,true)};
    for (int q = 2; q <= 6; ++q) groups.push_back(product_table(quaternion,q));
    for (int m = 4; m <= 16; ++m)
        groups.push_back(product_table(semidirect_table("D"+std::to_string(m),m,2,m-1),2));
    for (auto [p,q,a] : {std::tuple{5,4,2},{7,3,2},{3,8,2},{9,3,7},{7,4,6},{8,4,3},
                         {9,4,8},{13,3,3},{5,8,2},{7,6,3},{12,4,11},{13,4,5},{11,5,3},
                         {7,8,6},{19,3,7},{15,4,2},{7,9,2}}) {
        std::string label = p == 5 && q == 4 ? "AGL15" : p == 7 && q == 6 ? "AGL17" :
            "SD"+std::to_string(p)+"x"+std::to_string(q)+"a"+std::to_string(a);
        groups.push_back(semidirect_table(label,p,q,a));
    }
    // The two faithful actions of order three on Z9 give the same group.
    groups.erase(std::remove_if(groups.begin(),groups.end(),[](const auto& g) {
        return g.name == "SD9x3a7";
    }),groups.end());
    return groups;
}
