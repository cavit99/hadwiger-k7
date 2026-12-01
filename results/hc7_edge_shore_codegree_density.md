# Common neighbours of an edge at minimum degree nine

**Status.** Written proof. The external rooted minor theorem used below is Dvořák's Theorem 2.

For distinct vertices $a,b$ of a finite simple graph $G$, write $k(a,b)=|N_G(a)\cap N_G(b)|$. A spanning $K_7^-$ model with two singleton deficient bags consists of nonadjacent vertices $a,b$ and five connected, pairwise adjacent bags partitioning $V(G)\setminus\{a,b\}$, each with a neighbour of both $a$ and $b$.

**Theorem.** Suppose $G$ is seven-connected, has no $K_7$ minor and has no spanning $K_7^-$ model with two singleton deficient bags.

1. If $\delta(G)\ge8$, every two pairs of vertices of codegree at least five intersect. In particular, all such pairs are edges of a single star or all are contained in one triangle of the complete graph on $V(G)$.
2. If $\delta(G)\ge9$, at most one pair has codegree at least five. If it exists, its ends are nonadjacent, and each has degree at least thirteen greater than that of every vertex outside the pair. In particular, every edge $xy$ has $k(x,y)\le4$.

**Rooted density bound.** For every pair $a,b$ with $k(a,b)\ge5$, let $F=G-\{a,b\}$ and $j=|V(F)|$. Then

\[
                      |E(F)|\le 4j-11.                     \tag{1}
\]

**Proof.** The graph $F$ is five-connected. Select five distinct common neighbours as roots. If $|E(F)|\ge4j-10$, Dvořák's Theorem 2 supplies a $K_5$ minor in $F$ with the five roots in distinct bags. All five bags touch both $a,b$. If $ab$ is an edge these seven bags give $K_7$. Otherwise, as $F$ is connected, enlarge the five bags to cover $F$ by adding one adjacent unused vertex at a time. This gives the excluded spanning model with deficient singletons $a,b$. This proves (1). [Dvořák, *Extremal function for rooted* $K_5$ *minors*, Theorem 2](https://arxiv.org/html/2609.13818v1#S1)

**Proof of part 1.** Write $n=|V(G)|$, $s(v)=d_G(v)-8\ge0$, and $W=\sum_{v\in V(G)}s(v)$. If $k(a,b)\ge5$, set $i=1$ when $ab$ is an edge and $i=0$ otherwise. Deleting $a,b$ removes $d_G(a)+d_G(b)-i$ edges. Hence

\[
 2|E(F)|-8(n-2)=W-2s(a)-2s(b)-16+2i.
\]

The left side is at most $-22$ by (1), so $2(s(a)+s(b))\ge W+6+2i$. Two disjoint qualifying pairs would use total surplus greater than $W$, impossible since every $s(v)$ is nonnegative. For the stated form of the family, choose two distinct intersecting pairs $ab,ac$. A pair avoiding $a$ and meeting both must be $bc$. If $bc$ occurs, every pair must meet all of $ab,ac,bc$ and therefore lies in this triangle. Families with at most one pair lie in a star. $\square$

**Proof of part 2.** For this part use $s(v)=d_G(v)-9\ge0$. For any two distinct vertices $a,b$ partition $F=G-\{a,b\}$ into $C$, $P$, and $Q$ according as a vertex is adjacent to both poles, to exactly one, or to neither. Put $c=|C|$, $p=|P|$, $q=|Q|$, $j=c+p+q$, and $S=\sum_{v\in V(F)}s(v)$. Summing degrees within $F$ gives

\[
                2|E(F)|=8j+q-c+S.                         \tag{2}
\]

Indeed the contributions before adding $s(v)$ are $7,8,9$ on $C,P,Q$, respectively. By (1) and (2), a pair of codegree at least five satisfies

\[
                        c-q\ge S+22.                       \tag{3}
\]

For any $v\in V(F)$, (3) gives $c\ge S+22\ge d_G(v)+13$. Each of $a,b$ has degree at least $c$. Thus the two poles exceed every outside degree by at least thirteen. Two different pairs cannot both have this property, as a vertex exclusive to either pair would have to exceed the degree of a vertex exclusive to the other. This proves uniqueness.

Now take an edge $xy$ and assume $k(x,y)\ge5$. Use $C,P,Q,j,S$ for this pair, and $S_U=\sum_{v\in U}s(v)$ for $U\subseteq V(F)$. For $v\in V(F)$ write $d_U(v)=|N_G(v)\cap U|$. The edge $xy$ gives the identity

\[
       k(x,v)+k(y,v)=d_G(v)+d_C(v)-d_Q(v).                \tag{4}
\]

Neighbours of $v$ in $C,P,Q$ contribute $2,1,0$ to the left side, respectively. A neighbour of $v$ in $\{x,y\}$ contributes one, since it is adjacent to the opposite pole. By uniqueness, $k(x,v)$ and $k(y,v)$ are at most four. Thus (4) gives $d_Q(v)\ge d_C(v)+1+s(v)$ for every $v\in V(F)$.

Sum this inequality over $V(F)$. The sums of $d_Q$ and $d_C$ are the sums of the degrees in $F$ of the vertices of $Q$ and $C$, respectively. They equal $9q+S_Q$ and $7c+S_C$. Consequently

\[
                  8(q-c)-S+S_Q-S_C\ge p.                  \tag{5}
\]

By (3) and $S_Q\le S$, the left side of (5) is negative, whereas $p\ge0$. This contradiction proves part 2. $\square$

**Application to deficient edge shores.** Let $G$ be a seven-connected, seven-chromatic $K_7$-minor-free graph whose proper minors are six-colourable. Suppose its minimum sorted pair of deficient shore sizes in a spanning $K_7^-$ model is $(1,2)$ or $(2,2)$. If deleting an edge shore $\{x,y\}$ leaves a five-chromatic graph, then $k(x,y)\ge5$. Indeed, in any five-colouring, if a colour were absent from the common neighbourhood, recolour the neighbours of $x$ of that colour with a fresh sixth colour. None is a neighbour of $y$. Assign $x$ the vacated colour and $y$ the sixth, contradicting seven-chromaticity. Thus part 2 excludes the entire five-chromatic deletion case when $\delta(G)\ge9$. At $\delta(G)\ge8$, part 1 excludes two disjoint edges both having five-chromatic deletions, in particular two such deficient edge shores in the same model. [Common-neighbour recolouring](../results/hc7_leaf_rooted_chromatic_drop.md#theorem-23-uniform-common-neighbour-rooted-composition)

**Application to a six-chromatic deletion.** Under the same model hypotheses assume $\delta(G)\ge9$ and $J=G-\{x,y\}$ has chromatic number six. With $C,Q$ defined for $xy$ as above, $Q$ is nonempty, and all but at most one $z\in Q$ satisfy

\[
                  d_Q(z)\ge d_C(z)+d_G(z)-8.
\]

The set $Q$ contains an edge. In every six-colouring of $G/xy$, the vertices of $J$ sharing the contracted pole's colour form a nonempty independent set $I\subsetneq Q$. Each $z\in I$ subject to the displayed bound has at least $d_C(z)+d_G(z)-8$ neighbours in $Q\setminus I$.

**Proof.** The contracted graph is a proper minor, so it has a six-colouring. The other five colours cannot suffice for $J$, hence $I$ is nonempty. The contracted vertex is adjacent to every vertex outside $Q$ in $J$, which proves $I\subseteq Q$. If the displayed bound fails, identity (4) implies $k(x,z)+k(y,z)\ge9$. At least one of the pairs $xz,yz$ has codegree at least five. Two different exceptional vertices $z$ would give different pairs, contradicting uniqueness in part 2. For $z\in I$, all its neighbours in $Q$ are outside $I$.

Suppose $Q$ is independent. As $d_G(z)-8\ge1$, every vertex of $Q$ fails the displayed bound. Thus $Q=\{z\}$, and the unique pair of codegree at least five is $xz$ or $yz$. For every $v\in V(J)\setminus\{z\}$, both $k(x,v)$ and $k(y,v)$ are at most four. By (4), $d_Q(v)\ge d_G(v)+d_C(v)-8\ge1$. Hence $z$ is adjacent to every vertex of $J-z$.

The nonadjacent vertices $x,z$ could take a common fresh colour if $G-\{x,z\}$ were five-colourable, so this proper minor has chromatic number six. The Hadwiger theorem through order six gives a $K_6$ model there. If all six bags meet $J-z$, adjoining $\{z\}$ gives a $K_7$ model. Otherwise the bag avoiding $J-z$ is $\{y\}$, and the five other bags in $J-z$ touch both $y$ and $z$. Enlarge them to span the connected graph $G-\{y,z\}$. With the nonadjacent singleton bags $\{y\},\{z\}$ they give the excluded rank $(1,1)$. This contradiction proves that $Q$ contains an edge and so its independent subset $I$ is proper. $\square$ [Robertson, Seymour and Thomas, *Hadwiger's conjecture for* $K_6$-*free graphs*](https://doi.org/10.1007/BF01202354)
