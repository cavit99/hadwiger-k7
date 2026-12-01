# A dense five-connected core with an eight-edge five-cut

**Status.** Explicit counterexample to a minor-forcing inference from static singleton-shore hypotheses.

There is a seven-connected, six-chromatic, $K_7$-minor-free graph $G$ with nonadjacent degree-seven vertices $a,b$ serving as singleton deficient bags. Its core $J=G-\{a,b\}$ is five-connected and six-chromatic, has more than $4|J|-7$ edges, and contains a $K_7^-$ minor. One five-cut of $J$ spans eight of the ten possible edges. The complement of $G-W$ is connected for every $W$ inducing at most one edge. The example attains the colouring outcome of the singleton-shore problem.

## Construction

Take four disjoint cycles $L,D,M,U$ of lengths $12,12,6,6$, in that order, using subscripts cyclically on each cycle. Join $D_i$ to $L_{i-1},L_i$, join $M_i$ to $D_{2i},D_{2i+1},D_{2i+2}$, and join $U_i$ to $M_{i-1},M_i$. Add a cap $c$ complete to $L$ and a cap $d$ complete to $U$. The cycles bound successive triangulated annuli, and the two caps triangulate the end disks. This sphere triangulation $P$ has 38 vertices and 108 edges.

Add adjacent vertices $s,t$, each adjacent to all of $P$ except for the consecutive triple $M_0,M_1,M_2$ for $s$ and $M_3,M_4,M_5$ for $t$. Use no other edges. The resulting graph has 40 vertices and 179 edges. The plane graph has a four-colouring by alternating two colours on $L,M$ and a disjoint pair on $D,U$, and giving each cap a colour absent from its neighbouring cycle. Two fresh colours suffice for $s,t$. A $K_7$ model would leave at least five pairwise adjacent bags wholly in the planar $P$, which is impossible. Every proper minor is also six-colourable. Delete the at most two vertices of a minor whose branch sets contain an apex. The rest is a planar minor of $P$ and can be four-coloured, leaving two fresh colours.

## Connectivity and degrees

Delete at most four vertices of $P$. Every cycle losing at most one vertex stays connected. All such cycles share a component via an intact one of the six disjoint paths $L_{2i}D_{2i}M_iU_i$, and any surviving cap joins that component. A more damaged end cycle can use its cap. If the cap was deleted, at most one deletion remains for the neighbouring cycle, to which each end-cycle vertex has two neighbours. For a more damaged $D$, its vertices reach $L$ if $L$ lost at most one vertex. Otherwise $M$ is intact and every $D$-vertex reaches it. For a more damaged $M$ the same argument uses its two neighbours in $U$ or the intact $D$. Thus $P$ is five-connected.

After at most six deletions in $G$, two surviving apices together connect every remaining vertex. With both gone use five-connectivity of $P$. With exactly one left, each of its three missed vertices has neighbours on $D$ and $U$. These are five distinct neighbours. If all five are deleted for a surviving missed vertex $M_i$, all other planar vertices survive. Its cycle neighbours then reach the retained apex along $M$, which contains three vertices adjacent to that apex. Thus $G$ is seven-connected. The $L$-vertices have degree seven, so equality holds.

In $P$, the end cycles have degree five, $D$ has degrees five and six, $M$ has degree seven, and the caps have degrees twelve and six. A vertex outside $M$ with planar degree $k$ gains both apices. Its planar neighbours lie on a cycle, with independence number at most $\lfloor k/2\rfloor\le k-3$. An independent neighbourhood set using an apex adds at most one of its missed vertices, since the middle neighbours of any noncentral vertex form a clique of order at most two. At $M_i$ there is one apex and a seven-cycle of planar neighbours. A set using the apex adds at most two other middle vertices. Hence the neighbourhood independence number there is at most three. An independent set in $P$ has at most $6+6+3+3+2=20$ vertices. Consequently at an apex of degree 36 its neighbourhood independence number is at most 21. This proves $\alpha(G[N(v)])\le d_G(v)-5$ throughout. Also $L_0,L_2,L_4$ are independent.

If $G[W]$ has at most one edge, $W$ contains at most 21 planar vertices. Among the at least 17 survivors in $P$ every vertex except $c$ has planar degree at most seven. A nontrivial complete join on those survivors would have at most 14 vertices if both sides contained a vertex other than $c$, and at most 13 if one side were $\{c\}$. Their complement is therefore connected. Each retained apex sees a surviving vertex of its missed triple in the complement, since the triple spans two edges.

## The roots and their core

Take $a=L_0$, $b=L_2$. They each touch all five pairwise adjacent connected bags
\[
 \{c,L_{11},D_0\},\quad \{D_1,D_2\},\quad \{L_1\},\quad \{s\},\quad \{t\}.
\]
Since $J$ is connected, these can grow to cover $J$ while the poles stay singletons. The core has 38 vertices and $179-14=165$ edges. Seven-connectivity makes it five-connected. The neighbourhood of $L_1$ in $J$ consists of $c,D_1,D_2,s,t$, which span eight edges and separate $L_1$ from the rest.

In $J$, $L_7$ is the centre of a five-wheel with rim $c,L_6,D_7,D_8,L_8$. Both apices are complete to this four-chromatic wheel. Thus $J$ and $G$ have chromatic number six. A $K_7^-$ model in $J$ has deficient bags $\{L_7\},\{L_9,D_9\}$ and other bags $\{c,L_6,D_7\},\{D_8\},\{L_8\},\{s\},\{t\}$. All the asserted colouring and minor outcomes occur in the original graph. The example therefore leaves open the effects of seven-chromaticity and of colourings that fail to lift in a minimum counterexample.

The [construction checker](../active/experiments/hc7_dense_singleton_core_verify.py) reproduces the colouring, both minor models, the planar triangulation and its four-vertex deletions, the neighbourhood independence bounds and the five-cut.
