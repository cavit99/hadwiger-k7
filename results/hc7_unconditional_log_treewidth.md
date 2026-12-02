# Adjacent-apex disks, unconditional logarithmic treewidth, and surface constraints for $HC_7$

2 December 2026. **Status.** Written proof of the adjacent-apex disk bound, unconditional logarithmic treewidth for every minimum host, the explicit bounded-treewidth order bound, and the linear piece-to-vortex bound on $N_1$ and $N_2$, together with explicit mixed-list and disk-Kempe barriers. Separate internal audit recorded in [hc7_unconditional_log_treewidth_audit.md](hc7_unconditional_log_treewidth_audit.md).

A *minimum host* is a finite simple $K_7$-minor-free graph $G$ with $\chi(G)>6$ such that every proper minor of $G$ is six-colourable. Deleting any vertex gives $\chi(G)=7$, and Mader's theorem (§3, Satz 6, p. 249) gives seven-connectivity (and hence $\delta(G)\ge7$). The audited repository inputs used below are Corollary 3.2 and Proposition 4 of the surface arguments (in particular, for any edge $ab\in E(G)$, the global bound $\Delta(G[N_G(a)\cap N_G(b)])\le3$) and the absence of degree-one vertices in the complement of a degree-seven neighbourhood from the aligned near-clique theorem.
[Surface arguments](hc7_surface_precolouring_and_treewidth.md) ·
[Aligned near-clique theorem](hc7_degree7_aligned_near_k7_model.md#the-nonisolated-complement-is-two-connected)

## 1. The adjacent-apex disk and unconditional logarithmic treewidth

**Theorem 1.** Let $G$ be a minimum host, let $a,b\in V(G)$ be adjacent, and let $W\subseteq V(G)\setminus\{a,b\}$. Suppose there is a simple cycle $C$ on vertices of $W$ such that
\[
 P=(G[W]-E(G[V(C)]))\cup C
\]
is drawn in a closed disk with boundary $C$. Suppose every host edge from $I=W\setminus V(C)$ to $V(G)\setminus W$ ends at $a$ or $b$. Then $|W|\le109|C|-324$.

Here the edges of $C$ need only belong to the drawing; every edge contracted in the proof below is an actual edge of $G$.

**Proof.** Write $D=N_G(a)\cap N_G(b)$. Throughout $W$, call a vertex *double*, *single*, or *null* according as it sees both, exactly one, or neither of $a,b$ in $G$. For $v\in I$, put $d(v)=d_P(v)$ and $s(v)=|N_P(v)\cap V(C)|$, and call $v$ *clean* if $s(v)\le1$. Since $d_G(v)\ge7$ and every edge of $G$ incident with $v\in I$ ends in $W\cup\{a,b\}$, every edge of $P$ incident with $I$ is an actual edge of $G$, and the disk-degree lower bounds on $I$ for double, single, and null vertices are $5$, $6$, and $7$, respectively.

*The rotation at a clean vertex.* An actual edge of $G$ between two disk neighbours of an interior vertex $v$, at least one of which lies in $I$, joins consecutive neighbours in the cyclic rotation about $v$ in $P$. Indeed, such an edge belongs to $P$; together with $v$ it forms a triangle in $P$ having at most one vertex on $C$. Its bounded region lies in the closed disk with at least two vertices of $C$ outside, so any interior vertex strictly inside that region would be separated from the outside in $G$ by the three triangle corners together with $a,b$, contradicting seven-connectivity. A chord between rotation-nonconsecutive neighbours of $v$ would place a spoke of $v$ with its other endpoint strictly inside the bounded region (if that endpoint lay on $C$, it would contradict at most one boundary corner unless the chord had both ends in $I$ and the enclosed spoke ended on $C$, which is impossible because the cycle $C$ lies on the boundary of the closed disk). Thus no such chord exists. For a clean vertex $v$, at most one disk neighbour lies on $C$, so this accounts for all host edges on $N_P(v)$.

*Independence bound and clean degrees.* For any vertex $v\in V(G)$, contracting $v$ together with an independent set of $r\ge1$ of its host neighbours yields a six-colourable proper minor. Restoring those $r$ neighbours all in the colour of the contracted vertex yields a proper six-colouring of $G-v$, because edges to retained vertices were represented in the quotient. If $r\ge d_G(v)-4$, then at most five colours appear on $N_G(v)$ and $v$ can be coloured, a contradiction. Hence $\alpha(G[N_G(v)])\le d_G(v)-5$. At a clean vertex $v\in I$, $N_P(v)$ induces in $G$ a subgraph of a cycle of length $d(v)$, so $\alpha(G[N_G(v)])\ge\alpha(G[N_P(v)])\ge\lfloor d(v)/2\rfloor$. This forces $d(v)\ge7$ for every clean single vertex and $d(v)\ge9$ for every clean null vertex.

*The four clean degree-five neighbourhoods.* Let $v\in I$ be clean and double with $d(v)=5$, so $d_G(v)=7$. Its disk neighbours induce a full five-cycle $Q$ in $G$, since any proper spanning subgraph of $C_5$ is bipartite and has an independent triple, contradicting $\alpha(G[N_G(v)])\le2$. Each wheel triangle at $v$ is facial in $P$: its bounded region has no interior vertices by the seven-connectivity argument above, and simplicity leaves no further edges inside it. For each apex $t\in\{a,b\}$, its non-neighbours on $Q$ form a clique in $G$, since two nonadjacent non-neighbours together with $t$ would form an independent triple in $N_G(v)$. Moreover, $t$ cannot miss exactly one vertex of $Q$: since $a$ and $b$ are adjacent, $t$ would then have degree one in $\overline{G[N_G(v)]}$, contrary to the audited complement restriction for degree-seven vertices. Each apex therefore omits either an edge of $Q$ or nothing on $Q$. If both omitted nothing, then $v$ would have five neighbours in $D$, contradicting $\Delta(G[D])\le3$ from Proposition 4. Up to reflection of $Q$ and interchanging $a,b$, the exact possibilities for $N_G(v)$ are as follows:

| Row | Apex omissions on $Q$ | Double, single, null vertices on $Q$ | Neighbourhood description |
|---:|---|---|---|
| 1 | Same edge twice | $3,0,2$ | Exact $H_2$; its triangle is $a,b$ and the middle of the double path. |
| 2 | Two edges sharing one end | $2,2,1$ | Exact $H_3$; its four-clique is $a,b$ and the two double vertices. |
| 3 | Two disjoint edges | $1,4,0$ | $H_4+13$ in the labelling of the Kempe barrier. |
| 4 | One edge and one empty set | $3,2,0$ | One apex universal on $Q$, the other omitting one edge; the three double vertices form a path on $Q$. |

(The extra degree bounds for exact $H_2$ and $H_3$ from [exact neighbourhood bounds](hc7_h2_h3_degree_and_path_bounds.md) are not needed for the discharging below.)

*Adjacent degree-five vertices.* No interior vertex $u\in I$ with $d(u)=5$ is adjacent to a clean interior vertex $v\in I$ with $d(v)=5$. Suppose otherwise. Both $u$ and $v$ must be double and have host degree seven. Let $x,y$ be the two neighbours of $u$ on the induced five-cycle $Q$ about $v$. Because $u\in I$, both $ux$ and $uy$ are actual edges of $G$; because $v$ is clean, $xy\notin E(G)$. By the table above, some apex $t\in\{a,b\}$ omits an edge of $Q$. That omission edge cannot contain $u\in D$, and cannot have both ends in the nonadjacent pair $\{x,y\}$. Choose an endpoint $z\in V(Q)\setminus\{u,x,y\}$ of that omission edge; then $tz\notin E(G)$ and $vz,vt\in E(G)$.

The two sets $\{u,x,y\}$ and $\{v,t,z\}$ are disjoint and each induces a connected subgraph of $G$. Contract each to a single vertex in $G$ to form a proper minor, take a proper six-colouring of this minor, and restore both $x,y$ in the first image colour and both $t,z$ in the second image colour while keeping all other colours on $V(G)\setminus\{u,v\}$. Every edge of $G-\{u,v\}$ is properly coloured, because endpoints whose images coincide form one of the nonadjacent pairs $xy$ or $tz$, while all other edges have distinct adjacent images in the minor. Off $v$, vertex $u$ has six neighbours in $G$ containing the repeated pair $\{x,y\}$, so $u$ sees at most five colours and can be coloured. Off $u$, vertex $v$ has six neighbours in $G$ containing the two disjoint repeated pairs $\{x,y\}$ and $\{t,z\}$, so $v$ sees at most four colours before $u$ is counted and at most five colours afterwards, and can also be coloured. This contradicts $\chi(G)=7$.

*Discharging.* Set $c=|C|$, $R=\sum_{v\in I}s(v)$, $X=\sum_{v\in I,\ d(v)>6}(d(v)-6)$, and let $p$ be the number of interior vertices with $d(v)=5$. The plane graph $P$ is connected: $C$ is connected, and every component of $G[I]$ has an edge to $V(C)$ in $G-\{a,b\}$ by seven-connectivity, all of which remain in $P$. Every vertex of $C$ has degree $2$ plus its incidences to $I$, and every interior vertex has degree at least $5$. Every face other than the outer face of length $c$ has boundary walk length at least $3$, so $3(F-1)+c\le 2|E(P)|$. By Euler's formula $|W|-|E(P)|+F=2$, this yields $2|E(P)|\le 6|W|-2c-6$. Writing $|W|=c+|I|$ and $2|E(P)|=2c+R+\sum_{v\in I}d(v)$ gives
\[
 X+R\le 2c-6+p. \tag{1}
\]

We assign a total payment of $1$ to each degree-five vertex $v\in I$ as follows.
- If $s(v)\ge2$, pay $1/s(v)$ on each boundary incidence of $v$.
- If $s(v)\le1$ ($v$ is clean), pay $1/4$ from each single rim neighbour and $1/2$ from each null rim neighbour of $v$. This supplies $1$ in Rows 1–3 and $1/2$ in Row 4.
- In Row 4, supply the remaining $1/2$ from the three-vertex double path on $Q$: $1/4$ from its middle vertex and $1/8$ from each end.
- Any contribution from a vertex of $C$ is charged directly to the boundary incidence between that vertex and $v$. Any contribution from an interior double donor $w\in I\cap D$ is forwarded equally to all neighbours of $w$ in $W\setminus D$ (charging any edge from $w$ to $V(C)\setminus D$ to that boundary incidence).

We bound the relay load of each interior double donor $w\in I\cap D$. By the adjacent-pair exclusion, $d(w)\ge6$, and since $\Delta(G[D])\le3$ globally (including double vertices on $C$), $w$ has at least $d(w)-3\ge3$ neighbours in $W\setminus D$. If $w$ serves as a middle donor for some Row-4 recipient $v$, then $N_G(w)\cap D$ consists precisely of $v$ and the two ends of $v$'s double path; those two ends are adjacent to $v$, so neither can be a clean degree-five interior vertex, and $w$ makes no other contribution (total $1/4$). Otherwise $w$ serves only as an end donor. For any Row-4 recipient $v$ using $w$ as an end donor, the corresponding middle vertex also lies in $N_G(w)\cap D$ and is adjacent to $v$, so it is ineligible as a clean degree-five interior recipient. Since $|N_G(w)\cap D|\le3$, $w$ has at most two clean degree-five interior neighbours, so its total contribution is at most $2(1/8)=1/4$. In all cases, each neighbour of $w$ in $W\setminus D$ receives at most $(1/4)/3=1/12$ from $w$.

Now consider any interior single or null vertex $w\in I\setminus D$, and let $k$ be the number of clean degree-five interior neighbours of $w$. Each such neighbour $v$ lies in two facial wheel triangles at $v$ that contain the edge $vw$, so the two neighbours of $w$ consecutive to $v$ in the rotation about $w$ are adjacent to $v$ in $P$ (and in $G$, since $v\in I$). By the adjacent-pair exclusion, no two of the $k$ clean degree-five neighbours of $w$ are consecutive in the rotation about $w$; hence $k\le\lfloor d(w)/2\rfloor$. Moreover, only distinct rotation positions occupied by interior double vertices of degree at least $6$ can forward $1/12$ to $w$. If $w$ is single, then for each of its $k$ clean degree-five recipients $v$, the other endpoint $u$ of the omission edge of $v$ containing $w$ lies outside $D$ and forms a facial wheel triangle $vwu$ in $P$; hence $u$ is consecutive to $v$ in the rotation about $w$. Each such non-double position can be consecutive to at most two of the $k$ recipients. In particular, when $w$ is single with $d(w)=7$ and $k=3$, at least $\lceil 3/2\rceil=2$ of the remaining $4$ rotation positions are non-double (and hence cannot be interior double donors, even if one lies on $C$), leaving at most $2$ forwarding neighbours.

Check every degree of $w\in I\setminus D$:
- Single, $d(w)=6$: $w$ is not clean, so $s(w)\ge2$. Its total payment is at most $3(1/4)+3(1/12)=1\le s(w)/2$.
- Single, $d(w)=7$: if $k=3$ it pays at most $3(1/4)+2(1/12)=11/12$; if $k\le2$ it pays at most $2(1/4)+5(1/12)=11/12$. Both are at most $11(d(w)-6)/12$.
- Single, $d(w)\ge8$: it pays at most $k/4+(d(w)-k)/12=(d(w)+2k)/12\le d(w)/6\le 11(d(w)-6)/12$ (since $9d(w)\ge66$).
- Null, $d(w)=7$: $w$ is not clean, so $s(w)\ge2$. It pays at most $3(1/2)+4(1/12)=11/6<11/12+1\le 11(d(w)-6)/12+s(w)/2$.
- Null, $d(w)=8$: $w$ is not clean, so $s(w)\ge2$. It pays at most $4(1/2)+4(1/12)=7/3<22/12+1\le 11(d(w)-6)/12+s(w)/2$.
- Null, $d(w)\ge9$: it pays at most $k/2+(d(w)-k)/12=(d(w)+5k)/12\le 7d(w)/24\le 11(d(w)-6)/12$ (since $15d(w)\ge132$).

Thus every $w\in I\setminus D$ covers its total payment from $11(d(w)-6)/12$ together with an allowance of at most $1/2$ on each of its boundary incidences when $s(w)\ge2$.

Finally, check every boundary incidence $e=vw$ with $v\in I$ and $w\in V(C)$. The interior endpoint $v$ falls into exactly one of four disjoint classes:
1. $d(v)=5$ and $s(v)\ge2$: $e$ is charged $1/s(v)\le1/2$.
2. $d(v)=5$ and $s(v)=1$: $e$ is charged at most $1/2$ ($1/2$ if $w$ is null, $1/4$ if $w$ is single or a Row-4 middle double donor, $1/8$ if $w$ is a Row-4 end double donor, $0$ otherwise).
3. $v\in I\cap D$ with $d(v)\ge6$: $e$ is charged at most $1/12\le1/2$ (if $w\notin D$ and $v$ forwards to $w$).
4. $v\in I\setminus D$: $e$ is charged at most $1/2$ from $v$'s boundary allowance.

Summing all payments over vertices of $I\setminus D$ and boundary incidences gives $p\le \frac{11}{12}X+\frac{1}{2}R$. Substituting into (1) yields
\[
 \frac{1}{12}X+\frac{1}{2}R\le 2c-6. \tag{2}
\]

Put $A=I\setminus D$. Every vertex of $A$ with $d(w)=6$ has $s(w)\ge2$, and every other vertex of $A$ has $d(w)\ge7$. Writing $A_6=\{w\in A:d(w)=6\}$ and $A_{\ge7}=A\setminus A_6$, we have $|A_6|\le R/2$ and $|A_{\ge7}|\le X$, so $|A|\le X+R/2$. Using $d\le 7(d-6)$ for $d\ge7$ gives
\[
 \sum_{w\in A}d(w)\le 6|A_6|+7\sum_{w\in A_{\ge7}}(d(w)-6)\le 3R+7X.
\]
Every vertex of $I\cap D$ has disk degree at least $5$ and at most $3$ neighbours in $D$, hence at least $2$ neighbours in $A\cup V(C)$. Since $A$ and $V(C)$ are disjoint, counting edges between $I\cap D$ and $A\cup V(C)$ yields
\[
 2|I\cap D|\le \sum_{w\in A}d(w)+\sum_{v\in I\cap D}s(v)\le (7X+3R)+R=7X+4R,
\]
so $|I\cap D|\le \frac{7}{2}X+2R$. Combining with (2),
\[
 |W|=c+|A|+|I\cap D|\le c+\frac{9}{2}X+\frac{5}{2}R\le c+54\!\left(\frac{1}{12}X+\frac{1}{2}R\right)\le c+54(2c-6)=109c-324. \qquad\square
\]

**Corollary 1.1 (unconditional logarithmic treewidth).** There is an absolute constant $c_0$ such that every $n$-vertex minimum host $G$ satisfies $\operatorname{tw}(G)\le c_0\log(n+1)$.

**Proof.** In Theorem 3 and Corollary 3.2 of the surface arguments, enlarge the Postle–Thomas constant so that $\beta\ge11$, giving $B=\beta(\beta+1)\ge132$. Corollary 3.2 gives either $\operatorname{tw}(G)\le c_0\log(n+1)$ (with the correspondingly adjusted absolute constant $c_0$) or a closed disk $W$ bounded by a simple cycle $C$ of the embedded part $F_i$ of a spherical piece, with two adjacent major apices $a,b\in V(G)\setminus W$ such that every host edge from $W\setminus V(C)$ to $V(G)\setminus W$ ends at $a$ or $b$ and $|W|>B|C|\ge132|C|$. Because $G[W]-E(G[V(C)])$ embeds in that closed disk with boundary cycle $C$, the union $P=(G[W]-E(G[V(C)]))\cup C$ satisfies all hypotheses of Theorem 1, which gives $|W|\le 109|C|-324<132|C|$, a contradiction. Thus $\operatorname{tw}(G)\le c_0\log(n+1)$ holds unconditionally, including at $\delta(G)=7$. $\square$
[Corollary 3.2](hc7_surface_precolouring_and_treewidth.md#from-surface-patches-to-a-treewidth-alternative)

## 2. Mixed-list subgraph barrier and rooted minor compression

**Proposition 2.1 (subgraph barrier for mixed $(4,5)$-lists).** Even under the subcubic $K_4$-free constraint on $D$, the mixed-list system admits arbitrarily large deletion-critical planar disks of constant boundary size four.

**Proof.** For each $m\ge3$, take a path $x_0x_1\cdots x_m$ and two nonadjacent hubs $h_3,h_4$ joined to every vertex of the path, drawn in the plane with outer cycle $h_3x_0h_4x_mh_3$ and bounded triangular faces $h_jx_ix_{i+1}$ ($j=3,4$). Give the interior path vertices the common four-list $[4]$ (they induce a path, hence subcubic and $K_4$-free), and give the four boundary vertices full lists $[6]$. Precolour $h_3\mapsto 3$, $h_4\mapsto 4$, $x_0\mapsto 1$, and $x_m\mapsto 1$ if $m$ is odd or $2$ if $m$ is even. The boundary colouring is proper, and fails to extend because the interior path must alternate in $\{1,2\}$. Deleting any interior vertex or non-boundary path edge breaks the path so each side alternates from its own endpoint; deleting an interior spoke to $h_j$ lets its path endpoint take colour $j$, after which both sides alternate. Thus every proper subgraph retaining the outer cycle extends the trace. Pushing the outer curve slightly off its four edges while keeping the four contacts yields critical disks of four contacts and unbounded interior order. $\square$

*Padding to the numerical degree floors.* The failure of a linear subgraph certificate persists even when the ambient disk satisfies all numerical degree floors. In one bounded triangle incident with each interior path vertex (reusing no triangle), glue a punctured triangulated sphere constructed by subdividing each face of the icosahedron into a triangular lattice of side length $4$ and puncturing a small face with barycentric coordinates $(2,1,1),(1,2,1),(1,1,2)$ in one original face. The $12$ original icosahedral vertices are independent, avoid the puncture corners, and have degree $5$; all other added vertices have degree $6$. Label the original cap vertices double and the other added vertices single of one type, and join two adjacent exterior apices accordingly (with no edges to the four outer vertices). Then $D$ induces a path plus isolated vertices, every interior vertex meets its degree floor, the bad trace still fails, and deleting any $x_i$ ($0<i<m$) makes the trace extend (permuting a four-colouring of each cap to agree on surviving corners in $[4]$). Hence every subgraph on which the bad trace fails contains all $m-1$ interior path vertices. The padded graph has separating cap triangles giving cuts of order at most $5$ in the two-apex augmentation, showing that the numerical degree and list constraints alone do not force a linear subgraph bound.

*Rooted contraction and trace compression.* In the unpadded strip with adjacent apices $a,b$ (normalized to colours $5,6$), fixing the four outer vertices and $a,b$ as six distinct roots, contracting two interior path edges whenever at least three interior vertices remain preserves the exact six-colouring trace (parity is preserved; contracting a single interior edge flips parity and breaks the trace). More generally, for any fixed $r$ and treewidth bound $w$, Robertson–Seymour *Graph Minors IV*, (5.3) and the proof of (1.5), imply a constant $M(r,w)$ such that every $r$-rooted graph of treewidth at most $w$ has a root-preserving minor of order at most $M(r,w)$ with the exact same six-colouring trace (each of the finitely many exact trace classes has finitely many minor-minimal types under ordered-root simulation). Applying this to a patch with roots $V(C)\cup\{a,b\}$ lifts both six-colourings and $K_7$ models whenever the replacement is strictly smaller, but yields no bound when $|C|$ grows.
[Postle–Thomas, Theorems 2.15 and 3.17](https://thomas.math.gatech.edu/PAP/hyperbolic.pdf) ·
[Dvořák–Postle, Definition 1 and Theorems 1–2](https://arxiv.org/pdf/2010.01634) ·
[Robertson–Seymour, Graph Minors IV, (1.5) and (5.3)](https://web.math.princeton.edu/~pds/papers/GM4/paper.pdf)

*Disk-only Kempe barrier.* A Kempe switch confined to a disk does not lift automatically to the host: take a four-cycle $c_0c_1c_2c_3$, two interior leaves at $c_0,c_2$, and an exterior vertex joined to $c_0,c_2$. Colour $c_0,c_2\mapsto 2$, $c_1,c_3\mapsto 3$, and both leaves plus the exterior vertex $\mapsto 1$. The two leaves lie in distinct $1$–$2$ components of the disk but the same $1$–$2$ component of the host.

## 3. An explicit bounded-treewidth order bound

**Theorem 3.** For every integer $W\ge1$, every finite simple graph $G$ with $\chi(G)>6$, every proper minor six-colourable, and $\operatorname{tw}(G)\le W$ satisfies $|V(G)|\le N(W)$, where
\[
 M=2^{6^{W+1}},\qquad H=(M+1)^{W+2}-1,\qquad N(W)=(W+1)\sum_{i=0}^{H}M^i.
\]

**Proof.** Choose a finite lean tree decomposition $(T,\mathcal{B})$ of $G$ of width at most $W$ by Bellenbaum–Diestel Theorem 3. Its lean axiom (T4$'$) states that for any two bags $B_s,B_t$ and subsets $Z_1\subseteq B_s$, $Z_2\subseteq B_t$ of size $k$, either there exist $k$ vertex-disjoint $Z_1$–$Z_2$ paths in $G$ or an edge on the $s$–$t$ path in $T$ has adhesion strictly smaller than $k$. Suppress every tree edge whose end bags are comparable by contracting the edge and retaining the larger bag. By running intersection, every reattached edge keeps its original adhesion, and any small-adhesion separator witnessing failure of a linkage between surviving bags along a path through the suppressed edge is matched by the reattached edge through which that path entered the smaller bag (if the smaller bag was a leaf, no path between surviving bags used it). Thus leanness is preserved and adjacent bags are incomparable.

Root $T$. For each tree edge $e$ directed away from the root, let $L_e$ and $R_e$ be the unions of the bags on the root side and child side of $e$, respectively, and let $S_e=L_e\cap R_e$ be its adhesion; there is no edge of $G$ between $L_e\setminus S_e$ and $R_e\setminus S_e$.

*Branching bound.* At any bag $B_t$, record for each child edge $e$ the set of proper $[6]$-colourings of $G[B_t]$ whose restriction to $S_e$ extends to a proper six-colouring of $G[R_e]$. There are at most $2^{6^{|B_t|}}\le M$ such sets. If two children gave the same set, deleting $R_e\setminus S_e$ for one of them produces a proper subgraph (since the child bag is not contained in $B_t$). Any six-colouring of this proper subgraph induces a colouring on $B_t$ witnessed by the retained sibling, hence extending to the deleted side as well, contradicting $\chi(G)>6$. Thus every node of $T$ has at most $M$ children.

*Depth bound.* Suppose a root-to-leaf path in $T$ contains an interval of edges all having adhesion size at least $k$, in which $M+1$ edges have adhesion size exactly $k$. Let $e_1,\dots,e_{M+1}$ be these $M+1$ edges in root-to-leaf order. The parent bag of $e_1$ contains $S_{e_1}$, the child bag of $e_{M+1}$ contains $S_{e_{M+1}}$, and every intervening edge has adhesion size at least $k$, so (T4$'$) supplies $k$ vertex-disjoint paths $P_1,\dots,P_k$ from $S_{e_1}$ to $S_{e_{M+1}}$ (allowing length-zero paths). Each adhesion $S_{e_j}$ separates $S_{e_1}$ from $S_{e_{M+1}}$ and has size $k$, so each $P_i$ meets $S_{e_j}$ in a unique vertex $v_{i,j}$. Ordering each $S_{e_j}$ as $(v_{1,j},\dots,v_{k,j})$, record the set of tuples in $[6]^k$ extending to a proper six-colouring of $G[R_{e_j}]$. Since there are at most $2^{6^k}\le M$ such sets, two indices $r<s$ yield identical extension sets.

Write $e=e_r$ and $f=e_s$. Form a minor $G'$ of $G$ by keeping $G[L_e]$, $G[R_f]$, and for each $i\in\{1,\dots,k\}$ the subpath $Q_i$ of $P_i$ from $v_{i,r}$ to $v_{i,s}$, and then contracting each $Q_i$ to a single vertex (suppressing loops and parallel edges). Because $v_{i,s}\notin S_e$ implies $v_{i,s}\in R_e\setminus L_e$, vertex $v_{i,r}$ precedes $v_{i,s}$ along $P_i$ (or coincides with it, in which case $Q_i$ has length zero and $v_{i,r}=v_{i,s}$ by saturation); similarly, the interior of $Q_i$ avoids $L_e\cup R_f$ because re-entry would force a second visit to $S_e$ or $S_f$, and $L_e\cap R_f=S_e\cap S_f$ by running intersection. Thus no two distinct vertices of $L_e$ (or of $R_f$) are identified in $G'$, and every edge of $G[L_e]$ and $G[R_f]$ survives. If some $Q_i$ has positive length, then $G'$ has strictly fewer vertices than $G$. Otherwise $S_e=S_f$; the child bag of $e$ contains a vertex outside its parent bag (hence outside $L_e$) which lies on the root side of $f$ (so membership in $R_f$ would force it into $S_f=S_e$), so that vertex was deleted and $G'$ is again a proper minor. (This also covers $k=0$, with no segments $Q_i$.)

Every proper six-colouring of $G'$ restricts to proper six-colourings of $G[L_e]$ and $G[R_f]$ assigning the same ordered $k$-tuple on $S_e$ and $S_f$. That tuple lies in the extension set at $f$, hence in the identical extension set at $e$, so it extends to a proper six-colouring of $G[R_e]$. Gluing this extension to the colouring on $G[L_e]$ yields a proper six-colouring of $G$, contradicting $\chi(G)>6$.

Thus every interval of edges on a root-to-leaf path with adhesion size at least $k$ has length $L(k)\le M+(M+1)L(k+1)$, with $L(W+2)=0$ because adhesions have size at most $W+1$. Solving this recursion gives $L(0)\le (M+1)^{W+2}-1=H$. With depth at most $H$ and branching at most $M$, $T$ has at most $\sum_{i=0}^H M^i$ bags, each of size at most $W+1$, giving $|V(G)|\le N(W)$. $\square$
[Bellenbaum–Diestel, Lemma 1, (T4$'$) and Theorem 3](https://www.math.uni-hamburg.de/home/diestel/papers/LeanTDs.pdf) ·
[Thomas (1990)](https://people.math.gatech.edu/~thomas/PAP/finitemenger.pdf)

*Note on finiteness.* Robertson–Seymour *Graph Minors XX*, (1.1), already gives non-constructive finiteness of minor-minimal hosts (which form a minor antichain). Theorem 3 supplies an explicit order bound from any quantitative treewidth bound $W$, without invoking Graph Minors XX. Neither finiteness statement by itself bounds the chromatic number of arbitrary large seven-connected $K_7$-minor-free graphs (which can contain a small non-six-colourable minor).

## 4. Permitted surfaces, major apices, and linear piece-to-vortex bound on $N_1,N_2$

Let $S_h$ denote the orientable surface of genus $h$ and $N_j$ the nonorientable surface of $j$ crosscaps.

**Proposition 4.1 (surfaces and major apices in Dvořák–Thomas Theorem 12).** In a Dvořák–Thomas Theorem 12 decomposition of any $K_7$-minor-free graph $G$, every non-null surface $\Sigma_i$ belongs to $\{S_0,N_1,N_2\}$. Every nondegenerate piece has at most two major apices when $\Sigma_i=S_0$, and zero major apices when $\Sigma_i\in\{N_1,N_2\}$.

**Proof.** $K_7$ embeds on $S_1$ (the seven-vertex triangulation on $\mathbb{Z}/7\mathbb{Z}$ with oriented triangles $(i,i+1,i+3)$ and $(i,i+3,i+2)$), hence also on $S_1\mathbin{\#}N_1=N_3$ and all $S_h$ ($h\ge1$) and $N_j$ ($j\ge3$). Euler's bound excludes $K_7$ from $S_0$ and $N_1$. On $N_2$, Euler's bound is tight, so any embedding of $K_7$ on $N_2$ would be a cellular triangulation (capping boundary curves of a regular neighbourhood cannot lower Euler genus below $2$, so all complementary regions are disks), which is excluded by Franklin's theorem (and independently by Lawrencenko–Negami Corollary 2, since $K_7$ is six-connected and triangulates $S_1$). By Dvořák–Thomas Theorem 12(a), the non-null surfaces are therefore restricted to $\{S_0,N_1,N_2\}$.

The apex parameter $a(K_7,\Sigma)$ is $3$ on $S_0$ (since $K_5$ is nonplanar and $K_4$ is planar) and $1$ on $N_1$ and $N_2$ (the antipodal quotient of the icosahedron embeds $K_6$ on $N_1$, and adding a crosscap embeds $K_6$ on $N_2$). By Dvořák–Thomas Theorem 12(e), the number of major apices (apices having an edge to the embedded part $F_i$ outside its vortex boundary set $X_i$) is at most $a(K_7,\Sigma_i)-1$, giving at most $2$ on $S_0$ and $0$ on $N_1,N_2$. $\square$
[Ringel–Youngs, p. 439](https://pmc.ncbi.nlm.nih.gov/articles/PMC225066/) ·
[Franklin (1934)](https://doi.org/10.1002/sapm1934131363) ·
[Lawrencenko–Negami, Corollary 2](https://www.academia.edu/19073894/Constructing_the_Graphs_That_Triangulate_Both_the_Torus_and_the_Klein_Bottle) ·
[Dvořák–Thomas, Theorem 12(a)–(e)](https://arxiv.org/pdf/1401.1399)

**Proposition 4.2 (linear piece-to-vortex bound on $N_1$ and $N_2$).** Let $G$ be a minimum host with a Dvořák–Thomas Theorem 12 decomposition. In every nondegenerate piece $G_i$ whose surface $\Sigma_i$ is $N_1$ or $N_2$, the embedded part $F_i$ and its vortex boundary set $X_i$ satisfy
\[
 |V(F_i)|\le 7|X_i|.
\]
In particular, $X_i\neq\varnothing$ whenever $V(F_i)\neq\varnothing$.

**Proof.** Write $F=F_i$, $X=X_i$, and let $H$ be the underlying simple graph of $F$. By Proposition 4.1, $G_i$ has zero major apices, so no apex has an edge in $G_i$ to $V(F)\setminus X$, and vortex interiors attach only at $X$. Every host edge of $G$ with both endpoints in $V(G_i)$ belongs to $G_i$ (if supplied by another piece, both endpoints lie in the first adhesion along the tree path from $G_i$ to that piece, which is a clique in $G_i$). Any edge of $G_i$ incident with $z\in V(F)\setminus X$ lies in $F$ (hence in $H$). In particular, edge deletions in clique-sums cannot reduce $d_H(z)$ below the number of host neighbours of $z$ in $V(G_i)$.

First observe that any clique $K$ of $G_i$ contained in $V(F)$ of order at least $5$ has at most one vertex in $V(F)\setminus X$: if $z,z'\in K\cap(V(F)\setminus X)$ were distinct, then every edge of $K$ incident with $z$ or $z'$ would lie in $H$, placing the embedded edge $zz'$ in at least $|K|-2\ge3$ distinct embedded triangles of $F$, contrary to Dvořák–Thomas Theorem 12(d) (every triangle of $F$ bounds a $2$-cell face, whereas an edge has at most two face sides).

Suppose some $z\in V(F)\setminus X$ has $d_H(z)<7$. Since $d_G(z)\ge7$, $z$ has a host neighbour outside $V(G_i)$. Let $K$ be the first adhesion along the tree path from $G_i$ to a piece supplying that edge; then $z\in K$, and the exterior neighbour lies outside $V(G_i)$ (and hence outside $K$). Because $z$ has no apex or vortex-interior neighbours in $G_i$, we have $K\subseteq V(F)$ and every edge of $K$ incident with $z$ lies in $H$. If $V(G_i)=K$, then $V(G_i)=V(F)$ has order at least $5$ by nondegeneracy, so the observation above gives $|V(F)\setminus X|\le1$, hence $|X|\ge4$ and $|V(F)|\le |X|+1\le 7|X|$ immediately. Otherwise $V(G_i)\setminus K\neq\varnothing$, so $K$ separates two nonempty sides of $G$, giving $|K|\ge7$ by Mader's seven-connectivity theorem. Hence $d_H(z)\ge|K|-1\ge6$ (so $d_H(z)=6$), and the observation above places all $|K|-1\ge6$ other vertices of $K$ in $X$; in particular, $z$ has an edge in $H$ to $X$.

Excluding the already resolved case $V(G_i)=K$, every vertex $z\in V(F)\setminus X$ with $d_H(z)<7$ has $d_H(z)=6$ and is incident in $H$ with at least one edge to $X$. Choosing one such edge for each such $z$ gives distinct edges whose $X$-endpoints contribute at least $1$ each to $\sum_{x\in X}d_H(x)$, whence
\[
 2|E(H)|=\sum_{z\in V(F)\setminus X}d_H(z)+\sum_{x\in X}d_H(x)\ge 7|V(F)\setminus X|.
\]

On the other hand, every simple graph $H$ embedded on a surface $\Sigma$ of Euler genus $g\le2$ satisfies $|E(H)|\le 3|V(H)|$. Indeed, consider each connected component $C$ of $H$. If $|V(C)|\le2$, then $|E(C)|\le1<3|V(C)|$. If $|V(C)|\ge3$, capping the boundary circles of a closed regular neighbourhood of $C$ in $\Sigma$ produces a cellular embedding of $C$ in a closed connected surface $\Sigma_C$ of Euler genus $g_C\le g\le2$, hence Euler characteristic $\chi(\Sigma_C)=2-g_C\ge0$. Because $C$ is simple, connected, and has at least three vertices, every facial walk has length at least $3$ (no loop exists, no parallel two-cycle exists, and any bridge edge is incident with a further edge at some endpoint). Hence $3F_{\mathrm{faces}}\le 2|E(C)|$, and $|V(C)|-|E(C)|+F_{\mathrm{faces}}=\chi(\Sigma_C)\ge0$ gives $|E(C)|\le 3|V(C)|$. Summing over components gives $|E(H)|\le 3|V(H)|$.

Combining the two bounds gives
\[
 7|V(F)\setminus X|\le 2|E(H)|\le 6|V(F)|=6|V(F)\setminus X|+6|X|,
\]
so $|V(F)\setminus X|\le 6|X|$ and $|V(F)|\le 7|X|$. $\square$

## 5. Verification boundary

The four clean degree-five rim types, their receipt arithmetic, the payer discharging inequalities (given the geometric forwarding bounds proved in Theorem 1), and the final scalar comparisons for Theorem 1 are independently checked over exact rationals by [hc7_rung1_discharging_check.py](hc7_rung1_discharging_check.py). The finite script verifies only those finite local enumerations and rational inequalities; the global deductions, relay capacity, and boundary-incidence accounting rely on the written proofs above and the cited external theorems.
