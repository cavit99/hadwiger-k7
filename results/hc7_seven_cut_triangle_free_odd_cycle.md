# Triangle-free components containing an odd cycle behind a seven-cut

**Status.** Written proof with a computer-assisted finite lemma.

**Theorem.** Let $G$ be a finite simple seven-connected graph whose proper minors are six-colourable. Suppose $T$ is a seven-vertex cut and some component $C$ of $G-T$ is triangle-free and contains an odd cycle. Then $G$ is six-colourable or contains a $K_7$ minor.

## Boundary degrees and a three-colouring of the component

Suppose for contradiction that neither conclusion holds. For every $v\in V(G)$,
\[
\alpha(G[N(v)])\le d_G(v)-5.
\]
Indeed, if a stable set of $d_G(v)-4$ neighbours existed, contracting it together with $v$ would supply a six-colouring of $G-v$ with that set monochromatic. All neighbours of $v$ would then use at most five colours and the colouring would extend. For $v\in C$, its neighbours in $C$ are independent by triangle-freeness. Thus $d_T(v)=|N(v)\cap T|\ge5$.

Choose another component of $G-T$, contract it to a vertex $z$, and delete the other components apart from $C$. Each component has a contact at every vertex of $T$, since a missed contact gives a separator of size at most six. Thus $z$ sees all of $T$ and none of $C$. Contract $z$ into a minimum-degree vertex of $G[T]$. Writing $e_C,e_T$ for the numbers of edges induced by $C,T$ and $\delta_T$ for the minimum degree in $G[T]$, the resulting minor on $|C|+7$ vertices has
\[
 e_C + \sum_{v\in C}d_T(v) + e_T + 6-\delta_T
\]
edges. The new edges complete the chosen terminal to the other six terminals. By Mader's $5n-15$ upper bound for a $K_7$-minor-free graph on $n\ge7$ vertices,
\[
 e_C+\sum_{v\in C}(d_T(v)-5)+e_T-\delta_T\le14.
\]
[Mader, *Homomorphiesätze für Graphen*](https://doi.org/10.1007/BF01350657) · [Rolek and Song, Theorem 2.1](https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2018/04/Coloring-graphs-with-forbidden-minors.pdf)

In particular $e_C\le14$, so $C$ is three-colourable. Otherwise take a vertex-minimal induced subgraph $L$ requiring at least four colours. It has minimum degree at least three, hence order at most nine. If a vertex has degree at least four, deleting its independent neighbourhood leaves it isolated with at most four other vertices. Those other vertices induce a triangle-free graph and are bipartite. Two colours there and a third on the neighbourhood would colour $L$. If all degrees are three, the order is even and at most eight. The same argument at any vertex again leaves at most four others.

If $T$ contains a stable five-set $U$, contract the connected set $C\cup U$ and six-colour this proper minor. Keep that colouring outside $C$, assigning the contracted colour to the five vertices of $U$. Their independence makes this a proper colouring of $G-C$, using at most three colours on $T$. Use three other colours for $C$. We may now assume $\alpha(G[T])\le4$.

## Four boundary subgraphs and the finite lemma

A graph on seven vertices of independence number at most four contains at least one of $K_4$, $K_3\mathbin{\dot\cup}K_2$, $C_5$, or $3K_2$, as a subgraph. For a bipartite graph the part sizes must be three and four. Hall's condition holds on the smaller part, since a deficient subset together with the nonneighbours of that subset in the larger part would be an independent five-set. In a nonbipartite graph an odd cycle of length five gives $C_5$, and any longer odd cycle gives three disjoint edges. Otherwise take a triangle. An edge outside it finishes, so the other four vertices are independent. Every corner of the triangle has an outside neighbour. If two corners share an outside neighbour $x$, the third either sees $x$, yielding $K_4$, or has a neighbour different from $x$, whose edge is disjoint from the triangle through $x$. If the three outside neighbourhoods are disjoint, they supply a matching of size three.

**Finite lemma.** On seven terminals take one of these four boundary subgraphs, with unused terminals isolated. Add a disjoint five-cycle and one further vertex complete to the seven terminals. For each of $K_4,K_3\mathbin{\dot\cup}K_2,C_5$, if every vertex of the added cycle has at least five terminal neighbours, then the graph contains a $K_7$ minor. The same conclusion holds for $3K_2$ if in addition some cycle vertex has at least six terminal neighbours. All other edges are optional.

**Verification.** Label the terminals $0,\ldots,6$, the five-cycle $7,\ldots,11$ in cyclic order, and the additional vertex $12$. Delete excess cycle-to-terminal edges to leave exactly five terminal neighbours at each cycle vertex, or exactly six at vertex $7$ and five elsewhere in the matching case. It suffices to prove the minor for every resulting attachment. There are $3\cdot21^5+7\cdot21^4=13\,613\,670$ of them. The [certificates](../active/experiments/hc7_seven_cut_odd_cycle_models.json) give required cycle-to-terminal edges and seven disjoint connected branch sets on the graph with just those incidences, the boundary subgraph, the cycle and the seven edges at vertex 12. The [verifier](../active/hc7_seven_cut_odd_cycle_verify.py) checks connectivity and disjointness of the seven bags and all 21 pairwise contacts. It accounts for all attachment choices containing each verified support or a permuted copy. The permutations preserve the boundary edges, the cycle and the position of the six-neighbour vertex when specified. The union covers all attachment choices for each of the four graphs. Run `uv run python3 active/hc7_seven_cut_odd_cycle_verify.py` to reproduce the coverage. Additional edges preserve each minor.

## Lifting the five-cycle model

Take an odd cycle in $C$. Its length is at least five. Partition it into five consecutive nonempty paths. These five connected bags touch in cyclic order and each sees at least five terminals. If a specified $w\in C$ sees at least six terminals, the five bags can include $w$ in one of them. When $w$ is off the cycle, append to a bag a shortest path from $w$ to the cycle that ends in that bag. Its earlier vertices avoid every other bag. The cycle bags, the seven literal terminals and another full component serving as $z$ are disjoint. They give a minor containing the graph of the finite lemma for the boundary subgraph in question. A $K_7$ model there lifts by replacing each of its used vertices by its original connected bag. Therefore $G[T]$ contains none of the first three boundary subgraphs. It must contain $3K_2$, and every vertex of $C$ must have exactly five terminal neighbours.

No vertex of $C$ can have fewer than two neighbours in $C$, by minimum degree seven. If some $v$ had exactly two, its total degree would be seven. Its five terminal neighbours would consequently induce a graph of independence number at most two. Add two isolated vertices to that five-vertex graph. The resulting graph has independence number at most four and cannot contain three disjoint edges. The boundary classification therefore gives one of its other three subgraphs, entirely on the five actual neighbours, contradicting their exclusion from $G[T]$.

We have obtained minimum degree at least three in $C$. Since $T$ contains a three-edge matching, $e_T-\delta_T\ge3$. This follows from $e_T\ge3$ if $\delta_T=0$, and from $2e_T\ge7\delta_T$ otherwise, using integrality when $\delta_T=1$. The earlier inequality gives $e_C\le11$ and $|C|\le7$. A shortest odd cycle in this triangle-free graph is induced and has length five or seven. A seven-cycle would occupy the entire graph with no chord, contrary to minimum degree three. For a five-cycle the other at most two vertices have at most two neighbours each on the cycle by triangle-freeness. All five cycle vertices require an outside neighbour, whereas these vertices supply at most four incidences. This contradiction proves the theorem. ∎
