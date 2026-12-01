# Independent audit of changing the deficient pair at an edge shore

## Verdict

GREEN.

I reconstructed the row partition and the two transfers and checked them against the [proof](hc7_edge_shore_three_connections.md) with SHA-256

    cc0f924a50496750fb6948e5ba798dab8e8cccc4a595ce48fdabad24b519d286

The [minimum spanning-model proposition](../results/hc7_spanning_deficient_shores.md) has SHA-256 `56f74684c4674f4ee9b5f5eff3ae6640d94d329cba52ee679c297a7ab5e6d54d`, which I verified against its [separate audit](../results/hc7_spanning_deficient_shores_audit.md). Its structural hypotheses hold for the proposed minimum spanning model. It supplies at least two distinct private rows at each end of the edge. The presence of a common neighbour forces a fifth row touching both ends, since the opposite deficient bag is anticomplete to them. This accounts for exactly five rows and puts every common neighbour in the fifth row $R$.

## Three separate connections in the original row

After deleting both deficient bags, the remaining graph is at least three-connected, since the bags together have at most four vertices and the host is seven-connected. The common neighbours and the union of the four private rows are disjoint sets of sizes at least three and four. Deleting at most two vertices still leaves a member of each set and a path between them. The set version of Menger's theorem thus yields three vertex-disjoint paths with separate start and end vertices. On each path the prefix before the first private-row vertex starts in $C$, lies entirely inside $R$, and ends at a neighbour of that private row. This remains true for a one-edge path, whose prefix is a singleton. Taking prefixes preserves all disjointness. The three first hits may be in just one private row.

Successively adding adjacent unused row vertices keeps all three prefixes in separate connected pieces and exhausts $R$ by connectivity. Consequently each piece still contains a common neighbour and still touches some private row. Edges of $R$ make the three-piece adjacency graph connected.

## Ownership and the new seven bags

Suppose a piece $U$ can be removed while leaving the other pieces connected. If at most one external bag has every one of its contacts with $R$ in $U$, transfer $U$ to that bag, or to any touched external bag when there is none. The receiving bag gains a common neighbour. The remainder of $R$ touches the enlarged bag across the split and touches all four other external bags through contacts it retained. It contains a common neighbour of its own. Receiving $U$ in the opposite shore completes the missing edge. Receiving it in a row formerly private to $u\in\{x,y\}$ enables a second transfer, moving $u$ into its other private row. The other pole touches this last row through $xy$, and touches the first enlarged row through $U$. Both rows originally private to the surviving pole remain untouched. The opposite shore keeps its order, and the spanning partition strictly improves its sorted pair. Both outcomes contradict the hypotheses.

Each removable piece therefore owns at least two external labels. Different pieces have disjoint owned labels because each of the five external bags touches $R$. A triangle on the three pieces would require at least six labels. In the resulting three-vertex path, the two end pieces own at least four different labels between them. A private label touched by the middle piece cannot belong to either end. There are exactly five labels, so each end owns exactly two, and the sole label absent from the ends is private. This counting argument permits shared contacts and repeated labels on the three original paths. One end $U$ owns $B$ and a private row $F$. Let $u$ be the pole touching $F$, let $v$ be the other pole, and let $F'$ be the second row private to $u$.

The five external bags form a clique model even after enlarging $B$ by $U$ and $F$ by $u$. Both enlargements are disjoint and connected. Among these five, $R-U$ retains its contacts to all except possibly the two enlarged bags. An edge of the row split connects it to $B\cup U$, and its common neighbour gives an edge to $F\cup\{u\}$. This makes a six-bag clique model. The remaining singleton $v$ touches both $B\cup U$ and $R-U$ through their different common neighbours, the enlarged $F$ through $uv$, and each of its two original private rows. Privacy makes it anticomplete to $F'$. These seven bags cover the host exactly, as $U$ came from $R$ and $u,v$ comprised the old edge shore.

## Rank and chromatic scope

The new sorted pair $(1,|F'|)$ precedes $(2,2)$ for every positive size of $F'$. There is no requirement to bound the second coordinate in that comparison. With original rank $(1,2)$, a singleton $F'$ would give a strict decrease to $(1,1)$. Otherwise the construction can give equal or larger rank, and the proof asserts only the corresponding lower bound on the selected $|F'|$. No assertion that both shores become singletons is needed.

At rank $(2,2)$ either shore can be taken first, so each of the two edges has at most two common neighbours. In a five-colouring of the deletion, choose a colour absent from those neighbours, recolour the neighbours of the first pole in that colour with a fresh sixth colour, and assign the vacated colour to the first pole and the sixth to the second. This would colour the host. The minor hypothesis provides a six-colouring of the deletion, proving equality. I found no unresolved assumption in the theorem. The rank $(2,2)$ case with at most two common neighbours per shore and six-chromatic deletions remains possible under the conclusion.
