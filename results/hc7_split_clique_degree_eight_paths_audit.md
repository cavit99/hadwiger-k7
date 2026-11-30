# Separate internal audit of the six-path construction at degree eight

## Verdict

GREEN.

The six-path theorem and its clique-minor corollary pass independent mathematical reconstruction. The packing reserves an actual neighbour of the chosen triangle vertex. In the corollary that neighbour repairs a missing edge of the minor model while preserving all six other branch sets.

**Audited source.** [Reserving an exterior neighbour at a degree-eight triangle vertex](hc7_split_clique_degree_eight_paths.md), SHA-256 on 30 November 2026

```text
bbcc0c5cb92691695f36547e2be8c2487e1f6527f4009ead113385123a20f135
```

The structural theorem assumes a finite simple seven-connected graph, the stated split neighbourhood at `u`, degree eight at `p`, and degree at least eight at the other two triangle vertices. It makes no assumption on the edges induced by the five exterior neighbours `T`. The minor corollary adds that the complement of `G[T]` has maximum degree at most one. Seven-chromaticity and six-colourability of all proper minors allow the two degree assumptions on `R` to be dropped in that corollary. The external inputs are vertex Menger and the set-valued version of Mader's theorem. [Niu and Zhang, *Cliques, minors and apex graphs*, Lemma 3.2, p. 4097](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/DM-2009-Apex.pdf#page=4)

## The separator and capacity

With packing parameter six, the integral obstruction has cost at most five. After removing all cell-internal edges from `H−W`, a component cannot reach two terminal classes. An interior vertex is an isolated nonterminal in this graph. A path between different reachable classes must use an edge internal to some cell. Its maximal consecutive subpath inside that cell containing this edge starts and finishes at distinct frontier vertices. A whole-path endpoint is already in a frontier, and any other end has a path edge to the outside of the cell. Assigning one such disjoint pair to each path justifies the sum of the individual floor terms.

The complement of each class among the twelve terminals contains at least seven terminals. In the `(6−w)`-connected graph `H−W`, Menger therefore gives `|A_S|≤5−w` for each reachable set. The five-element class forces `W⊆T`. Since the four members of `D` survive, `w≤1`. For a certificate maximizing `w`, moving one vertex of an even positive frontier into `W` offsets the change in its floor term. Every path surviving this move keeps its internal witness edge. No moved vertex is counted as an external cell neighbour. An empty frontier would isolate a nonempty cell from all surviving terminals. Thus all frontiers have positive odd size.

For `w+|X_i|≤6` the cell interior would have boundary in `G` contained in `W∪X_i`, since `u` has only terminal neighbours. The surviving vertex `u` witnesses the other shore. Hence the cell equals its frontier. No terminal lies in a singleton cell, since all its neighbours outside `W` would be in its reachable set and its degree in `H` would be at most four. In a size-three cell an `R` vertex would have degree in `H` at most `2+(|A_P|−1)+w≤6`, below the assumed seven. Every surviving `t∈T` lies in the same cell as `p`, since the edge `pt` itself joins different classes and must have an internal witness edge.

## Both values of the cut size

If `w=1`, the cell containing `p` holds at least five frontier vertices. The remaining floor budget is four. If its frontier size is five, its vertices are `p` and all four surviving `T` terminals. Here `A_T=T−W`, so a `T` vertex has degree in `H` at most five, including its possible neighbour in `W`. If its size is seven, outside it the budget allows at most one triple and otherwise singletons. Both `R` vertices must join the seven-vertex frontier. This fills those seven slots while four `D` terminals still require at least four outside slots. If its size is nine, all eleven surviving terminals must use the nine slots. No larger odd size fits the budget.

With `w=0`, the cell containing `p` has six prescribed frontier vertices, so its odd size is seven, nine or eleven. At eleven there is no second nonsingleton frontier and twelve terminals have to fit. At nine both `R` vertices join it. The three remaining slots in a possible outside triple must hold three `D` vertices. Each of their neighbours in `H` is in `A_D`, including both its cellmates, which gives degree at most four. At seven at least one `R` is outside the `p` cell and needs a second frontier of size at least five. Its size must be five, and these two frontiers contain all twelve terminals. The five-vertex cell equals its frontier. All its vertices belong to `D∪R`, and some belong to `D`. Such a vertex misses its cellmates in `R`. Every remaining neighbour belongs to `A_D`, again contradicting minimum degree. Neither argument requires the interior of a cell of size seven, nine or eleven to be empty.

## Endpoints, ownership and the matching hypothesis

All twelve ends of the six disjoint good paths are distinct. A terminal internal to one would leave fewer than twelve available ends. The first neighbour along the path at `p` is in `R∪T=N_H(p)` and is therefore a terminal. The path stops at that neighbour, which must be in `T` because `R` shares the terminal class of `p`. Removing this single-edge path releases both `p` and `x`. The remaining endpoint totals `4,2,4` on `D,R,T−{x}` force exactly three `D–T`, one `D–R` and one `R–T` path.

Take those five paths and the two singleton centres. Both centres have an edge to each path through its ends. All paths meeting `D` touch there, and the two meeting `R` touch by the edge of `R`. The only contacts left to verify are from the `T` end `s` of the `R–T` path to the three `D–T` branches. If `s` misses a `T` end `y` of one of these paths, the matching hypothesis gives each of `s,y` exactly one nonneighbour in `T`, namely the other. The released vertex `x` is distinct from both and lies outside all seven sets. Assigning it to the branch at `s` preserves connectivity by `sx` and adds the edge `xy` to the branch at `y`. The two other `D–T` branches already met `s`. This gives every required adjacency in one model.

For the critical-host implication, a vertex of `R` has degree at least seven by connectivity. At equality the previous critical-host corollary applies with that vertex in the role of the chosen triangle vertex. I checked its proof and adjacent audit at hashes `583fcefe2a0f3ff78c8e12d771dc1c58d5badb9bcce9d1733ed67ab2a5290f14` and `01224c86ab516b9040f4ed299121f868ae87b34914377ebb57d0e3ff76a8edfb`, respectively. Otherwise the structural degree hypotheses hold. [Five-path theorem](../results/hc7_split_clique_mader_paths.md) and [its separate audit](../results/hc7_split_clique_mader_paths_audit.md).

I found no unresolved assumption in the stated theorem or corollary. The case `T=K_{2,2,1}` genuinely falls outside the exterior four-clique corollary because selecting one vertex from each of its three parts is the largest clique. General five-vertex exterior graphs can have several missing edges at a vertex. The argument establishes the packing there and leaves the clique-minor completion open.
