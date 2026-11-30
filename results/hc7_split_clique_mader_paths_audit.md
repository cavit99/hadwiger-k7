# Separate internal audit of the five disjoint paths theorem

## Verdict

GREEN.

The path-packing theorem and both corollaries pass independent mathematical reconstruction. The hypotheses suffice for every choice of the triangle vertex and the four distinct exterior vertices. The proof applies to graphs of arbitrary finite order.

**Audited source.** [Five disjoint paths from a split-clique neighbourhood](hc7_split_clique_mader_paths.md), SHA-256 on 30 November 2026

```text
583fcefe2a0f3ff78c8e12d771dc1c58d5badb9bcce9d1733ed67ab2a5290f14
```

The initial mathematical reconstruction covered revision `3b315b4026146ca1479885b5adf2ae7ddb76c2764b3c018640693bb4f200109f`. I checked the subsequent change to the status line, the author PDF link and the minimum-shore reference. The theorem statements and proofs agree across both revisions.

The published input is the set-valued form of Mader's theorem, attributed to Robertson, Seymour and Thomas. Its parameter `k=5` counts fully vertex-disjoint paths, and its obstruction permits `W` to contain terminals. Both the boundary condition on `X_i` and the internal-edge condition in `J−W` appear in the stated lemma. The other external fact used is the vertex version of Menger's theorem. [Niu and Zhang, *Cliques, minors and apex graphs*, Lemma 3.2, p. 4097](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/DM-2009-Apex.pdf#page=4)

## Reconstructing the capacity bound

Take `J=G−{u,p}`, `R=P−{p}`, and suppose there is a certificate of cost at most four. Remove `W` and the edges internal to individual cells. Each remaining component meets at most one of the three terminal sets, since a path in that component between two classes would violate the internal-edge condition. Every vertex in a component meeting a terminal lies in some frontier `X_i`. Indeed, every vertex outside the frontiers is an isolated nonterminal after the edge deletions.

A path between the reachable sets of different classes must leave a component of this edge-deleted graph. It uses some deleted edge, whose two ends are in a single cell. The maximal consecutive portion of the path in that cell containing the edge has distinct ends. Each end is either an endpoint of the whole path and hence in a frontier, or incident to an edge to a different cell and hence in the frontier of this cell. This proves the two-vertex charge even when the path starts in the cell, ends there, or revisits the cell. Assign each path to just one such frontier. Disjoint paths assigned there use disjoint pairs, giving the floor bound separately for each frontier.

Put `w=|W|`, so `w≤4`. For any one reachable set, the other two contain at least `6−w` distinct terminals between them. The disjoint sets version of Menger in the `(5−w)`-connected graph `J−W` gives `5−w` paths to their union whenever the first set has at least `5−w` vertices. The charge bounds the number by `4−w`. Thus each reachable set has at most `4−w` vertices. Counting the surviving members of `D` and then of `Q` forces `W⊆D` and `W⊆Q`. Their disjointness forces `W` empty for every such certificate, and their reachable sets are exactly `D` and `Q`.

An empty frontier would isolate its nonempty terminal-free cell from all ten terminals in connected `J`. For an even positive frontier, moving one frontier vertex to `W` decreases the floor term by one and increases `|W|` by one. The shrunken cell still contains a vertex. The surviving exterior edges still have frontier ends, the surviving terminals are still on frontiers, and every good path avoiding the moved vertex retains its former internal witness edge. Thus all certificate axioms persist, contradicting the conclusion that every certificate has empty `W`.

## Eliminating the remaining cell sizes

In a cell of frontier size at most five, all neighbours in `J` of its interior are in the same cell. Every surviving neighbour of `u` belongs to a terminal set. The interior therefore has boundary in `G` contained in `X_i∪{p}`. The vertex `u` is outside this set and the cell, so a nonempty interior gives a cut of size at most six. This proves the cell equals its frontier. The argument permits arbitrary neighbours of `p` in the interior.

Every intercell neighbour of a `D` vertex is in `D`, and the corresponding assertion holds for `Q`. Each vertex of these two sets sees at most one of `u,p`, because `D` misses `p` and `Q` misses `u`. A cell with at most three frontier vertices allows total degree at most `2+3+1=6`. A singleton containing an `R` vertex would put all its `J` neighbours in its reachable set, whose size is at most four including the vertex itself. Seven-connectivity excludes both situations by minimum degree.

Consequently eight terminals need frontiers of size at least five. With odd frontier sizes and total floor budget four, one such frontier must have size nine, or the only such frontiers are two of size five. In the first case every other frontier is a singleton, so both `R` terminals would also have to fit in the nine-vertex frontier. In the second case each five-vertex cell equals its frontier and all ten of its combined slots are terminals. If one contains `k` members of `D`, any of these has degree at most `4+(4−k)+1`, forcing `k≤2`. The same bound applies to `Q`, so each cell contains two from each four-element class and one from `R`. A `D` vertex misses this `R` vertex in its own cell. Its degree is then at most six. This excludes the last certificate.

## Branch sets, criticality and scope

The ten endpoints of the five disjoint paths exhaust all ten terminals. Thus none can be internal to another path. Counting endpoints gives three `D–Q` paths, one `D–R` path and one `Q–R` path. Under the first corollary's added adjacency assumptions, all pairs of paths sharing an endpoint class have adjacent ends in that clique. The two paths of types `D–R` and `Q–R` touch at their distinct `R` ends via the edge of `R`. The singleton `u` touches each path through `D` or `R`, the singleton `p` touches each through `Q` or `R`, and `up` joins the singletons. All seven branch sets are connected and disjoint. The path theorem permits arbitrary exterior `Q`; the clique and `p`-adjacency assumptions enter at this minor construction.

When `p` has degree seven, its four remaining neighbours are outside `N[u]` since it misses `D`. If two were nonadjacent, together with `u` they would be an independent triple in `N(p)`. Contracting the connected star on `p` and the triple gives a proper minor. Giving the triple the contracted colour is valid in `G−p`, since every exterior neighbour of the triple was adjacent to the contracted vertex. At most five colours occur on the seven neighbours of `p`, so `p` can be restored. This confirms the use of criticality in the second corollary. At the referenced singleton minimum shore, fullness gives six neighbours on the cut, two of them the other triangle vertices, and `u` supplies the seventh. [Minimum-shore construction](../active/hc7_split_clique_global_colour_lifts.md#minimising-a-shore-while-retaining-the-root-placements)

I found no unresolved assumption in either corollary or in the packing theorem. The split-clique host with all three exterior neighbour sets four-clique-free remains open. The audit establishes an internal verification of the stated case.
