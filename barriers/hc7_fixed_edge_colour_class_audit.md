# Separate internal audit of the fixed quotient class

## Verdict

GREEN on the [36-vertex barrier](hc7_fixed_edge_colour_class.md), SHA-256 `32f8034b7db0b090cc779575f490478534ed331fd9a04e882f69c9bf3c87fd7c`, and its [verifier](../active/hc7_fixed_edge_colour_class_verify.py), SHA-256 `38538a9384bcab5ea562df85166a457c07537e47b32059b391e66a5077de5a82`. I found no unresolved assumption in the stated obstruction for one fixed class.

**The universal quantifier.** I reconstructed the planar graph and the root-deleted edge from the ring description. Both apices lie in $H$ and are complete to the old planar vertices. After reserving their two colours, every five-colouring restricts to three colours on the 15 old vertices of $H$. I fixed the triangle $(0,4,5)$ to three distinct colours in that order and enumerated the $3^{12}$ assignments on the remaining vertices. The three surviving words below use names 0, 1, 2 *for the three planar colours*. The vertex order is $0,1,2,4,5,7,8,9,11,12,13,16,17,18,19$.

| Word on the 15 vertices | Path for colour 0 | Path for colour 1 | Path for colour 2 |
|---|---|---|---|
| 012120100121201 | $L$ | $3,4,20$ | $3,2,20$ |
| 020121201202012 | $3,2,20$ | $3,4,20$ | $R$ |
| 021120200212102 | $L$ | $3,2,20$ | $R$ |

Here $L=(3,9,10,11,6,0,20)$ and $R=(3,8,14,19,21,16,10,5,6,1,20)$. Each path alternates between its column colour and the restored sixth colour. The two remaining paths run through 34 and 35. This calculation covers even planar restrictions that might fail to extend across the added rings. The exhibited quotient colouring ensures that the quantifier over five-colourings is nonvacuous. In the last row the two long paths both use vertices 6 and 10, so they cannot automatically supply disjoint branch sets.

**Minor and chromatic checks.** Both apices are complete to the stated odd wheel in the pair deletion, giving the lower bound six. The displayed whole-graph colouring gives the upper bound and deletion of the sixth class costs at most one colour. Any seven pairwise adjacent, disjoint connected bags would leave five avoiding the two apices. Those five would be a clique minor of the plane triangulation. In a general minor, deleting any surviving bags containing an apex similarly leaves a planar minor. The two added rings triangulate a disk with the boundary in the stated cyclic order. The fixed singleton model uses poles 0 and 2, separate from the sparse edge. Its third planar row contains all vertices of the four original rings except 0, 1, 2, together with the retained cap and hexagonal insertion; it is connected and touches 1 and 20 as well as both poles and apices.

**Connectivity.** In a separately generated adjacency table every one of the $1\,947\,792$ six-vertex deletions leaves the graph connected, and every one of the 630 two-vertex deletions leaves the complement connected. The respective minimum degrees 7 and 3 give the upper bounds. In the proof for near-independent deletions, at most one of the 17 disjoint matching edges can lose both ends. A join partition with each part containing a vertex of degree at most seven cannot have more than 14 surviving planar vertices. A part containing no such vertex would have to be the singleton 9. Each missed triple of an apex contains two edges even before considering any deleted vertices outside it.

**Scope.** Changing the exterior sixth class actually can free a colour at an endpoint in this graph. A second proper colouring on $G-xy$, in label order from zero, is
```text
2 3 2 5 3 4 5 4 3 2 5 2 3 2 5 4 3 5 4 3 5 2 0 4 0 1 4 1 3 2 3 2 3 2 0 1
```
It gives colour 5 to both roots and to the exterior set $\{6,10,14,17\}$. The neighbours of vertex 20, excluding 3, see only 0, 1, 2 and 3, so assigning 4 to 20 restores the original edge. This separates persistence on the specified fixed class from persistence on every quotient class. Neither a seven-chromatic host nor an edge shore of minimum rank $(2,2)$ is constructed.
