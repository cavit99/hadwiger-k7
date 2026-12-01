# All five edge Kempe paths persist under every recolouring of a fixed quotient remainder

**Status.** Explicit counterexample to fixed-class Kempe extraction. The connectivity and finite colouring assertions have a reproducible construction check.

**Claim refuted.** In a seven-connected graph let an edge `xy` have codegree at most four and six-chromatic deletion `J`. Suppose a six-colouring of the contraction has a nonempty exterior class `S` of the contracted colour, leaving a five-chromatic graph `H=J−S` with connected complement. In *every* five-colouring of `H`, restore the sixth colour to `S∪{x,y}` in `G−xy`. Even if all five bichromatic subgraphs using the sixth colour then contain an `x`–`y` path, `G` need not have a `K7` minor. The paths make each root neighbourhood colourful in every five-colouring of this same `H`.

## Construction

Start with four pentagons. Ring `r` has vertices `5r+i`, in cyclic order, for `0≤r≤3` and `0≤i<5`. Between successive rings join index `i` on the outer ring to indices `i,i+1` on the inner ring, modulo five. Cap the first and last rings with vertices 20 and 21, respectively. Flip the edge 10–14 to 9–15. Remove vertex 15, whose neighbours now form the hexagon 10, 9, 14, 19, 21, 16 in order. Fill this face with the rings 22 through 27 and 28 through 33 and the cap 15. In each hexagonal annulus join outer index `i` to inner indices `i,i−1` modulo six. This defines the plane triangulation `P`. Add adjacent apices 34 and 35. The first sees all of `P` except 22, 23, 24 and the second all except 25, 26, 27.

The host is seven-connected with three-connected complement. It has no `K7` minor because five bags would avoid both apices and give a `K5` minor in the plane. Every minor is six-colourable by removing the at most two bags containing apices, four-colouring the remaining planar minor and restoring those vertices in fresh colours.

Even deleting any set inducing at most one edge leaves connected complement. The planar part has a perfect matching of size 17. Such a deleted set uses both ends of at most one matching edge, leaving at least 16 planar vertices. A disconnected complement on those survivors would give a complete join. Every planar degree is at most seven except vertex 9, of degree eight. If both join factors contain an ordinary vertex, each has size at most seven. If one factor is the singleton 9, the other has size at most eight. Either contradicts the survivor count. Each surviving apex retains a complement neighbour since its missed triple spans two edges.

Take `x=3`, `y=20`. Both have degree seven and their common neighbours are 2, 4, 34 and 35. The deletion `J` contains the five-wheel centred at 17 with rim 11, 12, 18, 21, 16, complete to the adjacent apices. Hence `χ(J)=χ(G)=6`. A spanning model of rank `(1,1)` uses deficient singleton bags 0 and 2 and the five bags 1, 20, `P−{0,1,2,20}`, 34 and 35. Here `xy` is a sparse host edge. This example does not supply a minimum-rank model with `xy` as a deficient bag.

## One fixed quotient class

Use colour names 0 through 5. Take the class of colour 5 in `G−xy` to be `{x,y}∪S`, where `S={6,10,14,21,32}`. The [checker](../active/hc7_fixed_edge_colour_class_verify.py) supplies an explicit proper colouring with this class and another colouring of the entire original graph. It also verifies that the complement of `H` is connected. The graph `H` is five-colourable by the displayed colouring and needs all five colours since giving `S` one additional colour must suffice for the six-chromatic `J`.

Let `O={0,…,21}−{15}`. In any five-colouring of `H`, permute the colour names to give the two apices colours 0 and 1. Every vertex of `O∩H` sees both, so it uses colours 2, 3 and 4. There are exactly 18 labelled proper three-colourings on these 15 vertices. For each of them, restoring 5 to `O−H` gives all three required bichromatic paths in `(G−xy)[O]`. The checker branches over every available colour at its next vertex and tests reachability in each induced two-colour subgraph. The paths of colours 0 and 1 use the respective apices as their sole internal vertices. This proves persistence under arbitrary five-colourings of the whole remainder, including those differing from the displayed colouring outside `O`.

In particular, no sequence that keeps this entire sixth class fixed while recolouring the remainder can prepare a two-colour switch separating the ends. A seven-chromatic minimum host would require the same obstruction for **every** possible quotient class. The construction tests one such class. It sharpens the [two-colouring pivot example](hc7_edge_shore_prescribed_pivot.md), which attains its palette and path conditions in different colourings, while leaving the rank-specific codegree-two case open.

## Verification

Run `uv run python3 active/hc7_fixed_edge_colour_class_verify.py`. The check uses NetworkX for graph operations and exhaustive recursion for the 18 restrictions. It verifies both displayed colourings, the spanning bags and all five paths across all restrictions.
