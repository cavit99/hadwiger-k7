# Independent audit of the two-root Kempe example

## Verdict

GREEN on the finite example and the stated counterexample. The marked count has global minimum one, and the marked class of size six is largest among the minimizers. From the specified minimizing colouring the shortest sequence of single-component Kempe exchanges reaching a joint extension has length two, even when colour 1 must stay missing at the first root throughout.

**Audited revisions.** SHA-256 of the [barrier](hc7_two_root_kempe_minimum.md) is `4c1aa94360a78664f780ead2805a5f4e09541472abf2f967664a86eb1399c5d2`. SHA-256 of its [verifier](../active/hc7_two_root_kempe_minimum_verify.py) is `1d4b3acc449d65d2af3dd73fb044fadf31e0a49a9c8e5420875550527f0d8b7e`. The shipped verifier passed. The independent checks below reconstructed the base edges from the printed table, added the annuli and apices from the written rule, and read the colouring from its printed tuple.

## Root equality and the universal palette

An independent SAT encoding used one variable per vertex and colour, exactly one colour at each vertex, and an inequality per edge and colour. An odd cycle and an even cycle gave the expected opposite results for a two-colour palette. The full graph admitted six colours. Adding equality constraints on vertices 18 and 3 gave an unsatisfiable six-colour instance. A zero marked count for any colouring and omitted colour would extend to a full colouring with these two roots equal, so this test rules out zero over all choices. The given colouring supplies one.

The sixteen vertices adjacent to neither root have respectively 1, 16, 82, 154, 90 and 11 independent subsets of sizes zero through five and none larger, by a separate enumeration of all subsets. Any class attaining the primary minimum has just one vertex outside this set because it misses the first root. Its size is at most six. The marked class attains this with vertices 2, 11, 22, 24 and 30 in the set and vertex 9 outside.

As a cross-check, fixing the colours of the triangle on vertices 0, 1 and 2 to 0, 1 and 2 removes all permutations of a four-colour palette. Blocking each complete assignment on the base produced 284 solutions. Every one separates the roots, and all 284 extend to the planar graph with four colours. Direct SAT tests ruled out five colours on the core, four on the core after removing the marked class, and five after adding the second root to that remainder. The displayed colourings give the matching upper bounds. A five-colouring omitting a neighbourhood colour at the second root would colour the last graph with five. This proves the claimed universal palette. A separate traversal found its complement connected.

## Switches and paths

Independent component traversals found a component meeting both prescribed neighbour colours in each of the ten unmarked pairs. For each marked pair the component containing vertex 9 also contains a neighbour of 18 of the other colour. Its path to 9 can be extended to the two roots by their incident edges. A component also has both of the contacts in the second lock, allowing the same contact vertex where the two sets intersect.

There are 28 individual component switches over the fifteen pairs. Allowing every subset of components of one pair gives 68 choices counted with multiplicity across pairs. Every such switch leaves at least one root seeing all six colours. Exchanging 2 and 3 on vertices 0 and 20, followed by exchanging 1 and 3 on vertex 8, uses actual components in the successive states. Both states still omit 1 at vertex 18. The final state omits 3 at vertex 3 and satisfies every edge after adjoining the roots. The 68-choice check supplies the length lower bound and the explicit sequence gives equality.

## Connectivity and minor exclusion

The planar part has a spherical rotation system with 32 vertices, 90 edges and 60 triangular faces. The face walks use every edge in both directions. The two apices account for the other 61 edges. In any seven-bag complete model at least five bags would avoid both apices. Their mutual contacts would form a planar clique minor of order five, which is impossible. Likewise deleting the at most two apex-containing vertices of any minor leaves a planar graph, and the four-colour theorem supplies six colours in total.

A bit-set traversal verified connectivity after all 35,960 deletions of four vertices of the planar graph, all 1,344,904 deletions of six vertices of the full graph, and all 201,376 deletions of five vertices of the core. Any smaller separating set could be enlarged to the tested order while retaining a vertex in each of two components. The respective minimum degrees 5, 7 and 6 give equality. The seven displayed bags are disjoint and connected and have exactly the twenty required contacts. Connectivity of the core permits the five row bags to absorb all unused vertices while retaining those contacts.

The planar part of the core has maximum degree seven and a matching covering all thirty vertices. An independent deletion therefore leaves at least fifteen of these vertices. A disconnected complement there would give two mutually complete nonempty parts, each of size at most seven. Either surviving apex has a complement neighbour because its two missed vertices are adjacent in the original graph. This verifies the claimed quantifier over all independent deletions of the core.

**Scope and remaining gap.** The example admits joint extensions using distinct root colours, including the displayed one at distance two. It defeats the proposed inference from the locks, five paths and minimum marked count. The obstruction in a seven-chromatic minimum host additionally forbids every joint extension. This internal audit establishes no case closure under that hypothesis.
