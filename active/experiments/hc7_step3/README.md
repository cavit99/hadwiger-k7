# Exact attachment searches for two singleton shores

**Computer-assisted finite result.** For the fifteen labelled six-chromatic cores and five-bag partitions below, every pair of root neighbourhoods satisfying the static hypotheses gives a proper six-colouring or a $K_7$ minor. The host orders range from 13 to 28. Each core is at least five-connected. All thirty exhaustion proofs and their individual graph witnesses are saved. A second checker builds a different SAT encoding from the witness meanings and obtains the same exhaustion. [Graph and row data](cores.json) · [Witnesses](witnesses) · [Solver, encodings and replay commands](SOLVER.md)

Both roots are nonadjacent and each meets every row. The static hypotheses are $\alpha(G)\ge3$, $\delta(G)\ge7$, $\lceil7n/2\rceil\le e(G)\le5n-15$, and $\alpha(G[N(v)])\le d(v)-5$ at every vertex. There are separate runs with connectivity thresholds six and seven. None of the threshold-six proofs used a separator clause. Consequently the displayed colouring-or-minor conclusion for these particular inputs already follows from the static hypotheses. The proofs quantify over all labelled attachments to each supplied partition. They impose no bound on the orders of other possible cores.

## Witness table

The numbers count solver proposals with a stored colouring or minor. A single witness can rule out many attachments. The final column counts separator clauses also learned from minor proposals in the threshold-seven run. A zero/zero row means the static conditions themselves are inconsistent on that input.

| Core and fixed partition | Core order | Colour, κ≥6 run | Minor, κ≥6 run | Colour, κ≥7 run | Minor, κ≥7 run | Separator clauses |
|---|---:|---:|---:|---:|---:|---:|
| Cube of the 11-cycle | 11 | 38 | 0 | 38 | 0 | 0 |
| 10-vertex antiprism joined to an edge | 12 | 1 | 0 | 1 | 0 | 0 |
| Klein-bottle graph 3 with one false twin | 11 | 0 | 0 | 0 | 0 | 0 |
| 9-cycle joined to a triangle | 12 | 0 | 0 | 0 | 0 | 0 |
| Mycielskian of $K_5$ | 11 | 0 | 0 | 0 | 0 | 0 |
| Line graph of a seven-vertex overfull graph | 16 | 35 | 0 | 35 | 0 | 0 |
| Klein-bottle graph 3 with two false twins | 12 | 0 | 0 | 0 | 0 | 0 |
| Cube of the 11-cycle with one false twin | 12 | 14 | 13 | 14 | 13 | 0 |
| 14-vertex antiprism joined to an edge | 16 | 1 | 4 | 0 | 4 | 4 |
| Twice iterated Mycielskian of $K_4$ | 19 | 0 | 0 | 0 | 0 | 0 |
| Line graph of a nine-vertex overfull graph | 21 | 224 | 0 | 224 | 0 | 0 |
| Matched five-clique and icosahedron construction | 17 | 0 | 2 | 0 | 2 | 2 |
| 22-vertex antiprism with two face vertices, joined to an edge | 26 | 0 | 0 | 0 | 0 | 0 |
| Two copies of the apex over the cube of the 11-cycle | 15 | 4 | 7 | 4 | 7 | 0 |
| Same construction with one edge moved | 15 | 8 | 4 | 8 | 4 | 0 |
| **Totals** | | **325** | **30** | **324** | **30** | **6** |

The Klein-bottle seeds extend graph 3 in the authors' data by adding vertices with the same open neighbourhood as a specified vertex. For the order-26 seed, a vertex inserted in a face has four mutually nonadjacent rim neighbours and final degree at most eight. It violates the neighbourhood bound under every attachment. The order-12 twin of the cubed cycle already has a $K_7$ model inside the core, with bags `0 | 1 | 2,4 | 3,5 | 6,9 | 7,10 | 8,11` in the supplied coordinates. The 13 minors in that row can therefore also be explained without either root. [Kawarabayashi, Král’, Kynčl and Lidický’s graph data](https://kam.mff.cuni.cz/~bernard/klein/) · [Seed generator](cores.py)

## A seven-connected example with both root-deletion colourings

Take two copies of $K_1\vee C_{11}^3$, writing the cycle vertices as $0,\ldots,10$ and the apex as $u$. Identify the apices and the six vertices $0,1,2,3,4,10$ across the two copies. The two roots are $a=4$ and $b=10$. In the second copy replace $u5'$ by $05'$. The result has 17 vertices, 70 edges, minimum degree and connectivity seven, and clique number five. Its 15-vertex core has chromatic number six and connected complement. The graph satisfies all the static conditions and deleting either root gives a six-colouring. The first copy is seven-chromatic since an independent set of $C_{11}^3$ has at most two vertices. The certificates give actual colourings and all attachment and branch-set coordinates. [Seventeen-vertex example](witnesses/double-torus-rerouted.example.json) · [Control with the original apex edge](witnesses/double-torus-apex.example.json)

The core genuinely excludes $K_7$. Its two parts intersect in the clique $0,1,2,3,u$. On each part, deleting $u$ and the local copy of vertex 5 leaves the same planar graph, as checked by the generator. A graph made planar by two deletions cannot have seven clique-minor bags, since at least five bags would avoid both deleted vertices. A clique sum of two such graphs still excludes $K_7$: a seven-bag model has a bag missing the five-clique, all bags missing the clique must lie on that same side, and every bag meeting the clique can be restricted to that side. Its clique vertices reconnect its surviving pieces and supply all contacts to other bags meeting the clique.

There is an explicit construction in any seven-connected attachment on this fixed core. Delete the five-clique and both roots. Each of the two resulting components must touch every vertex of the seven-set, since losing even one contact would give a cut of size at most six. Use the five clique singletons, one whole component, and the other component together with either chosen root. These seven disjoint connected bags are pairwise adjacent. In particular, two attachment edges at the chosen root, one into each component, suffice for this choice of bags.

On the two supplied partitions, a two-edge explanation also works at lower connectivity. In the stored coordinates the singleton row $\{1\}$ must meet both roots. Core vertex 7 has just six neighbours, namely $0,4,5,6,8,9$, so at least one root $r$ sees it. The seven bags `0 | 1 | 9 | 2,4 | 3,5 | 6,8 | 7,r` give a $K_7$ minor using only $1r$ and $7r$. This covers **all** attachments satisfying the row and minimum-degree conditions on either of these two cores, including six-colourable attachments.

The saved cuts give a second description. Each of the four minor cuts for the rerouted example uses the same five bags `0 | 1 | 2 | 9 | 3,4`. Up to exchanging the roots, every seven-chromatic admissible attachment contains one of the following two pairs of supports.

| Neighbours required of one root | Neighbours required of the other |
|---|---|
| $0,1,2,6$ | $1,6,9,10$ |
| $0,1,2,6$ | $2,4,6,14$ |

These supports are inclusion-minimal for their *saved bags*. The preceding two-edge construction uses different bags. On this example, separate root colourings, high connectivity and a $K_7$-minor-free core all coexist with a $K_7$ minor in the full graph. The particular five-clique separator explains the seven-connected case. A general singleton core need not have that separator.

## Independent reproduction

From the repository root run the commands in the [solver notes](SOLVER.md) for the archived proofs and use the following command for the second encoding:

```sh
UV_CACHE_DIR=/tmp/hadwiger-k7-uv-cache uv run python3 active/experiments/hc7_step3/check_coverage.py active/experiments/hc7_step3/cores.json active/experiments/hc7_step3/witnesses
```

The independent checker verifies the colourings, each fixed model and its edgewise-minimal support. Its own colour-class backtracking checks the negative colourability claims. It rebuilds the master with totalizer cardinalities, checks neighbourhood independence by counting outside maximal stable sets, expands each colouring cut into the 36 pairs of missing colours, and solves the residual formula with CaDiCaL. Each of the thirty lines ends in `independent formula UNSAT`.
