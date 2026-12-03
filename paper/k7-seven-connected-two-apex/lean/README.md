# Lean formalisation of Paper 2

[Theorem 1.1](Paper2/Parameters.lean) assembles the high-tangle and
bounded-treewidth conclusions at the manuscript threshold
`N₀ (max 1 (3 * θ - 1))`. Both conclusions are explicit fields of
`PaperObligations`. The treewidth-to-tangle implication is proved using
Robertson–Seymour's Graph Minors X (5.2) from GraphMinor, which suffices in
place of the manuscript's application of bramble duality.

The proofs of [Corollaries 1.2 and 1.3](Paper2/Corollaries.lean) and
[Corollary 1.4](Paper2/Extremal.lean) take the resulting large-order
theorem at that same threshold. They prove the degree bound after
deletion, the colouring extension, and the edge bound and equality case.
The equality case records the actual two vertices of the join in the
host and proves five-connectivity of the induced remainder. The
converse proves seven-connectivity and the exact edge count for the
join, and extracts a five-bag minor in the remainder from a hypothetical
seven-bag model. The finite-representative lemma applies to both
strict order bounds.

## Section 5

- [Lemma 5.1](Paper2/AdhesionChain.lean) is proved at the stated order
  bound. [Bag suppression](Paper2/ReduceLean.lean) preserves leanness,
  [the branching bound](Paper2/BranchTree.lean) uses the explicit
  `K₆,₆` minor argument, and [the tree-path bound](Paper2/TreeVolume.lean)
  supplies the required number of adhesions. The linkage visits the
  adhesions in order, allowing the same contact at successive
  adhesions. [Linear sections](Paper2/ChainSections.lean) have the
  selected adhesions as their actual portals, with both incident sections
  strictly larger. `boundedTreewidth_of_linked_sections` reduces the exact
  `N₀(w)` theorem to the closure of these linked sections.
- The [stationary-neighbour argument](Paper2/HandoffStationary.lean)
  proves the pocket count and the five-stationary exclusion from
  disjoint connected slices. It also gives the four-stationary
  completion for three pairwise adjacent moving bags.
- The [Return Lemma routing](Paper2/Returns.lean) proves the disjoint
  paths across clean even sections, pure stationary routing, and
  reassembly from balanced directed pieces.
  [Path splitting](Paper2/ReturnSplitting.lean) preserves darts and
  owns each piece's interior on a specified shore.
- The [three-handoff model](Paper2/Handoff.lean) handles both return
  pairings. The [routing lift](Paper2/HandoffRouting.lean) preserves
  branch-set ownership. Concrete [crossed paths](Paper2/HandoffTwists.lean)
  and [tunnel detachment](Paper2/HandoffTunnel.lean) supply local routing
  steps, and [the page count](Paper2/SectionCounts.lean) bounds the sum
  of leaf lengths of an isolated claw by 22 under the stated edge and
  degree inequalities.
- The endpoint-allowing [escape linkage](Paper2/BridgeEscape.lean)
  proves the three-path Menger step and the two exits on one rail.
  Lean checks the [three cap-cross models](Paper2/CapModels.lean),
  the [24-rung Möbius reduction](Paper2/MobiusPinwheel.lean), and the
  [ordinary 104-rung mould](Paper2/OrdinaryPinwheel.lean). The finite
  models use kernel-checked proofs and lift by minor composition.

The full bounded-treewidth theorem still requires a common stabilised
rail decomposition, including the global bridge rerouting and both
collars' transferred incidences. The remaining proof must derive the
drawn section and cylinder hypotheses, assemble the cap and pinwheel
models in the host, and close the rural sector case. Sections 2–4 remain
open in Lean.

## Literature inputs

[ExternalInputs](Paper2/External.lean) contains Euler's planar edge bound
and its triangulation case (`Euler`), the planar exclusion of a
five-clique minor (`Wagner1937`), the Four Colour Theorem (`RSST1997`),
Mader's Satz 6 for seven colours (`Mader1968b`), and Mader's all-order
edge bound (`Mader1968a`). The last field records the statement after
Corollary 1.4. The Section 5 fields are `KNTWbdtw` for the [consecutive
record unions](Paper2/Homogenisation.lean) of Lemma 3.4 and `NT2016`
for the two-hub instance of (10.2). The proofs of the corollaries use
the literature fields for planarity, colouring and connectivity
together with the large-order theorem.

## Reproduction

The manifest pins GraphMinor at
`438ee57351039d9a115ab6df0b7f29e9a6923e92`, Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and Lean at `v4.35.0`.
From this directory, materialise the pinned packages and download the
targeted Mathlib cache before building.

```sh
export LEAN_NUM_THREADS=6
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update --keep-toolchain
xargs lake exe cache get < cache-roots.txt
lake --fail-fast build
lake env lean -j 1 Verify.lean
```

Lake 5.0.0 rejects `lake build -j 6`. The runtime setting above caps
the worker threads. The default build targets are `Paper2` and `Verify`.
[Verify.lean](Verify.lean) prints the trust dependencies. The introduction's
theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## GraphMinor dependency

The import counts below include each requested root module and its
transitive GraphMinor source files. Mathlib archives are cached separately.

| Root | GraphMinor files |
| --- | ---: |
| `GraphMinor.Statement` | 1 |
| `GraphMinor.Minor.Model` | 3 |
| `GraphMinor.Menger.Basic` | 3 |
| `GraphMinor.Menger.SimpleGraph` | 2 |
| `GraphMinor.Thomas.LeanDecomp` | 8 |
| `GraphMinor.GM10.TreeWidth` | 11 |
| `GraphMinor.HP25.Web` | 5 |
| `GraphMinor.Planar.Defs` | 178 |
| `GraphMinor.Crossing.PlanarEuler` | 253 |

The introduction uses `GM10.TreeWidth` and the topological plane
embeddings and face definitions of `HP25.Web`. It uses the finite
hypergraph conversion in `Minor.Model` and defines branch sets directly
on Mathlib's simple graphs. Section 5 uses the simple-graph Menger theorem and the proved
Bellenbaum–Diestel lean decomposition theorem. The wider planarity and
Euler developments have larger transitive dependencies, including
`Compute` modules for the latter. The project imports only the light
modules above that its proofs use. [GraphMinor source](https://github.com/mahdi-jfri/GraphMinor/tree/438ee57351039d9a115ab6df0b7f29e9a6923e92).
