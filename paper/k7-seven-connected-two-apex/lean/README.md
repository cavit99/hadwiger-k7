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
- [Lemma 5.4 and grouping](Paper2/BoundedWidthSetup.lean) are proved at
  `N₀(w)` from the published KNTW Lemmas 2.1 and 3.4. [Rail records](Paper2/RailRecords.lean)
  are the actual advances and unordered bridge pairs of each slab, proved
  to be unions of fine records. [Normalisation](Paper2/BridgeNormalisation.lean)
  tracks proper reroutings in disjoint connected sets, rules out unstable
  pockets using seven-connectivity, and removes the artificial edges.
  [Stitching](Paper2/NormalisedRailDecomp.lean) preserves the portal contacts
  and bridge stability through the second homogenisation and grouping into
  exactly `100 * (w + 2)^2` fine sections per group.
- The [stationary-neighbour argument](Paper2/HandoffStationary.lean)
  proves the pocket count and the five-stationary exclusion from
  disjoint connected slices. [Stationary exclusions](Paper2/RailExclusions.lean)
  derive those slices from the actual homogeneous rails and rule out an
  all-stationary chain at the required length. The [section carriers](Paper2/SectionComponents.lean)
  show that every moving rail has a moving neighbour and derive the
  flanking blocks from the actual fine sections. [Component bounds](Paper2/ComponentStationary.lean)
  give at most four stationary neighbours for a whole component and
  at most three for a proper connected subset, using an actual bypass
  rail in the latter case.
- [Lemma 5.5](Paper2/ReturnExact.lean) is proved on the common homogeneous
  decomposition at the manuscript interval length `4q+4`. The proof
  classifies actual path pieces, derives the two collars'
  rail arms and clean even sections, and pushes a proposed separator
  of size at most one back to the preliminary host linkage. The
  returned paths use literal edges of the enlarged end graphs and
  unprotected middle rail segments. The four nominated vertices
  are the only permitted contacts with the protected middle rails.
- The [three-handoff model](Paper2/Handoff.lean) handles both return
  pairings. The [routing lift](Paper2/HandoffRouting.lean) preserves
  branch-set ownership. Concrete [crossed paths](Paper2/HandoffTwists.lean)
  and [tunnel detachment](Paper2/HandoffTunnel.lean) supply local routing
  steps, and [the page count](Paper2/SectionCounts.lean) bounds the sum
  of leaf lengths of an isolated claw by 22 under the stated edge and
  degree inequalities. [Three-rail twists](Paper2/RailTwists.lean) build
  the ordered crossing paths inside the actual rail slabs.
  The [clean interval lemma](Paper2/CleanInterval.lean) proves the
  consecutive interval selection at the manuscript constants once
  the occurrence bound for each obstruction type is established.
  [Handoff rails](Paper2/HandoffRails.lean) supply the straight
  handoff edges from the ordered port intervals. The
  [window assembly](Paper2/HandoffWindows.lean) turns seven local crossings
  and their contacts into the actual minor on the protected middle
  rails and the global collar returns. [Occurrence selection](Paper2/HandoffOccurrences.lean)
  bounds twists for each ordered pair of advancing rails, excludes
  advancing triangles, and excludes bridges attaching to three
  advancing rails. [Tunnel crossings](Paper2/TunnelCrossing.lean)
  give the occurrence bound for each ordered tunnel, and
  [clean interval selection](Paper2/CleanAdvancingInterval.lean)
  applies those bounds at the manuscript length. An
  [outside claw contact](Paper2/ClawCrossing.lean) gives the same
  three-handoff minor, including when the contact is at the spine. The
  [claw page separator](Paper2/ClawPage.lean) verifies both dummy-path
  exclusions and the host cut contradiction for an augmented page.
  [Page stability](Paper2/ClawStability.lean) applies KNTW Lemma 2.3
  to the actual augmented graphs. [Exterior fans](Paper2/ClawExteriorFan.lean)
  use a crosscut and Schoenflies to put both real page rails on the
  boundary before applying the two Euler inequalities. The resulting
  [Lemma 5.6](Paper2/GroupedComponentOrder.lean) supplies the clean
  interval and a path or cycle order on each advancing component, with
  at least two rails in every component.
- The endpoint-allowing [section separator](Paper2/SectionSeparator.lean)
  proves the exact neighbour-set saturation, both cases of the escape
  argument, and the resulting `K₇` model. It applies to an advancing
  component with the two-rail attachment property of Lemma 5.6.
  Lean checks the [three cap-cross models](Paper2/CapModels.lean),
  the [24-rung Möbius reduction](Paper2/MobiusPinwheel.lean), and the
  [ordinary 104-rung mould](Paper2/OrdinaryPinwheel.lean). The finite
  models use kernel-checked proofs and lift by minor composition.

- [The disc and annulus drawings](Paper2/GroupedIntervalDrawing.lean)
  combine the verified separator with the published drawing alternatives.
  Localisation applies the alternatives to the entire clean interval.
  The global annulus has two cuffs. [Rooted rings](Paper2/RootedRings.lean)
  build the individual cycle minor models on the induced advancing
  component with both portal contacts. [Annulus cleanup](Paper2/AnnulusCleanup.lean)
  removes unwanted cuff intersections while fixing the portal points.
  [Cylindrical portions](Paper2/CylindricalPortion.lean) carry the
  complementary subgraph, layer minors, and exact seam images. The
  [cyclic closure](Paper2/GroupedCyclicClosure.lean) constructs this
  portion from an actual clean grouped interval. It assigns every seam
  edge to one layer, obtains rooted cycles in those layer graphs and
  registers the annulus drawings at both cuffs. The
  [clean-window cyclic branch](Paper2/GroupedCleanWindow.lean) derives
  the local drawing hypotheses and applies the Theorem 5.3(1) implication
  at length `L - 2`.
- The [disc block argument](Paper2/DiscBlocks.lean) derives an interior
  vertex of degree at most five and counts its actual stationary
  neighbours. [Path marks](Paper2/GroupedPathMarks.lean) construct
  the fans in the block drawings and give a fixed literal pair or
  triple mark in more than `10^4 * (w + 2)^2` separated blocks.
  For an [extreme-rail triple](Paper2/ExtremeTriple.lean), any additional
  stationary vertex has neighbours in the strip only on the far extreme
  rail. The [cap society](Paper2/CapSociety.lean) inherits relative
  four-connectivity and yields a cross in the non-rural case.
  The [rural minor](Paper2/RuralStrip.lean) reroutes anchors through an
  available sector and builds seven disjoint branch sets on the
  rewired cycles. [Frontier ownership](Paper2/RuralRegion.lean)
  proves that a drawn edge entering a sector crosses its boundary only
  at an allowed endpoint.
- [Marked rungs](Paper2/MarkedRungs.lean) give the interior contact and
  its connector inside an actual bridge component. [Ordered ladder
  rails](Paper2/LadderRails.lean) assemble the open ladder and obtain
  exact returns from the common decomposition. [Pinwheel closure](Paper2/TwistedPinwheel.lean)
  uses the two-hub mould for the straight pairing and derives a
  `K₇` minor for the swapped pairing. The
  [off-side pair theorem](Paper2/InternalRailLadder.lean) derives the
  complete marked ladder from either of the two recurring pair types.

The full bounded-treewidth theorem remains an explicit paper obligation.
[The reduction at N₀(w)](Paper2/BoundedWidthReduction.lean) closes both
off-side cases and takes the drawn-cylinder implication of Theorem 5.3(1)
for the cyclic case. Its remaining path premise is the recurring
extreme-rail triple. [The drawn strip and exterior](Paper2/ExtremeStripData.lean)
construct the actual societies for this case, and [cap grid cells](Paper2/CapGridCells.lean)
take their common neighbours from the separated marked blocks.
[The ordinary cap-cross theorem](Paper2/ExtremeCapReindex.lean) constructs
the Figure 4 minor for every cross with four ordinary end contacts,
including both orders of the marked extreme rail. The case in which the
remaining stationary vertex is a cross endpoint is separate.
[Returned rims](Paper2/RuralMarkedRims.lean) realise the two rails,
their marked rungs and collar returns. In a planar graph the returns
are [necessarily straight](Paper2/CrossedRuralRims.lean). The
[facial-disc theorem](Paper2/RuralSectorBoundary.lean) constructs the
seven pairwise disjoint sectors from the actual marked rungs and
produces the minor when all three marked vertices have off-face
neighbours. The rural argument still needs the facial cycle containing
the marked rail and the connected off-face part of the graph.

[Cylinder cap gluing](Paper2/CylinderCapGluing.lean) proves Theorem 5.3(1)
for empty and singleton homogenised contact sets. The singleton case
uses the actual endpoint-allowing separator, the resulting rural caps
and the planar drawing of their union. [The three-contact case](Paper2/CylinderContactCompletion.lean)
builds the (K_7) minor by taking four moving branch sets and three
actual stationary contacts. Theorem 5.3(1) thus reduces to exactly two
common contacts. With no exterior return, the
[middle-shore reduction](Paper2/CylinderTwoCapSplit.lean) gives either
two-apexness by gluing or a cross on the shared middle rim. The
exterior-return and middle-rim cross constructions remain to close
Theorem 5.3.

## Literature inputs

[ExternalInputs](Paper2/External.lean) contains Euler's planar edge bound
and its triangulation case (`Euler`), the general bipartite planar
edge bound (`EulerBipartite`), the planar exclusion of a
five-clique minor (`Wagner1937`), the Four Colour Theorem (`RSST1997`),
Mader's Satz 6 for seven colours (`Mader1968b`), and Mader's all-order
edge bound (`Mader1968a`). The last field records the statement after
Corollary 1.4. The Section 5 fields are `KNTWbdtw` for the [consecutive
record unions](Paper2/Homogenisation.lean) of Lemma 3.4,
`KNTWbdtw_2_1` for the disjoint-path case of Lemma 2.1,
`KNTWbdtw_2_3` and `KNTWbdtw_2_4` for the disk and cylinder drawing
alternatives, `KNTWbdtw_2_5` for the society cross theorem, and
`KNTWbdtw_7_3` for the disc order bound.
`NT2016` records the two-hub instance of (10.2).
[Primary text for the KNTW inputs](https://arxiv.org/pdf/1203.2171v2). The proofs of the corollaries use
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
| `GraphMinor.Surface.PlaneDisc` | 20 |
| `GraphMinor.Planar.Defs` | 178 |
| `GraphMinor.Crossing.PlanarEuler` | 253 |
| `GraphMinor.Wagner.PlanarBridge` | 2,416 |

The introduction uses `GM10.TreeWidth` and the topological plane
embeddings and face definitions of `HP25.Web`. It uses the finite
hypergraph conversion in `Minor.Model` and defines branch sets directly
on Mathlib's simple graphs. Section 5 uses the simple-graph Menger theorem and the proved
Bellenbaum–Diestel lean decomposition theorem. The wider planarity and
Euler developments and Wagner's planarity bridge have larger transitive
dependencies, including 19 `Compute` modules in the Euler and Wagner
closures. The Euler module supplies the bound. The formalisation also
needs the equality characterisation for Corollary 1.4. The project imports only the light
modules above that its proofs use. The disc topology closure supplies the
proved crosscut and Schoenflies theorems for Lemma 5.6. Lake replays five
upstream linter warnings in the pinned `Surface.Crossing` and
`Surface.CrossCut` modules.
[GraphMinor source](https://github.com/mahdi-jfri/GraphMinor/tree/438ee57351039d9a115ab6df0b7f29e9a6923e92).
