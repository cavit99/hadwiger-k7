# Lean formalisation of Paper 2

[Theorem 1.1](Paper2/Parameters.lean) assembles the high-tangle and
bounded-treewidth conclusions at the manuscript threshold
`N₀ (max 1 (3 * θ - 1))`. The
[integrated Section 5 proof](Paper2/Integration/BoundedTwUnconditional.lean)
discharges `BoundedTreewidthConclusion` unconditionally.
`theorem_1_1_of_highTangle_unconditional` takes `HighTangleConclusion` as
its sole premise. The treewidth-to-tangle implication is proved using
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

[Theorem 5.7](Paper2/SectionFive.lean) and both parts of
[Theorem 5.3](Paper2/CylinderTheorem.lean) use `BoundedTwExternalInputs`.
The integration supplies a checked proof of every field of that bundle.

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

The proof at `N₀(w)` applies the proved
Theorem 5.3(1) in the cyclic case and closes both off-side pair cases.
In the remaining extreme-triple case, [the cap-cross theorem](Paper2/ExtremeStationaryCap.lean)
constructs the Figure 4 minor from every cross of the actual exterior,
including a cross that uses the surviving stationary vertex.
[The rural gluing theorem](Paper2/ExtremeStripClosure.lean) puts the
marked rail in the frontier of one face of the four-connected planar
deletion. The returned rims and their 154 marks use the same strip.
[Facial cycle extraction](Paper2/ExposedFacialRims.lean) applies
GraphMinor's Whitney face theorem in the sphere and transfers the
resulting circuit back to the literal rail edges. It moves the face
to the unbounded side and proves the other rim and rung contacts.
[Off-face connectivity](Paper2/RuralFacialConnectivity.lean) uses
the planar facial fan and the alternating (K_5) exclusion.
[The facial-cycle closure](Paper2/RuralFaceApex.lean) either draws a
stationary vertex as a star or produces a K₇ minor using the seven
disjoint sectors.

[Both parts of Theorem 5.3](Paper2/CylinderTheorem.lean) are proved
from the literature inputs. The drawn case handles zero, one and at
least three common contacts. The two-contact proof rules out an
exterior return by an explicit K₇ model and splits the remaining
graph at its middle rim. A cross in either shore gives another
K₇ model by routing four bags through the opposite cylinder.
When both shores are rural, their disc drawings glue to a planar
drawing of the two-vertex deletion.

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
alternatives, `KNTWbdtw_2_5` for the society cross theorem,
`KNTWbdtw_4_1` for the twelve-ring cylinder with two returns,
`KNTWbdtw_7_3` for the disc order bound and `KNTWbdtw_8_1` for
the double-crossed cylinder.
`NT2016` records the two-hub instance of (10.2).
The integrated proofs discharge all fifteen fields. Corollary 1.3 uses the
[finite graph Four Colour Theorem](Paper2/ExtBridges/FourColorGraphBridge.lean).
The graph-to-map transfer adapts [Dunpeng Cai's FourColorStudy](https://github.com/DunpengCai/FourColorStudy/tree/aef0979891997ebd3be6a6b8de81eba5ae83a4e5)
under [Apache-2.0](Paper2/ExtBridges/FourColor/LICENSE), with its
[NOTICE](Paper2/ExtBridges/FourColor/NOTICE). The real-plane theorem comes
from [Robert D. Barish's Lean port](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/tree/20fa34599f5189dd569d96dd22f306c94ab1c446)
of Gonthier and collaborators' Coq proof. The pinned dependency carries
its Apache-2.0 licence, NOTICE and the original CeCILL-B attribution.
Both pinned proof libraries provide a module named `Solution`, so the bridge
imports `FourColor.FourColorThm` and applies Barish's final compactness step.
[Primary text for the KNTW inputs](https://arxiv.org/pdf/1203.2171v2). The proofs of the corollaries use
the literature fields for planarity, colouring and connectivity
together with the large-order theorem.

## Reproduction

The manifest pins GraphMinor at
`438ee57351039d9a115ab6df0b7f29e9a6923e92`, Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and `FourColorPlanarity` at
`20fa34599f5189dd569d96dd22f306c94ab1c446`. The toolchain is Lean `v4.35.0`.
From this directory, Lake materialises the pinned packages when fetching
the targeted Mathlib cache.

```sh
export LEAN_NUM_THREADS=3
xargs lake exe cache get < cache-roots.txt
lake --fail-fast build
lake --fail-fast build Paper2.ExtKNTW18Nest Paper2.ExtKNTW18Nest.StartingCutAnnulus Paper2.ExtTW2022
lake env lean --trust=0 VerifyIntegrated.lean
```

Lake 5.0.0 rejects `lake build -j 6`. The runtime setting above caps
the worker threads. The default build targets are `Paper2` and `Verify`.
The [integrated audit](VerifyIntegrated.lean) checks all Paper 2 modules
against the allowlist `propext`, `Classical.choice` and `Quot.sound`.
It also checks that each headline theorem and both forms of the Four Colour
Theorem use exactly those three axioms.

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
| `GraphMinor.GM14.WhitneyFaces` | 123 |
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
needs the equality characterisation for Corollary 1.4. The disc topology
closure supplies the crosscut and Schoenflies theorems for Lemma 5.6.
The Whitney closure supplies the facial circuits for Theorem 5.7. It
has zero `Compute` modules and is built selectively, with the Mathlib
archives retrieved first. Lake replays upstream linter and deprecation
warnings from the pinned GraphMinor sources. The Paper 2 files are
warning-free.
[GraphMinor source](https://github.com/mahdi-jfri/GraphMinor/tree/438ee57351039d9a115ab6df0b7f29e9a6923e92).
