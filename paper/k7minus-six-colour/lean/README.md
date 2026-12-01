# Lean verification of the C21 density and five-connected theorems

The project uses Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` (85 Lean files, `0` `sorry`s, `0` `axiom`s). It formalizes all four main theorems of the manuscript — six-colourability of `K₇⁻`-minor-free graphs (Theorem 1.1), the five-connected `4n−8` equality theorem with unique exception `K₂,₂,₂,₂` (Theorem 1.2), the sharp 4-bilight `4n−7` bound (Theorem 2.1), and the five-rooted two-helper theorem (Theorem 4.1) — together with both all-order sharpness families, the eight-vertex classification, finite vertex Menger, and Mader's atom theorem. [Top-level declarations](C21.lean).

## Main theorems and external literature inputs

The complete top-level entry points in [C21.lean](C21.lean) take **only** named published external literature theorems as explicit parameters:

- `C21.Graph.rootedHelpers : RootedSeparation.RootedHelpers` (Theorem 4.1) takes `RootedTargets` and `HelperReductions.RootedReduction`.
- `C21.Graph.extremal_seven_complete : Extremal 7` (Theorem 2.1) takes `FourTerminalBound`, `RootedTargets`, `DNR_Reduction`, `RootedReduction`, and `DNR_Extraction`.
- `C21.Graph.sharp_and_C21_complete : Extremal 7 ∧ ColourConclusion` (Theorems 1.1 and 2.1) adds `DNR16` for the six-colourability implication.
- `C21.Graph.fiveConnectedException_complete : FiveConnectedException` (Theorem 1.2) takes `FourTerminalBound`, `RootedTargets`, `DNR_Reduction`, `RootedReduction`, and `DNR_Extraction` (no `DNR16` needed).

| Parameter | Published external literature input |
| --- | --- |
| `DNR16` | A minor-minimal counterexample to six-colourability excluding `K₇⁻` is seven-connected and has at least `4n−2` edges. Used only for `ColourConclusion`. [Dvořák, Norin and Rahman, Theorem 1.6](https://arxiv.org/html/2609.17760v1#S1) · [Lean statement](C21/Reduction.lean) |
| `DegreeSix.FourTerminalBound` | Four distinct ordered terminals in an induced graph on `W` give crossing disjoint paths, a terminal-free shore of size at least two with at most three external neighbours in `W`, or at most `3n−7` edges for `n = W.card` (Robertson–Seymour–Thomas (2.4) plus planar disc edge count). [Lean statement](C21/DegreeSix.lean) |
| `RootedSeparation.RootedTargets` | A 4-light five-rooted side contains every prescribed labelled target in the class allowed by its density. [Dvořák, Theorem 4](https://arxiv.org/abs/2609.13818v1) · [Labelled targets](C21/RootedSeparation.lean) |
| `RootedSeparation.DNR_Reduction` | Replacing a maximal reducible fragment yields a smaller 4-bilight minor of order at least three with at least the original global density (`MaximalReduction`). [DNR, Lemma 3.3](https://arxiv.org/abs/2609.17760v1) · [Replacement hypotheses](C21/RootedSeparation.lean) |
| `HelperReductions.RootedReduction` | Five-rooted specialization of DNR Lemma 3.3: replacing a maximal locally reducible fragment in a 4-light five-rooted side yields a smaller 4-light five-rooted side with at least the original density and a supported rooted minor. [DNR, Lemma 3.3](https://arxiv.org/abs/2609.17760v1) · [Lean statement](C21/HelperReductions.lean) |
| `RootedSeparation.DNR_Extraction` | In a 4-light rooted side of nonpositive density with at most four roots, the specified enclosed five-root helper model gives a locally reducible fragment containing its open shore (`SmallRootExtraction`). [DNR, Corollary 4.2](https://arxiv.org/abs/2609.17760v1) · [Extraction hypotheses](C21/RootedSeparation.lean) |

The global reduction proves transitivity of branch-set models and shows that every proper finite minor decreases vertex count or preserves vertex count and decreases edge count. It selects a lexicographically minimum critical minor and proves the final degree split and colouring implication. Contraction of a single edge has an explicit model, connectivity estimate and edge count. [Branch sets](C21/Model.lean), [critical descent](C21/Reduction.lean) and [edge contraction](C21/EdgeContraction.lean).

### Five-rooted two-helper theorem (Theorem 4.1)

`C21.Graph.rootedHelpers` proves `RootedSeparation.RootedHelpers` directly from `RootedTargets` and `HelperReductions.RootedReduction`, using only `[propext, Classical.choice, Quot.sound]` (no `native_decide`). It formalizes the minimum-counterexample reduction, internal five-connectivity, the five-root isolator via finite Menger, weighted-vertex and degree-five split-off reductions, contraction blockers, and a direct finite proof of Mader's atom theorem (`C21.Graph.HelperAtom.maderAtom`) to close the clique-padded case. [Rooted helpers assembly](C21/RootedHelpers.lean) · [Five-root isolator](C21/HelperIsolator.lean) · [Mader's atom theorem](C21/HelperAtom.lean) · [Degree-five elimination](C21/HelperDegreeFive.lean).

### From a minimum counterexample to six-connectivity

`BilightGlobal.structureAt_seven` proves `StructureAt 7` from the two rooted inputs and the two DNR fragment rules. The earlier entry points still accept the full structural statement (`sharp_and_C21`) or the individual fragment hypotheses (`sharp_and_C21_of_fragments`). [Assembly of the four obligations](C21/BilightGlobal.lean) · [Five-to-six connectivity](C21/SixConnectivity.lean).

| Obligation for `MinBad 7 G` | Proof |
| --- | --- |
| `BilightGlobal.noHeavy` | A separating set of order at most four between heavy shores yields a reducible fragment. Otherwise five disjoint paths link the actual boundary vertices and join a rooted clique to the two helpers. [Heavy shores](C21/HeavyLinkage.lean) · [Finite vertex Menger on an induced host](C21/Linkage.lean) |
| `BilightGlobal.five` | Restoring a deleted vertex lifts any positive pair that would obstruct minimum degree five. At a minimum cut of order at most four a nonpositive shore has a rooted clique or dart and is reducible. The three- and four-root models come from disjoint arms at one interior vertex. [Small cuts and minimum degree](C21/SmallCuts.lean) · [Fan construction](C21/CutFan.lean) · [Extending bags](C21/FanBags.lean) · [Rooted cliques](C21/SmallRooted.lean) · [Rooted dart](C21/RootedDart.lean) |
| `BilightGlobal.large` | Every proper five-fragment has at least four vertices. Under minimum degree six, a shore of order two or three has density at least three. One missing root edge can be filled through a connected component of the opposite shore, giving the sharp small-order threshold. [Small shores](C21/BilightGlobal.lean) · [Induced minors and edge filling](C21/Restriction.lean) |
| `BilightGlobal.low` | A proper low five-fragment meets an edge with at most three common neighbours. Double-counting selects an interior vertex. If every incident edge has at least four common neighbours, Menger and the rooted star give two helpers at the five boundary roots. The opposite rooted clique completes the forbidden minor. [Low-side theorem](C21/LowSide.lean) · [Rooted star](C21/LocalRooted.lean) |

`BilightGlobal.exact_edges` proves `4 * G.n = G.edges + 7` by deleting an edge after five-connectivity. To prove `BilightGlobal.min_deg_six`, a degree-five vertex with a clique neighbourhood gives the minor directly. At two nonadjacent neighbours, splitting off the vertex and lifting low shores gives two pairs on a four-cycle. A five-cut through one cycle edge must contain all four vertices. Each open shore then needs two vertices of the same three-element common neighbourhood, which is impossible. This argument covers every intersection of the exterior triples. [Exact edge count](C21/ExactDensity.lean) · [Clique neighbourhood](C21/CliqueCut.lean) · [Quasi-five-connected contraction](C21/QuasiContraction.lean) · [Lifted density-one shore](C21/DegreeFive.lean) · [Split-off](C21/SplitOff.lean) · [Four-cycle proof](C21/DegreeFiveCycle.lean).

In a six-connected host of order at least nine, a degree-seven vertex with at least four triangles through every incident edge forces the target minor. The proof constructs the nine-vertex quotient in the original host, covers all assignments to the 21 possible root pairs, and lifts the minor models. The finite witness uses 140 forbidden missing-edge triples, 1,207 labelled profiles and 60,560 decision-tree nodes. Its checker verifies the possible omitted exterior contact and every selected profile map. [Quotient](C21/Quotient.lean), [coverage proof](C21/CoverageClosure.lean), [decision-tree soundness](C21/CoverageCheck.lean) and [nine terminal models](C21/NineCases.lean).

## Equality cases and sharpness

- For every `k ≥ 0`, `C21.sharpWitness k` constructs a 4-bilight graph on `8+k` vertices with `4(8+k)−8` edges excluding the target. Its proof checks all positive-density pairs and projects every branch model back onto the eight-vertex core. [Family](C21/Family.lean) and [projection](C21/Attachments.lean).
- At order eight with at least 24 edges, the only graphs excluding the target are `K₂,₂,₂,₂` and the join of `K₄` with two disjoint edges. Only the former can be five-connected. The proof adds up to four missing edges one at a time and checks the relabellings among 20 complement types. Explicit models cover 18 types. From order three through eight, `4n−7` edges force the minor. [Full classification](C21/SmallOrder.lean) and [induction over missing edges](C21/EightCases.lean).
- A five-connected inverse split of a vertex of `K₂,₂,₂,₂` meeting the `4n−8` bound contains the target minor. The definition uses the two new adjacent ends and requires their neighbourhoods to cover the six old neighbours. The proof applies to arbitrary isomorphic hosts. [Inverse split](C21/SplitException.lean).
- For every `k ≥ 0`, the join of a triangle and a cycle gives a five-connected graph on `6+k` vertices with `4(6+k)−9` edges, excluding the target and different from the exceptional graph. [Cycle joins](C21/CycleJoin.lean).
- Both the general five-cut end lemma and the localized version used by the equality argument are proved on concrete graph cuts. [Fragment-end proofs](C21/FragmentEnd.lean).

### Five-connected equality theorem (Theorem 1.2)

`C21.Graph.fiveConnectedException_complete` proves `FiveConnectedException`: every five-connected graph with at least `4n−8` edges contains a `K₇⁻` minor or is isomorphic to `K₂,₂,₂,₂`. The formal proof covers the minimum-order reduction, the balanced five-cut orientation and replacement cases, degree-five contraction diamonds forcing a full `K₇`, matching-neighbourhood forcing, eligible triangle-free edges, and minimal five-fragment end elimination. [Five-connected assembly](C21/FiveConnected.lean) · [Balanced five-cuts](C21/FiveConnBalancedOrientation.lean) · [Degree-five diamond](C21/FiveConnDegFiveDiamond.lean) · [End elimination](C21/FiveConnEnd.lean) · [Manuscript section](../fiveconnected.tex).

## Reproduction and trust

On the compiler host with the pinned dependencies cached, run the following commands from this directory.

```sh
lake build
lake env lean C21.lean
```

The toolchain and Lake manifest pin the revisions. For a fresh installation, the targeted mathlib cache consists of `Mathlib.Combinatorics.SimpleGraph.Coloring`, `DegreeSum`, `Circulant` and `DeleteEdges` from the same namespace, plus `Mathlib.Tactic.NormNum` and `Mathlib.Tactic.FinCases`.

From the repository root, run `uv run python3 paper/k7minus-six-colour/lean/tools/make_nine_certificate.py` and `uv run python3 paper/k7minus-six-colour/lean/tools/make_eight_certificate.py` to regenerate the certificates. Both use the Python standard library and their generated data is untrusted input to the proved checkers. The standard build uses Lean's `native_decide` for three finite computations. It therefore trusts the Lean native compiler through `Lean.ofReduceBool`. This dependency propagates to the degree-seven result, the small-order classification, `BilightGlobal.structureAt_seven`, `extremal_seven_complete`, `sharp_and_C21_complete`, and `fiveConnectedException_complete`. The graph reductions, finite-checker soundness, explicit branch-model proofs, finite Menger, Mader's atom theorem, the five-root isolator, and the entire rooted two-helper theorem (`C21.Graph.rootedHelpers`) use only `[propext, Classical.choice, Quot.sound]`. For `extremal_seven_complete`, `sharp_and_C21_complete`, and `fiveConnectedException_complete`, `#print axioms` reports `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`.

The three computation declarations are `C21.CoverageCheck.tablesValid`, `C21.ProfileEncoding.mappingsValid` and `C21.EightCases.transitionsValid`. Printing the first and third shows `propext, Lean.ofReduceBool`. Printing the second also shows `Quot.sound`. For example, the proof that a valid classification yields the full eight-vertex exclusion, `C21.SmallOrder.eightFreeIffOfChecks`, uses only `propext, Classical.choice, Quot.sound`. The final command above prints the trust dependencies of the main results. [Decision tree](C21/TableVerification.lean), [profile maps](C21/MappingVerification.lean) and [eight-vertex transitions](C21/EightVerification.lean).

The project uses mathlib's `SimpleGraph` and `Colorable`. Minor models require disjoint, nonempty, connected bags and a host edge for every target adjacency. `KConnected` requires more than `k` vertices and at least `k` external neighbours around each nonempty set separated from another nonempty set. Density counts each edge incident to the chosen set once. Global graph statements use vertex type `Fin n` with arbitrary finite order.
