# Lean verification of the C21 density argument

The project uses Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. It contains proofs of the all-order lower constructions, the eight-vertex classification, and the degree-seven terminal argument. The upper bound and the six-colouring result have a conditional theorem. [Top-level declarations](C21.lean).

## The sharp upper bound and C21

`sharp_and_C21` gives a `K7` minus an edge minor in every 4-bilight graph of order at least three and size at least `4n−7`. It also gives six-colourability in every graph excluding that minor. Its mathematical inputs are explicit theorem parameters.

| Parameter | Mathematical content |
| --- | --- |
| `DNR16` | The critical-graph theorem gives seven-connectivity and at least `4n−2` edges in a minor-minimal counterexample to six-colourability. [Dvořák, Norin and Rahman, Theorem 1.6](https://arxiv.org/html/2609.17760v1#S1). |
| `StructureAt 7` | Every lexicographically minimum counterexample to the 4-bilight bound is six-connected. This is the remaining manuscript-specific input. The project derives the small-order exclusion, exact density, minimum degree and lower bound of four triangles per edge separately. [Formal reduction](C21/Upper.lean) and [written structural argument](../../../results/hc7minus_sharp_bilight_density.md). |
| `DegreeSix.FourTerminalBound` | An induced graph on `W` with four distinct ordered terminals has two disjoint crossing paths, a terminal-free set of at least two vertices with at most three external neighbours in `W`, or at most `3·|W|−7` edges. This follows from the Robertson–Seymour–Thomas disjoint-paths theorem and the plane edge count. The project proves the remaining steps of the degree-six argument, including the minor construction and the edge count in the original host. [Formal input and proof](C21/DegreeSix.lean). |

The global reduction proves transitivity of branch-set models and shows that every proper finite minor decreases vertex count or preserves vertex count and decreases edge count. It selects a lexicographically minimum critical minor and proves the final degree split and colouring implication. Contraction of a single edge has an explicit model, connectivity estimate and edge count. [Branch sets](C21/Model.lean), [critical descent](C21/Reduction.lean) and [edge contraction](C21/EdgeContraction.lean).

`sharp_and_C21_of_fragments` expands the six-connectivity argument into six explicit inputs. The two rooted inputs supply labelled targets and two helper bags. The other four concern a minimum counterexample. It must be five-connected, each proper five-fragment must have at least four vertices, two disjoint anticomplete heavy fragments are excluded, and each low fragment must meet an edge with at most three common neighbours. Lean proves the rooted-model gluing, the cut density identity, the existence of a five-cut containing both ends of a low-triangle edge and the end-fragment argument from these inputs. [Rooted separation](C21/RootedSeparation.lean), [five-to-six connectivity](C21/SixConnectivity.lean) and [conditional conclusions](C21.lean).

In a six-connected host of order at least nine, a degree-seven vertex with at least four triangles through every incident edge forces the target minor. The proof constructs the nine-vertex quotient in the original host, covers all assignments to the 21 possible root pairs, and lifts the minor models. The finite witness uses 140 forbidden missing-edge triples, 1,207 labelled profiles and 60,560 decision-tree nodes. Its checker verifies the possible omitted exterior contact and every selected profile map. [Quotient](C21/Quotient.lean), [coverage proof](C21/CoverageClosure.lean), [decision-tree soundness](C21/CoverageCheck.lean) and [nine terminal models](C21/NineCases.lean).

## Equality cases and sharpness

- For every `k ≥ 0`, `C21.sharpWitness k` constructs a 4-bilight graph on `8+k` vertices with `4(8+k)−8` edges excluding the target. Its proof checks all positive-density pairs and projects every branch model back onto the eight-vertex core. [Family](C21/Family.lean) and [projection](C21/Attachments.lean).
- At order eight with at least 24 edges, the only graphs excluding the target are `K₂,₂,₂,₂` and the join of `K₄` with two disjoint edges. Only the former can be five-connected. The proof adds up to four missing edges one at a time and checks the relabellings among 20 complement types. Explicit models cover 18 types. From order three through eight, `4n−7` edges force the minor. [Full classification](C21/SmallOrder.lean) and [induction over missing edges](C21/EightCases.lean).
- A five-connected inverse split of a vertex of `K₂,₂,₂,₂` meeting the `4n−8` bound contains the target minor. The definition uses the two new adjacent ends and requires their neighbourhoods to cover the six old neighbours. The proof applies to arbitrary isomorphic hosts. [Inverse split](C21/SplitException.lean).
- For every `k ≥ 0`, the join of a triangle and a cycle gives a five-connected graph on `6+k` vertices with `4(6+k)−9` edges, excluding the target and different from the exceptional graph. [Cycle joins](C21/CycleJoin.lean).
- Both the general five-cut end lemma and the localized version used by the equality argument are proved on concrete graph cuts. [Fragment-end proofs](C21/FragmentEnd.lean).

`FiveConnectedException` states the full five-connected `4n−8` upper bound with its exceptional graph. The written proof has a separate internal audit. Its arbitrary-order upper-bound proof remains to be formalized in Lean. [Manuscript section](../fiveconnected.tex) and [audit](../main_audit.md#five-connected-equality-proof).

## Reproduction and trust

From this directory, with `elan` installed, run

```sh
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Coloring Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Combinatorics.SimpleGraph.Circulant Mathlib.Combinatorics.SimpleGraph.DeleteEdges Mathlib.Tactic.NormNum Mathlib.Tactic.FinCases
lake build
lake env lean C21.lean
```

The toolchain and Lake manifest pin the revisions. If the native cache utility is incompatible with the platform linker, run `lake build Cache.Main` and then `lake env lean --run .lake/packages/mathlib/Cache/Main.lean get` with the same six module names.

From the repository root, run `uv run python3 paper/k7minus-six-colour/lean/tools/make_nine_certificate.py` and `uv run python3 paper/k7minus-six-colour/lean/tools/make_eight_certificate.py` to regenerate the certificates. Both use the Python standard library and their generated data is untrusted input to the proved checkers. The standard build uses Lean's `native_decide` for three finite computations. It therefore trusts the Lean native compiler through `Lean.ofReduceBool`. This dependency propagates to the degree-seven result, the small-order classification and `sharp_and_C21`. The graph reductions, finite-checker soundness and explicit branch-model proofs are checked as ordinary Lean proof terms. The three mathematical inputs to `sharp_and_C21` appear separately in its type.

The three computation declarations are `C21.CoverageCheck.tablesValid`, `C21.ProfileEncoding.mappingsValid` and `C21.EightCases.transitionsValid`. Printing the first and third shows `propext, Lean.ofReduceBool`. Printing the second also shows `Quot.sound`. For example, the proof that a valid classification yields the full eight-vertex exclusion, `C21.SmallOrder.eightFreeIffOfChecks`, uses only `propext, Classical.choice, Quot.sound`. The final command above prints the trust dependencies of the main results. [Decision tree](C21/TableVerification.lean), [profile maps](C21/MappingVerification.lean) and [eight-vertex transitions](C21/EightVerification.lean).

The project uses mathlib's `SimpleGraph` and `Colorable`. Minor models require disjoint, nonempty, connected bags and a host edge for every target adjacency. `KConnected` requires more than `k` vertices and at least `k` external neighbours around each nonempty set separated from another nonempty set. Density counts each edge incident to the chosen set once. Global graph statements use vertex type `Fin n` with arbitrary finite order.
