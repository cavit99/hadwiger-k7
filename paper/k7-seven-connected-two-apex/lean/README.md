# Verification guide: Lean 4 formalisation of *Large seven-connected graphs with no $K_7$ minor are two-apex*

This directory contains a complete, 100% unconditional Lean 4 (`v4.35.0`)
formalisation of *Large seven-connected graphs with no $K_7$ minor are
two-apex*, built on Mathlib, the `GraphMinor` library, and the pinned
`FourColorPlanarity` formalisation of Gonthier's proof of the Four Colour
Theorem. *(In the `hadwiger-k7` repository, the Lean library uses the
namespace `Paper2` because this is the second manuscript in the repository,
following `paper/k7minus-six-colour/`.)*

- **Unconditional end-to-end main results:** `Paper2.Integration.theorem_1_1`
  (Theorem 1.1), `Paper2.Integration.corollary_1_2_strong` and
  `Paper2.Integration.corollary_1_2` (Corollary 1.2),
  `Paper2.Integration.corollary_1_3` (Corollary 1.3, discharging both Mader's
  connectivity theorem and the Four Colour Theorem internally), and
  `Paper2.Integration.corollary_1_4` (Corollary 1.4) all compile
  **unconditionally with zero external theorem premises**.
- **Kernel audit and replay:** running
  `lake env lean --trust=0 VerifyIntegrated.lean` audits **34,945 first-party
  declarations** (swept by both defining module and `Paper2` namespace, and
  explicitly forbidding import of the upstream `Challenge` module) with
  `warningAsError true`, zero `sorry`s, zero custom axioms, zero
  `native_decide` / `Lean.ofReduceBool`, and dependencies restricted strictly
  to Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`,
  together with four non-vacuity sanity witnesses checked against the same
  top-level predicates. The bundled `leanchecker` independently replays the
  four-colour graph bridge and final assembly.

## Pinned environment and reproduction

All dependency revisions are pinned in [`lake-manifest.json`](lake-manifest.json)
and [`lean-toolchain`](lean-toolchain):

| Component | Pinned revision / version |
|---|---|
| Lean 4 | `v4.35.0` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| `GraphMinor` | [`438ee57351039d9a115ab6df0b7f29e9a6923e92`](https://github.com/mahdi-jfri/GraphMinor/tree/438ee57351039d9a115ab6df0b7f29e9a6923e92) |
| `FourColorPlanarity` | [`20fa34599f5189dd569d96dd22f306c94ab1c446`](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/tree/20fa34599f5189dd569d96dd22f306c94ab1c446) |

*(The graph-to-map transfer in `Paper2/ExtBridges/FourColor/` adapts Dunpeng
Cai's Apache-2.0 half-star distance-cell transfer from `FourColorStudy` with
upstream `LICENSE` and `NOTICE` preserved; `FourColorPlanarity` carries its
upstream Apache-2.0 licence and CeCILL-B attribution to Georges Gonthier's
Coq formalisation. `FourColorPlanarity` is imported solely via
[`FourColorGraphBridge.lean`](Paper2/ExtBridges/FourColorGraphBridge.lean) into
[`FullPaperAssembly.lean`](Paper2/Integration/FullPaperAssembly.lean) as a
kernel-checked internal proof of `Paper2.fourColor_of_isPlanar` for
Corollary 1.3; Theorem 1.1 and Corollaries 1.2 and 1.4 live in
[`MainTheorems.lean`](Paper2/Integration/MainTheorems.lean) with no
`FourColor` import, so auditing only the top-level `SimpleGraph` and `IsPlanar`
definitions below suffices for the verified statements.)*

From this directory (`paper/k7-seven-connected-two-apex/lean/`), fetch the
targeted Mathlib oleans (Lake automatically materialises the exact pinned
packages from `lake-manifest.json` — do **not** run `lake update`, which
rewrites the manifest), build the integrated target, and run the `--trust=0`
audit:

```sh
export LEAN_NUM_THREADS=8
xargs lake exe cache get < cache-roots.txt
lake --fail-fast build Paper2 Paper2.ExtHT2018 Paper2.ExtKNTW18Nest \
  Paper2.ExtKNTW18Nest.StartingCutAnnulus Paper2.ExtTW2022 \
  Paper2.HighTangle Paper2.Integration.Verify Paper2.Surfaces
lake env lean --trust=0 VerifyIntegrated.lean
lake env leanchecker -v Paper2.ExtBridges.FourColorGraphBridge
lake env leanchecker -v Paper2.Integration.MainTheorems
lake env leanchecker -v Paper2.Integration.FullPaperAssembly
```

*(Pass `--fresh` to `leanchecker` to replay the full transitive module closure
from an empty kernel.)*

To verify Theorem 1.1, Corollary 1.2 (strong and weak), Corollary 1.4, and
conditional Corollary 1.3 **without importing or compiling `FourColorPlanarity`
or `FourColorGraphBridge`**, build the standalone module directly:

```sh
lake --fail-fast build Paper2.Integration.MainTheorems
```

*(Lake 5.0.0 rejects `lake build -j`; `LEAN_NUM_THREADS` controls worker
parallelism. Lake replays upstream linter/deprecation warnings from pinned
upstream sources; all first-party `Paper2` modules are warning-free.)*

Expected final audit line from `VerifyIntegrated.lean`:

```text
Audited 34945 Paper 2 declarations
```

followed by `#print axioms` lines listing exclusively
`[propext, Classical.choice, Quot.sound]` for every audited theorem (including
`Paper2.fourColor_of_isPlanar`, `FourColor.RealPlane.four_color`, and
`Paper2.Integration.corollary_1_3`).

## Exact verified top-level statements

From [`Paper2/Integration/MainTheorems.lean`](Paper2/Integration/MainTheorems.lean),
[`Paper2/Integration/FullPaperAssembly.lean`](Paper2/Integration/FullPaperAssembly.lean),
and [`Paper2/ExtBridges/FourColorGraphBridge.lean`](Paper2/ExtBridges/FourColorGraphBridge.lean),
checked verbatim by [`VerifyIntegrated.lean`](VerifyIntegrated.lean):

```lean
theorem theorem_1_1 :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G

theorem corollary_1_2_strong :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
      ¬ IsKApex 1 G ∧ ∃ a b : Fin n, a ≠ b ∧ IsPlanar (delete G {a, b}) ∧
        12 ≤ ({v | v ≠ a ∧ v ≠ b ∧ degree G v = 7 ∧ G.Adj v a ∧ G.Adj v b} : Set (Fin n)).ncard

theorem corollary_1_2 :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → MinDegree G 8 → n < N₇

theorem corollary_1_3 :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      ¬ HasK7Minor G → MinorMinimalNonSixColourable G → n < N₇

theorem corollary_1_4 :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
      edgeCount G ≤ 5 * n - 15 ∧
      (edgeCount G = 5 * n - 15 ↔
        ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
          IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G))

theorem fourColor_of_isPlanar :
    ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      IsPlanar G → G.Colorable 4
```

Four non-vacuity sanity witnesses in [`VerifyIntegrated.lean`](VerifyIntegrated.lean)
confirm that the top-level predicates behave as intended on concrete graphs:
`sanity_join_icosahedron` ($K_2 \vee I_{12}$ on $14$ vertices with $55$ edges),
`sanity_K8` ($K_8$ is seven-connected and has a $K_7$ minor), `sanity_K7`
($K_7$ is not seven-connected and has a $K_7$ minor), and
`sanity_infinite_family` (an infinite sharp $(5k+14)$-vertex family of
seven-connected $K_7$-minor-free two-apex graphs with $5n-15$ edges).

## Mathematical-to-Lean definition correspondence

Every predicate in the top-level theorems unfolds directly in
[`Paper2/Basic.lean`](Paper2/Basic.lean) and [`Paper2/Join.lean`](Paper2/Join.lean):

| Mathematical concept | Lean definition | Unfolded meaning |
|---|---|---|
| Finite simple graph on $n$ vertices | `SimpleGraph (Fin n)` | Mathlib symmetric irreflexive relation (no loops, no parallel edges) |
| Vertex deletion $G - S$ | `delete G S` (`Basic.lean`) | Induced subgraph `G.induce Sᶜ` on `↥Sᶜ` |
| $k$-connected / $7$-connected | `IsKConnected k G`, `IsSevenConnected G` (`Basic.lean`) | `k < Nat.card V` (so $n \ge 8$ for $k=7$) and every separation `(A, B)` with disjoint nonempty `A, B` and no `A`–`B` edges has `k ≤ (A ∪ B)ᶜ.ncard` |
| $H$-minor / $K_7$-minor | `IsMinor H G`, `HasK7Minor G` (`Basic.lean`) | Disjoint connected branch sets `bag : W → Set V` in `G` with a host edge witnessing every `H`-edge (`clique 7 = (⊤ : SimpleGraph (Fin 7))`) |
| Planar graph | `IsPlanar G` (`Basic.lean`) | `Nonempty (GraphMinor.HP25.PlaneEmbedding G Set.univ)` (topological embedding in $\mathbb{R}^2$ with injective arcs meeting only at shared endpoints) |
| $k$-apex / two-apex | `IsKApex k G`, `IsTwoApex G` (`Basic.lean`) | `∃ S : Set V, S.ncard ≤ k ∧ IsPlanar (delete G S)` |
| Planar triangulation | `IsTriangulation G` (`Basic.lean`) | A `PlaneEmbedding` of `G` in which every face frontier is the image of a triangle of `G` |
| Join $K_2 \vee H$ | `joinTwo H` (`Join.lean`) | Simple graph on `Fin 2 ⊕ V` joining the two apex vertices to each other and to every vertex of `H` |
| Minimum degree $\delta(G) \ge d$ | `MinDegree G d` (`Basic.lean`) | `∀ v, d ≤ (G.neighborSet v).ncard` |
| Edge count $\|E(G)\|$ | `edgeCount G` (`Basic.lean`) | `G.edgeSet.ncard` |
| Minor-minimal non-$6$-colourable | `MinorMinimalNonSixColourable G` (`Basic.lean`) | `¬ G.Colorable 6` and every minor `H : SimpleGraph (Fin m)` not isomorphic to `G` satisfies `H.Colorable 6` |
| Four Colour Theorem | `fourColor_of_isPlanar` (`ExtBridges/FourColorGraphBridge.lean`) | Proved unconditionally from `FourColor.RealPlane.four_color` for every finite `SimpleGraph V` with `IsPlanar G` |

## Paper-to-Lean verification map

Theorem and lemma numbers below match the current manuscript:

| Manuscript result | Lean declaration | Defining file |
|---|---|---|
| Theorem 1.1 | `Paper2.Integration.theorem_1_1` | [`Paper2/Integration/MainTheorems.lean`](Paper2/Integration/MainTheorems.lean) |
| Corollary 1.2 | `Paper2.Integration.corollary_1_2_strong`, `corollary_1_2` | [`Paper2/Integration/MainTheorems.lean`](Paper2/Integration/MainTheorems.lean) |
| Corollary 1.3 | `Paper2.Integration.corollary_1_3` | [`Paper2/Integration/FullPaperAssembly.lean`](Paper2/Integration/FullPaperAssembly.lean) |
| Corollary 1.4 | `Paper2.Integration.corollary_1_4` (converse `Paper2.extremal_join`) | [`Paper2/Integration/MainTheorems.lean`](Paper2/Integration/MainTheorems.lean), [`Paper2/Extremal.lean`](Paper2/Extremal.lean) |
| Lemma 2.1 | `Paper2.HighTangle.four_common_neighbours_le`, `four_attachment_class_le` (wrapper `low_contact_components`); Section 3 uses `Paper2.Surfaces.low_contact_component_bound` | [`Paper2/HighTangle/MarkedMinor.lean`](Paper2/HighTangle/MarkedMinor.lean), [`Paper2/Surfaces/LowContactProfiles.lean`](Paper2/Surfaces/LowContactProfiles.lean) |
| Lemma 2.2 | `Paper2.HighTangle.annulus` | [`Paper2/HighTangle/AnnulusDrawing.lean`](Paper2/HighTangle/AnnulusDrawing.lean) |
| Theorem 3.2 | `Paper2.Integration.theorem_3_2_unconditional` | [`Paper2/Integration/SectionThreeAssembly.lean`](Paper2/Integration/SectionThreeAssembly.lean) |
| Corollary 3.4 | `Paper2.Integration.corollary_3_3_unconditional` | [`Paper2/Integration/SectionThreeAssembly.lean`](Paper2/Integration/SectionThreeAssembly.lean) |
| Lemma 3.5 | `Paper2.Surfaces.TWVortexCollar.exists_literal_deep_patch`, `TWCrossingDrawing.exists_shallow_patch` | [`Paper2/Surfaces/TWPatchTransport.lean`](Paper2/Surfaces/TWPatchTransport.lean) |
| Proposition 3.6 | `Paper2.Surfaces.exists_vortex_cut_of_placed` | [`Paper2/Surfaces/ArrangementVortexCut.lean`](Paper2/Surfaces/ArrangementVortexCut.lean) |
| Lemma 3.7 | `Paper2.Surfaces.rooted_five_in_linkage_zones`, `rooted_five_of_free_projective_rim` | [`Paper2/Surfaces/ProjectiveRootedAnnulus.lean`](Paper2/Surfaces/ProjectiveRootedAnnulus.lean), [`Paper2/Surfaces/RootedContactLinkage.lean`](Paper2/Surfaces/RootedContactLinkage.lean) |
| Proposition 3.8 | `Paper2.Surfaces.projective_retained_order_bound` | [`Paper2/Surfaces/ProjectiveCoreBound.lean`](Paper2/Surfaces/ProjectiveCoreBound.lean) |
| Theorem 3.9 | `Paper2.Surfaces.projective_triangulation_exclusion` | [`Paper2/Surfaces/ProjectiveExclusion.lean`](Paper2/Surfaces/ProjectiveExclusion.lean) |
| Theorem 3.10 | `Paper2.Integration.theorem_3_8_unconditional` | [`Paper2/Integration/SectionThreeAssembly.lean`](Paper2/Integration/SectionThreeAssembly.lean) |
| Lemma 4.1 | `Paper2.HighTangle.annular_cross_of_drawn_rings` | [`Paper2/HighTangle/DrawnAnnularCross.lean`](Paper2/HighTangle/DrawnAnnularCross.lean) |
| Theorem 4.2 | `Paper2.HighTangle.two_dispersed_apices` | [`Paper2/HighTangle/WheelTwoDispersed.lean`](Paper2/HighTangle/WheelTwoDispersed.lean) |
| Lemma 4.3 | `Paper2.HighTangle.receiver_obstruction_paths`, `k7_minor_of_matched_receiver_society` | [`Paper2/HighTangle/ReceiverObstructionChains.lean`](Paper2/HighTangle/ReceiverObstructionChains.lean), [`Paper2/HighTangle/ReceiverModelBoundary.lean`](Paper2/HighTangle/ReceiverModelBoundary.lean) |
| Proposition 4.4 | `Paper2.HighTangle.one_dispersed_in_cleared_cut` | [`Paper2/HighTangle/ReceiverOneDispersed.lean`](Paper2/HighTangle/ReceiverOneDispersed.lean) |
| Lemma 4.5 | `Paper2.HighTangle.clean_wall_system_of_one_dispersed` | [`Paper2/HighTangle/CleanDiscThreshold.lean`](Paper2/HighTangle/CleanDiscThreshold.lean) |
| Lemma 4.6 | `Paper2.HighTangle.short_star_from_clean_guard_bramble` (live $d=5$ cover); `exists_plane_torso_with_mixed_facial_cover` (standalone compiled $d=60$ variant, unused by `theorem_1_1`) | [`Paper2/HighTangle/ShortStarAssembly.lean`](Paper2/HighTangle/ShortStarAssembly.lean), [`Paper2/HighTangle/TorsoMixedAssembly.lean`](Paper2/HighTangle/TorsoMixedAssembly.lean) |
| Lemma 4.7 | `Paper2.HighTangle.exists_unpaid_degree_five_of_euler_bounds` | [`Paper2/HighTangle/Curvature.lean`](Paper2/HighTangle/Curvature.lean) |
| Lemma 4.8 | `Paper2.HighTangle.short_star_from_clean_guard_bramble` | [`Paper2/HighTangle/ShortStarAssembly.lean`](Paper2/HighTangle/ShortStarAssembly.lean) |
| Lemma 4.9 | `Paper2.HighTangle.SphericalCut.pack_clean_wall_fans` | [`Paper2/HighTangle/CleanWallFanPacking.lean`](Paper2/HighTangle/CleanWallFanPacking.lean) |
| Lemma 4.10 | `Paper2.HighTangle.SphericalCut.CleanWallSystem.two_apex_of_packed_fans` | [`Paper2/HighTangle/GuardedLadder.lean`](Paper2/HighTangle/GuardedLadder.lean) |
| Theorem 4.11 | `Paper2.HighTangle.theorem_4_9` | [`Paper2/HighTangle/ReceiverOneDispersed.lean`](Paper2/HighTangle/ReceiverOneDispersed.lean) |
| Lemma 5.1 | `Paper2.lemma_5_1` | [`Paper2/AdhesionChain.lean`](Paper2/AdhesionChain.lean) |
| Theorem 5.3 | `Paper2.theorem_5_3_1` (calling helper `theorem_5_3_2`) | [`Paper2/CylinderTheorem.lean`](Paper2/CylinderTheorem.lean) |
| Lemma 5.4 | `Paper2.normalised_rails_of_large_order` | [`Paper2/BoundedWidthSetup.lean`](Paper2/BoundedWidthSetup.lean) |
| Lemma 5.5 | `Paper2.ReturnFrame.linkage_exact` | [`Paper2/ReturnExact.lean`](Paper2/ReturnExact.lean) |
| Lemma 5.6 | `Paper2.GroupedRailSections.lemma_5_6` | [`Paper2/GroupedComponentOrder.lean`](Paper2/GroupedComponentOrder.lean) |
| Theorem 5.7 | `Paper2.Integration.theorem_5_7_unconditional` | [`Paper2/Integration/MainTheorems.lean`](Paper2/Integration/MainTheorems.lean) |

### Internal structural differences between prose and Lean

The exported top-level declarations establish Theorem 1.1 and Corollaries
1.2–1.4 directly (each top-level theorem quantifies its own `∃ N₇ : ℕ` while
unpacking the shared `theorem_1_1` witness internally; `corollary_1_3` exports
the minor-minimal order bound directly with the intermediate six-colourability
step inlined in `Corollaries.lean`, and the standalone converse
`Paper2.extremal_join` of Corollary 1.4 is proved in `Extremal.lean`). Inside
the proof, Section 5 follows the manuscript step-for-step including the exact
quantitative bound $N_0(w)$, while several steps in Sections 2–4 take a cleaner
formal path in Lean:

- **Treewidth-to-tangle split (`Paper2/Basic.lean`):** Uses `GraphMinor`'s
  verified Robertson–Seymour GM X (5.2) directly rather than bramble duality.
- **Klein-bottle triangulation (`Theorem 3.2`):** Proves every type-1, type-3,
  and type-5 enlargement of the explicit 32-vertex mesh $T_4$ contains $K_7$
  directly, bypassing the flat-metric compactness argument of Lemma 3.1.
- **Vortex surgery (`Proposition 3.6`):** Uses a rooted torso to suppress
  ordinary-cell interiors and places disjoint collars around the original
  vortices, clearing apex-neighbour zones directly without running sequential
  $t$-extensions.
- **Projective rooted $K_5$ routing (`Lemma 3.7`):** Discharges rim freeness
  and disc routing via `GraphMinor`'s verified GM XIV (7.8) (using 3 outer
  cycles) and GM XII (3.2) / (1.1), rather than formalising Liu–Thomas Theorems
  5.2 and 5.8.
- **Projective-plane triangulation exclusion (`Theorem 3.9`):** Uses an
  explicit projective square-quotient triangulation of side $j = 6(4b+1)+1$
  carrying persistent $K_{3,3}$ minors (`ProjectiveMeshWitness.lean`), bypassing
  the compactness and $K_5$ unique-nonplanar-component argument.
- **Receiver planting (`Proposition 4.4`):** Uses a polygonal overlay
  subdivided at intersections and overlap endpoints, plants the receiver's
  arbitrary-degree vertices directly as rooted minor bags (avoiding barycentric
  subcubification), uses $2s+1$ rings for the specialised KNTW 1.8, and applies
  an Erdős–Szekeres extraction over $q_0^2+1$ slots to recover $q$ cyclically
  monotone gateways.
- **Unlabelled clean wall system (`Lemma 4.5`):** Plants a single large
  elementary wall (already subcubic) and carves the $b+1$ concentric wall
  rectangles and guarded subwalls inside it, avoiding barycentric subdivision
  and cycle-replacement subcubification.
- **Torso facial cover and Euler surplus (`Lemmas 4.6–4.8`):** The live
  high-tangle path in `ShortStarAssembly.lean` feeds a bramble directly
  (bypassing treewidth / Seymour–Thomas (1.4)), reserves two singletons per
  triple of $A$ only (covering $D = H \cup B$ via the deleted-point facial
  cover), omits the unused non-facial-triangle exclusion, charges the unbounded
  face into $P'$, and proves Lemma 4.7 existentially by contradiction
  (`Curvature.lean`); the standalone module `TorsoMixedAssembly.lean` retains
  the earlier $d=60$ mixed edge/vertex version (compiled and audited, not
  imported by `theorem_1_1`).
- **Local tightenings:** Lemma 4.1 uses 4 intervening cycles instead of 5
  (`DrawnAnnularCross.lean`); Lemma 4.9 uses the tighter deletion budget
  $16k+z$ instead of $16km+z$ (`Fans.lean`); Remark 5.2's `(L6)` counterexample
  is prose-only (Lean bypasses `(L6)` directly); and Section 5 proves
  $J - V(C)$ connected by adding an exterior fan vertex over $C$ and applying
  Wagner's $K_5$ exclusion (`RuralFacialConnectivity.lean`).

## External literature formalised

All cited external results on the proof path — including the Four Colour
Theorem — are discharged internally with zero external theorem premises and no
custom axioms:

- **Formalised in full published generality:** the Four Colour Theorem (via the
  pinned `FourColorPlanarity` formalisation of Gonthier's proof, bridged to
  `GraphMinor`'s plane embeddings in `FourColorGraphBridge.lean`), Euler's
  planar edge bound and
  triangulation equality, bipartite planar Euler bound, Wagner's $K_5$-minor
  exclusion for planar graphs, Mader's Satz 6 (`Mader1968b`), Dvořák–Thomas
  Theorems 23 and 27 and Lemmas 33–34 (`DT2014`), KNTW Lemmas 4.1 and 8.1 and
  Theorem 7.3 (`KNTWbdtw`), KNTW Theorems 11.1–11.2 (`KNTWlarge`), DeVos–Seymour
  Theorem 3.1 (`DS2003`), Diestel–Kawarabayashi–Wollan Lemma 5.1 (`DKW2012`),
  Fabila-Monroy–Wood Theorem 9 (`FMW2013`), and Kawarabayashi–Wollan Theorem 1
  (`KW2010`).
- **Formalised in the specialised or corrected forms needed by the $K_7$ proof
  path:** Hegde–Thomas Theorem 2.1 (`HT2018`) on $T_4$; Thilikos–Wiederrecht
  Lemmas 28 and 31 (`TW2022`) on clean finite-cell drawn renditions at each
  fixed grid order $t$ (including $t=18$); Dvořák–Thomas Theorem 28 and Lemma
  32 on the placed arrangement projection; KNTW Theorem 1.8 (`KNTWlarge`) for
  simple $(2s+1)$-nested societies at $s \ge 25$; Norin–Thomas Theorem (10.2)
  (`NT2016`) for two-hub 104-rung ladders; Golovach–Stamoulis–Thilikos
  Corollary 1 (`GST2022`) at middle-belt width 5; and KNTW Lemma 2.4
  (`KNTWbdtw`) with cyclic rail adjacency. (Liu–Thomas Theorems 5.2 and 5.8,
  cited in prose Lemma 3.7, are discharged instead by `GraphMinor`'s verified
  GM XIV (7.8) and GM XII (3.2) / (1.1).)

## `GraphMinor` dependency profile

The selective import profile keeps build times manageable while reusing
`GraphMinor`'s verified topological and structural infrastructure. Each count
includes the root module and its transitive `GraphMinor` source files:

| Root | `GraphMinor` files | Role in this formalisation |
|---|---:|---|
| `GraphMinor.Statement` | 1 | Base graph interfaces |
| `GraphMinor.Minor.Model` | 3 | Minor conversions |
| `GraphMinor.Menger.Basic` / `SimpleGraph` | 5 | Simple-graph Menger theorem |
| `GraphMinor.Thomas.LeanDecomp` | 8 | Bellenbaum–Diestel lean decompositions |
| `GraphMinor.GM10.TreeWidth` | 11 | Treewidth-to-tangle duality (GM X 5.2) |
| `GraphMinor.HP25.Web` | 5 | Topological plane embeddings and faces |
| `GraphMinor.Surface.PlaneDisc` | 20 | Crosscut and Schoenflies theorems |
| `GraphMinor.GM14.WhitneyFaces` | 123 | Facial circuits in 3-connected plane graphs |
| `GraphMinor.Planar.Defs` | 178 | Planar embedding combinatorics |
| `GraphMinor.Crossing.PlanarEuler` | 253 | Euler edge bound and triangulation equality |
| `GraphMinor.Wagner.PlanarBridge` | 2,416 | Planar $K_5$-minor exclusion |
