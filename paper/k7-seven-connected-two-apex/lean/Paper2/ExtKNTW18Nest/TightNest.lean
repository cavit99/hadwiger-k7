module

public import Paper2.ExtKNTW18Leaps
import GraphMinor.GM09.EarCompare
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM14.FewCircuits

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18Leaps

variable {V E : Type} {N : Neighborhood V E}

private def IsCircuitDisc (P : Presentation N) (D : Set EuclideanPlane) : Prop :=
  IsClosedDisc D ∧ ∃ C : Graph V E, IsGraphCircuit N.G C ∧
    discBd D = graphDrawingSubgraphU P.Γ C

private theorem finite_circuit_discs (P : Presentation N) :
    Finite {D : Set EuclideanPlane // IsCircuitDisc P D} := by
  have hw (D : {D : Set EuclideanPlane // IsCircuitDisc P D}) :
      ∃ C : {C : Graph V E // C ≤ N.G},
        discBd D.val = graphDrawingSubgraphU P.Γ C.val := by
    obtain ⟨_, C, hC, hD⟩ := D.property
    exact ⟨⟨C, hC.1⟩, hD⟩
  choose f hf using hw
  let _ : Finite {C : Graph V E // C ≤ N.G} :=
    (GraphMinor.GM14.finite_subgraphs N.finite_V N.finite_E).to_subtype
  refine Finite.of_injective f fun A B he => Subtype.ext ?_
  exact eq_of_discBd_eq A.property.1 B.property.1 ((hf A).trans (he ▸ (hf B).symm))

private theorem subset_interior_of_disjoint_rims {G A B : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) (hA : A ≤ G) (hB : B ≤ G)
    {D F : Set EuclideanPlane} (hD : IsClosedDisc D) (hF : IsClosedDisc F)
    (hd : discBd D = graphDrawingSubgraphU Γ A) (hf : discBd F = graphDrawingSubgraphU Γ B)
    (hle : D ⊆ F) (hdisj : Disjoint V(A) V(B)) : D ⊆ interior F := by
  have hrims : Disjoint (discBd D) (discBd F) := by
    rw [Set.disjoint_iff_inter_eq_empty, hd, hf,
      graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hA hB
        (disjoint_edgeSet_of_disjoint_vertexSet hA hB hdisj),
      Set.disjoint_iff_inter_eq_empty.mp hdisj]
    simp
  intro x hx
  rw [interior_eq_discInt_plane hF]
  refine ⟨hle hx, fun hxb => ?_⟩
  have hxD : x ∈ discBd D := by
    rw [← frontier_eq_discBd_plane hD, hD.isCompact.isClosed.frontier_eq]
    refine ⟨hx, fun hi => ?_⟩
    have hf' := interior_mono hle hi
    rw [interior_eq_discInt_plane hF] at hf'
    exact hf'.2 hxb
  exact Set.disjoint_left.mp hrims hxD hxb

/-- Tighten all rings in the given drawing. Each ring disc is inclusion-minimal
subject to enclosing the cuff and containing all earlier ring discs in its
interior. -/
theorem exists_tight_nest (P : Presentation N) {s : ℕ} {C : Fin s → Graph V E}
    (hC : N.IsNest P C) :
    ∃ (J : Fin s → Graph V E) (D : Fin s → Set EuclideanPlane),
      (∀ i, IsGraphCircuit N.G (J i) ∧ IsClosedDisc (D i) ∧
        discBd (D i) = graphDrawingSubgraphU P.Γ (J i)) ∧
      (∀ i, P.Δ₀ ⊆ D i ∧ D i ⊆ P.Δ) ∧
      (∀ i j, i < j → D i ⊆ interior (D j)) ∧
      ∀ (i : Fin s) (Q : Graph V E) (B : Set EuclideanPlane),
        IsGraphCircuit N.G Q → IsClosedDisc B → discBd B = graphDrawingSubgraphU P.Γ Q →
        P.Δ₀ ⊆ B → B ⊆ D i → (∀ j < i, D j ⊆ interior B) → B = D i := by
  classical
  obtain ⟨hcirc, hdisj, outer, houter, hcontain, hmono⟩ := hC
  let nests : Set (Fin s → Set EuclideanPlane) :=
    {D | (∀ i, IsCircuitDisc P (D i)) ∧
      (∀ i, P.Δ₀ ⊆ D i ∧ D i ⊆ outer i) ∧
      ∀ i j, i < j → D i ⊆ interior (D j)}
  have houter' (i : Fin s) : IsCircuitDisc P (outer i) :=
    ⟨(houter i).1, C i, hcirc i,
      (subBd_eq_discBd_plane (houter i).1).symm.trans (houter i).2⟩
  have hne : nests.Nonempty := ⟨outer, houter', fun i => ⟨(hcontain i).1, Subset.rfl⟩,
    fun i j hij => subset_interior_of_disjoint_rims P.Γ (hcirc i).1 (hcirc j).1
      (houter i).1 (houter j).1
      ((subBd_eq_discBd_plane (houter i).1).symm.trans (houter i).2)
      ((subBd_eq_discBd_plane (houter j).1).symm.trans (houter j).2)
      (hmono i j hij.le) (hdisj hij.ne)⟩
  have hfin : nests.Finite := by
    let _ := finite_circuit_discs P
    apply Set.finite_coe_iff.mp
    refine Finite.of_injective (fun D : nests => fun i : Fin s =>
      (⟨D.val i, D.property.1 i⟩ : {B : Set EuclideanPlane // IsCircuitDisc P B})) ?_
    intro D F he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  obtain ⟨D, hD⟩ := hfin.exists_minimal hne
  have hcycle (i : Fin s) := (hD.prop.1 i).2
  choose J hJ hbd using hcycle
  refine ⟨J, D, fun i => ⟨hJ i, (hD.prop.1 i).1, hbd i⟩,
    fun i => ⟨(hD.prop.2.1 i).1, (hD.prop.2.1 i).2.trans (hcontain i).2⟩, hD.prop.2.2, ?_⟩
  intro i Q B hQ hB hBbd h₀B hBD hprior
  let D' := Function.update D i B
  have hDi : D' i = B := Function.update_self i B D
  have hDj (j : Fin s) (hj : j ≠ i) : D' j = D j := Function.update_of_ne hj B D
  have hle : D' ≤ D := fun j => by
    by_cases hj : j = i
    · subst j
      exact hDi ▸ hBD
    · exact hDj j hj ▸ Subset.rfl
  have hmember : D' ∈ nests := by
    refine ⟨fun j => ?_, fun j => ?_, fun a b hab => ?_⟩
    · by_cases hj : j = i
      · subst j
        exact hDi ▸ ⟨hB, Q, hQ, hBbd⟩
      · exact hDj j hj ▸ hD.prop.1 j
    · refine ⟨?_, (hle j).trans (hD.prop.2.1 j).2⟩
      by_cases hj : j = i
      · subst j
        exact hDi ▸ h₀B
      · exact hDj j hj ▸ (hD.prop.2.1 j).1
    · by_cases hb : b = i
      · subst b
        rw [hDi]
        exact (hle a).trans (hprior a hab)
      · rw [hDj b hb]
        exact (hle a).trans (hD.prop.2.2 a b hab)
  exact hDi.symm.trans (congrFun (le_antisymm hle (hD.le_of_le hmember hle)) i)

private theorem preconnected_disc {D : Set EuclideanPlane} (hD : IsClosedDisc D) :
    IsPreconnected D := by
  rw [← closure_interior_of_isClosedDisc hD, interior_eq_discInt_plane hD]
  exact hD.isPreconnected_discInt.closure

private theorem exists_inner_protection {s : ℕ} {K L : Set EuclideanPlane}
    (hK : IsClosedDisc K) (hL : IsClosed L) {D : Fin s → Set EuclideanPlane}
    (hD : ∀ j, IsClosedDisc (D j)) (hcontain : ∀ j, K ⊆ D j)
    (horder : ∀ j k, j < k → D j ⊆ interior (D k)) (i : Fin s)
    (hKdisj : Disjoint K L) (hdisj : ∀ j < i, Disjoint (D j) L) :
    ∃ R : Set EuclideanPlane, IsPreconnected R ∧ K ⊆ R ∧ R ⊆ D i ∧ Disjoint R L ∧
      ∀ B : Set EuclideanPlane, R ⊆ B → ∀ j < i, D j ⊆ interior B := by
  by_cases hi : i.val = 0
  · exact ⟨K, preconnected_disc hK, Subset.rfl, hcontain i, hKdisj, fun _ _ j hj => by
      have : j.val < i.val := hj
      omega⟩
  let k : Fin s := ⟨i.val - 1, by have := i.isLt; omega⟩
  have hki : k < i := by change i.val - 1 < i.val; omega
  let A := interior (D i) \ L
  have hA : IsOpen A := isOpen_interior.sdiff hL
  obtain ⟨x, hx⟩ := (hD k).nonempty_discInt
  have hx' : x ∈ D k := discInt_subset _ hx
  have hsub : D k ⊆ A := fun y hy => ⟨horder k i hki hy, Set.disjoint_left.mp (hdisj k hki) hy⟩
  let R := connectedComponentIn A x
  have hR : R ⊆ A := connectedComponentIn_subset A x
  have hkR : D k ⊆ R := (preconnected_disc (hD k)).subset_connectedComponentIn hx' hsub
  refine ⟨R, isPreconnected_connectedComponentIn, (hcontain k).trans hkR,
    hR.trans (sdiff_subset.trans interior_subset),
    Set.disjoint_left.mpr (fun y hy => (hR hy).2), ?_⟩
  intro B hRB j hj
  have hjk : j ≤ k := by
    change j.val ≤ i.val - 1
    have : j.val < i.val := hj
    omega
  have hjR : D j ⊆ R := by
    rcases lt_or_eq_of_le hjk with h | rfl
    · exact (horder j k h).trans (interior_subset.trans hkR)
    · exact hkR
  exact hjR.trans (interior_maximal hRB hA.connectedComponentIn)

/-- A chord of a tight ring inside its disc must meet the interior of
the cuff or an earlier ring disc. Contact with the cuff boundary alone
cannot prevent the smaller circuit from enclosing the whole cuff. -/
theorem no_internal_chord_of_tight_nest (P : Presentation N) (h₀ : IsClosedDisc P.Δ₀)
    {s : ℕ} {D : Fin s → Set EuclideanPlane} (hdisc : ∀ j, IsClosedDisc (D j))
    (hcontain : ∀ j, P.Δ₀ ⊆ D j) (horder : ∀ j k, j < k → D j ⊆ interior (D k))
    {i : Fin s} {C : Graph V E} (hC : IsGraphCircuit N.G C)
    (hbd : discBd (D i) = graphDrawingSubgraphU P.Γ C)
    (hmin : ∀ (J : Graph V E) (B : Set EuclideanPlane), IsGraphCircuit N.G J →
      IsClosedDisc B → discBd B = graphDrawingSubgraphU P.Γ J →
      P.Δ₀ ⊆ B → B ⊆ D i → (∀ j < i, D j ⊆ interior B) → B = D i)
    {Q : Graph V E} {u v : V} (hQ : IsGraphPathWithEnds N.G Q u v) (huv : u ≠ v)
    (hV : V(Q) ∩ V(C) = {u, v}) (hE : Disjoint E(Q) E(C))
    (hQD : graphDrawingSubgraphU P.Γ Q ⊆ D i)
    (hKdisj : Disjoint (interior P.Δ₀) (graphDrawingSubgraphU P.Γ Q))
    (hprior : ∀ j < i, Disjoint (D j) (graphDrawingSubgraphU P.Γ Q)) : False := by
  by_cases hi : i.val = 0
  · have hpre : IsPreconnected (interior P.Δ₀) :=
      (interior_eq_discInt_plane h₀).symm ▸ h₀.isPreconnected_discInt
    obtain ⟨J, B, hJ, hB, hBbd, h₀B, hBD⟩ :=
      smaller_circuit_disc_of_internal_chord P.Γ hC (hdisc i) hbd hpre
        (interior_subset.trans (hcontain i)) hQ huv hV hE hQD hKdisj
    have hcuff : P.Δ₀ ⊆ B :=
      closure_interior_of_isClosedDisc h₀ ▸ closure_minimal h₀B hB.isCompact.isClosed
    exact hBD.ne (hmin J B hJ hB hBbd hcuff hBD.subset fun j hj => by
      have : j.val < i.val := hj
      omega)
  · let k : Fin s := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hki : k < i := by change i.val - 1 < i.val; omega
    have hKdisj' := (hprior k hki).mono_left (hcontain k)
    have hclosed := (isLineWithEnds_graphDrawingSubgraphU P.Γ hQ huv).1.isCompact.isClosed
    obtain ⟨R, hR, h₀R, hRD, hRQ, hkeep⟩ :=
      exists_inner_protection h₀ hclosed hdisc hcontain horder i hKdisj' hprior
    obtain ⟨J, B, hJ, hB, hBbd, hRB, hBD⟩ :=
      smaller_circuit_disc_of_internal_chord P.Γ hC (hdisc i) hbd hR hRD hQ huv hV hE hQD hRQ
    exact hBD.ne (hmin J B hJ hB hBbd (h₀R.trans hRB) hBD.subset (hkeep B hRB))

/-- If a cut contains the cuff and all earlier discs, the open part of
a chord of a tight ring cannot avoid the cut. Its ends may lie on the
frontier of the cut. -/
theorem no_internal_chord_avoiding_cut (P : Presentation N) (h₀ : IsClosedDisc P.Δ₀)
    {s : ℕ} {D : Fin s → Set EuclideanPlane} (hdisc : ∀ j, IsClosedDisc (D j))
    (hcontain : ∀ j, P.Δ₀ ⊆ D j) (horder : ∀ j k, j < k → D j ⊆ interior (D k))
    {i : Fin s} {C : Graph V E} (hC : IsGraphCircuit N.G C)
    (hbd : discBd (D i) = graphDrawingSubgraphU P.Γ C)
    (hmin : ∀ (J : Graph V E) (B : Set EuclideanPlane), IsGraphCircuit N.G J →
      IsClosedDisc B → discBd B = graphDrawingSubgraphU P.Γ J →
      P.Δ₀ ⊆ B → B ⊆ D i → (∀ j < i, D j ⊆ interior B) → B = D i)
    {K : Set EuclideanPlane} (hK₀ : P.Δ₀ ⊆ K) (hK : ∀ j < i, D j ⊆ K)
    {Q : Graph V E} {u v : V} (hQ : IsGraphPathWithEnds N.G Q u v) (huv : u ≠ v)
    (hV : V(Q) ∩ V(C) = {u, v}) (hE : Disjoint E(Q) E(C))
    (hQD : graphDrawingSubgraphU P.Γ Q ⊆ D i)
    (havoid : Disjoint K (graphDrawingSubgraphU P.Γ Q \ {vertexPt P.Γ u, vertexPt P.Γ v})) :
    False := by
  have hends : ({vertexPt P.Γ u, vertexPt P.Γ v} : Set EuclideanPlane) ⊆ discBd (D i) := by
    have hu : u ∈ V(Q) ∩ V(C) := hV ▸ mem_insert _ _
    have hv : v ∈ V(Q) ∩ V(C) := hV ▸ mem_insert_of_mem _ rfl
    exact pair_subset (hbd ▸ vertexPt_mem_subgraphU P.Γ hu.2 hC.1)
      (hbd ▸ vertexPt_mem_subgraphU P.Γ hv.2 hC.1)
  have hdis {A : Set EuclideanPlane} (hAK : A ⊆ K) (hAD : A ⊆ interior (D i)) :
      Disjoint A (graphDrawingSubgraphU P.Γ Q) := by
    refine Set.disjoint_left.mpr fun z hz hzQ => ?_
    have hzN : z ∉ {vertexPt P.Γ u, vertexPt P.Γ v} := fun hz' =>
      ((interior_eq_discInt_plane (hdisc i) ▸ hAD hz : z ∈ discInt (D i))).2 (hends hz')
    exact Set.disjoint_left.mp havoid (hAK hz) ⟨hzQ, hzN⟩
  exact no_internal_chord_of_tight_nest P h₀ hdisc hcontain horder hC hbd hmin hQ huv hV hE hQD
    (hdis (interior_subset.trans hK₀) (interior_mono (hcontain i)))
    (fun j hj => hdis (hK j hj) (horder j i hj))

/-- Tighten the rings in the same presentation, allowing a competing
ring disc to meet the cuff. -/
theorem exists_tight_presented_nest (P : Presentation N)
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest P C) :
    ∃ (J : Fin s → Graph V E) (D : Fin s → Set EuclideanPlane),
      N.IsNest P J ∧
      (∀ i, IsClosedDisc (D i) ∧ discBd (D i) = graphDrawingSubgraphU P.Γ (J i)) ∧
      (∀ i, P.Δ₀ ⊆ D i ∧ D i ⊆ P.Δ) ∧
      (∀ i j, i < j → D i ⊆ interior (D j)) ∧
      ∀ (i : Fin s) (Q : Graph V E) (B : Set EuclideanPlane),
        IsGraphCircuit N.G Q → IsClosedDisc B → discBd B = graphDrawingSubgraphU P.Γ Q →
        P.Δ₀ ⊆ B → B ⊆ D i → (∀ j < i, D j ⊆ interior B) → B = D i := by
  obtain ⟨J, D, hJ, hcontain, horder, hmin⟩ := exists_tight_nest P hC
  have hdisc (i : Fin s) := (hJ i).2.1
  have hbd (i : Fin s) := (hJ i).2.2
  have hdisj : Pairwise fun i j => Disjoint V(J i) V(J j) := by
    have forward (i j : Fin s) (hij : i < j) : Disjoint V(J i) V(J j) := by
      rw [Set.disjoint_left]
      intro v hvi hvj
      have hx := vertexPt_mem_subgraphU P.Γ hvi (hJ i).1.1
      have hy := vertexPt_mem_subgraphU P.Γ hvj (hJ j).1.1
      rw [← hbd i] at hx
      rw [← hbd j] at hy
      have hz := horder i j hij (discBd_subset _ hx)
      rw [interior_eq_discInt_plane (hdisc j)] at hz
      exact hz.2 hy
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact forward i j h
    · exact (forward j i h).symm
  refine ⟨J, D, ⟨fun i => (hJ i).1, hdisj, D,
    fun i => ⟨hdisc i, (subBd_eq_discBd_plane (hdisc i)).trans (hbd i)⟩,
    hcontain, fun i j h => ?_⟩, fun i => ⟨hdisc i, hbd i⟩, hcontain, horder, hmin⟩
  rcases lt_or_eq_of_le h with h | rfl
  · exact (horder i j h).trans interior_subset
  · exact Subset.rfl

/-- In a tight nest, a path drawn inside a ring disc and disjoint from the
cuff and earlier disc interiors cannot be a chord joining two ring vertices.
Here disjointness includes the boundaries of the earlier discs. -/
theorem exists_nest_without_internal_chords (P : Presentation N) (h₀ : IsClosedDisc P.Δ₀)
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest P C) :
    ∃ (J : Fin s → Graph V E) (D : Fin s → Set EuclideanPlane),
      N.IsNest P J ∧
      (∀ i, IsClosedDisc (D i) ∧ discBd (D i) = graphDrawingSubgraphU P.Γ (J i)) ∧
      (∀ i, P.Δ₀ ⊆ D i ∧ D i ⊆ P.Δ) ∧
      (∀ i j, i < j → D i ⊆ interior (D j)) ∧
      ∀ (i : Fin s) {Q : Graph V E} {u v : V}, IsGraphPathWithEnds N.G Q u v →
        u ≠ v → V(Q) ∩ V(J i) = {u, v} → Disjoint E(Q) E(J i) →
        graphDrawingSubgraphU P.Γ Q ⊆ D i →
        Disjoint P.Δ₀ (graphDrawingSubgraphU P.Γ Q) →
        (∀ j < i, Disjoint (D j) (graphDrawingSubgraphU P.Γ Q)) → False := by
  obtain ⟨J, D, hJ, hdisc, hcontain, horder, hmin⟩ := exists_tight_presented_nest P hC
  refine ⟨J, D, hJ, hdisc, hcontain, horder, ?_⟩
  intro i Q u v hQ huv hV hE hQD hKdisj hprior
  exact no_internal_chord_of_tight_nest P h₀ (fun j => (hdisc j).1) (fun j => (hcontain j).1)
    horder (hJ.1 i) (hdisc i).2 (hmin i) hQ huv hV hE hQD
    (hKdisj.mono_left interior_subset) hprior

end Paper2.ExtKNTW18Nest
