module

public import Paper2.ExtKNTW18
public import Paper2.ExtLinkages.NestCut
import GraphMinor.GM09.EarCompare
import GraphMinor.GM09.Section10g
import GraphMinor.GM09.Section8

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18 Paper2.ExtLinkages

variable {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}

/-- Cut the rural neighbourhood at the last circuit. All its circuits, including
the cut circuit, lie in the new nested core with their original drawings. -/
theorem truncation_at_last_ring {s : ℕ} (hs : 0 < s)
    (htr : IsPlanarTruncation S S₀ N) (P : Presentation N)
    (hdisc : Surface.IsClosedDisc P.Δ₀) {C : Fin s → Graph V E}
    (hC : N.IsNest P C) :
    ∃ W I O, IsPlanarTruncation S W O ∧ W.Ω.bar = V(C ⟨s - 1, by omega⟩) ∧
      ∃ T : Society V E, T.Ω = S₀.Ω ∧ T.G ≤ S₀.G ∧ IsPlanarTruncation W T I ∧
        ∃ Q : Presentation I, Surface.IsClosedDisc Q.Δ₀ ∧ I.IsNest Q C ∧
          ∀ j, graphDrawingSubgraphU Q.Γ (C j) = graphDrawingSubgraphU P.Γ (C j) := by
  let i : Fin s := ⟨s - 1, by omega⟩
  obtain ⟨T, hcomp, hΩ, hsub⟩ := htr.exists_composition
  obtain ⟨D⟩ := exists_cut_at_ring P hC i
  obtain ⟨W, hWO, hWI, hbar, _⟩ := D.compose hcomp
  let R := D.innerPresentation
  have hinner (j : Fin s) : C j ≤ D.inner.G := by
    by_cases hj : j = i
    · exact hj.symm ▸ D.cut_le
    · have hji : j.val < i.val := by
        have hn : j.val ≠ i.val := Fin.val_ne_of_ne hj
        have hval : i.val = s - 1 := rfl
        omega
      exact (D.inner_nest.1 ⟨j.val, hji⟩).1
  have hrural {M : Neighborhood V E} (R : Presentation M) : M.IsRural :=
    ⟨R.Γ, R.Δ, R.Δ₀, R.isClosedDisc_Δ, R.Δ₀_subset_Δ, R.U_subset, R.mem_bd_Δ_iff,
      R.mem_bd_Δ₀_iff, R.agrees_Δ, R.agrees_Δ₀⟩
  obtain ⟨B, hB, hcontain, hmono⟩ := hC.2.2
  have hvi : ∀ j : Fin s, j ≤ i := by
    intro j
    change j.val ≤ s - 1
    omega
  have hBR : B i ⊆ R.Δ := by
    apply subset_of_discBd_subset R.isClosedDisc_Δ (hB i).1
    rw [discBd_eq_subBd (hB i).1, (hB i).2, ← D.inner_drawing _ D.cut_le]
    exact (graphDrawingSubgraphU_subset_U _ _).trans (R.U_subset.trans sdiff_subset)
  have hvert (v : V) (hv : v ∈ V(D.inner.G)) :
      graphDrawingVertexSet R.Γ v = graphDrawingVertexSet P.Γ v := by
    have hK : Graph.noEdge {v} E ≤ D.inner.G := noEdge_le_iff.mpr (singleton_subset_iff.mpr hv)
    simpa [graphDrawingSubgraphU] using D.inner_drawing (Graph.noEdge {v} E) hK
  have hU : graphDrawingSubgraphU P.Γ D.inner.G ⊆ R.Δ \ interior P.Δ₀ := by
    intro z hz
    refine ⟨?_, (P.U_subset (graphDrawingSubgraphU_subset_U _ _ hz)).2⟩
    rw [← D.inner_drawing _ le_rfl] at hz
    exact (R.U_subset (graphDrawingSubgraphU_subset_U _ _ hz)).1
  have houter : ∀ v ∈ V(D.inner.G),
      graphDrawingVertexSet P.Γ v ⊆ subBd R.Δ ↔ v ∈ D.inner.Ω.bar := by
    intro v hv
    rw [← hvert v hv]
    exact R.mem_bd_Δ_iff v hv
  have hinside : ∀ v ∈ V(D.inner.G),
      graphDrawingVertexSet P.Γ v ⊆ subBd P.Δ₀ ↔ v ∈ D.inner.Ω₀.bar := by
    intro v hv
    rw [D.inner_order]
    exact P.mem_bd_Δ₀_iff v (D.separation.1.vertexSet_mono hv)
  obtain ⟨φ, hφ, hag⟩ := R.agrees_Δ
  obtain ⟨Q, hQ, hQ₀, _, hdraw⟩ := P.exists_of_le (N' := D.inner)
    D.separation.1 R.isClosedDisc_Δ ((hcontain i).1.trans hBR) hU houter hinside
    ⟨φ, hφ, hag.congr (fun v hv => (hvert v (D.inner.bar_subset hv)).symm)⟩
    (D.inner_order.symm ▸ P.agrees_Δ₀)
  refine ⟨W, D.inner, D.outer, isPlanarTruncation_of_composition hWO (hrural D.outerPresentation), hbar,
    T, hΩ, hsub, isPlanarTruncation_of_composition hWI (hrural Q), Q, hQ₀.symm ▸ hdisc,
    ?_, fun j => hdraw _ (hinner j)⟩
  refine ⟨fun j => ⟨hinner j, (hC.1 j).2⟩, hC.2.1, B, ?_, ?_, hmono⟩
  · intro j
    exact ⟨(hB j).1, (hB j).2.trans (hdraw _ (hinner j)).symm⟩
  · intro j
    rw [hQ, hQ₀]
    exact ⟨(hcontain j).1, (hmono j i (hvi j)).trans hBR⟩

/-- Each path of a transaction consumes a distinct boundary vertex on
each side of the fence. -/
theorem twice_transaction_card_le_boundary {P : Set (Graph V E)}
    (hP : S.IsTransaction P) : 2 * P.ncard ≤ S.Ω.bar.ncard := by
  classical
  obtain ⟨A, B, hP⟩ := hP
  choose a ha b hb hab using hP.2.2
  let ends (p : P) : Bool → V :=
    fun side => if side then a p p.property else b p p.property
  have hends (p : P) (i : Bool) : ends p i ∈ V(p.val) := by
    cases i
    · exact (hab p p.property).1.right_mem
    · exact (hab p p.property).1.left_mem
  have hbar (p : P) (i : Bool) : ends p i ∈ S.Ω.bar := by
    cases i
    · exact hP.2.1.2.1 (hb p p.property)
    · exact hP.2.1.1 (ha p p.property)
  let f (p : P × Bool) : S.Ω.bar := ⟨ends p.1 p.2, hbar p.1 p.2⟩
  have hinj : Function.Injective f := by
    rintro ⟨p, i⟩ ⟨q, j⟩ he
    have hv : ends p i = ends q j := congrArg Subtype.val he
    have hpq : p = q := by
      by_contra h
      exact Set.disjoint_left.mp (hP.1.2 p.property q.property (fun he' => h (Subtype.ext he')))
        (hends p i) (hv.symm ▸ hends q j)
    subst q
    congr 1
    cases i <;> cases j
    · rfl
    · change b p p.property = a p p.property at hv
      exact (Set.disjoint_left.mp hP.2.1.2.2.1 (ha p p.property) (hv ▸ hb p p.property)).elim
    · change a p p.property = b p p.property at hv
      exact (Set.disjoint_left.mp hP.2.1.2.2.1 (ha p p.property) (hv.symm ▸ hb p p.property)).elim
    · rfl
  have : Finite S.Ω.bar := S.Ω.finite_bar.to_subtype
  have h := Nat.card_le_card_of_injective f hinj
  simpa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Nat.mul_comm] using h

/-- The full ring count and the required depth bound for a nest whose
last circuit has at most (4(79+2s)+1) vertices. The conclusion retains the
given circuits and their drawings in the cut neighbourhood. -/
theorem restore_short_last_ring {s : ℕ} (hs : 0 < s)
    (htr : IsPlanarTruncation S S₀ N) (P : Presentation N)
    (hdisc : Surface.IsClosedDisc P.Δ₀) {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (hshort : V(C ⟨s - 1, by omega⟩).ncard ≤ 4 * (79 + 2 * s) + 1) :
    ∃ W O, IsPlanarTruncation S W O ∧ IsNestedSociety W s ∧
      W.HasLinearDecompositionOfDepthLE (2 * (79 + 2 * s)) := by
  obtain ⟨W, I, O, hWO, hbar, T, _, _, hWI, Q, hQ, hC', _⟩ :=
    truncation_at_last_ring hs htr P hdisc hC
  refine ⟨W, O, hWO, ⟨T, I, hWI, Q, C, hQ, hC'⟩, ?_⟩
  have hne : W.Ω.bar.Nonempty := by
    rw [hbar]
    obtain ⟨e, he⟩ := (hC.1 ⟨s - 1, by omega⟩).edgeSet_nonempty
    obtain ⟨a, b, hab⟩ := (C ⟨s - 1, by omega⟩).exists_isLink_of_mem_edgeSet he
    exact ⟨a, hab.left_mem⟩
  apply W.theorem_8_1_proof (Or.inl hne)
  intro F hF
  have h := twice_transaction_card_le_boundary hF
  rw [hbar] at h
  omega

end Paper2.ExtKNTW18Leaps
