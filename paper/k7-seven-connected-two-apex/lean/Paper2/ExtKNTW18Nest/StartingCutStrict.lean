module

public import Paper2.ExtKNTW18Nest.TightNest
import GraphMinor.GM14.FewCircuits

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {N : Neighborhood V E}

private theorem inside_of_disjoint_circuit_rims (P : Presentation N)
    {A B : Graph V E} (hA : A ≤ N.G) (hB : B ≤ N.G) (hdis : Disjoint V(A) V(B))
    {D K : Set EuclideanPlane} (hK : IsClosedDisc K)
    (hd : subBd D = graphDrawingSubgraphU P.Γ A)
    (hk : subBd K = graphDrawingSubgraphU P.Γ B) (hle : D ⊆ K) : D ⊆ interior K := by
  intro x hx
  rw [interior_eq_discInt_plane hK]
  refine ⟨hle hx, fun h => ?_⟩
  have hxK : x ∈ subBd K := subBd_eq_discBd_plane hK ▸ h
  have hxD : x ∈ subBd D := inter_subBd_subset_subBd hle ⟨hx, hxK⟩
  exact Set.disjoint_left.mp (disjoint_subgraphU_of_disjoint_vertexSet P.Γ hA hB hdis)
    (hd ▸ hxD) (hk ▸ hxK)

/-- Tighten a nest within the family of ring discs that strictly enclose
the cuff. A competing disc must still enclose the cuff and all earlier
rings in its interior. -/
theorem exists_strict_tight_nest (P : Presentation N) {s : ℕ} {C : Fin s → Graph V E}
    (hC : N.IsNest P C) (hstrict : ∀ {i : Fin s} {D : Set EuclideanPlane},
      IsClosedDisc D → subBd D = graphDrawingSubgraphU P.Γ (C i) → P.Δ₀ ⊆ interior D) :
    ∃ (J : Fin s → Graph V E) (R : Fin s → Set EuclideanPlane),
      N.IsNest P J ∧ (∀ i, IsClosedDisc (R i) ∧ discBd (R i) = graphDrawingSubgraphU P.Γ (J i)) ∧
      (∀ i, P.Δ₀ ⊆ interior (R i) ∧ R i ⊆ P.Δ) ∧
      (∀ i j, i < j → R i ⊆ interior (R j)) ∧
      ∀ (i : Fin s) (Q : Graph V E) (B : Set EuclideanPlane),
        IsGraphCircuit N.G Q → IsClosedDisc B → discBd B = graphDrawingSubgraphU P.Γ Q →
        P.Δ₀ ⊆ interior B → B ⊆ R i → (∀ j < i, R j ⊆ interior B) → B = R i := by
  classical
  obtain ⟨hc, hdis, D, hD, hcontain, hmono⟩ := hC
  let Ring (K : Set EuclideanPlane) : Prop := IsClosedDisc K ∧
    ∃ A : Graph V E, IsGraphCircuit N.G A ∧ subBd K = graphDrawingSubgraphU P.Γ A
  have hfinite : Finite {K : Set EuclideanPlane // Ring K} := by
    have hw (K : {K : Set EuclideanPlane // Ring K}) :
        ∃ A : {A : Graph V E // A ≤ N.G}, subBd K.val = graphDrawingSubgraphU P.Γ A.val := by
      obtain ⟨_, A, hA, hKA⟩ := K.property
      exact ⟨⟨A, hA.1⟩, hKA⟩
    choose f hf using hw
    let _ : Finite {A : Graph V E // A ≤ N.G} :=
      (GM14.finite_subgraphs N.finite_V N.finite_E).to_subtype
    refine Finite.of_injective f fun K L he => Subtype.ext ?_
    apply eq_of_discBd_eq K.property.1 L.property.1
    rw [← subBd_eq_discBd_plane K.property.1, ← subBd_eq_discBd_plane L.property.1, hf K, hf L, he]
  let candidates : Set (Fin s → Set EuclideanPlane) := {R | (∀ i, Ring (R i)) ∧
    (∀ i, P.Δ₀ ⊆ interior (R i) ∧ R i ⊆ D i) ∧ ∀ i j, i < j → R i ⊆ interior (R j)}
  have hfin : candidates.Finite := by
    let _ := hfinite
    apply Set.finite_coe_iff.mp
    refine Finite.of_injective (fun R : candidates => fun i : Fin s =>
      (⟨R.val i, R.property.1 i⟩ : {K : Set EuclideanPlane // Ring K})) ?_
    intro A B he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  have hne : candidates.Nonempty := ⟨D, fun i => ⟨(hD i).1, C i, hc i, (hD i).2⟩,
    fun i => ⟨hstrict (hD i).1 (hD i).2, Subset.rfl⟩,
    fun i j hij => inside_of_disjoint_circuit_rims P (hc i).1 (hc j).1 (hdis hij.ne)
      (hD j).1 (hD i).2 (hD j).2 (hmono i j hij.le)⟩
  obtain ⟨R, hr⟩ := hfin.exists_minimal hne
  choose J hJ hbd using fun i => (hr.prop.1 i).2
  have hR (i : Fin s) := (hr.prop.1 i).1
  have horder := hr.prop.2.2
  have hdisj : Pairwise fun i j => Disjoint V(J i) V(J j) := by
    have forward (i j : Fin s) (hij : i < j) : Disjoint V(J i) V(J j) := by
      rw [Set.disjoint_left]
      intro x hx hy
      have hi := hbd i ▸ vertexPt_mem_subgraphU P.Γ hx (hJ i).1
      have hj := hbd j ▸ vertexPt_mem_subgraphU P.Γ hy (hJ j).1
      have hi' := horder i j hij (discBd_subset _ (subBd_eq_discBd_plane (hR i) ▸ hi))
      rw [interior_eq_discInt_plane (hR j)] at hi'
      exact hi'.2 (subBd_eq_discBd_plane (hR j) ▸ hj)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact forward i j h
    · exact (forward j i h).symm
  have hK (i : Fin s) : P.Δ₀ ⊆ interior (R i) ∧ R i ⊆ P.Δ :=
    ⟨(hr.prop.2.1 i).1, (hr.prop.2.1 i).2.trans (hcontain i).2⟩
  refine ⟨J, R, ⟨hJ, hdisj, R, fun i => ⟨hR i, hbd i⟩,
    fun i => ⟨(hK i).1.trans interior_subset, (hK i).2⟩, ?_⟩,
    fun i => ⟨hR i, (subBd_eq_discBd_plane (hR i)).symm.trans (hbd i)⟩, hK, horder, ?_⟩
  · intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (horder i j h).trans interior_subset
    · exact Subset.rfl
  · intro i Q B hQ hB hbdB h₀B hBR hprior
    let R' := Function.update R i B
    have hi : R' i = B := Function.update_self i B R
    have hj (j : Fin s) (h : j ≠ i) : R' j = R j := Function.update_of_ne h B R
    have hle : R' ≤ R := by
      intro j
      by_cases h : j = i
      · subst j
        simpa only [R', Function.update_self] using hBR
      · simp only [R', Function.update_of_ne h, Subset.rfl]
    have hmember : R' ∈ candidates := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases h : j = i
        · subst j
          rw [hi]
          exact ⟨hB, Q, hQ, (subBd_eq_discBd_plane hB).trans hbdB⟩
        · rw [hj j h]; exact hr.prop.1 j
      · intro j
        refine ⟨?_, (hle j).trans (hr.prop.2.1 j).2⟩
        by_cases h : j = i
        · subst j
          rw [hi]; exact h₀B
        · rw [hj j h]; exact (hK j).1
      · intro j k hjk
        by_cases h : k = i
        · subst k
          rw [hi]; exact (hle j).trans (hprior j hjk)
        · rw [hj k h]; exact (hle j).trans (horder j k hjk)
    exact hi.symm.trans
      (congrFun (le_antisymm hle (hr.le_of_le hmember hle)) i)

end Paper2.ExtKNTW18Nest
