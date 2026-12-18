import PaperFour

namespace PaperFour.HallRows
open C21 C21.Graph Finset
open scoped Classical
theorem hall_rows : ∀ (F : Graph) (R C : Finset (Fin F.n)), Disjoint R C → C.card = 4 →
    (∀ x ∈ R, ∀ y ∈ R, ¬ F.graph.Adj x y) → (∀ x ∈ C, ∀ y ∈ C, ¬ F.graph.Adj x y) →
    ((∀ U ⊆ R ∪ C, (∀ x ∈ U, ∀ y ∈ U, ¬ F.graph.Adj x y) → U.card ≤ 4) ↔
     ∀ S ⊆ R, S.card ≤ (C.filter (fun y => ∃ x ∈ S, F.graph.Adj x y)).card) := by
  intro F R C hRC hC hR hCol
  constructor
  · intro hInd S hS
    let N := C.filter (fun y => ∃ x ∈ S, F.graph.Adj x y)
    let M := C \ N
    have hNsub : N ⊆ C := Finset.filter_subset _ _
    have hMsub : M ⊆ C := Finset.sdiff_subset
    have hdisj : Disjoint S M :=
      Disjoint.mono_left hS (Disjoint.mono_right hMsub hRC)
    have hsub : S ∪ M ⊆ R ∪ C := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzS | hzM
      · exact Finset.mem_union_left C (hS hzS)
      · exact Finset.mem_union_right R (hMsub hzM)
    have hind : ∀ x ∈ S ∪ M, ∀ y ∈ S ∪ M, ¬ F.graph.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxS | hxM
      · rcases Finset.mem_union.mp hy with hyS | hyM
        · exact hR x (hS hxS) y (hS hyS) hxy
        · exact (Finset.mem_sdiff.mp hyM).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyM).1, x, hxS, hxy⟩)
      · rcases Finset.mem_union.mp hy with hyS | hyM
        · exact (Finset.mem_sdiff.mp hxM).2
            (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hxM).1, y, hyS, SimpleGraph.Adj.symm hxy⟩)
        · exact hCol x (hMsub hxM) y (hMsub hyM) hxy
    have hle : S.card + M.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact hInd (S ∪ M) hsub hind
    have hM4 : M.card = 4 - N.card := by
      show (C \ N).card = 4 - N.card
      rw [Finset.card_sdiff_of_subset hNsub, hC]
    have hNle4 : N.card ≤ 4 := by
      rw [← hC]
      exact Finset.card_le_card hNsub
    rw [hM4] at hle
    have h4 : N.card + (4 - N.card) = 4 := Nat.add_sub_of_le hNle4
    exact Nat.le_of_add_le_add_right (by rw [h4]; exact hle)
  · intro hHall U hUsub hUind
    let S := U ∩ R
    let N := C.filter (fun y => ∃ x ∈ S, F.graph.Adj x y)
    have hSsub : S ⊆ R := by
      intro z hz
      exact (Finset.mem_inter.mp hz).2
    have hUCsub : U ∩ C ⊆ C := by
      intro z hz
      exact (Finset.mem_inter.mp hz).2
    have hUeq : U = S ∪ (U ∩ C) := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_union.mp (hUsub hz) with hzR | hzC
        · exact Finset.mem_union_left (U ∩ C) (Finset.mem_inter.mpr ⟨hz, hzR⟩)
        · exact Finset.mem_union_right S (Finset.mem_inter.mpr ⟨hz, hzC⟩)
      · intro hz
        rcases Finset.mem_union.mp hz with hzS | hzC
        · exact (Finset.mem_inter.mp hzS).1
        · exact (Finset.mem_inter.mp hzC).1
    have hdisj : Disjoint S (U ∩ C) :=
      Disjoint.mono_left hSsub (Disjoint.mono_right hUCsub hRC)
    have hcard : U.card = S.card + (U ∩ C).card :=
      (congrArg Finset.card hUeq).trans (Finset.card_union_of_disjoint hdisj)
    have hmiss : U ∩ C ⊆ C \ N := by
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hy).2, ?_⟩
      intro hyN
      rcases (Finset.mem_filter.mp hyN).2 with ⟨x, hxS, hxy⟩
      exact hUind x (Finset.mem_inter.mp hxS).1 y (Finset.mem_inter.mp hy).1 hxy
    have hNsub : N ⊆ C := Finset.filter_subset _ _
    have hCle : (U ∩ C).card ≤ 4 - N.card := by
      have hsd : (C \ N).card = 4 - N.card := by
        rw [Finset.card_sdiff_of_subset hNsub, hC]
      rw [← hsd]
      exact Finset.card_le_card hmiss
    have hSle : S.card ≤ N.card := hHall S hSsub
    have hsum : S.card + (U ∩ C).card ≤ N.card + (4 - N.card) :=
      Nat.add_le_add hSle hCle
    have h4 : N.card + (4 - N.card) = 4 :=
      Nat.add_sub_of_le (by rw [← hC]; exact Finset.card_le_card hNsub)
    rw [hcard]
    exact Nat.le_trans hsum (Nat.le_of_eq h4)

end PaperFour.HallRows

#print axioms PaperFour.HallRows.hall_rows
