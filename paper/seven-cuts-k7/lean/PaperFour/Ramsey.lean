import PaperFour

namespace PaperFour.Ramsey
open C21 C21.Graph Finset
open scoped Classical
theorem clique_from_many_nonadj (G : Graph) (T : Finset (Fin G.n)) (w : Fin G.n)
    (hw : w ∈ T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z)
    (M : Finset (Fin G.n)) (hM : M ⊆ T.erase w) (hMc : 3 ≤ M.card)
    (hN : ∀ x ∈ M, ¬ G.graph.Adj w x) :
    ∃ A ⊆ T, A.card = 3 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y := by
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq hMc
  refine ⟨A, ?_, hAc, ?_⟩
  · exact hA.trans (hM.trans (erase_subset w T))
  · intro x hx y hy hxy
    have hxM : x ∈ M := hA hx
    have hyM : y ∈ M := hA hy
    have hxE : x ∈ T.erase w := hM hxM
    have hyE : y ∈ T.erase w := hM hyM
    have hxT : x ∈ T := mem_of_mem_erase hxE
    have hyT : y ∈ T := mem_of_mem_erase hyE
    have hxw : x ≠ w := ne_of_mem_erase hxE
    have hyw : y ≠ w := ne_of_mem_erase hyE
    rcases hT w hw x hxT y hyT (Ne.symm hxw) (Ne.symm hyw) hxy with hwx | hwy | hxya
    · exact absurd hwx (hN x hxM)
    · exact absurd hwy (hN y hyM)
    · exact hxya
theorem clique_of_two_adj_neighbours (G : Graph) (T : Finset (Fin G.n))
    (w a b : Fin G.n) (hw : w ∈ T) (ha : a ∈ T) (hb : b ∈ T)
    (hwa : w ≠ a) (hwb : w ≠ b) (hab : a ≠ b)
    (hwaAdj : G.graph.Adj w a) (hwbAdj : G.graph.Adj w b)
    (habAdj : G.graph.Adj a b) :
    ∃ A ⊆ T, A.card = 3 ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y := by
  refine ⟨{w, a, b}, ?_, ?_, ?_⟩
  · intro u hu
    rcases mem_insert.mp hu with hu | hu
    · rw [hu]; exact hw
    · rcases mem_insert.mp hu with hu | hu
      · rw [hu]; exact ha
      · rw [mem_singleton.mp hu]; exact hb
  · exact card_eq_three.mpr ⟨w, a, b, hwa, hwb, hab, rfl⟩
  · intro u hu v hv huv
    have hu3 : u = w ∨ u = a ∨ u = b := by
      rcases mem_insert.mp hu with hu | hu
      · exact Or.inl hu
      · rcases mem_insert.mp hu with hu | hu
        · exact Or.inr (Or.inl hu)
        · exact Or.inr (Or.inr (mem_singleton.mp hu))
    have hv3 : v = w ∨ v = a ∨ v = b := by
      rcases mem_insert.mp hv with hv | hv
      · exact Or.inl hv
      · rcases mem_insert.mp hv with hv | hv
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr (mem_singleton.mp hv))
    rcases hu3 with hu | hu | hu <;> rcases hv3 with hv | hv | hv
    · exact absurd (hu.trans hv.symm) huv
    · rw [hu, hv]; exact hwaAdj
    · rw [hu, hv]; exact hwbAdj
    · rw [hu, hv]; exact G.graph.symm.symm w a hwaAdj
    · exact absurd (hu.trans hv.symm) huv
    · rw [hu, hv]; exact habAdj
    · rw [hu, hv]; exact G.graph.symm.symm w b hwbAdj
    · rw [hu, hv]; exact G.graph.symm.symm a b habAdj
    · exact absurd (hu.trans hv.symm) huv
theorem triangle_in_six : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 6 →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z) →
    ∃ A ⊆ T, A.card = 3 ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) := by
  intro G T hcard hT
  have hpos : 0 < T.card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have herase : (T.erase w).card = 5 := by
    rw [Finset.card_erase_of_mem hw, hcard]
  let N := (T.erase w).filter (fun x => G.graph.Adj w x)
  let M := (T.erase w).filter (fun x => ¬ G.graph.Adj w x)
  have hdis : Disjoint N M := by
    rw [Finset.disjoint_left]
    intro a ha hm
    exact (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp ha).2
  have hun : N ∪ M = T.erase w := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp ha).1
    · intro ha
      by_cases hadj : G.graph.Adj w a
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha, hadj⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha, hadj⟩))
  have hsum : N.card + M.card = 5 := by
    rw [← herase, ← hun]
    exact (Finset.card_union_of_disjoint hdis).symm
  by_cases hmany : 3 ≤ M.card
  · have hMsub : M ⊆ T.erase w := by
      intro a ha
      exact (Finset.mem_filter.mp ha).1
    exact clique_from_many_nonadj G T w hw hT M hMsub hmany
      (fun x hx => (Finset.mem_filter.mp hx).2)
  · have hNge : 3 ≤ N.card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hNge
    rw [Finset.card_eq_three] at hScard
    obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := hScard
    have hxS : x ∈ S := by simp [hS]
    have hyS : y ∈ S := by simp [hS]
    have hzS : z ∈ S := by simp [hS]
    have hmem : ∀ a ∈ S, a ∈ T ∧ a ≠ w ∧ G.graph.Adj w a := by
      intro a ha
      obtain ⟨haE, haAdj⟩ := Finset.mem_filter.mp (hSsub ha)
      obtain ⟨haw, haT⟩ := Finset.mem_erase.mp haE
      exact ⟨haT, haw, haAdj⟩
    obtain ⟨hxT, hxw, hxAdj⟩ := hmem x hxS
    obtain ⟨hyT, hyw, hyAdj⟩ := hmem y hyS
    obtain ⟨hzT, hzw, hzAdj⟩ := hmem z hzS
    rcases hT x hxT y hyT z hzT hxy hxz hyz with hxyA | hxzA | hyzA
    · exact clique_of_two_adj_neighbours G T w x y hw hxT hyT hxw.symm hyw.symm hxy
        hxAdj hyAdj hxyA
    · exact clique_of_two_adj_neighbours G T w x z hw hxT hzT hxw.symm hzw.symm hxz
        hxAdj hzAdj hxzA
    · exact clique_of_two_adj_neighbours G T w y z hw hyT hzT hyw.symm hzw.symm hyz
        hyAdj hzAdj hyzA

end PaperFour.Ramsey

#print axioms PaperFour.Ramsey.triangle_in_six
