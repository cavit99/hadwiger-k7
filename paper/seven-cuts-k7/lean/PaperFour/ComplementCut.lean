import PaperFour

namespace PaperFour.ComplementCut
open C21 C21.Graph Finset
open scoped Classical
theorem complement_cut : ∀ (G : Graph) (T : Finset (Fin G.n)),
    (∀ U ⊆ T, G.graph.IsIndepSet (↑U : Set (Fin G.n)) → U.card ≤ 2) →
    (∀ S ⊆ T, S.card = 5 → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.graph.Adj x y) → False) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, G.graphᶜ.Adj x y → G.graphᶜ.Adj y z → ¬ G.graphᶜ.Adj z x) ∧
    (∀ I ⊆ T, G.graphᶜ.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 4) := by
  intro G T hInd hFive
  constructor
  · intro x hx y hy z hz hxy hyz hzx
    rw [SimpleGraph.compl_adj] at hxy hyz hzx
    obtain ⟨hxy_ne, hxy_na⟩ := hxy
    obtain ⟨hyz_ne, hyz_na⟩ := hyz
    obtain ⟨hzx_ne, hzx_na⟩ := hzx
    set U : Finset (Fin G.n) := insert x (insert y ({z} : Finset (Fin G.n))) with hUdef
    have hx_not : x ∉ insert y ({z} : Finset (Fin G.n)) := by
      intro hxmem
      rw [Finset.mem_insert, Finset.mem_singleton] at hxmem
      rcases hxmem with h | h
      · exact hxy_ne h
      · exact hzx_ne h.symm
    have hy_not : y ∉ ({z} : Finset (Fin G.n)) := by
      rw [Finset.mem_singleton]
      exact hyz_ne
    have hcard : U.card = 3 := by
      rw [hUdef, Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_singleton]
    have hUs : U ⊆ T := by
      intro a ha
      rw [hUdef, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    have hUi : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, hUdef, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hxy_na
      · exact fun h => hzx_na h.symm
      · exact fun h => hxy_na h.symm
      · exact absurd rfl hab
      · exact hyz_na
      · exact hzx_na
      · exact fun h => hyz_na h.symm
      · exact absurd rfl hab
    have hle : U.card ≤ 2 := hInd U hUs hUi
    rw [hcard] at hle
    exact absurd hle (by decide)
  · intro I hIT hI
    by_contra hge
    have h5 : 5 ≤ I.card := Nat.succ_le_of_lt ((Nat.not_le).mp hge)
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq h5
    apply hFive S (Finset.Subset.trans hS hIT) hSc
    intro x hx y hy hne
    have hna : ¬ G.graphᶜ.Adj x y :=
      hI (Finset.mem_coe.mpr (hS hx)) (Finset.mem_coe.mpr (hS hy)) hne
    rw [SimpleGraph.compl_adj] at hna
    by_contra hnot
    exact hna ⟨hne, hnot⟩

end PaperFour.ComplementCut

#print axioms PaperFour.ComplementCut.complement_cut
