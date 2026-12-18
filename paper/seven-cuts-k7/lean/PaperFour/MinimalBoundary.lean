import PaperFour.Bundle

namespace PaperFour.MinimalBoundary
open C21 C21.Graph Finset
open scoped Classical
theorem boundary_erase_subset_of_unique (G : Graph) (E : Finset (Fin G.n)) (t v : Fin G.n)
    (hunique : ∀ u ∈ E, G.graph.Adj u t → u = v) :
    G.boundary (E.erase v) ⊆ insert v ((G.boundary E).erase t) := by
  intro w hw
  rcases Bundle.boundary_mem_iff.mp hw with ⟨hwY, a, ha, hadj⟩
  have haE : a ∈ E := mem_of_mem_erase ha
  by_cases hwE : w ∈ E
  · have hwv : w = v := by
      by_contra hne
      exact hwY (mem_erase.mpr ⟨hne, hwE⟩)
    rw [hwv]
    exact mem_insert_self v ((G.boundary E).erase t)
  · have hwb : w ∈ G.boundary E := Bundle.boundary_mem_iff.mpr ⟨hwE, a, haE, hadj⟩
    have hwt : w ≠ t := by
      intro heq
      have hadj' : G.graph.Adj a t := by
        rw [heq] at hadj
        exact hadj
      exact (mem_erase.mp ha).1 (hunique a haE hadj')
    exact mem_insert_of_mem (mem_erase.mpr ⟨hwt, hwb⟩)

theorem double_boundary : ∀ (G : Graph) (E : Finset (Fin G.n)), 3 ≤ E.card → (G.boundary E).card = 7 →
    (∀ Y ⊂ E, 2 ≤ Y.card → 7 < (G.boundary Y).card) →
    ∀ t ∈ G.boundary E, 2 ≤ (E ∩ G.neighbours t).card := by
  intro G E hEcard hB hmin t ht
  by_contra hlt
  rcases Bundle.boundary_mem_iff.mp ht with ⟨_, u, huE, huadj⟩
  have hmem : u ∈ E ∩ G.neighbours t :=
    mem_inter.mpr ⟨huE, (G.mem_neighbours t u).mpr (G.graph.symm.symm u t huadj)⟩
  have hle : (E ∩ G.neighbours t).card ≤ 1 :=
    Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  have hc : (E ∩ G.neighbours t).card = 1 :=
    Nat.le_antisymm hle (Nat.succ_le_of_lt (card_pos.mpr ⟨u, hmem⟩))
  rcases card_eq_one.mp hc with ⟨v, hvS⟩
  have hvmem : v ∈ E ∩ G.neighbours t := by
    rw [hvS]
    exact mem_singleton_self v
  have hvE : v ∈ E := (mem_inter.mp hvmem).1
  have hunique : ∀ x ∈ E, G.graph.Adj x t → x = v := by
    intro x hxE hxadj
    have hx : x ∈ E ∩ G.neighbours t :=
      mem_inter.mpr ⟨hxE, (G.mem_neighbours t x).mpr (G.graph.symm.symm x t hxadj)⟩
    rw [hvS] at hx
    exact mem_singleton.mp hx
  have hsub : G.boundary (E.erase v) ⊆ insert v ((G.boundary E).erase t) :=
    boundary_erase_subset_of_unique G E t v hunique
  have hss : E.erase v ⊂ E := erase_ssubset hvE
  have h1 : 1 ≤ E.card := le_trans (by decide : (1 : Nat) ≤ 3) hEcard
  have hYcard : 2 ≤ (E.erase v).card := by
    rw [card_erase_of_mem hvE]
    have hsum : 2 + 1 ≤ (E.card - 1) + 1 := by
      rw [Nat.sub_add_cancel h1]
      exact hEcard
    exact Nat.le_of_add_le_add_right hsum
  have hbig : 7 < (G.boundary (E.erase v)).card := hmin (E.erase v) hss hYcard
  have hle3 : (G.boundary (E.erase v)).card ≤ ((G.boundary E).erase t).card + 1 :=
    le_trans (card_le_card hsub) (card_insert_le v ((G.boundary E).erase t))
  have h1b : 1 ≤ (G.boundary E).card := by
    rw [hB]
    decide
  have hstep : ((G.boundary E).erase t).card + 1 = (G.boundary E).card := by
    rw [card_erase_of_mem ht]
    exact Nat.sub_add_cancel h1b
  have hle5 : (G.boundary (E.erase v)).card ≤ 7 := by
    rw [← hB, ← hstep]
    exact hle3
  exact Nat.lt_irrefl 7 (Nat.lt_of_lt_of_le hbig hle5)

end PaperFour.MinimalBoundary

#print axioms PaperFour.MinimalBoundary.double_boundary
