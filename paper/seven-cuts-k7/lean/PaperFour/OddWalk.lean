import PaperFour.ParityColour

namespace PaperFour.OddWalk
open C21 C21.Graph Finset
open scoped Classical
theorem odd_walk : ∀ (V : Type) (F : SimpleGraph V) , ¬ F.Colorable 2 → ∃ (n : ℕ) (z : ℕ → V), Odd n ∧ z n = z 0 ∧ (∀ i, i < n → F.Adj (z i) (z (i+1))) ∧ (∀ m : ℕ, ∀ w : ℕ → V, Odd m → w m = w 0 → (∀ i, i < m → F.Adj (w i) (w (i+1))) → n ≤ m) := by
  classical
  intro V F hF
  have hWalk : ∃ u : V, ∃ p : F.Walk u u, Odd p.length := by
    by_contra h
    apply hF
    exact ParityColour.parity_colour V F (fun u p hp => h ⟨u, p, hp⟩)
  let P : ℕ → Prop := fun n =>
    ∃ z : ℕ → V, Odd n ∧ z n = z 0 ∧
      (∀ i, i < n → F.Adj (z i) (z (i+1)))
  have hP : ∃ n, P n := by
    obtain ⟨u, p, hp⟩ := hWalk
    refine ⟨p.length, p.getVert, hp, ?_, ?_⟩
    · first
      | exact p.getVert_length.trans p.getVert_zero.symm
      | simp only [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    · intro i hi
      first
      | exact p.adj_getVert_succ hi
      | exact p.adj_getVert_succ i hi
      | exact?
  obtain ⟨z, ho, hc, ha⟩ := Nat.find_spec hP
  refine ⟨Nat.find hP, z, ho, hc, ha, ?_⟩
  intro m w hm hw he
  exact Nat.find_min' hP (show P m from ⟨w, hm, hw, he⟩)

end PaperFour.OddWalk

#print axioms PaperFour.OddWalk.odd_walk
