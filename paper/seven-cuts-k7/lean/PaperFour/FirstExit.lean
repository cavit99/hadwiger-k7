import PaperFour

namespace PaperFour.FirstExit
open C21 C21.Graph Finset
open scoped Classical
theorem first_exit : ∀ (G : Graph) (E S : Finset (Fin G.n)), (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) → S.Nonempty → S ⊂ E → (∃ x ∈ S, ∃ y ∈ (E \ S), G.graph.Adj x y) := by
  classical
  intro G E S hconn hS hSE
  have hsub : S ⊆ E := by
    first
    | exact hSE.1
    | exact le_of_lt hSE
  have hnsub : ¬ E ⊆ S := by
    first
    | exact hSE.2
    | exact not_le_of_gt hSE
  obtain ⟨x, hx⟩ := hS
  have walkExit : ∀ {z : Fin G.n}, Within G.graph (fun v => v ∈ E) x z →
      z ∈ S ∨ (∃ a ∈ S, ∃ b ∈ (E \ S), G.graph.Adj a b) := by
    intro z p
    induction p with
    | refl _ => exact Or.inl hx
    | step q adj hz ih =>
        rename_i u v
        rcases ih with hu | hexit
        · by_cases hs : v ∈ S
          · exact Or.inl hs
          · exact Or.inr ⟨u, hu, v, Finset.mem_sdiff.mpr ⟨hz, hs⟩, adj⟩
        · exact Or.inr hexit
  have hout : ∃ y ∈ E, y ∉ S := by
    by_contra h
    apply hnsub
    intro y hy
    by_contra hys
    exact h ⟨y, hy, hys⟩
  obtain ⟨y, hyE, hyS⟩ := hout
  exact (walkExit (hconn x (hsub hx) y hyE)).resolve_left hyS

end PaperFour.FirstExit

#print axioms PaperFour.FirstExit.first_exit
