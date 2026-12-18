import PaperFour.PackingWalk
import C21.Linkage

namespace PaperFour.PackingSupport
open C21 C21.Graph Finset
open scoped Classical
theorem packing_support : ∀ (G : Graph) (W X Y : Finset (Fin G.n)), ∀ (k : ℕ) (H : SimpleGraph (Fin G.n)) (P : C21.Linkage.Packing H W X Y k), let M := fun i => (P.route i).walk.support.toFinset; (∀ i, (P.route i).start ∈ M i ∧ (P.route i).finish ∈ M i ∧ M i ⊆ W) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, ∀ x ∈ M i, ∀ y ∈ M i, Within H (fun z => z ∈ M i) x y) := by
  intro G W X Y k H P
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (P.route i).walk.start_mem_support
    · exact List.mem_toFinset.mpr (P.route i).walk.end_mem_support
    · intro x hx
      exact P.support i x (List.mem_toFinset.mp hx)
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hij (P.exclusive i j x (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))
  · intro i x hx y hy
    have px := PaperFour.PackingWalk.packing_walk G H _ _ (P.route i).walk x
      (List.mem_toFinset.mp hx)
    have py := PaperFour.PackingWalk.packing_walk G H _ _ (P.route i).walk y
      (List.mem_toFinset.mp hy)
    exact Within.mono (fun _ hz => List.mem_toFinset.mpr hz) (px.reverse.trans py)

end PaperFour.PackingSupport

#print axioms PaperFour.PackingSupport.packing_support
