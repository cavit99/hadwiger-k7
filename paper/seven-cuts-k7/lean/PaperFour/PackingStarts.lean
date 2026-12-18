import PaperFour
import C21.Linkage

namespace PaperFour.PackingStarts
open C21 C21.Graph Finset
open scoped Classical
theorem packing_starts : ∀ (G : Graph) (W X Y : Finset (Fin G.n)), ∀ (k : ℕ) (H : SimpleGraph (Fin G.n)) (P : C21.Linkage.Packing H W X Y k), Function.Injective (fun i => (P.route i).start) ∧ Function.Injective (fun i => (P.route i).finish) := by
  intro G W X Y k H P
  have hs (i : Fin k) : (P.route i).visits (P.route i).start := by
    change (P.route i).start ∈ (P.route i).walk.support
    first
    | exact (P.route i).walk.start_mem_support
    | simp
  have hf (i : Fin k) : (P.route i).visits (P.route i).finish := by
    change (P.route i).finish ∈ (P.route i).walk.support
    first
    | exact (P.route i).walk.end_mem_support
    | simp
  constructor
  · intro i j h
    change (P.route i).start = (P.route j).start at h
    have hj : (P.route j).visits (P.route i).start := by
      rw [h]
      exact hs j
    exact P.exclusive i j _ (hs i) hj
  · intro i j h
    change (P.route i).finish = (P.route j).finish at h
    have hj : (P.route j).visits (P.route i).finish := by
      rw [h]
      exact hf j
    exact P.exclusive i j _ (hf i) hj

end PaperFour.PackingStarts

#print axioms PaperFour.PackingStarts.packing_starts
