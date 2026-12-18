import PaperFour.PackingRanges
import C21.Linkage

namespace PaperFour.PackingFixed
open C21 C21.Graph Finset
open scoped Classical
theorem packing_fixed : ∀ (G : Graph) (W X Y : Finset (Fin G.n)), ∀ (k : ℕ) (H : SimpleGraph (Fin G.n)) (P : C21.Linkage.Packing H W X Y k), X.card = k → Y.card = k → (∀ i, C21.Linkage.Trimmed (P.route i) X Y) → ∀ i, ((P.route i).start ∈ Y ↔ (P.route i).finish ∈ X) ∧ ((P.route i).start ∈ Y → (P.route i).start = (P.route i).finish) := by
  intro G W X Y k H P _ _ htrim i
  have hs : (P.route i).start ∈ (P.route i).walk.support := by
    first
    | exact SimpleGraph.Walk.start_mem_support _
    | simpa
  have hf : (P.route i).finish ∈ (P.route i).walk.support := by
    first
    | exact SimpleGraph.Walk.end_mem_support _
    | simpa
  have fixed : (P.route i).start ∈ Y → (P.route i).start = (P.route i).finish := by
    intro hy
    first
    | exact (htrim i).last _ hs hy
    | exact ((htrim i).last _ hs hy).symm
  refine ⟨⟨?_, ?_⟩, fixed⟩
  · intro hy
    rw [← fixed hy]
    exact P.source i
  · intro hx
    have heq : (P.route i).start = (P.route i).finish := by
      first
      | exact (htrim i).first _ hf hx
      | exact ((htrim i).first _ hf hx).symm
    rw [heq]
    exact P.target i

end PaperFour.PackingFixed

#print axioms PaperFour.PackingFixed.packing_fixed
