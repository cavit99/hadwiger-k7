import PaperFour.LinkFlip
import PaperFour.LinkEdge

namespace PaperFour.LinkEither
open C21 C21.Graph Finset
open scoped Classical
theorem link_either : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∉ A) → (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → (∀ i, ∃ x ∈ A, G.graph.Adj (t i) x) → let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); ∀ a b c d, [a,b,c,d].Nodup → G.graph.Adj (t a) (t b) ∨ G.graph.Adj (t c) (t d) → linked a b c d := by
  intro G t A hinj hout hconn hattach
  dsimp only
  intro a b c d hnd hedge
  rcases hedge with hab | hcd
  · exact PaperFour.LinkEdge.link_edge G t A hinj hout hconn hattach a b c d hnd hab
  · have hnd' : [c, d, a, b].Nodup := by
      simp [List.nodup_cons, not_or, eq_comm] at hnd ⊢ <;> tauto
    have hlink :=
      PaperFour.LinkEdge.link_edge G t A hinj hout hconn hattach c d a b hnd' hcd
    exact (PaperFour.LinkFlip.link_flip G t A c d a b hlink).1

end PaperFour.LinkEither

#print axioms PaperFour.LinkEither.link_either
