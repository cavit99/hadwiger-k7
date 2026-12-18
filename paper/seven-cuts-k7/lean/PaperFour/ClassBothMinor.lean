import PaperFour.CoverEdges
import PaperFour.DoubleFour

namespace PaperFour.ClassBothMinor
open C21 C21.Graph Finset
open scoped Classical
theorem class_both_minor : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Fin 7 → Finset (Fin G.n)), Function.Injective t →
∀ (A B : Finset (Fin G.n)), Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ i, X i ⊆ insert (t i) A ∧ Y i ⊆ insert (t i) B) →
(∀ i, t i ∈ X i ∧ t i ∈ Y i) →
(∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (Y i) (Y j)) →
(∀ i, (∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y)) →
∀ (E : List (Fin 7 × Fin 7)), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); ∀ R S : List (Fin 7), (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∀ e ∈ E, (e.1 ∈ R ∧ e.2 ∈ R) ∨ (e.1 ∈ S ∧ e.2 ∈ S)) → (∀ i j, i ≠ j → i ∈ R → j ∈ R → (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y)) → (∀ i j, i ≠ j → i ∈ S → j ∈ S → (∃ x ∈ Y i, ∃ y ∈ Y j, G.graph.Adj x y)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G t X Y ht A B hAB hout hsub hroot hdisj hconn E
  dsimp only
  intro R S hmissing hcover hR hS
  refine PaperFour.DoubleFour.double_four G t X Y ht A B hAB hout hsub hroot
    hdisj hconn R.toFinset S.toFinset ?_ ?_ ?_
  · intro i j hij hi hj
    exact hR i j hij (by simpa using hi) (by simpa using hj)
  · intro i j hij hi hj
    exact hS i j hij (by simpa using hi) (by simpa using hj)
  · intro i j hij hn
    exact PaperFour.CoverEdges.cover_edges E R S hcover i j ((hmissing i j hij).2 hn)

end PaperFour.ClassBothMinor

#print axioms PaperFour.ClassBothMinor.class_both_minor
