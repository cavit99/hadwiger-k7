import PaperFour.PairContacts
import PaperFour.PairFinish

namespace PaperFour.ClassPairMinor
open C21 C21.Graph Finset
open scoped Classical
theorem class_pair_minor : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X : Fin 7 → Finset (Fin G.n)) (B : Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∈ X i) → (∀ i j, i ≠ j → Disjoint (X i) (X j)) → (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) → (∀ i, Disjoint (X i) B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → ∀ (E : List (Fin 7 × Fin 7)), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); ∀ (R : List (Fin 7)) (u v : Fin 7), u ≠ v → (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∀ i j, i ≠ j → i ∈ R → j ∈ R → (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y)) → let missing := fun x y => f x y && !(R.contains x && R.contains y); f u v = false → (∀ x y : Fin 7, x ≠ u → x ≠ v → y ≠ u → y ≠ v → missing x y = false) → (∀ x : Fin 7, x ≠ u → x ≠ v → missing x u = false ∨ missing x v = false) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X B hinj hroot hdisj hconn hdisjB hconnB hcontactB E
  dsimp only
  intro R u v huv hf hR huvFalse hrestFalse hsideFalse
  obtain ⟨hpair, hrest, hside⟩ :=
    PaperFour.PairContacts.pair_contacts G t X hroot E R u v huv hf hR
      huvFalse hrestFalse hsideFalse
  exact PaperFour.PairFinish.pair_finish G t X B hinj hroot hdisj hconn
    hdisjB hconnB hcontactB u v huv hpair hrest hside

end PaperFour.ClassPairMinor

#print axioms PaperFour.ClassPairMinor.class_pair_minor
