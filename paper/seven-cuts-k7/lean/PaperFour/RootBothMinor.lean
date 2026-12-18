import PaperFour.ClassBothMinor
import PaperFour.ModelToRooted
import PaperFour.HiddenSide

namespace PaperFour.RootBothMinor
open C21 C21.Graph Finset
open scoped Classical
theorem root_both_minor : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); ∀ (E : List (Fin 7 × Fin 7)), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); ∀ R S : List (Fin 7), (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∀ e ∈ E, (e.1 ∈ R ∧ e.2 ∈ R) ∨ (e.1 ∈ S ∧ e.2 ∈ S)) → rooted A R → rooted B S → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hout
  dsimp only
  intro E R S hmissing hcover hA hB
  obtain ⟨MA, hMAroot, hMAinside⟩ := hA
  obtain ⟨MB, hMBroot, hMBinside⟩ := hB
  obtain ⟨X, hXroot, hXdisj, hXconn, hXadj⟩ :=
    PaperFour.ModelToRooted.model_to_rooted G t A R.toFinset
      ht (fun i => (hout i).1) MA hMAroot hMAinside
  obtain ⟨Y, hYroot, hYdisj, hYconn, hYadj⟩ :=
    PaperFour.ModelToRooted.model_to_rooted G t B S.toFinset
      ht (fun i => (hout i).2) MB hMBroot hMBinside
  refine PaperFour.ClassBothMinor.class_both_minor G t X Y ht A B hAB hout
    (fun i => ⟨(hXroot i).2, (hYroot i).2⟩)
    (fun i => ⟨(hXroot i).1, (hYroot i).1⟩)
    (fun i j hij => ⟨hXdisj i j hij, hYdisj i j hij⟩)
    (fun i => ⟨hXconn i, hYconn i⟩)
    E R S hmissing hcover ?_ ?_
  · intro i j hij hi hj
    exact hXadj i j hij (Or.inr ⟨by simpa using hi, by simpa using hj⟩)
  · intro i j hij hi hj
    exact hYadj i j hij (Or.inr ⟨by simpa using hi, by simpa using hj⟩)

end PaperFour.RootBothMinor

#print axioms PaperFour.RootBothMinor.root_both_minor
