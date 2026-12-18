import PaperFour.ClassPairMinor
import PaperFour.ModelToRooted
import PaperFour.HiddenSide

namespace PaperFour.RootPairMinor
open C21 C21.Graph Finset
open scoped Classical
theorem root_pair_minor : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); ∀ (E : List (Fin 7 × Fin 7)), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); ∀ (R : List (Fin 7)) (u v : Fin 7), u ≠ v → (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → rooted A R → let missing := fun x y => f x y && !(R.contains x && R.contains y); f u v = false → (∀ x y : Fin 7, x ≠ u → x ≠ v → y ≠ u → y ≠ v → missing x y = false) → (∀ x : Fin 7, x ≠ u → x ≠ v → missing x u = false ∨ missing x v = false) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t A B ht hAB hout hBconn hBedge
  dsimp only
  intro E R u v huv hf hroot hgood hmissing hchoice
  obtain ⟨M, hMroot, hMsub⟩ := hroot
  obtain ⟨Z, hZroot, hZdisj, hZconn, hZedge⟩ :=
    PaperFour.ModelToRooted.model_to_rooted G t A R.toFinset
      ht (fun i => (hout i).1) M hMroot hMsub
  obtain ⟨hZB, _⟩ :=
    PaperFour.HiddenSide.hidden_side G t A B Z
      hAB (fun i => (hout i).2) hZroot hBedge
  refine PaperFour.ClassPairMinor.class_pair_minor G t Z B ht
    (fun i => (hZroot i).1) hZdisj hZconn hZB hBconn hBedge
    E R u v huv hf ?_ hgood hmissing hchoice
  intro i j hij hi hj
  have hi' : i ∈ R.toFinset := by simpa using hi
  have hj' : j ∈ R.toFinset := by simpa using hj
  exact hZedge i j hij (Or.inr ⟨hi', hj'⟩)

end PaperFour.RootPairMinor

#print axioms PaperFour.RootPairMinor.root_pair_minor
