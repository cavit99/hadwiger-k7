import PaperFour.RootGroups
import PaperFour.FourRootApply

namespace PaperFour.RootApplication
open C21 C21.Graph Finset
open scoped Classical
theorem root_application : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → let linked := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) U) ∧ Y ⊆ insert (t c) (insert (t d) U) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let good := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked U a b c d → f i j = true → [a,b,c,d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) ∧ (∀ a b c d : Fin 7, [a,b,c,d].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → linked U a b c d ∧ linked U a c b d ∧ linked U a d b c → rooted U [a,b,c,d]); ∀ E ∈ (([([(0,4),(1,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))]) ++ ([([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7))]) ++ ([([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,6)] : List (Fin 7 × Fin 7))]) ++ ([([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(5,6),(0,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(0,6)] : List (Fin 7 × Fin 7))] ++ [([(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(2,6)] : List (Fin 7 × Fin 7))]) ++ ([([(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7))])), let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → good A f → good B f → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G T t A B h ht hT linked rooted good E hE f hf hgA hgB
  rcases h with ⟨hsep, hcardA, hcardB, hpart, hconnA, hconnB, hadjA, hadjB⟩
  have hdisj : Disjoint A B := hsep.1
  have hanti := hsep.2
  have hterm (i : Fin 7) : t i ∈ T := (hT (t i)).2 ⟨i, rfl⟩
  have hout (i : Fin 7) : t i ∉ A ∧ t i ∉ B :=
    (hpart (t i)).1 (hterm i)
  have houtA (i : Fin 7) : t i ∉ A := (hout i).1
  have houtB (i : Fin 7) : t i ∉ B := (hout i).2
  have hattachA (i : Fin 7) : ∃ x ∈ A, G.graph.Adj (t i) x := by
    obtain ⟨x, hx, he⟩ := hadjA (t i) (hterm i)
    exact ⟨x, hx, he.symm⟩
  have hattachB (i : Fin 7) : ∃ x ∈ B, G.graph.Adj (t i) x := by
    obtain ⟨x, hx, he⟩ := hadjB (t i) (hterm i)
    exact ⟨x, hx, he.symm⟩
  have hneA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hneB : B.Nonempty := Finset.card_pos.mp (by omega)
  have hobsA := hgA.1
  have hobsB := hgB.1
  have hmodelA := hgA.2
  have hmodelB := hgB.2
  have hfAdj (i j : Fin 7) (hij : i ≠ j) :
      f i j = false ↔ G.graph.Adj (t i) (t j) := by
    cases hval : f i j with
    | false =>
        simp only [true_iff, hval]
        by_contra hn
        have hh := (hf i j hij).2 hn
        rw [hval] at hh
        contradiction
    | true =>
        have hn := (hf i j hij).1 hval
        simp [hval, hn]
  first
  | apply PaperFour.RootGroups.root_groups (G := G) (t := t) (A := A) (B := B) (E := E)
  | apply PaperFour.RootGroups.root_groups (G := G) (t := t) (E := E)
  | apply PaperFour.RootGroups.root_groups
  all_goals
    first
    | assumption
    | solve_by_elim
    | (apply PaperFour.FourRootApply.four_root_apply <;>
        first
        | assumption
        | solve_by_elim [And.intro]
        | (intros; solve_by_elim [And.intro])
        | (aesop; done))
    | (intros
       first
       | assumption
       | solve_by_elim [PaperFour.FourRootApply.four_root_apply, And.intro]
       | (apply PaperFour.FourRootApply.four_root_apply <;>
           first
           | assumption
           | solve_by_elim [And.intro]
           | (intros; solve_by_elim [And.intro])
           | (aesop; done))
       | (aesop; done))

end PaperFour.RootApplication

#print axioms PaperFour.RootApplication.root_application
