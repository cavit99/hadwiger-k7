import PaperFour

namespace PaperFour.Glue
open C21 C21.Graph Finset
open scoped Classical
theorem partition_glue : ∀ (G : Graph) (q : ℕ) (A B : Finset (Fin G.n)) (f g : Fin G.n → Fin q),
    G.Separated A B →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) →
    (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) →
    (∀ x ∉ A, x ∉ B → ∀ y ∉ A, y ∉ B → (f x = f y ↔ g x = g y)) →
    G.graph.Colorable q := by
  intro G q A B f g sep hf hg hm
  let X : Set (Fin G.n) := {x | x ∉ B}
  let Y : Set (Fin G.n) := {x | x ∉ A}
  have cover : X ∪ Y = Set.univ := by
    ext x
    simp only [X, Y, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact or_iff_not_imp_left.mpr fun h ha => disjoint_left.mp sep.1 ha (not_not.mp h)
  have no : ∀ a ∉ Y, ∀ b ∉ X, ¬ G.graph.Adj a b :=
    fun a ha b hb => sep.2 a (not_not.mp ha) b (not_not.mp hb)
  let cf : (G.graph.induce X).Coloring (Fin q) :=
    ⟨fun x => f x.val, by intro x y h; exact hf _ x.property _ y.property h⟩
  let cg : (G.graph.induce Y).Coloring (Fin q) :=
    ⟨fun x => g x.val, by intro x y h; exact hg _ x.property _ y.property h⟩
  exact Paper2.ExtMader.colour_of_matching_partitions cover no cf cg
    (fun a b => hm _ a.property.2 a.property.1 _ b.property.2 b.property.1)

end PaperFour.Glue
