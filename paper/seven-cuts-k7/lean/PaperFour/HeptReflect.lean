import PaperFour

namespace PaperFour.HeptReflect
open C21 C21.Graph Finset
open scoped Classical
theorem hept_reflect : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Finset (Fin G.n)), let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → let t' := fun i : Fin 7 => t (1-i); let split' := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t' i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t' i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t' i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t' i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t' i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t' i) a)); split' X Y := by
  intro G t X Y
  dsimp only
  rintro ⟨⟨hx, hxc, hxt⟩, ⟨hy, hyc, hyt⟩, hdisj, hedge, hD, hW⟩
  have reflectD : ∀ i : Fin 7,
      i ∈ ([0,1,4] : List (Fin 7)) → 1 - i ∈ ([0,1,4] : List (Fin 7)) := by
    intro i
    fin_cases i <;> decide
  have reflectW : ∀ i : Fin 7,
      i ∈ ([2,3,5,6] : List (Fin 7)) → 1 - i ∈ ([2,3,5,6] : List (Fin 7)) := by
    intro i
    fin_cases i <;> decide
  refine ⟨⟨hx, hxc, fun i => hxt (1 - i)⟩, ⟨hy, hyc, fun i => hyt (1 - i)⟩,
    hdisj, hedge, ?_, ?_⟩
  · intro i hi
    exact hD (1 - i) (reflectD i hi)
  · intro i hi
    exact hW (1 - i) (reflectW i hi)

end PaperFour.HeptReflect

#print axioms PaperFour.HeptReflect.hept_reflect
