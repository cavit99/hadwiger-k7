import PaperFour.HeptTransport
import PaperFour.HeptBipartite

namespace PaperFour.HeptTransportCase
open C21 C21.Graph Finset
open scoped Classical
theorem hept_transport_case : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)), (G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t)) → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let W := ([2,3,5,6] : List (Fin 7)).toFinset.image t; (∀ U : Finset (Fin G.n), U ⊆ T → U.card = 4 → (∃ p : Fin G.n → Bool, ∀ x ∈ U, ∀ y ∈ U, G.graph.Adj x y → p x ≠ p y) → (∃ (M : Fin 7 → Finset (Fin G.n)) (X Y : Finset (Fin G.n)), (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A ∧ (t i ∈ U → M i = {t i})) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ X ⊆ A ∧ Y ⊆ A ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i, Disjoint (M i) X ∧ Disjoint (M i) Y) ∧ (∀ i, (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i, t i ∉ U → (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b))) ∧ (∃ (M : Fin 7 → Finset (Fin G.n)) (X Y : Finset (Fin G.n)), (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) B ∧ (t i ∈ U → M i = {t i})) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ X ⊆ B ∧ Y ⊆ B ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i, Disjoint (M i) X ∧ Disjoint (M i) Y) ∧ (∀ i, (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i, t i ∉ U → (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G T t A B hs ht hT hc
  intro W hmodels
  rcases hs with ⟨hsep, _, _, hout, _⟩
  have hterminal (i : Fin 7) : t i ∈ T := (hT (t i)).2 ⟨i, rfl⟩
  have houtside (i : Fin 7) : t i ∉ A ∧ t i ∉ B :=
    (hout (t i)).1 (hterminal i)
  have himage (x : Fin G.n) :
      x ∈ W ↔ ∃ i ∈ ([2, 3, 5, 6] : List (Fin 7)), t i = x := by
    change x ∈ ([2, 3, 5, 6] : List (Fin 7)).toFinset.image t ↔ _
    simp only [Finset.mem_image, List.mem_toFinset]
  have hw (i : Fin 7) : t i ∈ W ↔ i ∈ ([2, 3, 5, 6] : List (Fin 7)) := by
    constructor
    · intro hi
      obtain ⟨j, hj, hji⟩ := (himage (t i)).1 hi
      have heq : j = i := ht hji
      rw [← heq]
      exact hj
    · intro hi
      exact (himage (t i)).2 ⟨i, hi, rfl⟩
  have hsub : W ⊆ T := by
    intro x hx
    obtain ⟨i, _, hi⟩ := (himage x).1 hx
    exact (hT x).2 ⟨i, hi⟩
  have hcard : W.card = 4 := by
    change (([2, 3, 5, 6] : List (Fin 7)).toFinset.image t).card = 4
    rw [Finset.card_image_of_injective _ ht] <;> decide
  have hbip : ∃ p : Fin G.n → Bool,
      ∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y → p x ≠ p y := by
    first
    | solve_by_elim [PaperFour.HeptBipartite.hept_bipartite]
    | have h := PaperFour.HeptBipartite.hept_bipartite G t ht hc
      first | exact h | exact h.2 | tauto
    | refine ⟨fun x => decide (x = t 2 ∨ x = t 3), ?_⟩
      intro x hx y hy hxy
      obtain ⟨i, hi, hix⟩ := (himage x).1 hx
      obtain ⟨j, hj, hjy⟩ := (himage y).1 hy
      rw [← hix, ← hjy] at hxy ⊢
      have hij : i ≠ j := by
        intro heq
        rw [heq] at hxy
        simpa using hxy
      have hnonconsecutive : ¬ (i + 1 = j ∨ j + 1 = i) := by
        intro h
        have he := (hc i j).2 h
        exact he.2 hxy
      have hcolor : ∀ k l : Fin 7,
          k ∈ ([2, 3, 5, 6] : List (Fin 7)) →
          l ∈ ([2, 3, 5, 6] : List (Fin 7)) →
          k ≠ l → ¬ (k + 1 = l ∨ l + 1 = k) →
          decide (k = 2 ∨ k = 3) ≠ decide (l = 2 ∨ l = 3) := by decide
      have heq (k l : Fin 7) : t k = t l ↔ k = l :=
        ⟨fun h => ht h, congrArg t⟩
      simpa only [heq] using hcolor i j hi hj hij hnonconsecutive
  obtain ⟨hA, hB⟩ := hmodels W hsub hcard hbip
  exact PaperFour.HeptTransport.hept_transport G t A B W ht hsep.1 houtside hc hw hA hB

end PaperFour.HeptTransportCase

#print axioms PaperFour.HeptTransportCase.hept_transport_case
