import PaperFour.EqualNormalize

namespace PaperFour.EqualRename
open C21 C21.Graph Finset
open scoped Classical
theorem pair_sdiff_eq_erase {q : ℕ} (S : Finset (Fin q)) (a b : Fin q) (h : a = b) :
    S \ ({a, b} : Finset (Fin q)) = S.erase a := by
  ext x
  rw [h, pair_eq_singleton, erase_eq]

theorem equal_rename : ∀ (G : Graph) (q : ℕ) (A B U C R : Finset (Fin G.n)) (g : Fin G.n → Fin q) (a b i j h : Fin q),
    6 ≤ q → i ≠ j → i ≠ h → j ≠ h → ((U.image g) \ ({a,b} : Finset (Fin q))).card ≤ q - 3 →
    (∀ x ∈ C, g x = a) → (∀ x ∈ R, g x = b) →
    a = b → (    (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ C, ∀ y ∈ C, g x = g y) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → (x ∈ C ↔ y ∈ C) → (x ∈ R ↔ y ∈ R) → g x = g y) ∧
      (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ R, ∀ y ∉ R, G.graph.Adj x y → g x ≠ g y)) →
    ∃ d : Fin G.n → Fin q, (∀ x ∈ C, d x = h) ∧ (∀ x ∈ R, d x = h) ∧ i ∉ U.image d ∧ j ∉ U.image d ∧     (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ C, ∀ y ∈ C, d x = d y) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → (x ∈ C ↔ y ∈ C) → (x ∈ R ↔ y ∈ R) → d x = d y) ∧
      (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ R, ∀ y ∉ R, G.graph.Adj x y → d x ≠ d y) := by
  intro G q A B U C R g a b i j h hq hij hih hjh hcard hC hR hab hprop
  rcases hprop with ⟨hA, hCC, hB, hCout, hRout⟩
  have hcard' : ((U.image g).erase a).card ≤ q - 3 := by
    rw [← pair_sdiff_eq_erase (U.image g) a b hab]
    exact hcard
  obtain ⟨e, hea, hev⟩ := PaperFour.EqualNormalize.equal_normalize G q U g a i j h hq hcard'
  refine ⟨fun x => e (g x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    show e (g x) = h
    rw [hC x hx, hea]
  · intro x hx
    show e (g x) = h
    rw [hR x hx, ← hab, hea]
  · intro hi
    rcases mem_image.mp hi with ⟨x, hxU, hx⟩
    by_cases hga : g x = a
    · rw [hga, hea] at hx
      exact hih hx.symm
    · exact (hev x hxU hga).1 hx
  · intro hj
    rcases mem_image.mp hj with ⟨x, hxU, hx⟩
    by_cases hga : g x = a
    · rw [hga, hea] at hx
      exact hjh hx.symm
    · exact (hev x hxU hga).2.1 hx
  · intro x hxA y hyA hadj
    exact e.injective.ne (hA x hxA y hyA hadj)
  · intro x hx y hy
    show e (g x) = e (g y)
    rw [hCC x hx y hy]
  · intro x hxB y hyB hadj hCxy hRxy
    show e (g x) = e (g y)
    rw [hB x hxB y hyB hadj hCxy hRxy]
  · intro x hx y hy hadj
    exact e.injective.ne (hCout x hx y hy hadj)
  · intro x hx y hy hadj
    exact e.injective.ne (hRout x hx y hy hadj)

end PaperFour.EqualRename

#print axioms PaperFour.EqualRename.equal_rename
