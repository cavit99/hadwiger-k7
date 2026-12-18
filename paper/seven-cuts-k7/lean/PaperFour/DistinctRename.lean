import PaperFour.ColourPins

namespace PaperFour.DistinctRename
open C21 C21.Graph Finset
open scoped Classical
theorem distinct_rename : ∀ (G : Graph) (q : ℕ) (A B U C R : Finset (Fin G.n)) (g : Fin G.n → Fin q) (a b i j h : Fin q),
    6 ≤ q → i ≠ j → i ≠ h → j ≠ h → ((U.image g) \ ({a,b} : Finset (Fin q))).card ≤ q - 3 →
    (∀ x ∈ C, g x = a) → (∀ x ∈ R, g x = b) →
    a ≠ b → (    (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ C, ∀ y ∈ C, g x = g y) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → (x ∈ C ↔ y ∈ C) → (x ∈ R ↔ y ∈ R) → g x = g y) ∧
      (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ R, ∀ y ∉ R, G.graph.Adj x y → g x ≠ g y)) →
    ∃ d : Fin G.n → Fin q, (∀ x ∈ C, d x = i) ∧ (∀ x ∈ R, d x = j) ∧ h ∉ U.image d ∧     (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ C, ∀ y ∈ C, d x = d y) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → (x ∈ C ↔ y ∈ C) → (x ∈ R ↔ y ∈ R) → d x = d y) ∧
      (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ R, ∀ y ∉ R, G.graph.Adj x y → d x ≠ d y) := by
  intro G q A B U C R g a b i j h hq hij hih hjh hcard hC hR hab hconj
  rcases hconj with ⟨proper, monoC, monoB, sepC, sepR⟩
  have h3 : 3 ≤ q := Nat.le_trans (by decide) hq
  obtain ⟨e, hea, heb, heU⟩ :=
    PaperFour.ColourPins.pin_residual G q U g a b i j h hab hij hcard h3
  refine ⟨fun x => e (g x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    show e (g x) = i
    rw [hC x hx, hea]
  · intro x hx
    show e (g x) = j
    rw [hR x hx, heb]
  · intro hmem
    exfalso
    obtain ⟨x, hxU, hxeq⟩ := Finset.mem_image.mp hmem
    have hxeq' : e (g x) = h := hxeq
    rcases eq_or_ne (g x) a with hga | hga
    · rw [hga, hea] at hxeq'
      exact hih hxeq'
    · rcases eq_or_ne (g x) b with hgb | hgb
      · rw [hgb, heb] at hxeq'
        exact hjh hxeq'
      · exact (heU x hxU hga hgb).2.2 hxeq'
  · intro x hxA y hyA hadj
    exact (Equiv.injective e).ne (proper x hxA y hyA hadj)
  · intro x hx y hy
    exact congrArg (fun c => e c) (monoC x hx y hy)
  · intro x hxB y hyB hadj hCiff hRiff
    exact congrArg (fun c => e c) (monoB x hxB y hyB hadj hCiff hRiff)
  · intro x hxC y hyC hadj
    exact (Equiv.injective e).ne (sepC x hxC y hyC hadj)
  · intro x hxR y hyR hadj
    exact (Equiv.injective e).ne (sepR x hxR y hyR hadj)

end PaperFour.DistinctRename

#print axioms PaperFour.DistinctRename.distinct_rename
