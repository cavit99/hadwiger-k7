import PaperFour.PackingStarts
import C21.Linkage

namespace PaperFour.PackingRanges
open C21 C21.Graph Finset
open scoped Classical
theorem packing_ranges : ∀ (G : Graph) (W X Y : Finset (Fin G.n)), ∀ (k : ℕ) (H : SimpleGraph (Fin G.n)) (P : C21.Linkage.Packing H W X Y k), X.card = k → Y.card = k → (∀ x, x ∈ X ↔ ∃ i, (P.route i).start = x) ∧ (∀ y, y ∈ Y ↔ ∃ i, (P.route i).finish = y) := by
  intro G W X Y k H P hX hY
  have range_eq (A : Finset (Fin G.n)) (f : Fin k → Fin G.n)
      (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ A)
      (hcard : A.card = k) : ∀ x, x ∈ A ↔ ∃ i, f i = x := by
    let S : Finset (Fin G.n) := Finset.univ.image f
    have hsub : S ⊆ A := by
      intro x hx
      change x ∈ Finset.univ.image f at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      rw [← hi]
      exact hmem i
    have hS : S.card = k := by
      simp [S, Finset.card_image_of_injective _ hinj]
    have heq : S = A :=
      Finset.eq_of_subset_of_card_le hsub ((hcard.trans hS.symm).le)
    intro x
    rw [← heq]
    change x ∈ Finset.univ.image f ↔ ∃ i, f i = x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  obtain ⟨hs, ht⟩ := PaperFour.PackingStarts.packing_starts G W X Y k H P
  exact ⟨range_eq X (fun i => (P.route i).start) hs (fun i => P.source i) hX,
    range_eq Y (fun i => (P.route i).finish) ht (fun i => P.target i) hY⟩

end PaperFour.PackingRanges

#print axioms PaperFour.PackingRanges.packing_ranges
