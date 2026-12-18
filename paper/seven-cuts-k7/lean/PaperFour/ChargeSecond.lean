import PaperFour.OtherExtension

namespace PaperFour.ChargeSecond
open C21 C21.Graph Finset
open scoped Classical
theorem charge_second : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) , (∀ x ∈ T, x.card = 3) → (∀ x, A x → ¬ B x) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → A q ∨ ∃ y ∈ T, q ⊆ y ∧ A y) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → B q ∨ ∃ y ∈ T, q ⊆ y ∧ B y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → A x → ¬ A y → ∃ q ⊆ x, q.card = 2 ∧ A q ∧ q ≠ x ∩ y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → B x → ¬ B y → ∃ q ⊆ x, q.card = 2 ∧ B q ∧ q ≠ x ∩ y) → let H := T.filter (fun x => ∃ y ∈ T, L.Adj x y ∧ ((A x ∧ ¬ A y) ∨ (B x ∧ ¬ B y))); let D := fun x y : Finset V => L.Adj x y ∧ ((A x ∧ B y ∧ A (x ∩ y)) ∨ (B x ∧ A y ∧ B (x ∩ y))); ∀ x ∈ H, ∀ y ∈ H, D x y → ∃ z ∈ H, z ≠ y ∧ D x z := by
  classical
  intro V T L A B hT hAB hA hB hL hsA hsB
  dsimp only
  intro x hx y hy hxy
  have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
  have hyT : y ∈ T := (Finset.mem_filter.mp hy).1
  rcases hxy with ⟨hadj, ⟨hxA, hyB, _⟩ | ⟨hxB, hyA, _⟩⟩
  · have hyNotA : ¬ A y := fun hyA => hAB y hyA hyB
    obtain ⟨q, hqx, hqcard, hqA, hqne⟩ := hsA x hxT y hyT hadj hxA hyNotA
    obtain ⟨z, hzT, hxz, hzB, hinter⟩ :=
      PaperFour.OtherExtension.other_extension V T L A B x q
        hT hAB hL hB hxT hxA hqx hqcard hqA
    refine ⟨z, Finset.mem_filter.mpr ⟨hzT, ?_⟩, ?_, ?_⟩
    · exact ⟨x, hxT, hxz.symm, Or.inr ⟨hzB, hAB x hxA⟩⟩
    · intro hzy
      apply hqne
      rw [← hinter, hzy]
    · exact ⟨hxz, Or.inl ⟨hxA, hzB, hinter.symm ▸ hqA⟩⟩
  · have hyNotB : ¬ B y := hAB y hyA
    obtain ⟨q, hqx, hqcard, hqB, hqne⟩ := hsB x hxT y hyT hadj hxB hyNotB
    obtain ⟨z, hzT, hxz, hzA, hinter⟩ :=
      PaperFour.OtherExtension.other_extension V T L B A x q
        hT (fun t htB htA => hAB t htA htB) hL hA hxT hxB hqx hqcard hqB
    refine ⟨z, Finset.mem_filter.mpr ⟨hzT, ?_⟩, ?_, ?_⟩
    · exact ⟨x, hxT, hxz.symm, Or.inl ⟨hzA, fun hxA => hAB x hxA hxB⟩⟩
    · intro hzy
      apply hqne
      rw [← hinter, hzy]
    · exact ⟨hxz, Or.inr ⟨hxB, hzA, hinter.symm ▸ hqB⟩⟩

end PaperFour.ChargeSecond

#print axioms PaperFour.ChargeSecond.charge_second
