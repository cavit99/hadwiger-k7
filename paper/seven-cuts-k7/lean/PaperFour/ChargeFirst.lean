import PaperFour.OtherExtension

namespace PaperFour.ChargeFirst
open C21 C21.Graph Finset
open scoped Classical
theorem charge_first : ∀ (V : Type) (T : Finset (Finset V)) (L : SimpleGraph (Finset V)) (A B : Finset V → Prop) , (∀ x ∈ T, x.card = 3) → (∀ x, A x → ¬ B x) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → A q ∨ ∃ y ∈ T, q ⊆ y ∧ A y) → (∀ x ∈ T, ∀ q ⊆ x, q.card = 2 → B q ∨ ∃ y ∈ T, q ⊆ y ∧ B y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y ↔ x ≠ y ∧ (x ∩ y).card = 2) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → A x → ¬ A y → ∃ q ⊆ x, q.card = 2 ∧ A q ∧ q ≠ x ∩ y) → (∀ x ∈ T, ∀ y ∈ T, L.Adj x y → B x → ¬ B y → ∃ q ⊆ x, q.card = 2 ∧ B q ∧ q ≠ x ∩ y) → let H := T.filter (fun x => ∃ y ∈ T, L.Adj x y ∧ ((A x ∧ ¬ A y) ∨ (B x ∧ ¬ B y))); let D := fun x y : Finset V => L.Adj x y ∧ ((A x ∧ B y ∧ A (x ∩ y)) ∨ (B x ∧ A y ∧ B (x ∩ y))); ∀ x ∈ H, ∃ y ∈ H, D x y := by
  intro V T L A B hcard hAB hA hB hAdj hExposeA hExposeB
  dsimp only
  intro x hx
  obtain ⟨hxT, z, hzT, hxz, he⟩ := Finset.mem_filter.mp hx
  have hBA : ∀ w, B w → ¬ A w := fun w hb ha => hAB w ha hb
  rcases he with ⟨hAx, hnAz⟩ | ⟨hBx, hnBz⟩
  · obtain ⟨q, hqx, hqcard, hAq, _⟩ := hExposeA x hxT z hzT hxz hAx hnAz
    obtain ⟨y, hyT, hxy, hBy, hmeet⟩ :=
      PaperFour.OtherExtension.other_extension V T L A B x q
        hcard hAB hAdj hB hxT hAx hqx hqcard hAq
    refine ⟨y, ?_, hxy, Or.inl ⟨hAx, hBy, ?_⟩⟩
    · exact Finset.mem_filter.mpr
        ⟨hyT, x, hxT, hxy.symm, Or.inr ⟨hBy, hAB x hAx⟩⟩
    · simpa only [hmeet] using hAq
  · obtain ⟨q, hqx, hqcard, hBq, _⟩ := hExposeB x hxT z hzT hxz hBx hnBz
    obtain ⟨y, hyT, hxy, hAy, hmeet⟩ :=
      PaperFour.OtherExtension.other_extension V T L B A x q
        hcard hBA hAdj hA hxT hBx hqx hqcard hBq
    refine ⟨y, ?_, hxy, Or.inr ⟨hBx, hAy, ?_⟩⟩
    · exact Finset.mem_filter.mpr
        ⟨hyT, x, hxT, hxy.symm, Or.inl ⟨hAy, hBA x hBx⟩⟩
    · simpa only [hmeet] using hBq

end PaperFour.ChargeFirst

#print axioms PaperFour.ChargeFirst.charge_first
