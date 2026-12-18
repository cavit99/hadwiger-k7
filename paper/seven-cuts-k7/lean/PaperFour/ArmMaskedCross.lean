import PaperFour

namespace PaperFour.ArmMaskedCross
open C21 C21.Graph Finset
open scoped Classical
theorem arm_masked_cross : ∀ (G : Graph) (A X Y S C : Finset (Fin G.n)), ∀ H : SimpleGraph (Fin G.n), (∀ u v, H.Adj u v ↔ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) → C ⊆ A \ S → (∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y) → (∃ u ∈ C, ∃ x ∈ X \ S, G.graph.Adj u x) → (∃ u ∈ C, ∃ x ∈ Y \ S, G.graph.Adj u x) → ∃ x ∈ X \ S, ∃ y ∈ Y \ S, Within H (fun z => z ∈ (A ∪ X ∪ Y) \ S) x y := by
  intro G A X Y S C H hH hC hconn hX hY
  have inA {z : Fin G.n} (hz : z ∈ C) : z ∈ A :=
    (Finset.mem_sdiff.mp (hC hz)).1
  have liftWithin {a b : Fin G.n} (p : Within G.graph (fun z => z ∈ C) a b) :
      Within H (fun z => z ∈ C) a b := by
    induction p with
    | refl ha => exact Within.refl ha
    | step q adj hz ih =>
        exact Within.step ih ((hH _ _).2 ⟨adj, Or.inr (inA hz)⟩) hz
  have enlarge (z : Fin G.n) (hz : z ∈ C) : z ∈ (A ∪ X ∪ Y) \ S := by
    have hz' := Finset.mem_sdiff.mp (hC hz)
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hz'.1))), hz'.2⟩
  rcases hX with ⟨u, hu, x, hx, hux⟩
  rcases hY with ⟨v, hv, y, hy, hvy⟩
  have hx' : x ∈ (A ∪ X ∪ Y) \ S := by
    have hx₀ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx₀.1))), hx₀.2⟩
  have hy' : y ∈ (A ∪ X ∪ Y) \ S := by
    have hy₀ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hy₀.1), hy₀.2⟩
  have left : Within H (fun z => z ∈ (A ∪ X ∪ Y) \ S) x u :=
    Within.step (Within.refl hx') ((hH x u).2 ⟨hux.symm, Or.inr (inA hu)⟩)
      (enlarge u hu)
  have middle : Within H (fun z => z ∈ (A ∪ X ∪ Y) \ S) u v :=
    Within.mono enlarge (liftWithin (hconn u hu v hv))
  exact ⟨x, hx, y, hy,
    Within.step (left.trans middle) ((hH v y).2 ⟨hvy, Or.inl (inA hv)⟩) hy'⟩

end PaperFour.ArmMaskedCross

#print axioms PaperFour.ArmMaskedCross.arm_masked_cross
