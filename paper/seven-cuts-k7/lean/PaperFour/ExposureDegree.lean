import PaperFour.ExchangeLabels

namespace PaperFour.ExposureDegree
open C21 C21.Graph Finset
open scoped Classical
theorem exposure_degree : ∀ (V : Type) (T : Finset (Finset V)) (H : Finset (Finset V)) (D : Finset V → Finset V → Prop), H ⊆ T → (∀ M ∈ T, M.card = 3) → (∀ q : Finset V, q.card = 2 → (T.filter (fun N => q ⊆ N)).card ≤ 2) → (∀ x ∈ H, ∀ y ∈ H, D x y → x ≠ y ∧ (x ∩ y).card = 2) → ∀ x ∈ H, (H.filter (fun y => D x y ∨ D y x)).card ≤ 3 := by
  classical
  intro V T H D hHT htriple hpair hD x hx
  have hxT : x ∈ T := hHT hx
  have hsub :
      H.filter (fun y => D x y ∨ D y x) ⊆
        T.filter (fun y => y ≠ x ∧ (x ∩ y).card = 2) := by
    intro y hy
    obtain ⟨hyH, hxy | hyx⟩ := Finset.mem_filter.mp hy
    · obtain ⟨hne, hinter⟩ := hD x hx y hyH hxy
      exact Finset.mem_filter.mpr ⟨hHT hyH, hne.symm, hinter⟩
    · obtain ⟨hne, hinter⟩ := hD y hyH x hx hyx
      refine Finset.mem_filter.mpr ⟨hHT hyH, hne, ?_⟩
      rw [Finset.inter_comm x y]
      exact hinter
  exact (Finset.card_le_card hsub).trans
    (PaperFour.ExchangeLabels.exchange_labels V T x hxT (htriple x hxT)
      (fun q _ hq => hpair q hq))

end PaperFour.ExposureDegree

#print axioms PaperFour.ExposureDegree.exposure_degree
