import PaperFour.ChargeBalance

namespace PaperFour.NoExposed
open C21 C21.Graph Finset
open scoped Classical
lemma out_in_disjoint {V : Type} (H : Finset V) (D : V → V → Prop)
    (hAsym : ∀ x ∈ H, ∀ y ∈ H, D x y → ¬ D y x) {x : V} (hx : x ∈ H) :
    Disjoint (H.filter (fun y => D x y)) (H.filter (fun y => D y x)) := by
  refine Finset.disjoint_left.mpr ?_
  intro y hy hin
  have hy' : y ∈ H ∧ D x y := Finset.mem_filter.mp hy
  have hin' : y ∈ H ∧ D y x := Finset.mem_filter.mp hin
  exact hAsym x hx y hy'.1 hy'.2 hin'.2

lemma out_union_in {V : Type} (H : Finset V) (D : V → V → Prop) (x : V) :
    H.filter (fun y => D x y) ∪ H.filter (fun y => D y x) =
      H.filter (fun y => D x y ∨ D y x) := by
  ext y
  constructor
  · intro hy
    rcases Finset.mem_union.mp hy with hy | hy
    · have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy'.1, Or.inl hy'.2⟩
    · have hy' := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy'.1, Or.inr hy'.2⟩
  · intro hy
    have hy' := Finset.mem_filter.mp hy
    rcases hy'.2 with hxy | hyx
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy'.1, hxy⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy'.1, hyx⟩))

lemma card_out_add_card_in {V : Type} (H : Finset V) (D : V → V → Prop)
    (hAsym : ∀ x ∈ H, ∀ y ∈ H, D x y → ¬ D y x) {x : V} (hx : x ∈ H) :
    (H.filter (fun y => D x y)).card + (H.filter (fun y => D y x)).card =
      (H.filter (fun y => D x y ∨ D y x)).card :=
  (Finset.card_union_of_disjoint (out_in_disjoint H D hAsym hx)).symm.trans
    (congrArg Finset.card (out_union_in H D x))

lemma card_in_le_one {V : Type} (H : Finset V) (D : V → V → Prop)
    (hAsym : ∀ x ∈ H, ∀ y ∈ H, D x y → ¬ D y x)
    (hOut : ∀ x ∈ H, 2 ≤ (H.filter (fun y => D x y)).card)
    (hTot : ∀ x ∈ H, (H.filter (fun y => D x y ∨ D y x)).card ≤ 3)
    {x : V} (hx : x ∈ H) :
    (H.filter (fun y => D y x)).card ≤ 1 := by
  have hadd := card_out_add_card_in H D hAsym hx
  have hsum : (H.filter (fun y => D x y)).card + (H.filter (fun y => D y x)).card ≤ 3 := by
    rw [hadd]
    exact hTot x hx
  have htwo : 2 + (H.filter (fun y => D y x)).card ≤
      (H.filter (fun y => D x y)).card + (H.filter (fun y => D y x)).card :=
    Nat.add_le_add_right (hOut x hx) ((H.filter (fun y => D y x)).card)
  have h31 : (2 + 1 : ℕ) = 3 := rfl
  have h21 : 2 + (H.filter (fun y => D y x)).card ≤ 2 + 1 := by
    rw [h31]
    exact htwo.trans hsum
  exact Nat.le_of_add_le_add_left h21

lemma two_mul_card_le_sum_out {V : Type} (H : Finset V) (D : V → V → Prop)
    (hOut : ∀ x ∈ H, 2 ≤ (H.filter (fun y => D x y)).card) :
    2 * H.card ≤ ∑ x ∈ H, (H.filter (fun y => D x y)).card := by
  have hle : ∑ x ∈ H, (2 : ℕ) ≤ ∑ x ∈ H, (H.filter (fun y => D x y)).card :=
    Finset.sum_le_sum fun x hx => hOut x hx
  have hr : ∑ x ∈ H, (2 : ℕ) = ∑ x ∈ H, ((1 : ℕ) + 1) := rfl
  have hsplit : ∑ x ∈ H, (2 : ℕ) = (∑ x ∈ H, (1 : ℕ)) + ∑ x ∈ H, (1 : ℕ) :=
    hr.trans Finset.sum_add_distrib
  have hcard : (∑ x ∈ H, (1 : ℕ)) + ∑ x ∈ H, (1 : ℕ) = H.card + H.card :=
    congrArg (fun n => n + n) (Finset.card_eq_sum_ones H).symm
  have hsum2 : ∑ x ∈ H, (2 : ℕ) = 2 * H.card :=
    hsplit.trans (hcard.trans (Nat.two_mul H.card).symm)
  rw [hsum2] at hle
  exact hle

lemma sum_in_le_card {V : Type} (H : Finset V) (D : V → V → Prop)
    (hIn : ∀ x ∈ H, (H.filter (fun y => D y x)).card ≤ 1) :
    ∑ x ∈ H, (H.filter (fun y => D y x)).card ≤ H.card := by
  have hle : ∑ x ∈ H, (H.filter (fun y => D y x)).card ≤ ∑ x ∈ H, 1 :=
    Finset.sum_le_sum fun x hx => hIn x hx
  rw [← Finset.card_eq_sum_ones H] at hle
  exact hle

theorem no_exposed : ∀ (V : Type) (H : Finset V) (D : V → V → Prop), 
    (∀ x ∈ H, ∀ y ∈ H, D x y → ¬ D y x) →
    (∀ x ∈ H, 2 ≤ (H.filter (fun y => D x y)).card) →
    (∀ x ∈ H, (H.filter (fun y => D x y ∨ D y x)).card ≤ 3) → H = ∅ := by
  intro V H D hAsym hOut hTot
  have hIn : ∀ x ∈ H, (H.filter (fun y => D y x)).card ≤ 1 :=
    fun x hx => card_in_le_one H D hAsym hOut hTot hx
  have hout := two_mul_card_le_sum_out H D hOut
  have hin := sum_in_le_card H D hIn
  have hbal :
      ∑ x ∈ H, (H.filter (fun y => D x y)).card =
        ∑ x ∈ H, (H.filter (fun y => D y x)).card :=
    PaperFour.ChargeBalance.charge_balance V H D
  have htwo : 2 * H.card ≤ H.card := hout.trans ((le_of_eq hbal).trans hin)
  have hdup : H.card + H.card ≤ H.card + 0 := by
    rw [← Nat.two_mul, Nat.add_zero]
    exact htwo
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left hdup))

end PaperFour.NoExposed

#print axioms PaperFour.NoExposed.no_exposed
