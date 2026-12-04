module

public import Paper2.ChainSections
public import Paper2.RailRecords

@[expose] public section

namespace Paper2

open RailDecomp

theorem sectionPayload_pos (w : ℕ) : 1 ≤ sectionPayload w := by
  unfold sectionPayload
  omega

theorem sectionGroupSize_pos (w : ℕ) : 0 < sectionGroupSize w := by
  unfold sectionGroupSize
  positivity

private theorem homogenisationBound_ge_self (u k : ℕ) : k ≤ homogenisationBound u k := by
  unfold homogenisationBound
  calc
    k ≤ k + 2 := by omega
    _ ≤ (k + 2) ^ (u + 1) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)

/-- The slack in the paper's bound pays for the one-section difference
between the number of cuts and the number of interior slabs. -/
theorem record_bound_lt_homogenisationBound {q w k : ℕ} (hqw : q ≤ w) (hk : 1 ≤ k) :
    k ^ (featureCount q + 1) * (featureCount q).factorial <
      homogenisationBound (featureCount w) k := by
  have hc : featureCount q ≤ featureCount w :=
    Nat.add_le_add hqw (Nat.choose_le_choose 2 hqw)
  unfold homogenisationBound
  calc
    _ ≤ k ^ (featureCount w + 1) * (featureCount w + 1).factorial :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hk (by omega)) (Nat.factorial_le (by omega))
    _ < _ := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left (by omega) (by omega)) (Nat.factorial_pos _)

/-- The linked chain at the manuscript's width and order threshold supplies
the first homogeneous family of actual bridge records and rail segments. -/
theorem homogeneous_rails_of_large_order (input : KNTWbdtw_3_4)
    {n w : ℕ} (G : SimpleGraph (Fin n)) (hconn : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hw : Treewidth G ≤ w) (horder : N₀ w ≤ n) :
    ∃ q, 7 ≤ q ∧ q ≤ w ∧
      ∃ D : RailDecomp G q (homogenisationBound (featureCount w) (sectionPayload w) + 1),
        D.Homogeneous := by
  have hge := connectivity_le_treewidth hconn hw
  have hn : chainOrderBound w (sectionCount w) < order (Fin n) := by
    simp [N₀, not_lt_of_ge hge] at horder
    change chainOrderBound w (sectionCount w) < Nat.card (Fin n)
    rw [Nat.card_fin]
    omega
  obtain ⟨q, hq, hqw, ⟨D⟩⟩ :=
    linear_sections_of_large_order hge (sectionCount_ge_two w) hw hconn hfree hn
  let k := homogenisationBound (featureCount w) (sectionPayload w)
  have hk : 1 ≤ k := (sectionPayload_pos w).trans (homogenisationBound_ge_self _ _)
  let length := sectionCount w - 1
  have hlength : sectionCount w = length + 1 := by
    have := sectionCount_ge_two w
    dsimp [length]
    omega
  rw [hlength] at D
  have hbudget : k ^ (featureCount q + 1) * (featureCount q).factorial ≤ length := by
    have hlt := record_bound_lt_homogenisationBound hqw hk
    change _ < sectionCount w at hlt
    omega
  obtain ⟨e, he, hD⟩ := D.homogenise input hk hbudget
  exact ⟨q, hq, hqw, D.select e he, hD⟩

/-- The second application of the same literature input leaves the precise
number of sections needed for grouping. It applies to the actual rerouted
rail family once those paths have been concatenated. -/
theorem RailDecomp.homogenise_for_grouping (input : KNTWbdtw_3_4)
    {V : Type} {G : SimpleGraph V} {q w : ℕ} (hqw : q ≤ w)
    (D : RailDecomp G q (homogenisationBound (featureCount w) (sectionPayload w) + 1)) :
    ∃ (e : Fin (sectionPayload w + 1) →
      Fin (homogenisationBound (featureCount w) (sectionPayload w) + 1))
      (he : StrictMono e), (D.select e he).Homogeneous :=
  D.homogenise input (sectionPayload_pos w)
    (record_bound_lt_homogenisationBound hqw (sectionPayload_pos w)).le

/-- Group exactly `g` consecutive sections while retaining their original
indices. Homogeneity holds on the grouped cuts themselves. -/
theorem RailDecomp.group_sections {V : Type} {G : SimpleGraph V} {q w : ℕ}
    (D : RailDecomp G q (sectionPayload w + 1)) (hD : D.Homogeneous) :
    ∃ (e : Fin (groupedSectionCount w + 1) → Fin (sectionPayload w + 1))
      (he : StrictMono e),
      (∀ i, (e i).val = sectionGroupSize w * i.val) ∧ (D.select e he).Homogeneous := by
  let e := fun i : Fin (groupedSectionCount w + 1) =>
    (⟨sectionGroupSize w * i.val, by
      have h := Nat.mul_le_mul_left (sectionGroupSize w) (Nat.le_of_lt_succ i.isLt)
      change sectionGroupSize w * i.val < sectionGroupSize w * groupedSectionCount w + 10 + 1
      omega⟩ : Fin (sectionPayload w + 1))
  have he : StrictMono e := fun _ _ hij =>
    Nat.mul_lt_mul_of_pos_left hij (sectionGroupSize_pos w)
  exact ⟨e, he, fun _ => rfl, hD.select e he⟩

end Paper2
