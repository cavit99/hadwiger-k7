module

public import Paper2.AnnulusCleanup

/-! Interpolating the prescribed angles of a clockwise portal. -/

@[expose] public section

namespace Paper2.CylinderAngle

open Set

noncomputable def turn : ℝ := 2 * Real.pi

theorem turn_pos : 0 < turn := by unfold turn; positivity

/-- The last sample repeats the first one, translated by a full turn. -/
noncomputable def sample {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) (j : ℕ) : ℝ :=
  if hj : j < k then θ ⟨j, hj⟩ else θ ⟨0, hk⟩ + turn

private theorem sample_mono {k : ℕ} (hk : 0 < k) {θ : Fin k → ℝ}
    (hm : StrictMono θ) (hspan : ∀ i j, θ i < θ j + turn) :
    ∀ j < k, sample hk θ j < sample hk θ (j + 1) := by
  intro j hj
  by_cases hn : j + 1 < k
  · simpa only [sample, dite_eq_left hj, dite_eq_left hn] using hm (show (⟨j, hj⟩ : Fin k) < ⟨j + 1, hn⟩ from Nat.lt_succ_self _)
  · simpa only [sample, dite_eq_left hj, dite_eq_right hn] using hspan ⟨j, hj⟩ ⟨0, hk⟩

noncomputable def ramp (j : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (x - j))

/-- The linear interpolant at equally spaced sample sites. -/
noncomputable def interp {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) (x : ℝ) : ℝ :=
  sample hk θ 0 + ∑ j ∈ Finset.range k, (sample hk θ (j + 1) - sample hk θ j) * ramp j x

theorem interp_continuous {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) :
    Continuous (interp hk θ) := by unfold interp ramp; fun_prop

theorem interp_at_sample {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) {j : ℕ} (hj : j ≤ k) :
    interp hk θ j = sample hk θ j := by
  let w (i : ℕ) := (sample hk θ (i + 1) - sample hk θ i) * ramp i j
  have he : ∑ i ∈ Finset.range j, w i = ∑ i ∈ Finset.range k, w i := by
    apply Finset.sum_subset (Finset.range_mono hj)
    intro i _ hi
    have hji : (j : ℝ) ≤ i := by
      exact_mod_cast Nat.le_of_not_lt (fun h => hi (Finset.mem_range.mpr h))
    have hr : ramp i j = 0 := by unfold ramp; rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    simp [w, hr]
  have h₁ : ∑ i ∈ Finset.range j, w i =
      ∑ i ∈ Finset.range j, (sample hk θ (i + 1) - sample hk θ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hji : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.mp hi
    have hr : ramp i j = 1 := by unfold ramp; rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    simp [w, hr]
  change sample hk θ 0 + (∑ i ∈ Finset.range k, w i) = sample hk θ j
  rw [← he, h₁, Finset.sum_range_sub]
  ring

theorem interp_strictMonoOn {k : ℕ} (hk : 0 < k) {θ : Fin k → ℝ}
    (hm : StrictMono θ) (hspan : ∀ i j, θ i < θ j + turn) :
    StrictMonoOn (interp hk θ) (Icc 0 (k : ℝ)) := by
  intro x hx y hy hxy
  unfold interp
  rw [add_lt_add_iff_left]
  have wpos (i : ℕ) (hi : i ∈ Finset.range k) : 0 < sample hk θ (i + 1) - sample hk θ i :=
    sub_pos.mpr (sample_mono hk hm hspan i (Finset.mem_range.mp hi))
  apply Finset.sum_lt_sum
  · intro i hi
    apply mul_le_mul_of_nonneg_left _ (wpos i hi).le
    exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hxy.le _))
  · let i := ⌊x⌋₊
    have hi₁ : (i : ℝ) ≤ x := Nat.floor_le hx.1
    have hi₂ : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
    have hi : i ∈ Finset.range k := Finset.mem_range.mpr (by
      exact_mod_cast (show (i : ℝ) < k from hi₁.trans_lt (hxy.trans_le hy.2)))
    refine ⟨i, hi, mul_lt_mul_of_pos_left ?_ (wpos i hi)⟩
    unfold ramp
    rw [max_eq_right (sub_nonneg.mpr hi₁), min_eq_right (by linarith),
      max_eq_right (by linarith)]
    exact lt_min (by linarith) (by linarith)

theorem interp_zero {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) :
    interp hk θ 0 = θ ⟨0, hk⟩ := by
  simpa [sample, hk] using (interp_at_sample hk θ (j := 0) (Nat.zero_le k))

theorem interp_end {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) :
    interp hk θ k = θ ⟨0, hk⟩ + turn := by
  simpa [sample] using (interp_at_sample hk θ (j := k) le_rfl)

theorem interp_portal {k : ℕ} (hk : 0 < k) (θ : Fin k → ℝ) (j : Fin k) :
    interp hk θ j.val = θ j := by
  simpa [sample, j.isLt] using (interp_at_sample hk θ j.isLt.le)

end Paper2.CylinderAngle
