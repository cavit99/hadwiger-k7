module

public import Paper2.PathFanGeometry

@[expose] public section

namespace Paper2.PathFan

open Set Topology Metric AnnulusCleanup

variable {k : ℕ} {p : Fin k → ℂ}

/-- A continuous weight that vanishes on one side arc and equals one on
the other. The weight is based on distances to the two disjoint arcs. -/
noncomputable def sideWeight (near far : SideArc p) (z : ℂ) : ℝ :=
  infDist z (range near.point) / (infDist z (range near.point) + infDist z (range far.point))

private theorem sideWeight_denom (near far : SideArc p)
    (disjoint : Disjoint (range near.point) (range far.point)) (z : ℂ) :
    0 < infDist z (range near.point) + infDist z (range far.point) := by
  by_cases hn : z ∈ range near.point
  · have hf : z ∉ range far.point := fun hf => Set.disjoint_left.1 disjoint hn hf
    have hc : IsClosed (range far.point) := (isCompact_range far.continuous).isClosed
    exact add_pos_of_nonneg_of_pos infDist_nonneg
      ((hc.notMem_iff_infDist_pos (range_nonempty far.point)).1 hf)
  · have hc : IsClosed (range near.point) := (isCompact_range near.continuous).isClosed
    exact add_pos_of_pos_of_nonneg ((hc.notMem_iff_infDist_pos (range_nonempty near.point)).1 hn)
      infDist_nonneg

theorem sideWeight_continuous (near far : SideArc p)
    (disjoint : Disjoint (range near.point) (range far.point)) : Continuous (sideWeight near far) :=
  (continuous_infDist_pt _).div ((continuous_infDist_pt _).add (continuous_infDist_pt _))
    (fun z => (sideWeight_denom near far disjoint z).ne')

theorem sideWeight_nonneg (near far : SideArc p) (z : ℂ) : 0 ≤ sideWeight near far z :=
  div_nonneg infDist_nonneg (add_nonneg infDist_nonneg infDist_nonneg)

theorem sideWeight_zero (near far : SideArc p) {z : ℂ} (hz : z ∈ range near.point) :
    sideWeight near far z = 0 := by
  simp [sideWeight, infDist_zero_of_mem hz]

theorem sideWeight_one (near far : SideArc p)
    (disjoint : Disjoint (range near.point) (range far.point)) {z : ℂ} (hz : z ∈ range far.point) :
    sideWeight near far z = 1 := by
  have h := sideWeight_denom near far disjoint z
  rw [infDist_zero_of_mem hz, add_zero] at h
  simp [sideWeight, infDist_zero_of_mem hz, h.ne']

/-- Push a radial collar into the unit disc while fixing the opposite
side arc pointwise. -/
noncomputable def squeezeOneSide (near far : SideArc p) (z : ℂ) : ℂ :=
  ((1 + sideWeight near far (direction z) * displacement p (direction z) : ℝ) : ℂ)⁻¹ * z

private theorem squeezeOneSide_denom (near far : SideArc p) (z : ℂ) :
    0 < 1 + sideWeight near far (direction z) * displacement p (direction z) :=
  zero_lt_one.trans_le (le_add_of_nonneg_right
    (mul_nonneg (sideWeight_nonneg near far _) (displacement_bounds p _).1))

theorem squeezeOneSide_norm (near far : SideArc p) (z : ℂ) :
    ‖squeezeOneSide near far z‖ =
      ‖z‖ / (1 + sideWeight near far (direction z) * displacement p (direction z)) := by
  rw [squeezeOneSide, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
    (squeezeOneSide_denom near far z).le, div_eq_inv_mul]

theorem squeezeOneSide_norm_le (near far : SideArc p) (z : ℂ) :
    ‖squeezeOneSide near far z‖ ≤ ‖z‖ := by
  rw [squeezeOneSide_norm]
  exact div_le_self (norm_nonneg _) (le_add_of_nonneg_right
    (mul_nonneg (sideWeight_nonneg near far _) (displacement_bounds p _).1))

theorem squeezeOneSide_continuous (near far : SideArc p)
    (disjoint : Disjoint (range near.point) (range far.point)) :
    Continuous (squeezeOneSide near far) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    have hzero : squeezeOneSide near far 0 = 0 := by simp [squeezeOneSide]
    intro ε hε
    refine ⟨ε, hε, fun z hz => ?_⟩
    rw [hzero, dist_zero_right]
    exact (squeezeOneSide_norm_le near far z).trans_lt (by simpa only [dist_zero_right] using hz)
  · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    have hnorm : Continuous fun z : ℂ => ((‖z‖ : ℝ) : ℂ) := by fun_prop
    have hd : ContinuousAt direction z := (hnorm.continuousAt.inv₀ hn).mul continuous_id.continuousAt
    have hw := (sideWeight_continuous near far disjoint).continuousAt.comp hd
    have hδ := (displacement_continuous p).continuousAt.comp hd
    have h : ContinuousAt (fun z => ((1 + sideWeight near far (direction z) *
        displacement p (direction z) : ℝ) : ℂ)) z :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add (hw.mul hδ))
    exact (h.inv₀ (by exact_mod_cast (squeezeOneSide_denom near far z).ne')).mul continuous_id.continuousAt

theorem squeezeOneSide_direction (near far : SideArc p) {z : ℂ} (hz : z ≠ 0) :
    direction (squeezeOneSide near far z) = direction z := by
  let a := ‖z‖ / (1 + sideWeight near far (direction z) * displacement p (direction z))
  have he : squeezeOneSide near far z = (a : ℂ) * direction z := by
    unfold squeezeOneSide a
    conv_lhs => arg 2; rw [← norm_mul_direction hz]
    push_cast
    ring
  rw [he, direction_scalar (div_pos (norm_pos_iff.mpr hz) (squeezeOneSide_denom near far z))
    (direction_norm hz)]

theorem squeezeOneSide_injective (near far : SideArc p) :
    Function.Injective (squeezeOneSide near far) := by
  intro x y h
  have hn := congrArg norm h
  simp only [squeezeOneSide_norm] at hn
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_div, eq_comm, div_eq_zero_iff] at hn
    exact hx.trans (norm_eq_zero.mp (hn.resolve_right (squeezeOneSide_denom near far y).ne')).symm
  by_cases hy : y = 0
  · rw [hy, norm_zero, zero_div, div_eq_zero_iff] at hn
    exact (hx (norm_eq_zero.mp (hn.resolve_right (squeezeOneSide_denom near far x).ne'))).elim
  have hd := congrArg direction h
  rw [squeezeOneSide_direction near far hx, squeezeOneSide_direction near far hy] at hd
  rw [hd, div_left_inj' (squeezeOneSide_denom near far y).ne'] at hn
  calc
    x = (‖x‖ : ℂ) * direction x := (norm_mul_direction hx).symm
    _ = (‖y‖ : ℂ) * direction y := by rw [hn, hd]
    _ = y := norm_mul_direction hy

theorem squeezeOneSide_fix_near (near far : SideArc p) (z : unitInterval) :
    squeezeOneSide near far (near.point z) = near.point z := by
  have he : direction (near.point z) = near.point z := by simp [direction, near.norm_eq]
  simp [squeezeOneSide, he, sideWeight_zero near far (mem_range_self z)]

theorem squeezeOneSide_fix_portal (near far : SideArc p) (h : ∀ i, ‖p i‖ = 1) (i : Fin k) :
    squeezeOneSide near far (p i) = p i := by
  have he : direction (p i) = p i := by simp [direction, h]
  simp [squeezeOneSide, he, (displacement_zero_iff p _).2 (mem_range_self i)]

theorem squeezeOneSide_far_ray (near far : SideArc p)
    (disjoint : Disjoint (range near.point) (range far.point)) (v s : unitInterval) :
    squeezeOneSide near far (far.ray v s) = squeeze p (far.ray v s) := by
  unfold squeezeOneSide squeeze
  rw [far.ray_direction, sideWeight_one near far disjoint (mem_range_self (slide v s)), one_mul]

end Paper2.PathFan
