module

public import Paper2.PathSideArc
public import Paper2.AnnulusCleanup

/-! Exterior fan spokes in a radial collar of a drawn rail. -/

@[expose] public section

namespace Paper2.PathFan

open Set Topology AnnulusCleanup

noncomputable def middle : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

noncomputable def slide (v s : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * v.val + s.val * middle.val, by
    have hs := sub_nonneg.mpr s.property.2
    have h1 := mul_le_mul_of_nonneg_left v.property.2 hs
    have h2 := mul_le_mul_of_nonneg_left middle.property.2 s.property.1
    exact ⟨add_nonneg (mul_nonneg hs v.property.1) (mul_nonneg s.property.1 middle.property.1),
      by linarith⟩⟩

theorem slide_zero (v : unitInterval) : slide v 0 = v := by ext; simp [slide]

theorem slide_one (v : unitInterval) : slide v 1 = middle := by ext; simp [slide]

theorem slide_interior (v s : unitInterval) (h : s ≠ 0) :
    0 < (slide v s).val ∧ (slide v s).val < 1 := by
  have hs : 0 < s.val := s.property.1.lt_of_ne (fun h₀ => h (Subtype.ext h₀.symm))
  have hv := mul_le_mul_of_nonneg_left v.property.2 (sub_nonneg.mpr s.property.2)
  have hl := mul_nonneg (sub_nonneg.mpr s.property.2) v.property.1
  change 0 < (1 - s.val) * v.val + s.val * (1 / 2) ∧ (1 - s.val) * v.val + s.val * (1 / 2) < 1
  constructor <;> linarith

theorem slide_injective_at (s : unitInterval) (hs : s ≠ 1) :
    Function.Injective (fun v => slide v s) := by
  intro v w h
  have hpos : 0 < 1 - s.val := sub_pos.mpr
    (s.property.2.lt_of_ne (fun h => hs (Subtype.ext h)))
  have h := congrArg (fun x : unitInterval => x.val) h
  change (1 - s.val) * v.val + s.val * middle.val = (1 - s.val) * w.val + s.val * middle.val at h
  exact Subtype.ext ((mul_right_inj' hpos.ne').mp (add_right_cancel h))

/-- A side arc frozen at its two portal endpoints. -/
structure SideArc {k : ℕ} (markers : Fin k → ℂ) where
  point : unitInterval → ℂ
  continuous : Continuous point
  injective : Function.Injective point
  norm_eq : ∀ u, ‖point u‖ = 1
  interior_off_portals : ∀ u : unitInterval, 0 < u.val → u.val < 1 → point u ∉ range markers

namespace SideArc

variable {k : ℕ} {markers : Fin k → ℂ}

noncomputable def rayRadius (A : SideArc markers) (v s : unitInterval) : ℝ :=
  1 + s.val * displacement markers (A.point (slide v s))

noncomputable def ray (A : SideArc markers) (v s : unitInterval) : ℂ :=
  (rayRadius A v s : ℂ) * A.point (slide v s)

noncomputable def tip (A : SideArc markers) : ℂ := ray A 0 1

theorem radius_ge_one (A : SideArc markers) (v s : unitInterval) : 1 ≤ rayRadius A v s :=
  le_add_of_nonneg_right (mul_nonneg s.property.1 (displacement_bounds markers _).1)

theorem norm_ray (A : SideArc markers) (v s : unitInterval) : ‖A.ray v s‖ = A.rayRadius v s := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (A.radius_ge_one v s)),
    A.norm_eq, mul_one]

theorem positive_displacement (A : SideArc markers) (v s : unitInterval) (hs : s ≠ 0) :
    0 < displacement markers (A.point (slide v s)) :=
  lt_of_le_of_ne (displacement_bounds markers _).1 (fun h =>
    A.interior_off_portals _ (slide_interior v s hs).1 (slide_interior v s hs).2
      ((displacement_zero_iff _ _).mp h.symm))

theorem norm_ray_gt_one (A : SideArc markers) (v s : unitInterval) (hs : s ≠ 0) : 1 < ‖A.ray v s‖ := by
  rw [A.norm_ray, rayRadius]
  exact lt_add_of_pos_right _ (mul_pos
    (s.property.1.lt_of_ne (fun h => hs (Subtype.ext h.symm))) (A.positive_displacement v s hs))

theorem ray_zero (A : SideArc markers) (v : unitInterval) : A.ray v 0 = A.point v := by
  simp [ray, rayRadius, slide_zero]

theorem ray_one (A : SideArc markers) (v : unitInterval) : A.ray v 1 = A.tip := by
  simp [ray, rayRadius, tip, slide_one]

theorem ray_direction (A : SideArc markers) (v s : unitInterval) :
    direction (A.ray v s) = A.point (slide v s) :=
  direction_scalar (zero_lt_one.trans_le (A.radius_ge_one v s)) (A.norm_eq _)

theorem ray_eq (A : SideArc markers) {v w s t : unitInterval} (h : A.ray v s = A.ray w t) :
    s = t ∧ (s = 1 ∨ v = w) := by
  have hd := congrArg direction h
  rw [A.ray_direction, A.ray_direction] at hd
  have hn := congrArg norm h
  rw [A.norm_ray, A.norm_ray] at hn
  have hst : s = t := by
    by_cases hs : s = 0
    · subst s
      by_contra ht
      have hgt := A.norm_ray_gt_one w t (Ne.symm ht)
      rw [← h, A.ray_zero, A.norm_eq] at hgt
      exact (lt_irrefl _ hgt)
    · have hp := A.positive_displacement v s hs
      unfold rayRadius at hn
      rw [← hd] at hn
      exact Subtype.ext ((mul_left_inj' hp.ne').mp (add_left_cancel hn))
  subst t
  exact ⟨rfl, or_iff_not_imp_left.mpr
    (fun hs => slide_injective_at _ hs (A.injective hd))⟩

theorem ray_continuous (A : SideArc markers) (v : unitInterval) : Continuous (A.ray v) := by
  have hs : Continuous (slide v) := by
    apply Continuous.subtype_mk
    change Continuous fun s : unitInterval => (1 - s.val) * v.val + s.val * middle.val
    fun_prop
  have hp := A.continuous.comp hs
  have hd := (displacement_continuous markers).comp hp
  unfold ray rayRadius
  exact (Complex.continuous_ofReal.comp (continuous_const.add (continuous_subtype_val.mul hd))).mul hp

theorem ray_isLine (A : SideArc markers) (v : unitInterval) :
    GraphMinor.Surface.IsLineWithEnds (range (A.ray v)) (A.point v) A.tip :=
  ⟨((A.ray_continuous v).isClosedEmbedding (fun _ _ h => (A.ray_eq h).1)).isEmbedding.toHomeomorph,
    A.ray_zero v, A.ray_one v⟩

theorem disjoint_rays (A B : SideArc markers) (h : Disjoint (range A.point) (range B.point))
    (v w : unitInterval) : Disjoint (range (A.ray v)) (range (B.ray w)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ ⟨t, he⟩
  have hd := congrArg direction he
  rw [A.ray_direction, B.ray_direction] at hd
  exact Set.disjoint_left.mp h ⟨_, rfl⟩ ⟨_, hd⟩

end SideArc


variable {k : ℕ} (markers : Fin k → ℂ)

/-- Move the radial collar back into the unit disc. Its outer edge is
sent to the unit circle, and its radius is scaled by a positive factor. -/
noncomputable def squeeze (z : ℂ) : ℂ :=
  ((1 + displacement markers (direction z) : ℝ) : ℂ)⁻¹ * z

theorem squeeze_norm (z : ℂ) : ‖squeeze markers z‖ =
    ‖z‖ / (1 + displacement markers (direction z)) := by
  rw [squeeze, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg,
    div_eq_inv_mul]
  exact zero_le_one.trans (le_add_of_nonneg_right (displacement_bounds markers _).1)

theorem squeeze_norm_le (z : ℂ) : ‖squeeze markers z‖ ≤ ‖z‖ := by
  rw [squeeze_norm]
  apply div_le_self (norm_nonneg _)
  exact le_add_of_nonneg_right (displacement_bounds markers _).1

theorem squeeze_continuous : Continuous (squeeze markers) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    have he : squeeze markers 0 = 0 := by simp [squeeze]
    intro ε hε
    refine ⟨ε, hε, fun w hw => ?_⟩
    rw [he, dist_zero_right]
    have h := squeeze_norm_le markers w
    exact h.trans_lt (by simpa only [dist_zero_right] using hw)
  · have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    have hnorm : Continuous fun w : ℂ => ((‖w‖ : ℝ) : ℂ) := by fun_prop
    have hd : ContinuousAt direction z := (hnorm.continuousAt.inv₀ hn).mul continuous_id.continuousAt
    have hc : ContinuousAt (fun w => displacement markers (direction w)) z :=
      (displacement_continuous markers).continuousAt.comp hd
    have hp : 0 < 1 + displacement markers (direction z) :=
      zero_lt_one.trans_le (le_add_of_nonneg_right (displacement_bounds markers _).1)
    have he : ((1 + displacement markers (direction z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hD : ContinuousAt (fun w => ((1 + displacement markers (direction w) : ℝ) : ℂ)) z :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add hc)
    exact (hD.inv₀ he).mul continuous_id.continuousAt

theorem squeeze_injective : Function.Injective (squeeze markers) := by
  intro x y h
  have hn := congrArg norm h
  simp only [squeeze_norm] at hn
  have hden (z : ℂ) : 0 < 1 + displacement markers (direction z) :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (displacement_bounds markers _).1)
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_div, eq_comm, div_eq_zero_iff] at hn
    exact hx.trans (norm_eq_zero.mp (hn.resolve_right (hden y).ne')).symm
  by_cases hy : y = 0
  · rw [hy, norm_zero, zero_div, div_eq_zero_iff] at hn
    exact (hx (norm_eq_zero.mp (hn.resolve_right (hden x).ne'))).elim
  have preserve (z : ℂ) (hz : z ≠ 0) : direction (squeeze markers z) = direction z := by
    let a := ‖z‖ / (1 + displacement markers (direction z))
    have he : squeeze markers z = (a : ℂ) * direction z := by
      unfold squeeze a
      conv_lhs => arg 2; rw [← norm_mul_direction hz]
      push_cast
      ring
    rw [he, direction_scalar (div_pos (norm_pos_iff.mpr hz) (hden z)) (direction_norm hz)]
  have hd := congrArg direction h
  rw [preserve x hx, preserve y hy] at hd
  rw [hd, div_left_inj' (hden y).ne'] at hn
  calc
    x = (‖x‖ : ℂ) * direction x := (norm_mul_direction hx).symm
    _ = (‖y‖ : ℂ) * direction y := by rw [hn, hd]
    _ = y := norm_mul_direction hy

theorem squeeze_at_disk_boundary {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖squeeze markers z‖ = 1 ↔ ‖z‖ = 1 ∧ z ∈ range markers := by
  have hden : 0 < 1 + displacement markers (direction z) :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (displacement_bounds markers _).1)
  have hdiv : ‖squeeze markers z‖ = 1 ↔ ‖z‖ = 1 + displacement markers (direction z) := by
    rw [squeeze_norm, div_eq_iff hden.ne', one_mul]
  constructor
  · intro h
    have he := hdiv.mp h
    have hnorm : ‖z‖ = 1 := by linarith [(displacement_bounds markers (direction z)).1]
    have hdisp : displacement markers (direction z) = 0 := by linarith
    have hd : direction z = z := by unfold direction; rw [hnorm]; simp
    exact ⟨hnorm, hd ▸ (displacement_zero_iff _ _).mp hdisp⟩
  · rintro ⟨hnorm, hm⟩
    have hd : direction z = z := by unfold direction; rw [hnorm]; simp
    exact hdiv.mpr (by rw [hd, (displacement_zero_iff _ _).mpr hm, add_zero, hnorm])

theorem squeeze_norm_ray {markers : Fin k → ℂ} (A : SideArc markers) (v s : unitInterval) :
    ‖squeeze markers (A.ray v s)‖ =
      (1 + s.val * displacement markers (A.point (slide v s))) /
        (1 + displacement markers (A.point (slide v s))) := by
  rw [squeeze_norm, A.norm_ray, A.ray_direction, SideArc.rayRadius]

theorem squeeze_ray_le {markers : Fin k → ℂ} (A : SideArc markers) (v s : unitInterval) :
    ‖squeeze markers (A.ray v s)‖ ≤ 1 := by
  rw [squeeze_norm_ray]
  have hp := (displacement_bounds markers (A.point (slide v s))).1
  apply (div_le_iff₀ (by linarith [hp])).mpr
  simpa using add_le_add_right (mul_le_of_le_one_left hp s.property.2) (1 : ℝ)

theorem squeeze_tip_norm {markers : Fin k → ℂ} (A : SideArc markers) :
    ‖squeeze markers A.tip‖ = 1 := by
  rw [SideArc.tip, squeeze_norm_ray]
  have hp := (displacement_bounds markers (A.point (slide 0 1))).1
  have hne : 1 + displacement markers (A.point (slide 0 1)) ≠ 0 := by linarith
  simpa using div_self hne

end Paper2.PathFan
