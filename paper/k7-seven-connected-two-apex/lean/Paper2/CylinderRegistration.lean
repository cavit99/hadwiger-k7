module

public import Paper2.CylinderAngle

/-! Match the portal angles by a radial-coordinate-preserving homeomorphism. -/

@[expose] public section

namespace Paper2.CylinderAngle

open Set Topology Function AnnulusCleanup

noncomputable def polar (r a : ℝ) : ℂ := (r : ℂ) * Complex.exp (-(a : ℂ) * Complex.I)

theorem polar_norm {r : ℝ} (hr : 0 ≤ r) (a : ℝ) : ‖polar r a‖ = r := by
  rw [polar, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp]
  simp [Complex.mul_re]

theorem polar_continuous : Continuous fun p : ℝ × ℝ => polar p.1 p.2 := by
  unfold polar
  fun_prop

theorem polar_angles {r a b : ℝ} (hr : 0 < r) :
    polar r a = polar r b ↔ ∃ n : ℤ, a = b + n * turn := by
  have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [polar, mul_right_inj' hne, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at him
    refine ⟨-n, ?_⟩
    push_cast
    unfold turn
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [hn]
    unfold turn
    push_cast
    ring

private theorem polar_angles_in_one_turn {r s a b : ℝ} (hr : 0 < r)
    (ha : a ∈ Icc s (s + turn)) (hb : b ∈ Icc s (s + turn)) :
    polar r a = polar r b ↔ a = b ∨ a = s ∧ b = s + turn ∨ a = s + turn ∧ b = s := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (polar_angles hr).mp h
    have hup : (n : ℝ) ≤ 1 := by
      by_contra! he
      have h := mul_lt_mul_of_pos_right he turn_pos
      linarith [ha.2, hb.1]
    have hlo : (-1 : ℝ) ≤ n := by
      by_contra! he
      have h := mul_lt_mul_of_pos_right he turn_pos
      linarith [ha.1, hb.2]
    have hu : n ≤ 1 := by exact_mod_cast hup
    have hl : -1 ≤ n := by exact_mod_cast hlo
    have hval : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases hval with rfl | rfl | rfl
    · push_cast at hn
      exact Or.inr (Or.inl ⟨by linarith [ha.1, hb.2], by linarith [ha.1, hb.2]⟩)
    · exact Or.inl (by simp at hn; exact hn)
    · push_cast at hn
      exact Or.inr (Or.inr ⟨by linarith [ha.2, hb.1], by linarith [ha.2, hb.1]⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (polar_angles hr).mpr ⟨-1, by push_cast; ring⟩
    · exact (polar_angles hr).mpr ⟨1, by push_cast; ring⟩

private theorem polar_of_turn (z : band) (s : ℝ) :
    ∃ a ∈ Icc s (s + turn), polar ‖z.val‖ a = z.val := by
  let θ := -Complex.arg z.val
  let n := ⌊(θ - s) / turn⌋
  let a := θ - (n : ℝ) * turn
  have hlo := (le_div_iff₀ turn_pos).mp (Int.floor_le ((θ - s) / turn))
  have hup := (div_lt_iff₀ turn_pos).mp (Int.lt_floor_add_one ((θ - s) / turn))
  have hr : 0 < ‖z.val‖ := zero_lt_one.trans_le z.property.1
  refine ⟨a, ⟨by dsimp [a, n]; linarith, by dsimp [a, n]; linarith⟩, ?_⟩
  calc
    polar ‖z.val‖ a = polar ‖z.val‖ θ := (polar_angles hr).mpr ⟨-n, by simp [a, sub_eq_add_neg]⟩
    _ = z.val := by simp [polar, θ, Complex.norm_mul_exp_arg_mul_I]

/-- Angular coordinates on a rectangle give a chart of the closed annulus
after identifying the two vertical sides. -/
structure Chart (k : ℕ) where
  angle : ℝ → ℝ → ℝ
  continuous : Continuous fun p : ℝ × ℝ => angle p.1 p.2
  mono : ∀ r ∈ Icc (1 : ℝ) 2, StrictMonoOn (angle r) (Icc 0 (k : ℝ))
  end_angle : ∀ r ∈ Icc (1 : ℝ) 2, angle r k = angle r 0 + turn

def Rectangle (k : ℕ) : Type := ↥(Icc (1 : ℝ) 2) × ↥(Icc (0 : ℝ) (k : ℝ))

instance (k : ℕ) : TopologicalSpace (Rectangle k) := inferInstanceAs (TopologicalSpace (_ × _))

instance (k : ℕ) : CompactSpace (Rectangle k) := by
  let : CompactSpace ↥(Icc (1 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace ↥(Icc (0 : ℝ) (k : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact inferInstanceAs (CompactSpace (_ × _))

namespace Chart

variable {k : ℕ}

noncomputable def map (C : Chart k) (p : Rectangle k) : band :=
  ⟨polar p.1.val (C.angle p.1.val p.2.val), by
    show 1 ≤ ‖polar _ _‖ ∧ ‖polar _ _‖ ≤ 2
    rw [polar_norm (zero_le_one.trans p.1.property.1)]
    exact p.1.property⟩

theorem map_continuous (C : Chart k) : Continuous C.map := by
  apply Continuous.subtype_mk
  have hprod : Continuous fun p : Rectangle k => (p.1.val, p.2.val) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  exact polar_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (C.continuous.comp hprod))

theorem map_surjective (C : Chart k) : Surjective C.map := by
  intro z
  let r := ‖z.val‖
  obtain ⟨θ, hθ, he⟩ := polar_of_turn z (C.angle r 0)
  have hc : Continuous (C.angle r) := C.continuous.comp (continuous_const.prodMk continuous_id)
  have h : θ ∈ Icc (C.angle r 0) (C.angle r (k : ℝ)) := by
    rw [C.end_angle r z.property]
    exact hθ
  obtain ⟨x, hx, hxθ⟩ := intermediate_value_Icc (Nat.cast_nonneg k) hc.continuousOn h
  exact ⟨(⟨r, z.property⟩, ⟨x, hx⟩), Subtype.ext (by change polar r (C.angle r x) = z.val; rwa [hxθ])⟩

theorem map_eq_iff (C : Chart k) (p q : Rectangle k) :
    C.map p = C.map q ↔ p.1 = q.1 ∧
      (p.2.val = q.2.val ∨ p.2.val = 0 ∧ q.2.val = k ∨ p.2.val = k ∧ q.2.val = 0) := by
  obtain ⟨r, x⟩ := p
  obtain ⟨s, y⟩ := q
  have hr := polar_norm (zero_le_one.trans r.property.1) (C.angle r.val x.val)
  have hs := polar_norm (zero_le_one.trans s.property.1) (C.angle s.val y.val)
  have hzero : (0 : ℝ) ∈ Icc 0 (k : ℝ) := ⟨le_rfl, Nat.cast_nonneg _⟩
  have hlast : (k : ℝ) ∈ Icc 0 (k : ℝ) := ⟨Nat.cast_nonneg _, le_rfl⟩
  have hrange (r : ↥(Icc (1 : ℝ) 2)) (x : ↥(Icc (0 : ℝ) (k : ℝ))) :
      C.angle r.val x.val ∈ Icc (C.angle r.val 0) (C.angle r.val 0 + turn) := by
    rw [← C.end_angle r.val r.property]
    exact ⟨(C.mono r.val r.property).monotoneOn hzero x.property x.property.1,
      (C.mono r.val r.property).monotoneOn x.property hlast x.property.2⟩
  constructor
  · intro h
    have he : polar r.val (C.angle r.val x.val) = polar s.val (C.angle s.val y.val) :=
      congrArg Subtype.val h
    have hrs : r = s := Subtype.ext (hr.symm.trans ((congrArg norm he).trans hs))
    subst s
    refine ⟨rfl, ?_⟩
    have hm := (C.mono r.val r.property).injOn
    rcases (polar_angles_in_one_turn (zero_lt_one.trans_le r.property.1) (hrange r x) (hrange r y)).mp he with
      heq | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl (hm x.property y.property heq)
    · rw [← C.end_angle r.val r.property] at hy
      exact Or.inr (Or.inl ⟨hm x.property hzero hx, hm y.property hlast hy⟩)
    · rw [← C.end_angle r.val r.property] at hx
      exact Or.inr (Or.inr ⟨hm x.property hlast hx, hm y.property hzero hy⟩)
  · rintro ⟨h, he⟩
    change r = s at h
    subst s
    apply Subtype.ext
    change polar r.val (C.angle r.val x.val) = polar r.val (C.angle r.val y.val)
    apply (polar_angles_in_one_turn (zero_lt_one.trans_le r.property.1) (hrange r x) (hrange r y)).mpr
    rcases he with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl (congrArg (C.angle r.val) h)
    · exact Or.inr (Or.inl ⟨congrArg _ hx, (congrArg _ hy).trans (C.end_angle r.val r.property)⟩)
    · exact Or.inr (Or.inr ⟨(congrArg _ hx).trans (C.end_angle r.val r.property), congrArg _ hy⟩)

/-- Coordinate changes on the rectangle descend to annular
homeomorphisms, with the radius preserved. -/
theorem exists_homeomorph (A B : Chart k) :
    ∃ H : band ≃ₜ band, ∀ p, H (A.map p) = B.map p := by
  let : Nonempty band := ⟨⟨1, by simp [band]⟩⟩
  have same (x y : Rectangle k) : A.map x = A.map y ↔ B.map x = B.map y := by
    rw [A.map_eq_iff, B.map_eq_iff]
  obtain ⟨f, hf⟩ := (factorsThrough_iff (f := A.map) B.map).mp (fun _ _ h => (same _ _).mp h)
  have hf' (x : Rectangle k) : f (A.map x) = B.map x := (congrFun hf x).symm
  have hsurj : Surjective f := fun z => by
    obtain ⟨x, hx⟩ := B.map_surjective z
    exact ⟨A.map x, (hf' x).trans hx⟩
  have hinj : Injective f := by
    intro x y h
    obtain ⟨p, rfl⟩ := A.map_surjective x
    obtain ⟨q, rfl⟩ := A.map_surjective y
    exact (same p q).mpr (by rw [← hf', ← hf', h])
  have hc : Continuous f :=
    (A.map_continuous.isClosedMap.isQuotientMap A.map_continuous A.map_surjective).continuous_iff.mpr
      (hf ▸ B.map_continuous)
  let : CompactSpace band := A.map_surjective.compactSpace A.map_continuous
  exact ⟨(hc.isClosedEmbedding hinj).isEmbedding.toHomeomorphOfSurjective hsurj, hf'⟩

end Chart

end Paper2.CylinderAngle

namespace Paper2.CylinderAngle

open Set Topology Function AnnulusCleanup

namespace Chart

noncomputable def standard {k : ℕ} (hk : 0 < k) : Chart k where
  angle _ x := turn * x / k
  continuous := by fun_prop
  mono _ _ := fun _ _ _ _ h =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h turn_pos) (by exact_mod_cast hk)
  end_angle _ _ := by
    have hne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    simp [hne]

noncomputable def fromAngles {k : ℕ} (hk : 0 < k) {θ φ : Fin k → ℝ}
    (hθ : StrictMono θ) (hφ : StrictMono φ)
    (hθspan : ∀ i j, θ i < θ j + turn) (hφspan : ∀ i j, φ i < φ j + turn) : Chart k where
  angle r x := (2 - r) * interp hk θ x + (r - 1) * interp hk φ x
  continuous := by
    have A : Continuous (fun p : ℝ × ℝ => interp hk θ p.2) := (interp_continuous hk θ).comp continuous_snd
    have B : Continuous (fun p : ℝ × ℝ => interp hk φ p.2) := (interp_continuous hk φ).comp continuous_snd
    exact ((continuous_const.sub continuous_fst).mul A).add ((continuous_fst.sub continuous_const).mul B)
  mono r hr := by
    intro x hx y hy hxy
    have hleft := interp_strictMonoOn hk hθ hθspan hx hy hxy
    have hright := interp_strictMonoOn hk hφ hφspan hx hy hxy
    by_cases h : r = 2
    · subst r
      simpa using hright
    · have h₁ := mul_lt_mul_of_pos_left hleft (sub_pos.mpr (hr.2.lt_of_ne h))
      have h₂ := mul_le_mul_of_nonneg_left hright.le (sub_nonneg.mpr hr.1)
      exact add_lt_add_of_lt_of_le h₁ h₂
  end_angle r _ := by
    rw [interp_end, interp_end, interp_zero, interp_zero]
    ring

theorem homeomorph_prescribes_portals {k : ℕ} (hk : 0 < k) {p q : Fin k → ℂ}
    (hp : ClockwiseCircleOrder 1 p) (hq : ClockwiseCircleOrder 2 q) :
    ∃ H : band ≃ₜ band,
      (∀ z, ‖(H z).val‖ = ‖z.val‖) ∧
      (∀ (i : Fin k) (hz : p i ∈ band), (H ⟨p i, hz⟩).val = polar 1 (turn * i.val / k)) ∧
      (∀ (i : Fin k) (hz : q i ∈ band), (H ⟨q i, hz⟩).val = polar 2 (turn * i.val / k)) := by
  obtain ⟨θ, hθ, hθspan, hp⟩ := hp
  obtain ⟨φ, hφ, hφspan, hq⟩ := hq
  let A := fromAngles hk hθ hφ hθspan hφspan
  let B := standard hk
  obtain ⟨H, he⟩ := A.exists_homeomorph B
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨s, rfl⟩ := A.map_surjective z
    rw [he]
    exact (polar_norm (zero_le_one.trans s.1.property.1) _).trans
      (polar_norm (zero_le_one.trans s.1.property.1) _).symm
  · intro i hz
    let s : Rectangle k := (⟨1, by norm_num⟩, ⟨i.val, Nat.cast_nonneg _, by exact_mod_cast i.isLt.le⟩)
    have hs : A.map s = ⟨p i, hz⟩ := by
      apply Subtype.ext
      change polar 1 ((2 - 1) * interp hk θ i.val + (1 - 1) * interp hk φ i.val) = p i
      rw [interp_portal, interp_portal, hp]
      norm_num [polar]
    rw [← hs, he]
    rfl
  · intro i hz
    let s : Rectangle k := (⟨2, by norm_num⟩, ⟨i.val, Nat.cast_nonneg _, by exact_mod_cast i.isLt.le⟩)
    have hs : A.map s = ⟨q i, hz⟩ := by
      apply Subtype.ext
      change polar 2 ((2 - 2) * interp hk θ i.val + (2 - 1) * interp hk φ i.val) = q i
      have h : (2 - 2 : ℝ) * interp hk θ i.val + (2 - 1 : ℝ) * interp hk φ i.val = φ i := by
        norm_num [interp_portal]
      rw [h, hq]
      norm_num [polar]
    rw [← hs, he]
    rfl

end Chart

/-- Translate the radial coordinate while keeping the angle. -/
noncomputable def shift (c : ℝ) (z : ℂ) : ℂ := (((‖z‖ + c : ℝ) : ℂ)) * direction z

theorem shift_continuousOn (c : ℝ) : ContinuousOn (shift c) band := by
  have hf : Continuous fun z : ℂ => ((‖z‖ + c : ℝ) : ℂ) := by fun_prop
  exact hf.continuousOn.mul direction_continuousOn

theorem shift_norm {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : z ∈ band) :
    ‖shift c z‖ = ‖z‖ + c := by
  rw [shift, norm_mul, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) hc),
    direction_norm (band_nonzero hz), mul_one]

theorem shift_injOn {c : ℝ} (hc : 0 ≤ c) : InjOn (shift c) band := by
  intro x hx y hy h
  have hn := congrArg norm h
  rw [shift_norm hc hx, shift_norm hc hy, add_left_inj] at hn
  have hne : (((‖x‖ + c : ℝ) : ℂ)) ≠ 0 := by
    have hp : 0 < ‖x‖ + c := (zero_lt_one.trans_le hx.1).trans_le (le_add_of_nonneg_right hc)
    exact_mod_cast hp.ne'
  have hd : direction x = direction y := by
    change (((‖x‖ + c : ℝ) : ℂ)) * direction x = (((‖y‖ + c : ℝ) : ℂ)) * direction y at h
    rw [← hn, mul_right_inj' hne] at h
    exact h
  rw [← norm_mul_direction (band_nonzero hx), ← norm_mul_direction (band_nonzero hy), hn, hd]

theorem shift_polar {c r : ℝ} (hr : 0 < r) (θ : ℝ) :
    shift c (polar r θ) = polar (r + c) θ := by
  have hnorm : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  unfold shift
  rw [polar_norm hr.le]
  change (((r + c : ℝ) : ℂ)) * direction ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) = _
  rw [direction_scalar hr hnorm]
  rfl

end Paper2.CylinderAngle
