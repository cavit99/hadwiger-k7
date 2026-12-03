module

public import Paper2.Surfaces.KleinSplitChart
public import GraphMinor.Surface.CutCyl
public import GraphMinor.GM06.Section5PolarRimCoordinates
import GraphMinor.GM06.Section5RadialCircleExtension
import GraphMinor.GM14.DiscSlope

/-! Radial coordinates for the square used to realise a conforming split. -/

public section

namespace Paper2.Surfaces.KleinSplitChart

open GraphMinor Surface Set Metric Topology

private theorem max_abs_sum_diff (x y : ℝ) : max |x + y| |x - y| = |x| + |y| := by
  apply le_antisymm (max_le (abs_add_le ..) (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y))) ?_
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · apply le_trans ?_ (le_max_left _ _)
    rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy)]
  · apply le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonneg hx,abs_of_nonpos hy,abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · apply le_trans ?_ (le_max_right _ _)
    rw [abs_of_nonpos hx,abs_of_nonneg hy,abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith
  · apply le_trans ?_ (le_max_left _ _)
    rw [abs_of_nonpos hx,abs_of_nonpos hy,abs_of_nonpos (add_nonpos hx hy)]
    linarith

private noncomputable def toBox (z : closedBall (0 : ℂ) 1) : Box := by
  let a := nu z.val
  have h : nn a ≤ 1 := (nn_nu z.val).trans_le (mem_closedBall_zero_iff.mp z.property)
  exact (⟨a.re + a.im,abs_le.mp ((abs_add_le ..).trans h)⟩,
    ⟨a.re - a.im,abs_le.mp ((show |a.re - a.im| ≤ nn a by simpa only [sub_eq_add_neg,nn,abs_neg] using abs_add_le a.re (-a.im)).trans h)⟩)

private theorem nu_nonneg_scale (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    nu ((r : ℂ) * z) = (r : ℂ) * nu z := by
  rcases eq_or_lt_of_le hr with rfl | hp
  · simp [nu_zero]
  · unfold nu
    rw [nn_smul hr,norm_smul' hr,mul_div_mul_left _ _ hp.ne']
    exact mul_left_comm ..

/-- The round disc and the square are radially homeomorphic. The
maximum of the two absolute coordinates is the round radial parameter. -/
theorem exists_radial_box_homeomorph :
    ∃ Q : closedBall (0 : ℂ) 1 ≃ₜ Box,
      (∀ z, max |(Q z).1.val| |(Q z).2.val| = ‖z.val‖) ∧
      ∀ (t : unitInterval) (z w : closedBall (0 : ℂ) 1), w.val = (t.val : ℂ) * z.val →
        (Q w).1.val = t.val * (Q z).1.val ∧ (Q w).2.val = t.val * (Q z).2.val := by
  have hCont : Continuous toBox := by
    refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)
    · change Continuous fun z : closedBall (0 : ℂ) 1 => (nu z.val).re + (nu z.val).im
      exact (Complex.continuous_re.comp (continuous_nu.comp continuous_subtype_val)).add
        (Complex.continuous_im.comp (continuous_nu.comp continuous_subtype_val))
    · change Continuous fun z : closedBall (0 : ℂ) 1 => (nu z.val).re - (nu z.val).im
      exact (Complex.continuous_re.comp (continuous_nu.comp continuous_subtype_val)).sub
        (Complex.continuous_im.comp (continuous_nu.comp continuous_subtype_val))
  have hInj : Function.Injective toBox := by
    intro w z h
    have h₁ := congrArg (Subtype.val ∘ Prod.fst) h
    have h₂ := congrArg (Subtype.val ∘ Prod.snd) h
    change (nu w.val).re + (nu w.val).im = (nu z.val).re + (nu z.val).im at h₁
    change (nu w.val).re - (nu w.val).im = (nu z.val).re - (nu z.val).im at h₂
    exact Subtype.ext (nu_injective (Complex.ext (by linarith) (by linarith)))
  have hNorm (z : closedBall (0 : ℂ) 1) :
      max |(toBox z).1.val| |(toBox z).2.val| = ‖z.val‖ :=
    (max_abs_sum_diff ..).trans (nn_nu _)
  have hSurj : Function.Surjective toBox := by
    intro p
    let a : ℂ := ⟨(p.1.val + p.2.val) / 2,(p.1.val - p.2.val) / 2⟩
    have h₁ : a.re + a.im = p.1.val := by dsimp [a]; ring
    have h₂ : a.re - a.im = p.2.val := by dsimp [a]; ring
    have h : ‖mu a‖ ≤ 1 := by
      rw [norm_mu, show nn a = max |a.re + a.im| |a.re - a.im| from
        (max_abs_sum_diff ..).symm,h₁,h₂]
      exact max_le (abs_le.mpr p.1.property) (abs_le.mpr p.2.property)
    let z : closedBall (0 : ℂ) 1 := ⟨mu a,mem_closedBall_zero_iff.mpr h⟩
    refine ⟨z,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change (nu (mu a)).re + (nu (mu a)).im = p.1.val
      rwa [nu_mu]
    · change (nu (mu a)).re - (nu (mu a)).im = p.2.val
      rwa [nu_mu]
  let : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine ⟨(Equiv.ofBijective _ ⟨hInj,hSurj⟩).toHomeomorphOfContinuousClosed hCont hCont.isClosedMap,
    hNorm,?_⟩
  intro t z w hw
  change (nu w.val).re + (nu w.val).im = t.val * ((nu z.val).re + (nu z.val).im) ∧
    (nu w.val).re - (nu w.val).im = t.val * ((nu z.val).re - (nu z.val).im)
  rw [hw,nu_nonneg_scale _ t.property.1]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  constructor <;> ring

/-- An initial portion of a ray of strictly positive first coordinate
lies to the right of the parabolic cut, and a ray of strictly negative
first coordinate lies to its left. -/
theorem ray_eventually_outside_middle (x y : ℝ) (hx : x ≠ 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      if 0 < x then (t*y)^2 < t*x else t*x < -(t*y)^2 := by
  let δ := |x| / (1 + y^2)
  have hδ : 0 < δ := div_pos (abs_pos.mpr hx) (by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht htδ
  have ht' : 0 < t := ht
  have htδ' : t < δ := htδ
  have hlt : t * (1 + y^2) < |x| := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + y^2)).mp htδ'
  have hsq : t * y^2 < |x| := by nlinarith
  have h := mul_lt_mul_of_pos_left hsq ht'
  by_cases hpos : 0 < x
  · rw [ite_eq_left hpos]
    rw [abs_of_pos hpos] at h
    nlinarith only [h]
  · rw [ite_eq_right hpos]
    rw [abs_of_nonpos (le_of_not_gt hpos)] at h
    nlinarith only [h]

/-- In the square, directions through the narrow parabolic strip converge
to the vertical direction on the chosen side of the cut. -/
theorem strip_eventually_has_direction (side : Coord) {O : Set Box}
    (hOpen : IsOpen O) (hSide : (point.1,side) ∈ O) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), ∀ p : Box,
      p.2.val = side.val * t → |p.1.val| ≤ t^2 →
      ∃ w ∈ O, p.1.val = t * w.1.val ∧ p.2.val = t * w.2.val := by
  obtain ⟨ε,hε,hO⟩ := Metric.isOpen_iff.mp hOpen _ hSide
  have hd : 0 < min ε (1 : ℝ) := lt_min hε one_pos
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with t ht hSmall p hY hX
  have hpos : 0 < t := ht
  have hSmall : t < min ε 1 := hSmall
  have hAbs : |p.1.val / t| ≤ t := by
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    simpa only [pow_two] using hX
  let w : Box := (⟨p.1.val / t,abs_le.mp (hAbs.trans (lt_min_iff.mp hSmall).2.le)⟩,side)
  have hw : w ∈ O := hO (by
    rw [mem_ball,Prod.dist_eq]
    change max (dist (w.1.val : ℝ) 0) (dist side side) < ε
    rw [dist_self,dist_zero_right,Real.norm_eq_abs,max_lt_iff]
    exact ⟨hAbs.trans_lt (lt_min_iff.mp hSmall).1,hε⟩)
  exact ⟨w,hw,by dsimp [w]; field_simp,hY.trans (mul_comm ..)⟩


@[expose] noncomputable def boxRim (Q : closedBall (0 : ℂ) 1 ≃ₜ Box) (w : Circle) : Box :=
  Q ⟨w,mem_closedBall_zero_iff.mpr (Circle.norm_coe w).le⟩

/-- A polar disc chart can be read in the square after an arbitrary
change of rim parameter. The change acts radially throughout the chart. -/
theorem exists_box_coordinates_of_polar {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : IsClosedSurface X) (Φ : C(ClosedUnitDisc,X)) (hΦ : Function.Injective Φ)
    (Q : closedBall (0 : ℂ) 1 ≃ₜ Box)
    (hQ : ∀ z, max |(Q z).1.val| |(Q z).2.val| = ‖z.val‖)
    (hScale : ∀ (t : unitInterval) (z w : closedBall (0 : ℂ) 1), w.val = (t.val : ℂ) * z.val →
      (Q w).1.val = t.val * (Q z).1.val ∧ (Q w).2.val = t.val * (Q z).2.val)
    (angle : Circle ≃ₜ Circle) :
    ∃ χ : Box ≃ₜ range Φ, (χ point).val = Φ GM11.polarCentre ∧
      (∀ x : range Φ, x.val ∈ frontier (range Φ) →
        |(χ.symm x).1.val| = 1 ∨ |(χ.symm x).2.val| = 1) ∧
      ∀ (w : Circle) (t : unitInterval),
        ∃ p : Box, (χ p).val = Φ (GM06.polarDiscPoint t (angle w)) ∧
          p.1.val = t.val * (boxRim Q w).1.val ∧ p.2.val = t.val * (boxRim Q w).2.val := by
  obtain ⟨R,hR₀,hR,hRscale⟩ := GM06.exists_radial_circle_homeomorph angle
  let C₁ := closedBall (0 : ℂ) 1
  let e : C₁ ≃ₜ ClosedUnitDisc := GM11.planeOf.toHomeomorph.sets (by
    ext x
    change x ∈ closedBall (0 : ℂ) 1 ↔ GM11.planeOf x ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map])
  let U : C₁ ≃ₜ C₁ := R.sets (by
    ext x
    change x ∈ closedBall (0 : ℂ) 1 ↔ R x ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,hR])
  let E := (Φ.continuous.isClosedEmbedding hΦ).isEmbedding.toHomeomorph
  let χ := Q.symm.trans (U.trans (e.trans E))
  refine ⟨χ,?_,?_,?_⟩
  · have h₀ : Q ⟨0,by simp⟩ = point := by
      have h : max |(Q ⟨0,by simp⟩).1.val| |(Q ⟨0,by simp⟩).2.val| = 0 :=
        (hQ ⟨0,by simp⟩).trans norm_zero
      have h₁ : |(Q ⟨0,by simp⟩).1.val| ≤ 0 := (le_max_left _ _).trans h.le
      have h₂ : |(Q ⟨0,by simp⟩).2.val| ≤ 0 := (le_max_right _ _).trans h.le
      exact Prod.ext (Subtype.ext (abs_nonpos_iff.mp h₁)) (Subtype.ext (abs_nonpos_iff.mp h₂))
    rw [← h₀]
    change Φ ⟨GM11.planeOf (R (Q.symm (Q ⟨0,_⟩)).val),_⟩ = _
    simp only [Q.symm_apply_apply,hR₀,LinearIsometryEquiv.map_zero,GM11.polarCentre]
  · intro x hx
    have hd : IsClosedDisc (range Φ) := ⟨E⟩
    have hb : x.val ∈ discBd (range Φ) := GM14.IsClosedDisc.frontier_eq_discBd hX hd ▸ hx
    rw [disc_boundary _ E] at hb
    obtain ⟨z,hz,hzx⟩ := hb
    have h := hQ (U.symm (e.symm z))
    have he : ‖(U.symm (e.symm z)).val‖ = 1 := by
      have h₁ : ‖(e.symm z).val‖ = ‖(U.symm (e.symm z)).val‖ := by
        nth_rw 1 [← U.apply_symm_apply (e.symm z)]
        exact hR _
      have h₂ : ‖z.val‖ = ‖(e.symm z).val‖ := by
        nth_rw 1 [← e.apply_symm_apply z]
        exact GM11.planeOf.norm_map _
      exact h₁.symm.trans (h₂.symm.trans (mem_sphere_zero_iff_norm.mp hz))
    have hx' : χ.symm x = Q (U.symm (e.symm z)) := by
      rw [← show E z = x from Subtype.ext hzx]
      simp [χ]
    rw [hx']
    rcases le_total |(Q (U.symm (e.symm z))).1.val| |(Q (U.symm (e.symm z))).2.val| with hab | hab
    · exact Or.inr ((max_eq_right hab).symm.trans (h.trans he))
    · exact Or.inl ((max_eq_left hab).symm.trans (h.trans he))
  · intro w t
    let z : C₁ := ⟨w,mem_closedBall_zero_iff.mpr (Circle.norm_coe w).le⟩
    let u : C₁ := ⟨(t.val : ℂ) * w,mem_closedBall_zero_iff.mpr (by
      rw [norm_mul,Complex.norm_real,Circle.norm_coe,mul_one,Real.norm_of_nonneg t.property.1]
      exact t.property.2)⟩
    refine ⟨Q u,?_,(hScale t z u rfl).1,(hScale t z u rfl).2⟩
    change Φ ⟨GM11.planeOf (R (Q.symm (Q u)).val),_⟩ = Φ (GM06.polarDiscPoint t (angle w))
    congr 1
    apply Subtype.ext
    change GM11.planeOf (R (Q.symm (Q u)).val) = GM11.planeOf ((t.val : ℂ) * angle w)
    rw [Q.symm_apply_apply]
    exact congrArg GM11.planeOf (hRscale t.val t.property.1 w)

end Paper2.Surfaces.KleinSplitChart
