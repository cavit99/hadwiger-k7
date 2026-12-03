module

public import Paper2.Surfaces.SquareQuotients
import Paper2.Surfaces.PolygonMetric
import GraphMinor.Surface.Cuffs

/-! Affine charts for the square model of the projective plane. -/

public section

namespace Paper2.Surfaces.ProjectiveCharts

open Set Topology

noncomputable section

private def x (p : Square) : ℝ := p.1.val - 1/2
private def y (p : Square) : ℝ := p.2.val - 1/2
private def z (p : Square) : ℝ := 1/2 - max |x p| |y p|

private def coords (p : Square) : Fin 3 → ℝ := ![x p,y p,z p]

private theorem coords_continuous (k : Fin 3) : Continuous (fun p => coords p k) := by
  fin_cases k
  · change Continuous x
    unfold x
    fun_prop
  · change Continuous y
    unfold y
    fun_prop
  · change Continuous z
    unfold z x y
    fun_prop

private theorem xy_bounds (t : Interval) : |t.val - 1/2| ≤ 1/2 := by
  exact abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩

private theorem z_nonneg (p : Square) : 0 ≤ z p :=
  sub_nonneg.mpr (max_le (xy_bounds p.1) (xy_bounds p.2))

private theorem z_zero_iff (p : Square) : z p = 0 ↔ SquareBoundary p := by
  have axis (t : Interval) : |t.val - 1/2| = 1/2 ↔ OnSide t := by
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1/2)]
    constructor
    · rintro (h | h)
      · exact Or.inr (Subtype.ext (by change t.val = 1; linarith))
      · exact Or.inl (Subtype.ext (by change t.val = 0; linarith))
    · rintro (rfl | rfl) <;> norm_num
  unfold z SquareBoundary
  rw [sub_eq_zero, eq_comm]
  constructor
  · intro h
    rcases le_total |x p| |y p| with hle | hle
    · exact Or.inr ((axis _).mp ((max_eq_right hle).symm.trans h))
    · exact Or.inl ((axis _).mp ((max_eq_left hle).symm.trans h))
  · rintro (h | h)
    · have hX := (axis _).mpr h
      change |x p| = 1/2 at hX
      rw [hX]
      exact max_eq_left (xy_bounds p.2)
    · have hY := (axis _).mpr h
      change |y p| = 1/2 at hY
      rw [hY]
      exact max_eq_right (xy_bounds p.1)

private theorem coords_antipode (p : Square) (hp : SquareBoundary p) (k : Fin 3) :
    coords (squareAntipode p) k = -coords p k := by
  have hx : x (squareAntipode p) = -x p := by
    unfold x squareAntipode
    rw [unitInterval.coe_symm_eq]
    ring
  have hy : y (squareAntipode p) = -y p := by
    unfold y squareAntipode
    rw [unitInterval.coe_symm_eq]
    ring
  fin_cases k
  · exact hx
  · exact hy
  · change z (squareAntipode p) = -z p
    have hz : z (squareAntipode p) = z p := by unfold z; rw [hx,hy,abs_neg,abs_neg]
    rw [hz,(z_zero_iff _).mpr hp,neg_zero]

private def ratios (k : Fin 3) (p : Square) : ℂ :=
  ⟨coords p (k+1) / coords p k, coords p (k+2) / coords p k⟩

private theorem ratios_respects (k : Fin 3) {p q : Square} (h : projectivePoint p = projectivePoint q) :
    ratios k p = ratios k q := by
  rcases (projectivePoint_eq_iff p q).mp h with rfl | ⟨hp,rfl⟩
  · rfl
  · apply Complex.ext <;> simp [ratios,coords_antipode p hp]

/-- The two affine ratios with a prescribed denominator coordinate. -/
def chart (k : Fin 3) : SurfaceKind.projective.Space → ℂ :=
  Quotient.lift (ratios k) (fun _ _ h => ratios_respects k (Quotient.sound h))

/-- The projective points at which the denominator coordinate is nonzero. -/
def domain (k : Fin 3) : Set SurfaceKind.projective.Space :=
  projectivePoint '' {p | coords p k ≠ 0}

private theorem preimage_domain (k : Fin 3) :
    projectivePoint ⁻¹' (domain k) = {p | coords p k ≠ 0} := by
  refine subset_antisymm ?_ (subset_preimage_image _ _)
  rintro p ⟨q,hq,he⟩
  rcases (projectivePoint_eq_iff q p).mp he with rfl | ⟨hq',rfl⟩
  · exact hq
  · change coords (squareAntipode q) k ≠ 0
    rw [coords_antipode q hq']
    intro hz
    exact hq (by linarith)

theorem domain_open (k : Fin 3) : IsOpen (domain k) := by
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (projectivePoint ⁻¹' (domain k))
  rw [preimage_domain]
  exact isOpen_ne_fun (coords_continuous k) continuous_const

theorem chart_continuousOn (k : Fin 3) : ContinuousOn (chart k) (domain k) := by
  have hratio : ContinuousOn (ratios k) {p | coords p k ≠ 0} := by
    change ContinuousOn (Complex.equivRealProdCLM.symm ∘ fun p =>
      (coords p (k+1) / coords p k, coords p (k+2) / coords p k)) _
    apply Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    exact ((coords_continuous (k+1)).continuousOn.div (coords_continuous k).continuousOn
      (fun _ h => h)).prodMk
      ((coords_continuous (k+2)).continuousOn.div (coords_continuous k).continuousOn (fun _ h => h))
  rw [continuousOn_iff_continuous_domRestrict]
  apply (isQuotientMap_quotient_mk'.restrictPreimage_isOpen (domain_open k)).continuous_iff.mpr
  change Continuous (fun p : projectivePoint ⁻¹' domain k => ratios k p.val)
  exact (continuousOn_iff_continuous_domRestrict.mp (preimage_domain k ▸ hratio))

private theorem projective_of_proportional {p q : Square} {a : ℝ} (ha : a ≠ 0)
    (hp : ∀ i, coords q i = a * coords p i) : projectivePoint p = projectivePoint q := by
  have hx : x q = a * x p := hp 0
  have hy : y q = a * y p := hp 1
  have hz : z q = a * z p := hp 2
  have hscale : max |x q| |y q| = |a| * max |x p| |y p| := by
    rw [hx,hy,abs_mul,abs_mul,mul_max_of_nonneg _ _ (abs_nonneg a)]
  have normalize (v : Square) : max |x v| |y v| + z v = 1/2 := by unfold z; ring
  have hq := normalize q
  rw [hscale,hz] at hq
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hzp : z p = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (z_nonneg p) (Ne.symm hn)
      have hq := mul_neg_of_neg_of_pos hneg hp
      rw [← hz] at hq
      exact hq.not_ge (z_nonneg q)
    have hnorm : max |x p| |y p| = 1/2 := by linarith [normalize p]
    rw [hnorm, hzp, abs_of_neg hneg] at hq
    have ha' : a = -1 := by linarith
    apply (projectivePoint_eq_iff p q).mpr
    refine Or.inr ⟨(z_zero_iff p).mp hzp,?_⟩
    apply Prod.ext <;> apply Subtype.ext
    · change q.1.val = (unitInterval.symm p.1).val
      rw [unitInterval.coe_symm_eq]
      unfold x at hx
      rw [ha'] at hx
      linarith
    · change q.2.val = (unitInterval.symm p.2).val
      rw [unitInterval.coe_symm_eq]
      unfold y at hy
      rw [ha'] at hy
      linarith
  · rw [abs_of_pos hpos,← mul_add,normalize] at hq
    have ha' : a = 1 := by linarith
    apply congrArg projectivePoint
    apply Prod.ext <;> apply Subtype.ext
    · unfold x at hx
      rw [ha'] at hx
      linarith
    · unfold y at hy
      rw [ha'] at hy
      linarith

theorem chart_injOn (k : Fin 3) : InjOn (chart k) (domain k) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
  change coords p k ≠ 0 at hp
  change coords q k ≠ 0 at hq
  let a := coords q k / coords p k
  have ha : a ≠ 0 := div_ne_zero hq hp
  have hk : coords q k = a * coords p k := (div_mul_cancel₀ _ hp).symm
  have ratio_eq (i : Fin 3) (h : coords p i / coords p k = coords q i / coords q k) :
      coords q i = a * coords p i := by
    have h' := (div_eq_div_iff hp hq).mp h
    rw [show a * coords p i = (coords p i * coords q k) / coords p k by unfold a; ring]
    exact (eq_div_iff hp).mpr h'.symm
  have h1 := ratio_eq (k+1) (congrArg Complex.re he)
  have h2 := ratio_eq (k+2) (congrArg Complex.im he)
  apply projective_of_proportional ha
  intro i
  have h : i = k ∨ i = k+1 ∨ i = k+2 := by fin_cases i <;> fin_cases k <;> decide
  rcases h with rfl | rfl | rfl
  · exact hk
  · exact h1
  · exact h2

theorem x_domain (p : Square) (h : p.1.val ≠ 1/2) : projectivePoint p ∈ domain 0 :=
  ⟨p,fun he => h (sub_eq_zero.mp he),rfl⟩

theorem y_domain (p : Square) (h : p.2.val ≠ 1/2) : projectivePoint p ∈ domain 1 :=
  ⟨p,fun he => h (sub_eq_zero.mp he),rfl⟩

theorem interior_domain (p : Square) (h : ¬ SquareBoundary p) : projectivePoint p ∈ domain 2 :=
  ⟨p,fun he => h ((z_zero_iff p).mp he),rfl⟩

private def affineCoords (k : Fin 3) (w : ℂ) (i : Fin 3) : ℝ :=
  if i = k then 1 else if i = k + 1 then w.re else w.im

private theorem affineCoords_continuous (k i : Fin 3) :
    Continuous (fun w => affineCoords k w i) := by
  unfold affineCoords
  split
  · exact continuous_const
  · split
    · exact Complex.continuous_re
    · exact Complex.continuous_im

private theorem cyclic_indices (k : Fin 3) :
    k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by
  fin_cases k <;> decide

private def scale (r : Fin 3 → ℝ) : ℝ := 2 * (max |r 0| |r 1| + |r 2|)

private theorem scale_pos {r : Fin 3 → ℝ} {k : Fin 3} (hk : r k = 1) :
    0 < scale r := by
  have hx := le_max_left |r 0| |r 1|
  have hy := le_max_right |r 0| |r 1|
  have hz := abs_nonneg (r 2)
  have hxy := (abs_nonneg (r 0)).trans hx
  unfold scale
  fin_cases k
  · change r 0 = 1 at hk
    rw [hk, abs_one] at hx ⊢
    linarith
  · change r 1 = 1 at hk
    rw [hk, abs_one] at hy ⊢
    linarith
  · change r 2 = 1 at hk
    rw [hk, abs_one]
    linarith

private def normalisedSquare (r : Fin 3 → ℝ) {ε : ℝ} (hε : |ε| = 1) (hs : 0 < scale r) :
    Square :=
  let point (i : Fin 3) (hi : |r i| ≤ max |r 0| |r 1|) : Interval :=
    ⟨ε * r i / scale r + 1/2, by
      have hm : |ε * r i / scale r| ≤ 1/2 := by
        rw [abs_div, abs_mul, hε, one_mul, abs_of_pos hs, div_le_iff₀ hs]
        unfold scale
        linarith [abs_nonneg (r 2)]
      exact ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hm).2]⟩⟩
  (point 0 (le_max_left _ _), point 1 (le_max_right _ _))

private theorem coords_normalised (r : Fin 3 → ℝ) {ε : ℝ} (hε : |ε| = 1) (hs : 0 < scale r)
    (he : ε * r 2 = |r 2|) (i : Fin 3) :
    coords (normalisedSquare r hε hs) i = ε * r i / scale r := by
  have hx : x (normalisedSquare r hε hs) = ε * r 0 / scale r := by
    unfold x normalisedSquare
    dsimp
    ring
  have hy : y (normalisedSquare r hε hs) = ε * r 1 / scale r := by
    unfold y normalisedSquare
    dsimp
    ring
  fin_cases i
  · exact hx
  · exact hy
  · change 1/2 - max |x _| |y _| = ε * r 2 / scale r
    rw [hx, hy, abs_div, abs_div, abs_mul, abs_mul, hε, one_mul, one_mul,
      abs_of_pos hs, he]
    have hmax : max (|r 0| / scale r) (|r 1| / scale r) =
        max |r 0| |r 1| / scale r := by
      simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (inv_nonneg.mpr hs.le)]
    rw [hmax, sub_eq_iff_eq_add, ← add_div, eq_div_iff hs.ne']
    unfold scale
    ring

private theorem affine_scale_pos (k : Fin 3) (w : ℂ) : 0 < scale (affineCoords k w) :=
  scale_pos (k := k) (by simp [affineCoords])

private def chartLift (k : Fin 3) {ε : ℝ} (hε : |ε| = 1) (w : ℂ) : Square :=
  normalisedSquare (affineCoords k w) hε (affine_scale_pos k w)

private theorem chartLift_continuous (k : Fin 3) {ε : ℝ} (hε : |ε| = 1) :
    Continuous (chartLift k hε) := by
  have hs : Continuous (fun w => scale (affineCoords k w)) := by
    unfold scale
    exact continuous_const.mul (((affineCoords_continuous k 0).abs.max
      (affineCoords_continuous k 1).abs).add (affineCoords_continuous k 2).abs)
  refine Continuous.prodMk ?_ ?_ <;> apply Continuous.subtype_mk
  all_goals
    exact ((continuous_const.mul (affineCoords_continuous k _)).div hs
      (fun w => (affine_scale_pos k w).ne')).add continuous_const

private def chartInverse (k : Fin 3) (w : ℂ) : SurfaceKind.projective.Space :=
  if 0 ≤ affineCoords k w 2 then projectivePoint (chartLift k abs_one w)
  else projectivePoint (chartLift k (abs_neg (1 : ℝ) |>.trans abs_one) w)

private theorem chartInverse_continuous (k : Fin 3) : Continuous (chartInverse k) := by
  unfold chartInverse
  refine continuous_if_le continuous_const (affineCoords_continuous k 2)
    (continuous_projectivePoint.comp (chartLift_continuous _ _)).continuousOn
    (continuous_projectivePoint.comp (chartLift_continuous _ _)).continuousOn ?_
  intro w hw
  apply projective_of_proportional (a := -1) (by norm_num)
  intro i
  have hr (ε : ℝ) : ε * affineCoords k w 2 = |affineCoords k w 2| := by rw [← hw]; simp
  unfold chartLift
  rw [coords_normalised _ _ _ (hr _), coords_normalised _ _ _ (hr _)]
  ring

private theorem chartInverse_spec (k : Fin 3) (w : ℂ) :
    chartInverse k w ∈ domain k ∧ chart k (chartInverse k w) = w := by
  have h (ε : ℝ) (hε : |ε| = 1) (he : ε * affineCoords k w 2 = |affineCoords k w 2|) :
      projectivePoint (chartLift k hε w) ∈ domain k ∧
      chart k (projectivePoint (chartLift k hε w)) = w := by
    have hε₀ : ε ≠ 0 := by rintro rfl; simp at hε
    have hcoord (i : Fin 3) : coords (chartLift k hε w) i =
        ε * affineCoords k w i / scale (affineCoords k w) :=
      coords_normalised (affineCoords k w) hε (affine_scale_pos k w) he i
    have hs := (affine_scale_pos k w).ne'
    refine ⟨⟨_, ?_, rfl⟩, ?_⟩
    · change coords (chartLift k hε w) k ≠ 0
      rw [hcoord]
      simpa [affineCoords, hs] using hε₀
    · change ratios k (chartLift k hε w) = w
      apply Complex.ext <;> change coords (chartLift k hε w) _ / coords (chartLift k hε w) k = _
      all_goals
        rw [hcoord, hcoord]
        simp [affineCoords, (cyclic_indices k).1, (cyclic_indices k).2.1, (cyclic_indices k).2.2]
        field_simp
  unfold chartInverse
  split
  · rename_i hp
    exact h 1 abs_one (by simp [abs_of_nonneg hp])
  · rename_i hp
    exact h (-1) ((abs_neg (1 : ℝ)).trans abs_one) (by simp [abs_of_neg (lt_of_not_ge hp)])

/-- The affine ratios give a homeomorphism from each chart domain to the
complex plane, including charts that cross the identified boundary. -/
def chartHomeomorph (k : Fin 3) : domain k ≃ₜ ℂ where
  toFun p := chart k p.val
  invFun w := ⟨chartInverse k w, (chartInverse_spec k w).1⟩
  left_inv p := Subtype.ext
    (chart_injOn k (chartInverse_spec k (chart k p.val)).1 p.property (chartInverse_spec k _).2)
  right_inv w := (chartInverse_spec k w).2
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp (chart_continuousOn k)
  continuous_invFun := (chartInverse_continuous k).subtype_mk _

/-- The projective square quotient is a compact surface without boundary. -/
theorem projective_isClosedSurface : GraphMinor.Surface.IsClosedSurface
    SurfaceKind.projective.Space := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro p
  have hp : ∃ k, p ∈ domain k := by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep p
    by_cases hx : q.1.val = 1/2
    · by_cases hy : q.2.val = 1/2
      · refine ⟨2, interior_domain q ?_⟩
        rintro (h | h) <;> rcases h with h | h
        · rw [h] at hx; norm_num at hx
        · rw [h] at hx; norm_num at hx
        · rw [h] at hy; norm_num at hy
        · rw [h] at hy; norm_num at hy
      · exact ⟨1, y_domain q hy⟩
    · exact ⟨0, x_domain q hx⟩
  obtain ⟨k, hk⟩ := hp
  let B := Metric.ball (chart k p) 1
  let U := domain k ∩ chart k ⁻¹' B
  let f := chartHomeomorph k
  have hB : IsOpen (f ⁻¹' B) := Metric.isOpen_ball.preimage f.continuous
  have hImage : Subtype.val '' (f ⁻¹' B) = U := by
    ext q
    exact ⟨fun ⟨v, hv, hq⟩ => hq ▸ ⟨v.property, hv⟩, fun h => ⟨⟨q,h.1⟩,h.2,rfl⟩⟩
  have hU : IsOpen U := hImage ▸ (domain_open k).isOpenEmbedding_subtypeVal.isOpenMap _ hB
  let i : (f ⁻¹' B) ≃ₜ U :=
    ((domain_open k).isOpenEmbedding_subtypeVal.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr hImage)
  let e : U ≃ₜ B := i.symm.trans (f.subtype (fun _ => Iff.rfl))
  obtain ⟨b⟩ := GraphMinor.Surface.exists_homeomorph_ball (chart k p) one_pos
  exact ⟨U, hU, ⟨hk, Metric.mem_ball_self one_pos⟩, ⟨e.trans b⟩⟩

end

end Paper2.Surfaces.ProjectiveCharts
