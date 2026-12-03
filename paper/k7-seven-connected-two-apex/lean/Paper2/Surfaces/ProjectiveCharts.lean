module

public import Paper2.Surfaces.SquareQuotients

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

end

end Paper2.Surfaces.ProjectiveCharts
