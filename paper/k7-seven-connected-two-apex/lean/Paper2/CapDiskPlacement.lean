module

public import Paper2.CapDiscCleanup
public import Paper2.CylinderRegistration

/-! Boundary-preserving placement of a rural cap on either side of a circle. -/

@[expose] public section

namespace Paper2.CapDiscCleanup

open GraphMinor SimpleGraph Set Topology Metric CylinderAngle
open scoped ComplexConjugate

variable {V : Type} {G : SimpleGraph V} {t : ℕ}

private noncomputable def move (w z : ℂ) : ℂ := z + ((1 - ‖z‖ : ℝ) : ℂ) * w

private theorem move_continuous (w : ℂ) : Continuous (move w) := by
  unfold move
  fun_prop

private theorem move_disc {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ disc) :
    move w z ∈ disc := by
  change ‖z‖ ≤ 1 at hz
  change ‖move w z‖ ≤ 1
  have h := norm_add_le z (((1 - ‖z‖ : ℝ) : ℂ) * w)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hz)] at h
  exact h.trans (by nlinarith)

private theorem move_injective {w : ℂ} (hw : ‖w‖ < 1) : Function.Injective (move w) := by
  intro x y he
  have h : x - y = ((‖x‖ - ‖y‖ : ℝ) : ℂ) * w := by
    unfold move at he
    push_cast at he ⊢
    linear_combination he
  have hk := congrArg norm h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hk
  have hl := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) (norm_nonneg w)
  have hm : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hm)

private theorem move_surjective_disc {w : ℂ} (y : disc) :
    ∃ z : disc, move w z.val = y.val := by
  by_cases he : y.val = w
  · exact ⟨⟨0, by norm_num [disc]⟩, by simp [move, he]⟩
  let u := y.val - w
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let s := 1 + (1 + ‖w‖) / ‖u‖
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  let f (a : ℝ) := ‖w + (a : ℂ) * u‖
  have hf : Continuous f := by unfold f; fun_prop
  have hy : f 1 ≤ 1 := by
    have heq : w + (1 : ℂ) * u = y.val := by simp [u]
    have hy' : ‖y.val‖ ≤ 1 := y.property
    simpa only [f, Complex.ofReal_one, heq] using hy'
  have hfar : 1 ≤ f s := by
    have hsz : 0 ≤ s := zero_le_one.trans hs
    have h : s * ‖u‖ ≤ f s + ‖w‖ := by
      have hn := norm_sub_le (w + (s : ℂ) * u) w
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsz] at hn
      exact hn
    have hcalc : s * ‖u‖ = ‖u‖ + 1 + ‖w‖ := by
      dsimp [s]
      field_simp
      ring
    linarith
  obtain ⟨a, ha, haone⟩ := intermediate_value_Icc hs hf.continuousOn
    (show (1 : ℝ) ∈ Icc (f 1) (f s) from ⟨hy, hfar⟩)
  let b := w + (a : ℂ) * u
  have hb : ‖b‖ = 1 := haone
  have haPos : 0 < a := zero_lt_one.trans_le ha.1
  let z := ((a⁻¹ : ℝ) : ℂ) * b
  have hnorm : ‖z‖ = a⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr haPos.le), hb, mul_one]
  have hz : z ∈ disc := by
    change ‖z‖ ≤ 1
    rw [hnorm]
    exact (inv_le_one₀ haPos).2 ha.1
  refine ⟨⟨z, hz⟩, ?_⟩
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast haPos.ne'
  rw [move, hnorm]
  dsimp [z, b]
  push_cast
  field_simp
  unfold u
  ring

private theorem exists_disc_homeomorph {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ H : disc ≃ₜ disc, (H ⟨0, by norm_num [disc]⟩).val = w ∧
      ∀ z : disc, ‖z.val‖ = 1 → (H z).val = z.val := by
  let f : disc → disc := fun z => ⟨move w z.val, move_disc hw z.property⟩
  have hc : Continuous f := ((move_continuous w).comp continuous_subtype_val).subtype_mk _
  have hin : Function.Injective f := fun x y h => Subtype.ext (move_injective hw (congrArg Subtype.val h))
  have hsu : Function.Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := move_surjective_disc (w := w) y
    exact ⟨z, Subtype.ext hz⟩
  have hcompact : IsCompact disc := by
    have he : disc = closedBall (0 : ℂ) 1 := by ext z; simp [disc, dist_zero_right]
    rw [he]
    exact isCompact_closedBall _ _
  let := isCompact_iff_compactSpace.mp hcompact
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hin, hsu⟩) hc
  refine ⟨H, ?_, ?_⟩
  · change move w 0 = w
    simp [move]
  · intro z hz
    change move w z.val = z.val
    simp [move, hz]

private theorem embedding_isClosed (E : HP25.PlaneEmbedding G univ) : IsClosed E.U := by
  refine IsCompact.isClosed ((E.finite.image _).isCompact.union ?_)
  refine E.finite.isCompact_biUnion fun u hu => E.finite.isCompact_biUnion fun v hv => ?_
  by_cases h : G.Adj u v
  · simp only [h, iUnion_true]
    obtain ⟨e, -, -⟩ := E.isLine u hu v hv h
    have heq : (fun z => (e z).val) '' univ = E.line u v := by
      ext z
      constructor
      · rintro ⟨w, -, rfl⟩
        exact (e w).property
      · intro hz
        obtain ⟨w, he⟩ := e.surjective ⟨z, hz⟩
        exact ⟨w, mem_univ _, congrArg Subtype.val he⟩
    rw [← heq]
    exact isCompact_univ.image (continuous_subtype_val.comp e.continuous)
  · simp [h]

private theorem circle_infinite : circle.Infinite := by
  have inj : Set.InjOn (polar 1) (Ioo 0 turn) := by
    intro a ha b hb h
    obtain ⟨n, hn⟩ := (polar_angles (r := 1) one_pos).mp h
    have hnz : n = 0 := by
      by_contra he
      have hn' : n ≤ -1 ∨ 1 ≤ n := by omega
      rcases hn' with hL | hR
      · have h := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ -1 by exact_mod_cast hL) turn_pos.le
        linarith [ha.1, hb.2]
      · have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by exact_mod_cast hR) turn_pos.le
        linarith [ha.2, hb.1]
    simpa [hnz] using hn
  have hsub : polar 1 '' Ioo 0 turn ⊆ circle := by
    rintro _ ⟨a, -, rfl⟩
    exact polar_norm zero_le_one a
  exact ((Set.Ioo_infinite turn_pos).image inj).mono hsub

private theorem exists_off_drawing {E : HP25.PlaneEmbedding G univ} (p : Fin t → ℂ)
    (hrim : E.U ∩ circle = range p) : ∃ z : ℂ, ‖z‖ < 1 ∧ z ∉ E.U := by
  have hnon : ¬ circle ⊆ range p := fun h => circle_infinite ((Set.finite_range p).subset h)
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp hnon
  have hyU : y ∈ E.Uᶜ := by
    intro h
    exact hy' (hrim ▸ And.intro h hy)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (embedding_isClosed E).isOpen_compl y hyU
  let δ := min (ε / 2) (1 / 2)
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  let z := ((1 - δ : ℝ) : ℂ) * y
  have hn : ‖z‖ = 1 - δ := by
    change ‖y‖ = 1 at hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hy, mul_one]
  have hz : z ∈ ball y ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖(((1 - δ : ℝ) : ℂ) * y - y)‖ < ε
    have he : ((1 - δ : ℝ) : ℂ) * y - y = ((-δ : ℝ) : ℂ) * y := by push_cast; ring
    change ‖y‖ = 1 at hy
    rw [he, norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hd.le, hy, mul_one]
    linarith
  exact ⟨z, by linarith, hball hz⟩

private theorem fixed_by_radial_inversion {x : ℂ} (hx : ‖x‖ = 1) : (conj x)⁻¹ = x := by
  rw [Complex.inv_def, Complex.conj_conj, Complex.normSq_eq_norm_sq, Complex.norm_conj, hx]
  norm_num

/-- The outer cap can be drawn outside the unit circle, retaining the
coordinates of all rim vertices and no other circle incidences. -/
theorem rural_outer_exact_boundary (C : DiscSociety G t) (hC : C.Rural) :
    ∃ E : HP25.PlaneEmbedding G univ, E.U ⊆ {z : ℂ | 1 ≤ ‖z‖} ∧
      ClockwiseCircleOrder 1 (E.pt ∘ C.boundary) ∧
      E.U ∩ circle = range (E.pt ∘ C.boundary) := by
  classical
  obtain ⟨E, hE, order, hrim⟩ := rural_exact_boundary C hC
  obtain ⟨w, hw, hwE⟩ := exists_off_drawing _ hrim
  obtain ⟨H, hzero, fix⟩ := exists_disc_homeomorph hw
  let pull (x : E.U) : disc := H.symm ⟨x.val, hE x.property⟩
  have hPull : Continuous pull := H.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have pull_ne (x : E.U) : (pull x).val ≠ 0 := by
    intro hx
    have he : pull x = ⟨0, by norm_num [disc]⟩ := Subtype.ext hx
    have hg := congrArg (fun y : disc => (H y).val) he
    change (H (H.symm ⟨x.val, hE x.property⟩)).val = _ at hg
    rw [H.apply_symm_apply, hzero] at hg
    exact hwE (hg ▸ x.property)
  let f (z : ℂ) : ℂ := if h : z ∈ disc then (conj (H.symm ⟨z, h⟩).val)⁻¹ else 0
  have hfEval (x : E.U) : f x.val = (conj (pull x).val)⁻¹ :=
    dite_eq_left (hE x.property)
  have hnorm (x : E.U) : ‖f x.val‖ = ‖(pull x).val‖⁻¹ := by
    rw [hfEval, norm_inv, Complex.norm_conj]
  have hcont : ContinuousOn f E.U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : E.U.domRestrict f = fun x => (conj (pull x).val)⁻¹ := funext hfEval
    rw [heq]
    exact (Complex.continuous_conj.comp (continuous_subtype_val.comp hPull)).inv₀
      (fun x h => pull_ne x (Complex.isometry_conj.injective (h.trans (map_zero (starRingEnd ℂ)).symm)))
  have hinj : InjOn f E.U := by
    intro x hx y hy he
    have e := inv_injective ((hfEval ⟨x, hx⟩).symm.trans (he.trans (hfEval ⟨y, hy⟩)))
    have e' := H.symm.injective (Subtype.ext (Complex.isometry_conj.injective e))
    exact congrArg Subtype.val e'
  have fixed (x : E.U) (hx : ‖x.val‖ = 1) : f x.val = x.val := by
    have he : H.symm ⟨x.val, hE x.property⟩ = ⟨x.val, hE x.property⟩ :=
      H.symm_apply_eq.mpr (Subtype.ext (fix _ hx).symm)
    rw [hfEval]
    change (conj (H.symm ⟨x.val, hE x.property⟩).val)⁻¹ = x.val
    rw [he]
    exact fixed_by_radial_inversion hx
  have exact_circle (x : E.U) (h : ‖f x.val‖ = 1) : ‖x.val‖ = 1 := by
    rw [hnorm] at h
    have hn : ‖(pull x).val‖ = 1 := inv_eq_one.mp h
    have he := fix (pull x) hn
    change (H (H.symm ⟨x.val, hE x.property⟩)).val = _ at he
    rw [H.apply_symm_apply] at he
    rw [he, hn]
  let F := AnnulusCleanup.mapEmbedding E hcont hinj Set.Subset.rfl
  have hF : F.U = f '' E.U := AnnulusCleanup.mapEmbedding_U _ _ _ _
  have hpts : F.pt ∘ C.boundary = E.pt ∘ C.boundary := by
    funext i
    exact fixed ⟨_, Or.inl ⟨C.boundary i, mem_univ _, rfl⟩⟩
      (SectionRailBoundary.norm_of_clockwise order zero_le_one i)
  refine ⟨F, ?_, hpts.symm ▸ order, ?_⟩
  · rw [hF]
    rintro _ ⟨x, hx, rfl⟩
    have hp : 0 < ‖(pull ⟨x, hx⟩).val‖ := norm_pos_iff.mpr (pull_ne ⟨x, hx⟩)
    change 1 ≤ ‖f (⟨x, hx⟩ : E.U).val‖
    rw [hnorm]
    exact (one_le_inv₀ hp).2 (pull ⟨x, hx⟩).property
  · rw [hF, hpts]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hnorm⟩
      have hy1 := exact_circle ⟨y, hy⟩ hnorm
      rw [fixed ⟨y, hy⟩ hy1, ← hrim]
      exact ⟨hy, hy1⟩
    · rintro ⟨i, rfl⟩
      let x : E.U := ⟨E.pt (C.boundary i), Or.inl ⟨C.boundary i, mem_univ _, rfl⟩⟩
      have hx := SectionRailBoundary.norm_of_clockwise order zero_le_one i
      exact ⟨⟨x.val, x.property, fixed x hx⟩, hx⟩

private theorem circle_registration {p q : Fin t → ℂ} (ht : 0 < t)
    (hp : ClockwiseCircleOrder 1 p) (hq : ClockwiseCircleOrder 1 q) :
    ∃ f : circle → ℂ, Continuous f ∧ Function.Injective f ∧
      (∀ z, ‖f z‖ = 1) ∧ ∀ i (h : p i ∈ circle), f ⟨p i, h⟩ = q i := by
  have scale {p : Fin t → ℂ} (hp : ClockwiseCircleOrder 1 p) :
      ClockwiseCircleOrder 2 (fun i => 2 * p i) := by
    obtain ⟨θ, hθ, hspan, he⟩ := hp
    refine ⟨θ, hθ, hspan, fun i => ?_⟩
    change (2 : ℂ) * p i = _
    rw [he i]
    norm_num
  obtain ⟨Hp, hpNorm, hpPos, -⟩ := Chart.homeomorph_prescribes_portals ht hp (scale hp)
  obtain ⟨Hq, hqNorm, hqPos, -⟩ := Chart.homeomorph_prescribes_portals ht hq (scale hq)
  let incl (z : circle) : AnnulusCleanup.band := ⟨z.val, by
    have hz : ‖z.val‖ = 1 := z.property
    exact ⟨hz.ge, hz.le.trans (by norm_num)⟩⟩
  let f (z : circle) := (Hq.symm (Hp (incl z))).val
  refine ⟨f, continuous_subtype_val.comp (Hq.symm.continuous.comp
    (Hp.continuous.comp (continuous_subtype_val.subtype_mk _))), ?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (congrArg (fun (z : AnnulusCleanup.band) => z.val)
      (Hp.injective (Hq.symm.injective (Subtype.ext h))))
  · intro z
    have h := hqNorm (Hq.symm (Hp (incl z)))
    rw [Hq.apply_symm_apply] at h
    exact h.symm.trans ((hpNorm (incl z)).trans z.property)
  · intro i hi
    have hq' : q i ∈ circle := SectionRailBoundary.norm_of_clockwise hq zero_le_one i
    have e : Hp (incl ⟨p i, hi⟩) = Hq (incl ⟨q i, hq'⟩) :=
      Subtype.ext ((hpPos i _).trans (hqPos i _).symm)
    change (Hq.symm (Hp (incl ⟨p i, hi⟩))).val = _
    rw [e, Hq.symm_apply_apply]

private noncomputable def radial (f : circle → ℂ) (z : ℂ) : ℂ :=
  if h : z = 0 then 0 else (‖z‖ : ℂ) * f ⟨AnnulusCleanup.direction z, AnnulusCleanup.direction_norm h⟩

private theorem norm_radial {f : circle → ℂ} (hn : ∀ z, ‖f z‖ = 1) (z : ℂ) :
    ‖radial f z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [radial, hz]
  · rw [radial, dite_eq_right hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), hn, mul_one]

private theorem radial_continuous {f : circle → ℂ} (hf : Continuous f) (hn : ∀ z, ‖f z‖ = 1) :
    Continuous (radial f) := by
  have hcont : ContinuousOn (radial f) ({0}ᶜ : Set ℂ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let d (z : ↥(({0} : Set ℂ)ᶜ)) : circle := ⟨AnnulusCleanup.direction z.val,
      AnnulusCleanup.direction_norm (fun he => z.property (Set.mem_singleton_iff.mpr he))⟩
    have hNorm : Continuous fun z : ↥(({0} : Set ℂ)ᶜ) => (‖z.val‖ : ℂ) := by fun_prop
    have hD : Continuous d := by
      apply Continuous.subtype_mk _ _
      exact (hNorm.inv₀ (fun x h => x.property (Set.mem_singleton_iff.mpr
        (norm_eq_zero.mp (by exact_mod_cast h))))).mul continuous_subtype_val
    have eq : ({0}ᶜ : Set ℂ).domRestrict (radial f) = fun z => (‖z.val‖ : ℂ) * f (d z) := by
      funext z
      exact dite_eq_right (fun he => z.property (Set.mem_singleton_iff.mpr he))
    rw [eq]
    exact hNorm.mul (hf.comp hD)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [show radial f 0 = 0 by simp [radial], dist_zero_right, norm_radial hn]
    simpa only [dist_zero_right] using hx
  · have hz' : z ∈ ({0}ᶜ : Set ℂ) := fun h => hz (Set.mem_singleton_iff.mp h)
    exact (hcont z hz').continuousAt (isOpen_compl_singleton.mem_nhds hz')

private theorem radial_injective {f : circle → ℂ} (hf : Function.Injective f)
    (hn : ∀ z, ‖f z‖ = 1) : Function.Injective (radial f) := by
  intro x y he
  have eq := (norm_radial hn x).symm.trans ((congrArg norm he).trans (norm_radial hn y))
  by_cases hx : x = 0
  · rw [hx, norm_zero] at eq
    exact hx.trans (norm_eq_zero.mp eq.symm).symm
  · have hy : y ≠ 0 := norm_ne_zero_iff.mp (eq ▸ norm_ne_zero_iff.mpr hx)
    rw [radial, dite_eq_right hx, radial, dite_eq_right hy, eq] at he
    have hn : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
    have hd : AnnulusCleanup.direction x = AnnulusCleanup.direction y :=
      congrArg Subtype.val (hf (mul_left_cancel₀ hn he))
    rw [← AnnulusCleanup.norm_mul_direction hx, ← AnnulusCleanup.norm_mul_direction hy, eq, hd]

/-- Radial registration matches an ordered unit rim to a prescribed
positive-radius rim, while scaling all distances from the centre by
the same factor. -/
theorem radial_registration {p q : Fin t → ℂ} {c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hp : ClockwiseCircleOrder 1 p) (hq : ClockwiseCircleOrder c q) :
    ∃ f : ℂ → ℂ, Continuous f ∧ Function.Injective f ∧ (∀ z, ‖f z‖ = c * ‖z‖) ∧
      ∀ i, f (p i) = q i := by
  let z (i : Fin t) := AnnulusCleanup.direction (q i)
  have hqNorm := SectionRailBoundary.norm_of_clockwise hq hc.le
  have hzOrder : ClockwiseCircleOrder 1 z := by
    obtain ⟨θ, hθ, hspan, he⟩ := hq
    refine ⟨θ, hθ, hspan, ?_⟩
    intro i
    unfold z AnnulusCleanup.direction
    rw [hqNorm i, he i]
    have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [hn]
  obtain ⟨F, hF, hinj, hnorm, hmatch⟩ := circle_registration ht hp hzOrder
  let f (u : ℂ) := (c : ℂ) * radial F u
  have hne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  refine ⟨f, continuous_const.mul (radial_continuous hF hnorm),
    fun a b h => radial_injective hinj hnorm (mul_left_cancel₀ hne h), ?_, ?_⟩
  · intro u
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_radial hnorm]
  · intro i
    have hpi := SectionRailBoundary.norm_of_clockwise hp zero_le_one i
    have hpn : p i ≠ 0 := by intro h; simp [h] at hpi
    have hpdir : AnnulusCleanup.direction (p i) = p i := by simp [AnnulusCleanup.direction, hpi]
    have hqne : q i ≠ 0 := norm_ne_zero_iff.mp ((hqNorm i) ▸ hc.ne')
    have hC : (⟨AnnulusCleanup.direction (p i), AnnulusCleanup.direction_norm hpn⟩ : circle) =
        ⟨p i, hpi⟩ := Subtype.ext hpdir
    change (c : ℂ) * radial F (p i) = q i
    rw [radial, dite_eq_right hpn, hC, hmatch i hpi, hpi, Complex.ofReal_one, one_mul]
    exact (hqNorm i).symm ▸ AnnulusCleanup.norm_mul_direction hqne

/-- Place a rural drawing on either specified side of a circle, at its
prescribed clockwise rim points. -/
theorem place (C : DiscSociety G t) (hC : C.Rural) (outer : Bool)
    {q : Fin t → ℂ} {r : ℝ} (ht : 0 < t) (hr : 0 < r) (hq : ClockwiseCircleOrder r q) :
    ∃ F : HP25.PlaneEmbedding G univ, F.pt ∘ C.boundary = q ∧
      F.U ⊆ {x | if outer then r ≤ ‖x‖ else ‖x‖ ≤ r} ∧
      F.U ∩ {x | ‖x‖ = r} = range q := by
  have rural : ∃ E : HP25.PlaneEmbedding G univ,
      E.U ⊆ {x | if outer then 1 ≤ ‖x‖ else ‖x‖ ≤ 1} ∧
      ClockwiseCircleOrder 1 (E.pt ∘ C.boundary) ∧ E.U ∩ circle = range (E.pt ∘ C.boundary) := by
    cases outer
    · exact rural_exact_boundary C hC
    · exact rural_outer_exact_boundary C hC
  obtain ⟨E, hE, ho, hcircle⟩ := rural
  obtain ⟨f, hf, hinj, hnorm, hmatch⟩ := radial_registration ht hr ho hq
  let F := AnnulusCleanup.mapEmbedding E hf.continuousOn hinj.injOn Set.Subset.rfl
  have hImage : F.U = f '' E.U := AnnulusCleanup.mapEmbedding_U _ _ _ _
  refine ⟨F, funext hmatch, ?_, ?_⟩
  · rw [hImage]
    rintro _ ⟨x, hx, rfl⟩
    have hn := hE hx
    change (if outer then r ≤ ‖f x‖ else ‖f x‖ ≤ r)
    rw [hnorm]
    cases outer
    · exact (mul_le_mul_of_nonneg_left hn hr.le).trans_eq (mul_one r)
    · exact (mul_one r).symm.trans_le (mul_le_mul_of_nonneg_left hn hr.le)
  · rw [hImage]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hnorm'⟩
      change ‖f y‖ = r at hnorm'
      rw [hnorm] at hnorm'
      have hn : ‖y‖ = 1 := mul_left_cancel₀ hr.ne' (hnorm'.trans (mul_one r).symm)
      have h : y ∈ range (E.pt ∘ C.boundary) := hcircle ▸ And.intro hy hn
      obtain ⟨i, rfl⟩ := h
      exact ⟨i, (hmatch i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨E.pt (C.boundary i), Or.inl ⟨C.boundary i, mem_univ _, rfl⟩, hmatch i⟩,
        SectionRailBoundary.norm_of_clockwise hq hr.le i⟩

end Paper2.CapDiscCleanup
