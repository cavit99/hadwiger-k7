module

public import Paper2.ExtDT2014.TorusClique
import GraphMinor.Surface.NormalWord
import GraphMinor.Surface.ModelCriterion
import GraphMinor.Surface.DrawCarry
import GraphMinor.Surface.DiscGrow

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.Surface GraphMinor.GM17

namespace TorusModel

private def tilt (z : ℂ) : ℝ × ℝ := (z.re + z.im, z.im - z.re)

private noncomputable def untilt (w : ℝ × ℝ) : ℂ := ⟨(w.1 - w.2) / 2, (w.1 + w.2) / 2⟩

private theorem untilt_tilt (z : ℂ) : untilt (tilt z) = z := by
  apply Complex.ext <;> simp only [untilt, tilt] <;> ring

private theorem tilt_untilt (w : ℝ × ℝ) : tilt (untilt w) = w := by
  apply Prod.ext <;> simp only [untilt, tilt] <;> ring

private theorem tilt_smul (r : ℝ) (z : ℂ) : tilt (r • z) = r • tilt z := by
  apply Prod.ext <;> simp only [tilt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

private theorem tilt_ne_zero {z : ℂ} (hz : z ≠ 0) : tilt z ≠ 0 := by
  intro h
  exact hz (by rw [← untilt_tilt z, h]; simp [untilt, Complex.ext_iff])

private noncomputable def squarePoint (z : ℂ) : ℝ × ℝ :=
  (‖z‖ / ‖tilt z‖) • tilt z

private theorem norm_squarePoint (z : ℂ) : ‖squarePoint z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    simp [squarePoint]
  · rw [squarePoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (tilt_ne_zero hz))]

private theorem continuous_squarePoint : Continuous squarePoint := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, fun w hw => ?_⟩
    have hzero : squarePoint 0 = 0 := by
      rw [← norm_eq_zero, norm_squarePoint, norm_zero]
    rwa [hzero, dist_zero_right, norm_squarePoint, ← dist_zero_right]
  · have ht : Continuous tilt := by
      unfold tilt
      exact (Complex.continuous_re.add Complex.continuous_im).prodMk
        (Complex.continuous_im.sub Complex.continuous_re)
    exact (continuous_norm.continuousAt.div (ht.norm.continuousAt) (norm_ne_zero_iff.mpr
      (tilt_ne_zero hz))).smul ht.continuousAt

private theorem squarePoint_injective : Function.Injective squarePoint := by
  intro z w h
  have hn := congrArg norm h
  rw [norm_squarePoint, norm_squarePoint] at hn
  by_cases hz : z = 0
  · subst z
    exact ((norm_eq_zero.mp (hn.symm.trans norm_zero))).symm
  · have hw : w ≠ 0 := fun he => hz (norm_eq_zero.mp (by rw [hn, he, norm_zero]))
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let uz := ‖tilt z‖
    let uw := ‖tilt w‖
    have hzn' : uz ≠ 0 := norm_ne_zero_iff.mpr (tilt_ne_zero hz)
    have hwn' : uw ≠ 0 := norm_ne_zero_iff.mpr (tilt_ne_zero hw)
    have htilt : tilt z = (uz / uw) • tilt w := by
      have hh := congrArg (fun x : ℝ × ℝ => (uz / ‖z‖) • x) h
      change (uz / ‖z‖) • ((‖z‖ / uz) • tilt z) =
        (uz / ‖z‖) • ((‖w‖ / uw) • tilt w) at hh
      rw [smul_smul, smul_smul, ← hn,
        show uz / ‖z‖ * (‖z‖ / uz) = 1 by field_simp,
        show uz / ‖z‖ * (‖z‖ / uw) = uz / uw by field_simp, one_smul] at hh
      exact hh
    have hzw : z = (uz / uw) • w := by
      rw [← untilt_tilt z, htilt, ← tilt_smul, untilt_tilt]
    have hf := congrArg norm hzw
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp [uz, uw]; positivity),
      ← hn, eq_comm, mul_eq_right₀ hzn] at hf
    rwa [hf, one_smul] at hzw

private theorem squarePoint_surjective : Function.Surjective squarePoint := by
  intro w
  by_cases hw : w = 0
  · subst w
    exact ⟨0, by simp [squarePoint]⟩
  · let z₀ := untilt w
    have hz₀ : z₀ ≠ 0 := by
      intro h
      exact hw (by rw [← tilt_untilt w]; change tilt z₀ = _; rw [h]; simp [tilt])
    let r := ‖w‖ / ‖z₀‖
    have hr : 0 < r := div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hz₀)
    refine ⟨r • z₀, ?_⟩
    rw [squarePoint, tilt_smul, show tilt z₀ = w from tilt_untilt w,
      norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
    have hscalar : r * ‖z₀‖ / (r * ‖w‖) * r = 1 := by
      have hw' := norm_ne_zero_iff.mpr hw
      have hz' := norm_ne_zero_iff.mpr hz₀
      dsimp [r]
      field_simp
    rw [hscalar, one_smul]

private noncomputable def circleCoord (x : ℝ) : Circle :=
  Circle.exp (Real.pi * (x + 1))

private theorem circleCoord_eq {x y : ℝ} :
    circleCoord x = circleCoord y ↔ ∃ k : ℤ, x = y + 2 * k := by
  unfold circleCoord
  rw [Circle.exp_eq_exp]
  refine exists_congr (fun k => ⟨?_, ?_⟩)
  · intro h
    have hp := Real.pi_pos
    have he : Real.pi * (x - y - 2 * k) = 0 := by linarith only [h]
    rcases mul_eq_zero.mp he with h₀ | h₀
    · exact (hp.ne' h₀).elim
    · linarith
  · rintro rfl
    ring

private theorem circleCoord_cases {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (he : circleCoord x = circleCoord y) :
    x = y ∨ (x = 1 ∧ y = -1) ∨ (x = -1 ∧ y = 1) := by
  obtain ⟨k, hk⟩ := circleCoord_eq.mp he
  have h₁ : (-1 : ℤ) ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith [hx.1, hy.2])
  have h₂ : k ≤ (1 : ℤ) := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith [hx.2, hy.1])
  have h : k = 0 ∨ k = 1 ∨ k = -1 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (Or.inl ⟨by norm_num at hk; linarith [hx.2, hy.1],
      by norm_num at hk; linarith [hx.2, hy.1]⟩)
  · exact Or.inr (Or.inr ⟨by norm_num at hk; linarith [hx.1, hy.2],
      by norm_num at hk; linarith [hx.1, hy.2]⟩)

private theorem circleCoord_surj (w : Circle) : ∃ x ∈ Icc (-1 : ℝ) 1, circleCoord x = w := by
  obtain ⟨t, ht, he⟩ := exists_circle_angle 1 w
  have hp := Real.pi_pos
  have he' : Real.pi * (t / Real.pi - 1 + 1) = t := by field_simp; ring
  refine ⟨t / Real.pi - 1, ⟨?_, ?_⟩, ?_⟩
  · linarith [div_nonneg ht.1 hp.le]
  · have := (div_le_iff₀ hp).mpr ht.2.le
    linarith
  · rw [circleCoord, he', he, one_mul]

private noncomputable def squareTorus (z : ℂ) : Circle × Circle :=
  (circleCoord (squarePoint z).1, circleCoord (squarePoint z).2)

private theorem continuous_squareTorus : Continuous squareTorus := by
  refine (Circle.exp.continuous.comp ?_).prodMk (Circle.exp.continuous.comp ?_)
  · exact continuous_const.mul (continuous_squarePoint.fst.add continuous_const)
  · exact continuous_const.mul (continuous_squarePoint.snd.add continuous_const)

private noncomputable def east (t : ℝ) : ℂ := sdPt 4 0 true t
private noncomputable def north (t : ℝ) : ℂ := sdPt 4 1 true t
private noncomputable def west (t : ℝ) : ℂ := sdPt 4 2 false t
private noncomputable def south (t : ℝ) : ℂ := sdPt 4 3 false t

private theorem east_eq (t : ℝ) : east t = cis' (Real.pi / 2 * t) := by
  unfold east sdPt per
  congr 1
  simp
  ring

private theorem north_eq (t : ℝ) : north t = cis' (Real.pi / 2 * (1 + t)) := by
  unfold north sdPt per
  congr 1
  simp
  ring

private theorem west_eq (t : ℝ) : west t = cis' (Real.pi / 2 * (3 - t)) := by
  unfold west sdPt per
  congr 1
  simp
  ring

private theorem south_eq (t : ℝ) : south t = cis' (Real.pi / 2 * (4 - t)) := by
  unfold south sdPt per
  congr 1
  simp
  ring

private theorem square_east {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (squarePoint (east t)).1 = 1 := by
  have hq : 0 ≤ Real.pi / 2 * t ∧ Real.pi / 2 * t ≤ Real.pi / 2 :=
    ⟨mul_nonneg (by positivity) ht.1, by nlinarith [Real.pi_pos, ht.2]⟩
  have hre : 0 ≤ (east t).re := by
    rw [east_eq, cis'_re]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hq.1, Real.pi_pos], hq.2⟩
  have him : 0 ≤ (east t).im := by
    rw [east_eq, cis'_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hq.1 (by linarith [hq.2, Real.pi_pos])
  have hn : ‖east t‖ = 1 := by rw [east_eq, norm_cis']
  have hd : ‖tilt (east t)‖ = (east t).re + (east t).im := by
    simp only [Prod.norm_def, tilt, Real.norm_eq_abs]
    rw [abs_of_nonneg (add_nonneg hre him), max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
  have hne : ‖tilt (east t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (tilt_ne_zero (fun h => by rw [h, norm_zero] at hn; norm_num at hn))
  change ‖east t‖ / ‖tilt (east t)‖ * ((east t).re + (east t).im) = 1
  calc
    _ = ‖east t‖ / ‖tilt (east t)‖ * ‖tilt (east t)‖ :=
      congrArg (fun d : ℝ => ‖east t‖ / ‖tilt (east t)‖ * d) hd.symm
    _ = 1 := (div_mul_cancel₀ _ hne).trans hn

private theorem square_north {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (squarePoint (north t)).2 = 1 := by
  have hq : Real.pi / 2 ≤ Real.pi / 2 * (1 + t) ∧ Real.pi / 2 * (1 + t) ≤ Real.pi :=
    ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
  have hangle : Real.pi / 2 * (1 + t) = Real.pi -
      (Real.pi - Real.pi / 2 * (1 + t)) := by ring
  have haux : Real.pi - Real.pi / 2 * (1 + t) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hq.2, Real.pi_pos], by linarith [hq.1]⟩
  have hneg : (north t).re ≤ 0 := by
    rw [north_eq, cis'_re, hangle, Real.cos_pi_sub]
    exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc haux)
  have him : 0 ≤ (north t).im := by
    rw [north_eq, cis'_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hq.1, Real.pi_pos]) hq.2
  have hn : ‖north t‖ = 1 := by rw [north_eq, norm_cis']
  have hd : ‖tilt (north t)‖ = (north t).im - (north t).re := by
    simp only [Prod.norm_def, tilt, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr (hneg.trans him)),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
  have hne : ‖tilt (north t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (tilt_ne_zero (fun h => by rw [h, norm_zero] at hn; norm_num at hn))
  change ‖north t‖ / ‖tilt (north t)‖ * ((north t).im - (north t).re) = 1
  calc
    _ = ‖north t‖ / ‖tilt (north t)‖ * ‖tilt (north t)‖ :=
      congrArg (fun d : ℝ => ‖north t‖ / ‖tilt (north t)‖ * d) hd.symm
    _ = 1 := (div_mul_cancel₀ _ hne).trans hn

private theorem west_coordinates (t : ℝ) :
    (west t).re = -(east t).im ∧ (west t).im = -(east t).re := by
  rw [west_eq, east_eq, show Real.pi / 2 * (3 - t) =
    (Real.pi / 2 - Real.pi / 2 * t) + Real.pi by ring]
  rw [cis'_re, cis'_im, cis'_re, cis'_im, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  exact ⟨rfl, rfl⟩

private theorem south_coordinates (t : ℝ) :
    (south t).re = (north t).im ∧ (south t).im = (north t).re := by
  have he : Real.pi / 2 * (4 - t) = (Real.pi / 2 - Real.pi / 2 * (1 + t)) + 2 * Real.pi := by ring
  rw [south_eq, north_eq, he, cis'_period, cis'_re, cis'_im, cis'_re, cis'_im,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  exact ⟨rfl, rfl⟩

private theorem square_west (t : ℝ) :
    squarePoint (west t) = (-(squarePoint (east t)).1, (squarePoint (east t)).2) := by
  have ⟨hx, hy⟩ := west_coordinates t
  have hn : ‖west t‖ = ‖east t‖ := by rw [west_eq, east_eq, norm_cis', norm_cis']
  have ht₁ : (tilt (west t)).1 = -(tilt (east t)).1 := by dsimp [tilt]; rw [hx, hy]; ring
  have ht₂ : (tilt (west t)).2 = (tilt (east t)).2 := by dsimp [tilt]; rw [hx, hy]; ring
  have htn : ‖tilt (west t)‖ = ‖tilt (east t)‖ := by
    simp only [Prod.norm_def, Real.norm_eq_abs, ht₁, ht₂, abs_neg]
  apply Prod.ext <;> simp only [squarePoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ht₁, ht₂, hn, htn, mul_neg]

private theorem square_south (t : ℝ) :
    squarePoint (south t) = ((squarePoint (north t)).1, -(squarePoint (north t)).2) := by
  have ⟨hx, hy⟩ := south_coordinates t
  have hn : ‖south t‖ = ‖north t‖ := by rw [south_eq, north_eq, norm_cis', norm_cis']
  have ht₁ : (tilt (south t)).1 = (tilt (north t)).1 := by dsimp [tilt]; rw [hx, hy]; ring
  have ht₂ : (tilt (south t)).2 = -(tilt (north t)).2 := by dsimp [tilt]; rw [hx, hy]; ring
  have htn : ‖tilt (south t)‖ = ‖tilt (north t)‖ := by
    simp only [Prod.norm_def, Real.norm_eq_abs, ht₁, ht₂, abs_neg]
  apply Prod.ext <;> simp only [squarePoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ht₁, ht₂, hn, htn, mul_neg]

private theorem square_east_covers {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, squarePoint (east t) = (1, y) := by
  have hc : Continuous (fun t => (squarePoint (east t)).2) := by
    have h : Continuous east := by
      simp only [funext east_eq]
      exact continuous_cis'.comp (by fun_prop)
    exact continuous_squarePoint.snd.comp h
  have h₀ : (squarePoint (east 0)).2 = -1 := by
    simp [east_eq, squarePoint, tilt, cis', Prod.norm_def]
  have h₁ : (squarePoint (east 1)).2 = 1 := by
    simp [east_eq, squarePoint, tilt, norm_cis', cis'_re, cis'_im, Prod.norm_def]
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show y ∈ Icc ((squarePoint (east 0)).2) ((squarePoint (east 1)).2) by rwa [h₀, h₁])
  exact ⟨t, ht, Prod.ext (square_east ht) hty⟩

private theorem square_north_covers {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, squarePoint (north t) = (x, 1) := by
  have hc : Continuous (fun t => (squarePoint (north t)).1) := by
    have h : Continuous north := by
      simp only [funext north_eq]
      exact continuous_cis'.comp (by fun_prop)
    exact continuous_squarePoint.fst.comp h
  have h₀ : (squarePoint (north 0)).1 = 1 := by
    simp [north_eq, squarePoint, tilt, norm_cis', cis'_re, cis'_im, Prod.norm_def]
  have h₁ : (squarePoint (north 1)).1 = -1 := by
    have he : Real.pi / 2 * (1 + 1) = Real.pi := by ring
    simp [north_eq, he, squarePoint, tilt, norm_cis', cis'_re, cis'_im, Prod.norm_def]
  obtain ⟨t, ht, htx⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show x ∈ Icc ((squarePoint (north 1)).1) ((squarePoint (north 0)).1) by rwa [h₀, h₁])
  exact ⟨t, ht, Prod.ext htx (square_north ht)⟩

private def torusWord : List Letter := [(0, true), (1, true), (0, false), (1, false)]

private abbrev torusWords := sW torusWord

private theorem torusWord_ew : WEq.{0} torusWord (ew 1 0 0) := by
  have hfold := WEq.fold.{0} (2, true) (u := torusWord)
    (by decide) (by simp [NoLab, torusWord])
  have hrot := WEq.rot.{0} [(2, true), (2, false)] torusWord
  exact hfold.trans hrot

private theorem torusDsk (p : ℕ × ℂ) :
    p ∈ Dsk torusWords ↔ p.1 = 0 ∧ ‖p.2‖ ≤ 1 := by
  classical
  by_cases h : p.1 = 0
  · simp [Dsk, torusWords, sW, h, torusWord]
  · simp [Dsk, torusWords, sW, h, nW]

private theorem squareTorus_east_west {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    squareTorus (east t) = squareTorus (west t) := by
  unfold squareTorus
  rw [square_west, square_east ht]
  apply Prod.ext
  · exact circleCoord_eq.mpr ⟨1, by norm_num⟩
  · rfl

private theorem squareTorus_north_south {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    squareTorus (north t) = squareTorus (south t) := by
  unfold squareTorus
  rw [square_south, square_north ht]
  apply Prod.ext
  · rfl
  · exact circleCoord_eq.mpr ⟨1, by norm_num⟩

private theorem torusWord_pair {p q k : ℕ} {ε ε' : Bool}
    (hp : torusWord[p]? = some (k, ε)) (hq : torusWord[q]? = some (k, ε')) (hneq : p ≠ q) :
    (p = 0 ∧ q = 2 ∧ ε = true ∧ ε' = false) ∨
    (p = 1 ∧ q = 3 ∧ ε = true ∧ ε' = false) ∨
    (p = 2 ∧ q = 0 ∧ ε = false ∧ ε' = true) ∨
    (p = 3 ∧ q = 1 ∧ ε = false ∧ ε' = true) := by
  have hp' : p < 4 := (List.getElem?_eq_some_iff.mp hp).choose
  have hq' : q < 4 := (List.getElem?_eq_some_iff.mp hq).choose
  interval_cases p <;> interval_cases q <;> simp [torusWord] at hp hq hneq ⊢ <;> grind

private theorem squareTorus_stp {a b : ℕ × ℂ} (h : Stp torusWords a b) :
    squareTorus a.2 = squareTorus b.2 := by
  have hi := (torusDsk a).mp h.mem_Dsk.1
  have hj := (torusDsk b).mp h.mem_Dsk.2
  obtain ⟨i, j, p, q, k, ε, ε', t, hp, hq, hne, ht, rfl, rfl⟩ := h
  simp only at hi hj
  obtain rfl := hi.1
  obtain rfl := hj.1
  change torusWord[p]? = some (k, ε) at hp
  change torusWord[q]? = some (k, ε') at hq
  change squareTorus (sdPt 4 p ε t) = squareTorus (sdPt 4 q ε' t)
  have hneq : p ≠ q := fun hpq => hne (Prod.ext rfl hpq)
  rcases torusWord_pair hp hq hneq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact squareTorus_east_west ht
  · exact squareTorus_north_south ht
  · exact (squareTorus_east_west ht).symm
  · exact (squareTorus_north_south ht).symm

private theorem square_ball_coords {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (squarePoint z).1 ∈ Icc (-1 : ℝ) 1 ∧ (squarePoint z).2 ∈ Icc (-1 : ℝ) 1 := by
  rw [← norm_squarePoint z, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz
  exact ⟨abs_le.mp hz.1, abs_le.mp hz.2⟩

private theorem prel_east_west {a b : ℂ} (ha : ‖a‖ ≤ 1) (hx : (squarePoint a).1 = 1)
    (hb : squarePoint b = (-1, (squarePoint a).2)) : PRel torusWords (0, a) (0, b) := by
  obtain ⟨t, ht, he⟩ := square_east_covers (square_ball_coords ha).2
  have hleft : east t = a := squarePoint_injective (he.trans (Prod.ext hx.symm rfl))
  have hright : west t = b := squarePoint_injective (by rw [square_west, hleft, hx, hb])
  exact .rel _ _ ⟨0, 0, 0, 2, 0, true, false, t, rfl, rfl, by decide, ht,
    congrArg (fun z => ((0 : ℕ), z)) hleft.symm, congrArg (fun z => ((0 : ℕ), z)) hright.symm⟩

private theorem prel_north_south {a b : ℂ} (ha : ‖a‖ ≤ 1) (hy : (squarePoint a).2 = 1)
    (hb : squarePoint b = ((squarePoint a).1, -1)) : PRel torusWords (0, a) (0, b) := by
  obtain ⟨t, ht, he⟩ := square_north_covers (square_ball_coords ha).1
  have hleft : north t = a := squarePoint_injective (he.trans (Prod.ext rfl hy.symm))
  have hright : south t = b := squarePoint_injective (by rw [square_south, hleft, hy, hb])
  exact .rel _ _ ⟨0, 0, 1, 3, 1, true, false, t, rfl, rfl, by decide, ht,
    congrArg (fun z => ((0 : ℕ), z)) hleft.symm, congrArg (fun z => ((0 : ℕ), z)) hright.symm⟩

private theorem prel_change_x {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hx : circleCoord (squarePoint a).1 = circleCoord (squarePoint b).1)
    (hy : (squarePoint a).2 = (squarePoint b).2) : PRel torusWords (0, a) (0, b) := by
  rcases circleCoord_cases (square_ball_coords ha).1 (square_ball_coords hb).1 hx with he | h | h
  · obtain rfl := squarePoint_injective (Prod.ext he hy)
    exact .refl _
  · exact prel_east_west ha h.1 (Prod.ext h.2 hy.symm)
  · exact .symm _ _ (prel_east_west hb h.2 (Prod.ext h.1 hy))

private theorem prel_change_y {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hx : (squarePoint a).1 = (squarePoint b).1)
    (hy : circleCoord (squarePoint a).2 = circleCoord (squarePoint b).2) :
    PRel torusWords (0, a) (0, b) := by
  rcases circleCoord_cases (square_ball_coords ha).2 (square_ball_coords hb).2 hy with he | h | h
  · obtain rfl := squarePoint_injective (Prod.ext hx he)
    exact .refl _
  · exact prel_north_south ha h.1 (Prod.ext hx.symm h.2)
  · exact .symm _ _ (prel_north_south hb h.2 (Prod.ext hx h.1))

private theorem squareTorus_presents : Presents torusWords (squareTorus ∘ Prod.snd) := by
  refine ⟨(continuous_squareTorus.comp continuous_snd).continuousOn, ?_, ?_⟩
  · apply eq_univ_of_forall
    rintro ⟨u, v⟩
    obtain ⟨x, hx, hxu⟩ := circleCoord_surj u
    obtain ⟨y, hy, hyv⟩ := circleCoord_surj v
    obtain ⟨z, hz⟩ := squarePoint_surjective (x, y)
    have hz' : ‖z‖ ≤ 1 := by
      rw [← norm_squarePoint z, hz, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (abs_le.mpr hx) (abs_le.mpr hy)
    exact ⟨(0, z), (torusDsk _).mpr ⟨rfl, hz'⟩, by simp [squareTorus, hz, hxu, hyv]⟩
  · intro a ha b hb
    constructor
    · intro he
      obtain ⟨i, x⟩ := a
      obtain ⟨j, y⟩ := b
      obtain ⟨hxi, hx⟩ := (torusDsk (i, x)).mp ha
      obtain ⟨hyj, hy⟩ := (torusDsk (j, y)).mp hb
      change i = 0 at hxi
      change j = 0 at hyj
      subst i
      subst j
      obtain ⟨z, hz⟩ := squarePoint_surjective ((squarePoint y).1, (squarePoint x).2)
      have hz' : ‖z‖ ≤ 1 := by
        rw [← norm_squarePoint z, hz, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le (abs_le.mpr (square_ball_coords hy).1) (abs_le.mpr (square_ball_coords hx).2)
      have he₁ := congrArg Prod.fst he
      have he₂ := congrArg Prod.snd he
      change circleCoord (squarePoint x).1 = circleCoord (squarePoint y).1 at he₁
      change circleCoord (squarePoint x).2 = circleCoord (squarePoint y).2 at he₂
      have h₁ := prel_change_x hx hz' (by rw [hz]; exact he₁) (by rw [hz])
      have h₂ := prel_change_y hz' hy (by rw [hz]) (by rw [hz]; exact he₂)
      exact .trans _ _ _ h₁ h₂
    · intro h
      change squareTorus a.2 = squareTorus b.2
      induction h with
      | rel a b h => exact squareTorus_stp h
      | refl _ => rfl
      | symm _ _ _ ih => exact (ih hb ha).symm
      | trans a b c hab hbc ih₁ ih₂ =>
        have hm := (prel_mem_iff hab).mp ha
        exact (ih₁ ha hm).trans (ih₂ hm hb)

end TorusModel

/-- The product of circles presents the one-handle closed surface by the
square word with opposite sides identified. -/
theorem circleProduct_homeomorph_torus :
    Nonempty ((Circle × Circle) ≃ₜ SurfaceModel 1 0 0) := by
  have hp := (TorusModel.torusWord_ew (Circle × Circle)).mp ⟨_, TorusModel.squareTorus_presents⟩
  obtain ⟨f, hf⟩ := (peq_modelW_ew 1 0 0 (Circle × Circle)).mpr hp
  exact model_homeo 1 0 0 hf

/-- The seven-vertex complete graph has a drawing on the one-handle model. -/
theorem canBeDrawn_K7_torus :
    CanBeDrawn (SurfaceModel 1 0 0) (asHypergraph (⊤ : SimpleGraph (Fin 7))) := by
  obtain ⟨e⟩ := circleProduct_homeomorph_torus
  exact GM20.Draw.CanBeDrawn.map e canBeDrawn_K7_circleProduct

/-- Adding a cross-cap to the torus gives the three-cross-cap model. -/
theorem canBeDrawn_K7_three_crosscaps :
    CanBeDrawn (SurfaceModel 0 3 0) (asHypergraph (⊤ : SimpleGraph (Fin 7))) := by
  obtain ⟨e⟩ := model_tp 0 0 0
  exact GM20.Draw.CanBeDrawn.map e
    (canBeDrawn_of_le (asHypergraph_isGraph _) le_rfl (by decide) canBeDrawn_K7_torus)

/-- Every closed model with a handle or at least three cross-caps draws
the seven-vertex complete graph. -/
theorem canBeDrawn_K7_closed_model {a b : ℕ} (h : 1 ≤ a ∨ 3 ≤ b) :
    CanBeDrawn (SurfaceModel a b 0) (asHypergraph (⊤ : SimpleGraph (Fin 7))) := by
  rcases h with h | h
  · exact canBeDrawn_of_le (asHypergraph_isGraph _) h (Nat.zero_le _) canBeDrawn_K7_torus
  · exact canBeDrawn_of_le (asHypergraph_isGraph _) (Nat.zero_le _) h canBeDrawn_K7_three_crosscaps

/-- Excluding a seven-clique drawing on a closed connected surface leaves
the three closed models with zero handles and at most two cross-caps. -/
theorem closed_surface_K7_restriction {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (hS : IsClosedSurface S)
    (hno : ¬ CanBeDrawn S (asHypergraph (⊤ : SimpleGraph (Fin 7)))) :
    ∃ b ≤ 2, Nonempty (S ≃ₜ SurfaceModel 0 b 0) := by
  let : T2Space S := hS.2.1
  obtain ⟨a, b, c, ⟨e⟩⟩ := classification S hS.isSurface inferInstance
  obtain ⟨_, f, hf⟩ := presents_ew a b c
  have hp : Presents (sW (ew a b c)) (e.symm ∘ f) := by
    refine ⟨e.symm.continuous.comp_continuousOn hf.1, ?_, ?_⟩
    · rw [image_comp, hf.2.1, image_univ, e.symm.surjective.range_eq]
    · intro x hx y hy
      exact e.symm.injective.eq_iff.trans (hf.2.2 x hx y hy)
  have hc : c = 0 := by
    have h := ncard_cuffs hp
    have he : cuffs S = ∅ := by
      ext C
      constructor
      · rintro ⟨x, hx, _⟩
        exact (hx (hS.2.2 x)).elim
      · simp
    rw [he, ncard_empty] at h
    exact h.symm
  subst c
  have hn : ¬ (1 ≤ a ∨ 3 ≤ b) := fun h =>
    hno (GM20.Draw.CanBeDrawn.map e.symm (canBeDrawn_K7_closed_model h))
  have ha : a = 0 := by omega
  subst a
  exact ⟨b, by omega, ⟨e⟩⟩

end Paper2.ExtDT2014
