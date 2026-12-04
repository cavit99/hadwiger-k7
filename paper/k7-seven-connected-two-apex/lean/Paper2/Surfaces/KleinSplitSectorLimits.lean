module

public import Paper2.Surfaces.KleinSplitAmbient
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A sector containing one of the separating rays accumulates at the
whole inserted edge. A transverse curve through each point gives the
required accumulation from the indicated side. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSplitChart

open Filter Set Topology

private theorem cut_abs_bound (y : Coord) : |cut y.val| ≤ 1 := by
  have hAbs : |y.val| ≤ 1 := abs_le.mpr y.property
  have hSquare : y.val ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (abs_nonneg y.val) (by norm_num : (0 : ℝ) ≤ 1)).mpr hAbs
  have hGap : 0 ≤ gap y.val := by unfold gap; linarith
  have hScale : 0 ≤ scale y.val := by unfold scale gap; linarith [abs_nonneg y.val]
  have hNonneg := add_nonneg (mul_nonneg hScale (sq_nonneg y.val)) hGap
  rw [abs_of_nonneg (show 0 ≤ cut y.val from hNonneg)]
  have hMul := mul_le_mul_of_nonneg_left hSquare hScale
  unfold cut scale at *
  linarith

/-- A face containing the narrowing strip along one cut ray meets the
whole new edge in the closure of its inverse image. -/
theorem splitEdge_subset_closure_of_sector {X : Type} [TopologicalSpace X]
    {D R : Set X} (chart : Box ≃ₜ D) (f : X → X)
    (hInside : ∀ p : Box, f (chart p).val = (chart (collapse p)).val)
    (σ : ℝ) (hσ : |σ| = 1)
    (hSector : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q : Box,
      q.2.val = σ * t → |q.1.val| ≤ t ^ 2 → (chart q).val ∈ R) :
    (Subtype.val ∘ chart) '' splitEdge ⊆ closure (f ⁻¹' R) := by
  rintro _ ⟨p,hp,rfl⟩
  have hY : p.2.val = 0 := hp.1
  have hX : p.1.val ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := hp.2
  let k : Coord := ⟨2 * p.1.val,⟨by linarith [hX.1],by linarith [hX.2]⟩⟩
  let y (t : ℝ) : Coord := projIcc (-1) 1 (by norm_num) (σ * t)
  have hProd (u : Coord) : k.val * cut u.val ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (abs_le.mpr k.property) (cut_abs_bound u) (abs_nonneg _) zero_le_one
      _ = _ := by norm_num
  let q (t : ℝ) : Box := (⟨k.val * cut (y t).val,hProd (y t)⟩,y t)
  have hYc : Continuous y := continuous_projIcc.comp (continuous_const.mul continuous_id)
  have hCc : Continuous fun u : Coord => cut u.val := by unfold cut scale gap; fun_prop
  have hQc : Continuous q := ((continuous_const.mul (hCc.comp hYc)).subtype_mk _).prodMk hYc
  have hY0 : (y 0).val = 0 := by
    simp [y, projIcc_of_mem (by norm_num) (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)]
  have hQ0 : q 0 = p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hY0.trans hY.symm))
    change k.val * cut (y 0).val = p.1.val
    rw [hY0, show cut 0 = 1 / 2 by norm_num [cut,gap]]
    change 2 * p.1.val * (1 / 2) = p.1.val
    ring
  let χ : Box → X := Subtype.val ∘ chart
  have hχ : Continuous χ := continuous_subtype_val.comp chart.continuous
  have hT : Tendsto (χ ∘ q) (𝓝[>] (0 : ℝ)) (𝓝 (χ p)) := by
    rw [← hQ0]
    exact ((hχ.comp hQc).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hT
  filter_upwards [hSector,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with t hR ht₀ ht₁
  have htPos : 0 < t := ht₀
  have htLt : t < 1 := ht₁
  have hTAbs : |σ * t| ≤ 1 := by
    rw [abs_mul,hσ,one_mul,abs_of_pos htPos]
    exact htLt.le
  have hT1 : (y t).val = σ * t :=
    congrArg Subtype.val (projIcc_of_mem (by norm_num) (abs_le.mp hTAbs))
  have hY2 : (y t).val ^ 2 = t ^ 2 := by
    have hs : σ ^ 2 = 1 := by nlinarith [sq_abs σ]
    rw [hT1,mul_pow,hs,one_mul]
  change f (chart (q t)).val ∈ R
  rw [hInside]
  apply hR
  · exact hT1
  · change |fibre (y t).val (k.val * cut (y t).val)| ≤ t ^ 2
    rw [fibre_middle (y t) k.val k.property,hY2,abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_left (sq_nonneg _) (abs_le.mpr k.property)

private theorem coordinate_middle_bound (q : Box) (h : |q.1.val| < cut q.2.val) :
    |(collapse q).1.val| ≤ q.2.val ^ 2 := by
  have hC := (abs_nonneg q.1.val).trans_lt h
  let k : ℝ := q.1.val / cut q.2.val
  have hk : k ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    change |q.1.val / cut q.2.val| ≤ 1
    rw [abs_div,abs_of_pos hC]
    exact (div_le_one hC).mpr h.le
  have hEq : k * cut q.2.val = q.1.val := div_mul_cancel₀ _ hC.ne'
  have hf := fibre_middle q.2 k hk
  rw [hEq] at hf
  change |fibre q.2.val q.1.val| ≤ q.2.val ^ 2
  rw [hf,abs_mul,abs_of_nonneg (sq_nonneg q.2.val)]
  exact mul_le_of_le_one_left (sq_nonneg _) (abs_le.mpr hk)

/-- If a region misses both sides of the narrow strip along the cut
direction, its inverse image can meet the split edge only at endpoints. -/
theorem notMem_closure_of_missed_sector {X : Type} [TopologicalSpace X]
    {D R : Set X} (chart : Box ≃ₜ D) (f : X → X)
    (hInside : ∀ p : Box, f (chart p).val = (chart (collapse p)).val)
    (hOld : (chart point).val ∉ R)
    (hMiss : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ q : Box,
      q.2.val = t → |q.1.val| ≤ t ^ 2 → (chart q).val ∉ R)
    {p : Box} (hp : p ∈ splitEdge) (hpInt : |p.1.val| < 1 / 2)
    (hpD : (chart p).val ∈ interior D) :
    (chart p).val ∉ closure (f ⁻¹' R) := by
  have hEv := eventually_nhdsWithin_iff.mp hMiss
  obtain ⟨δ,hδ,hSmall⟩ := Metric.eventually_nhds_iff.mp hEv
  let W : Set Box := {q | |q.1.val| < cut q.2.val ∧ |q.2.val| < δ}
  have hX : Continuous fun q : Box => |q.1.val| := by fun_prop
  have hY : Continuous fun q : Box => |q.2.val| := by fun_prop
  have hCut : Continuous fun q : Box => cut q.2.val := by unfold cut scale gap; fun_prop
  have hW : IsOpen W := (isOpen_lt hX hCut).inter (isOpen_lt hY continuous_const)
  have hpW : p ∈ W := by
    have hy : p.2.val = 0 := hp.1
    change |p.1.val| < cut p.2.val ∧ |p.2.val| < δ
    rw [hy,abs_zero,show cut 0 = 1 / 2 by norm_num [cut,gap]]
    exact ⟨hpInt,hδ⟩
  let χ : Box → X := Subtype.val ∘ chart
  have hχ : IsEmbedding χ := IsEmbedding.subtypeVal.comp chart.isEmbedding
  obtain ⟨U,hU,hUW⟩ := hχ.isInducing.isOpen_iff.mp hW
  have hpU : χ p ∈ U ∩ interior D :=
    ⟨(show p ∈ χ ⁻¹' U from hUW.symm ▸ hpW),hpD⟩
  intro hpClose
  obtain ⟨x,hx,hxR⟩ := mem_closure_iff.mp hpClose _ (hU.inter isOpen_interior) hpU
  obtain ⟨q,hq⟩ := chart.surjective ⟨x,interior_subset hx.2⟩
  have hqx : χ q = x := congrArg Subtype.val hq
  have hqW : q ∈ W := hUW ▸ (show χ q ∈ U from hqx.symm ▸ hx.1)
  have hqR : f (chart q).val ∈ R := by
    change f (χ q) ∈ R
    rwa [hqx]
  rw [hInside] at hqR
  by_cases hq0 : q.2.val = 0
  · have hqEdge : q ∈ splitEdge := by
      have hqX : |q.1.val| < cut q.2.val := hqW.1
      rw [hq0,show cut 0 = 1 / 2 by norm_num [cut,gap]] at hqX
      exact ⟨hq0,abs_le.mp hqX.le⟩
    rw [(collapse_eq_point _).mpr hqEdge] at hqR
    exact hOld hqR
  · have hqSmall : dist q.2.val 0 < δ := by
      rw [Real.dist_eq,sub_zero]
      exact hqW.2
    exact hSmall (y := q.2.val) hqSmall
      (show q.2.val ∈ ({0} : Set ℝ)ᶜ from hq0) (collapse q) rfl
      (coordinate_middle_bound q hqW.1) hqR

end Paper2.Surfaces.KleinSplitChart
