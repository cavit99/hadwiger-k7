module

public import Paper2.Surfaces.KleinCircleCut
public import GraphMinor.GM11.LocalCone
import GraphMinor.GM06.Section5PolarShrink

/-! Membership in the atoms of a polar drawing can be tested on the
square rim after changing the angular coordinate. -/

public section

namespace Paper2.Surfaces.KleinSplitChart

open GraphMinor GM06 GM11 Surface Set Topology Metric
open scoped unitInterval

private theorem exists_polar_radius_direction (z : ClosedUnitDisc) :
    ∃ (t : unitInterval) (w : Circle), z = polarDiscPoint t w := by
  obtain ⟨⟨w,t⟩,rfl⟩ := coneMap_surjective z
  refine ⟨unitInterval.symm t,w,Subtype.ext ?_⟩
  change (1 - t.val : ℝ) • planeOf (w : ℂ) =
    planeOf (((1 - t.val : ℝ) : ℂ) * w)
  rw [← map_smul]
  rfl

/-- A square chart of a polar disc with its radial coordinate fixed. -/
structure PolarBox {X : Type} [TopologicalSpace X]
    (Φ : C(ClosedUnitDisc,X)) (Q : closedBall (0 : ℂ) 1 ≃ₜ Box) (angle : Circle ≃ₜ Circle) where
  chart : Box ≃ₜ range Φ
  centre : (chart point).val = Φ polarCentre
  boundary : ∀ x : range Φ, x.val ∈ frontier (range Φ) →
    |(chart.symm x).1.val| = 1 ∨ |(chart.symm x).2.val| = 1
  point_of_ray : ∀ (w : Circle) (t : unitInterval),
    ∃ p : Box, (chart p).val = Φ (polarDiscPoint t (angle w)) ∧
      p.1.val = t.val * (boxRim Q w).1.val ∧ p.2.val = t.val * (boxRim Q w).2.val

/-- Every point except the centre is on one of the rays in the square. -/
theorem PolarBox.exists_ray_of_point {X : Type} [TopologicalSpace X]
    {Φ : C(ClosedUnitDisc,X)} {Q : closedBall (0 : ℂ) 1 ≃ₜ Box} {angle : Circle ≃ₜ Circle}
    (P : PolarBox Φ Q angle) {p : Box} (hp : p ≠ point) :
    ∃ (t : unitInterval) (w : Circle), 0 < t ∧ (P.chart p).val = Φ (polarDiscPoint t (angle w)) ∧
      p.1.val = t.val * (boxRim Q w).1.val ∧ p.2.val = t.val * (boxRim Q w).2.val := by
  obtain ⟨z,hz⟩ := (P.chart p).property
  obtain ⟨t,u,rfl⟩ := exists_polar_radius_direction z
  let w := angle.symm u
  have hu : angle w = u := angle.apply_symm_apply u
  have ht : 0 < t := unitInterval.pos_iff_ne_zero.mpr fun h => by
    apply hp
    apply P.chart.injective
    apply Subtype.ext
    rw [P.centre,← hz,h]
    apply congrArg Φ
    apply Subtype.ext
    simp [polarDiscPoint,polarCentre]
  obtain ⟨q,hq,h₁,h₂⟩ := P.point_of_ray w t
  have he : q = p := P.chart.injective (Subtype.ext (hq.trans (hu ▸ hz)))
  exact ⟨t,w,ht,he ▸ hq,he ▸ h₁,he ▸ h₂⟩

/-- A polar ray at positive radius lies in the same atom as its rim.
This version applies both to faces and to open edges. -/
theorem polarDiscPoint_mem_nice_iff {X : Type} [TopologicalSpace X] [T2Space X]
    {Γ : Drawing X} {z : X} {Φ : C(ClosedUnitDisc,X)} (hΦ : IsPolar Γ z Φ)
    {R : Set X} (hR : IsGammaNice Γ R) (w : Circle)
    {t : unitInterval} (ht : 0 < t) :
    Φ (polarDiscPoint t w) ∈ R ↔ polarRimMap Φ w ∈ R := by
  have h := polar_ray_mem_nice_iff hΦ hR (polarDiscPoint_one_ne_centre w) t ht
  rw [discScale_polarDiscPoint_one] at h
  exact h.symm

/-- Any small strip centred on a cut direction that lies in a face
stays in that face. -/
theorem PolarBox.eventually_strip_in_face {X : Type} [TopologicalSpace X] [T2Space X]
    {Γ : Drawing X} {z : X} {Φ : C(ClosedUnitDisc,X)} (hΦ : IsPolar Γ z Φ)
    {Q : closedBall (0 : ℂ) 1 ≃ₜ Box} {angle : Circle ≃ₜ Circle}
    (P : PolarBox Φ Q angle)
    (hQ : ∀ v, max |(Q v).1.val| |(Q v).2.val| = ‖v.val‖)
    {F : Set X} (hF : IsOpen F) (hNice : IsGammaNice Γ F)
    (side : Coord) (hSide : |side.val| = 1) {w : Circle}
    (hPoint : boxRim Q w = (point.1,side)) (hRim : polarRimMap Φ (angle w) ∈ F) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Box, p.2.val = side.val * t →
      |p.1.val| ≤ t^2 → (P.chart p).val ∈ F := by
  let O : Set Box := (Subtype.val ∘ P.chart) ⁻¹' F
  have hO : IsOpen O := hF.preimage (continuous_subtype_val.comp P.chart.continuous)
  have hw : (point.1,side) ∈ O := by
    obtain ⟨p,hp,h₁,h₂⟩ := P.point_of_ray w 1
    have he : p = boxRim Q w := Prod.ext (Subtype.ext (by simpa using h₁))
      (Subtype.ext (by simpa using h₂))
    rw [← hPoint,← he]
    change (P.chart p).val ∈ F
    rw [hp]
    exact hRim
  filter_upwards [strip_eventually_has_direction side hO hw,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t hDir ht ht₁ p hY hX
  have hpos : 0 < t := ht
  have hsmall : t < 1 := ht₁
  obtain ⟨u,hu,hu₁,hu₂⟩ := hDir p hY hX
  have hy : u.2.val = side.val := by
    apply mul_left_cancel₀ hpos.ne'
    calc t * u.2.val = p.2.val := hu₂.symm
    _ = side.val * t := hY
    _ = t * side.val := mul_comm ..
  have hR : max |u.1.val| |u.2.val| = 1 := by
    rw [hy,hSide,max_eq_right (abs_le.mpr u.1.property)]
  obtain ⟨v,hv⟩ := boxRim_surj_boundary Q hQ u hR
  have hVF : polarRimMap Φ (angle v) ∈ F := by
    obtain ⟨q,hq,h₁,h₂⟩ := P.point_of_ray v 1
    have he : q = u := Prod.ext (Subtype.ext (by simpa [hv] using h₁))
      (Subtype.ext (by simpa [hv] using h₂))
    exact (he ▸ hq) ▸ hu
  let T : unitInterval := ⟨t,hpos.le,hsmall.le⟩
  obtain ⟨q,hq,h₁,h₂⟩ := P.point_of_ray v T
  rw [hv] at h₁ h₂
  have hpq : p = q := Prod.ext (Subtype.ext (hu₁.trans h₁.symm))
    (Subtype.ext (hu₂.trans h₂.symm))
  rw [hpq,hq]
  exact (polarDiscPoint_mem_nice_iff hΦ hNice (angle v) hpos).mpr hVF


/-- An incident arc near its endpoint stays beyond the parabolic cut
on the side of its labelled ray. -/
theorem PolarBox.eventually_arc_side {X : Type} [TopologicalSpace X]
    {Γ : Drawing X} {z : X} {Φ : C(ClosedUnitDisc,X)} (hΦ : IsPolar Γ z Φ)
    {Q : closedBall (0 : ℂ) 1 ≃ₜ Box} {angle : Circle ≃ₜ Circle}
    (P : PolarBox Φ Q angle)
    (hQ : ∀ v, max |(Q v).1.val| |(Q v).2.val| = ‖v.val‖)
    {γ : unitInterval → X} (hγ : Continuous γ) {a : unitInterval} (ha : γ a = z)
    (w : Circle) (right : Prop) [Decidable right]
    (hSide : if right then 0 < (boxRim Q w).1.val else (boxRim Q w).1.val < 0)
    (hRay : ∀ᶠ t in 𝓝[≠] a, γ t ∈ range Φ →
      ∃ r : unitInterval, 0 < r ∧ γ t = Φ (polarDiscPoint r (angle w))) :
    ∀ᶠ t in 𝓝[≠] a, ∃ p : Box, γ t = (P.chart p).val ∧
      if right then p.2.val ^ 2 < p.1.val else p.1.val < -p.2.val ^ 2 := by
  let x := (boxRim Q w).1.val
  let y := (boxRim Q w).2.val
  have hx : x ≠ 0 := by
    split at hSide
    · exact (ne_of_gt hSide)
    · exact (ne_of_lt hSide)
  obtain ⟨δ,hδ,hδRay⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ray_eventually_outside_middle x y hx))
  let radius (p : Box) := max |p.1.val| |p.2.val|
  have hc : Continuous radius := by unfold radius; fun_prop
  let W : Set Box := radius ⁻¹' Iio δ
  have hW : IsOpen W := isOpen_Iio.preimage hc
  let f : Box → X := Subtype.val ∘ P.chart
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp P.chart.isEmbedding
  obtain ⟨O,hO,hOeq⟩ := hf.isInducing.isOpen_iff.mp hW
  have hz : z ∈ O := by
    have hp : point ∈ W := by simpa [W,radius,point] using hδ
    have hp' : point ∈ f ⁻¹' O := hOeq.symm ▸ hp
    exact (P.centre.trans hΦ.centre) ▸ hp'
  have hMem : ∀ᶠ t in 𝓝[≠] a, γ t ∈ O ∩ interior (range Φ) :=
    ((hγ.continuousAt : ContinuousAt γ a).eventually_mem
      ((hO.inter isOpen_interior).mem_nhds (ha.symm ▸ ⟨hz,hΦ.nhd⟩))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hMem,hRay] with t ht hRay
  obtain ⟨r,hr,he⟩ := hRay (interior_subset ht.2)
  obtain ⟨p,hp,h₁,h₂⟩ := P.point_of_ray w r
  have hpr : radius p = r.val := by
    change max |p.1.val| |p.2.val| = r.val
    rw [h₁,h₂,abs_mul,abs_mul,abs_of_nonneg r.property.1,
      ← mul_max_of_nonneg _ _ r.property.1,boxRim_max Q hQ,mul_one]
  have hsmall : r.val < δ := by
    have hpO : p ∈ f ⁻¹' O := by
      change (P.chart p).val ∈ O
      rw [hp,← he]
      exact ht.1
    have hm : p ∈ W := hOeq.subset hpO
    change radius p < δ at hm
    rwa [hpr] at hm
  have hd : dist r.val 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_nonneg r.property.1]; exact hsmall
  have hh := hδRay hd (show r.val ∈ Ioi 0 from hr)
  refine ⟨p,he.trans hp.symm,?_⟩
  rw [h₁,h₂]
  by_cases hRight : right
  · rw [ite_eq_left hRight] at hSide ⊢
    simpa only [x,y,ite_eq_left hSide] using hh
  · rw [ite_eq_right hRight] at hSide ⊢
    simpa only [x,y,ite_eq_right (not_lt_of_gt hSide)] using hh


/-- A punctured interval is covered by its two one-sided intervals. -/
theorem eventually_nonzero_of_sides {P : ℝ → Prop}
    (hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t)
    (hNeg : ∀ᶠ t in 𝓝[>] (0 : ℝ), P (-t)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), P t := by
  obtain ⟨d₁,hd₁,H₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hPos)
  obtain ⟨d₂,hd₂,H₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hNeg)
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨min d₁ d₂,lt_min hd₁ hd₂,?_⟩)
  intro t ht ht₀
  have hn : t ≠ 0 := fun h => ht₀ (mem_singleton_iff.mpr h)
  rcases lt_or_gt_of_ne hn with h | h
  · have he : dist (-t) 0 = dist t 0 := by simp
    have hdist : dist (-t) 0 < d₂ := he.trans_lt ((lt_min_iff.mp ht).2)
    simpa only [neg_neg] using H₂ hdist (show -t ∈ Ioi 0 from neg_pos.mpr h)
  · exact H₁ (lt_min_iff.mp ht).1 (show t ∈ Ioi 0 from h)

end Paper2.Surfaces.KleinSplitChart
