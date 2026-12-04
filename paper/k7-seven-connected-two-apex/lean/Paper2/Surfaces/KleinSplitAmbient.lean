module

public import Paper2.Surfaces.KleinSplitChart
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import GraphMinor.GM12.Section73CollapseComplement

@[expose] public section

/-! Transport of the local split collapse to a closed surface chart. -/

namespace Paper2.Surfaces.KleinSplitChart

open Filter Set Topology

/-- The two affine inverse branches, extended continuously across the
centre of the original chart. -/
noncomputable def sideLift (right : Bool) (p : Box) : Box :=
  (projIcc (-1) 1 (by norm_num)
    (scale p.2.val * p.1.val + if right then gap p.2.val else -gap p.2.val), p.2)

theorem continuous_sideLift (right : Bool) : Continuous (sideLift right) := by
  apply Continuous.prodMk _ continuous_snd
  refine continuous_projIcc.comp ?_
  cases right
  · simp only [Bool.false_eq_true, ite_false]
    unfold scale gap
    fun_prop
  · simp only [ite_true]
    unfold scale gap
    fun_prop

/-- The split edge is parametrised from the first side of the split to
the second side. -/
noncomputable def segmentPoint (t : unitInterval) : Box :=
  (⟨1 / 2 - t.val,⟨by linarith [t.property.2],by linarith [t.property.1]⟩⟩,
    ⟨0,by norm_num⟩)

theorem continuous_segmentPoint : Continuous segmentPoint := by
  refine Continuous.prodMk ?_ continuous_const
  exact (continuous_const.sub continuous_subtype_val).subtype_mk _

theorem segmentPoint_injective : Function.Injective segmentPoint := by
  intro t u he
  have hx := congrArg (fun p : Box => p.1.val) he
  change 1 / 2 - t.val = 1 / 2 - u.val at hx
  exact Subtype.ext (by linarith)

theorem collapse_segmentPoint (t : unitInterval) : collapse (segmentPoint t) = point := by
  apply (collapse_eq_point _).mpr
  refine ⟨rfl,?_⟩
  change -(1 / 2 : ℝ) ≤ 1 / 2 - t.val ∧ 1 / 2 - t.val ≤ 1 / 2
  exact ⟨by linarith [t.property.2],by linarith [t.property.1]⟩

/-- The new arc fills exactly the nontrivial fibre of the collapse. -/
theorem range_segmentPoint : range segmentPoint = splitEdge := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact (collapse_eq_point _).mp (collapse_segmentPoint t)
  · rintro ⟨hy,hx⟩
    let t : unitInterval := ⟨1 / 2 - p.1.val,⟨by linarith [hx.2],by linarith [hx.1]⟩⟩
    refine ⟨t,Prod.ext (Subtype.ext ?_) (Subtype.ext hy.symm)⟩
    change 1 / 2 - (1 / 2 - p.1.val) = p.1.val
    ring

theorem segmentPoint_first : segmentPoint 0 = sideLift true point := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change 1 / 2 - (0 : ℝ) =
    (projIcc (-1) 1 (by norm_num) (scale 0 * 0 + gap 0)).val
  rw [show scale 0 * 0 + gap 0 = 1 / 2 by norm_num [gap]]
  rw [projIcc_of_mem (by norm_num) (show (1 / 2 : ℝ) ∈ Icc (-1) 1 by norm_num)]
  norm_num

theorem segmentPoint_last : segmentPoint 1 = sideLift false point := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change 1 / 2 - (1 : ℝ) =
    (projIcc (-1) 1 (by norm_num) (scale 0 * 0 + -gap 0)).val
  rw [show scale 0 * 0 + -gap 0 = -(1 / 2) by norm_num [gap]]
  rw [projIcc_of_mem (by norm_num) (show (-(1 / 2) : ℝ) ∈ Icc (-1) 1 by norm_num)]
  norm_num

/-- The sign of the first coordinate selects the endpoint on a ray
near the centre. -/
theorem eventually_right_of_parabola (x y : ℝ) (hx : 0 < x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (t * y) ^ 2 < t * x := by
  let δ := x / (y ^ 2 + 1)
  have hd : 0 < δ := div_pos hx (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)]
    with t ht₀ htδ
  have ht : 0 < t := ht₀
  have hp : t * (y ^ 2 + 1) < x :=
    (lt_div_iff₀ (by positivity : 0 < y ^ 2 + 1)).mp htδ
  have hq : t * y ^ 2 < x := by linarith
  calc
    (t * y) ^ 2 = t * (t * y ^ 2) := by ring
    _ < t * x := mul_lt_mul_of_pos_left hq ht

theorem eventually_left_of_parabola (x y : ℝ) (hx : x < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t * x < -(t * y) ^ 2 := by
  filter_upwards [eventually_right_of_parabola (-x) y (neg_pos.mpr hx)] with t ht
  rw [mul_neg] at ht
  linarith

/-- The inverse chart extends to the assigned endpoint of the split
edge for every arc approaching within a specified side of the parabola. -/
theorem tendsto_lift_of_tendsto_on_side {α : Type} {l : Filter α}
    (right : Bool) {p q : α → Box} (hp : Tendsto p l (𝓝 point))
    (hf : ∀ᶠ t in l, collapse (q t) = p t)
    (hSide : ∀ᶠ t in l, if right then (p t).2.val ^ 2 < (p t).1.val
      else (p t).1.val < -(p t).2.val ^ 2) :
    Tendsto q l (𝓝 (sideLift right point)) := by
  have h := ((continuous_sideLift right).tendsto point).comp hp
  apply h.congr'
  filter_upwards [hf,hSide] with t hf' hs
  change sideLift right (p t) = q t
  rw [← hf'] at hs ⊢
  have hY : (collapse (q t)).2 = (q t).2 := rfl
  rw [hY] at hs
  refine Prod.ext (Subtype.ext ?_) rfl
  cases right
  · have hx := inverse_left_of_lt_neg_height_sq (p := q t) (by simpa using hs)
    rw [sub_eq_add_neg] at hx
    change (projIcc (-1) 1 (by norm_num) (scale (q t).2.val * (collapse (q t)).1.val +
      -gap (q t).2.val)).val = (q t).1.val
    rw [← hx]
    exact congrArg Subtype.val (projIcc_val _ (q t).1)
  · have hx := inverse_right_of_height_sq_lt (p := q t) (by simpa using hs)
    change (projIcc (-1) 1 (by norm_num) (scale (q t).2.val * (collapse (q t)).1.val +
      gap (q t).2.val)).val = (q t).1.val
    rw [← hx]
    exact congrArg Subtype.val (projIcc_val _ (q t).1)

/-- A closed chart carrying its rim to the frontier of the chart image
extends the square collapse by the identity outside the chart. -/
theorem exists_supported_collapse {X : Type} [TopologicalSpace X]
    {D : Set X} (hD : IsClosed D) (chart : Box ≃ₜ D)
    (hRim : ∀ x : D, x.val ∈ frontier D →
      |(chart.symm x).1.val| = 1 ∨ |(chart.symm x).2.val| = 1) :
    ∃ f : X → X,
      Continuous f ∧ Function.Surjective f ∧
      (∀ x ∉ D, f x = x) ∧
      (∀ p : Box, f (chart p).val = (chart (collapse p)).val) ∧
      ∀ x y, f x = f y ↔ x = y ∨
        (x ∈ (Subtype.val ∘ chart) '' splitEdge ∧
          y ∈ (Subtype.val ∘ chart) '' splitEdge) := by
  classical
  let χ : Box → X := Subtype.val ∘ chart
  let f (x : X) : X :=
    if hx : x ∈ D then χ (collapse (chart.symm ⟨x,hx⟩)) else x
  have hInside (p : Box) : f (χ p) = χ (collapse p) := by
    simp [f,χ,(chart p).property]
  have hOutside (x : X) (hx : x ∉ D) : f x = x := dite_eq_right hx
  have hContOn : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : D.domRestrict f = fun x => χ (collapse (chart.symm x)) := by
      funext x
      exact dite_eq_left x.property
    rw [he]
    exact (continuous_subtype_val.comp chart.continuous).comp
      (continuous_collapse.comp chart.symm.continuous)
  have hCont : Continuous f := by
    have hPiece : D.piecewise f id = f := by
      funext x
      by_cases hx : x ∈ D
      · simp [piecewise,hx]
      · simp [piecewise,hx,hOutside x hx]
    rw [← hPiece]
    apply continuous_piecewise _ (hD.closure_eq.symm ▸ hContOn) continuous_id.continuousOn
    intro x hx
    let u : D := ⟨x,hD.frontier_subset hx⟩
    have hR := collapse_eq_self_of_on_rim (chart.symm u) (hRim u hx)
    have he : χ (chart.symm u) = x := congrArg Subtype.val (chart.apply_symm_apply u)
    calc
      f x = f (χ (chart.symm u)) := congrArg f he.symm
      _ = χ (collapse (chart.symm u)) := hInside _
      _ = id x := by simpa only [hR, id_eq] using he
  have hχ : Function.Injective χ := Subtype.val_injective.comp chart.injective
  have hMem (p : Box) : χ p ∈ D := (chart p).property
  have hFib (p q : Box) : collapse p = collapse q ↔
      p = q ∨ p ∈ splitEdge ∧ q ∈ splitEdge := by
    constructor
    · intro h
      by_cases hp : p ∈ splitEdge
      · exact Or.inr ⟨hp, (collapse_eq_point q).mp (h.symm.trans ((collapse_eq_point p).mpr hp))⟩
      · have hq : q ∉ splitEdge := by
          intro hq
          exact hp ((collapse_eq_point p).mp (h.trans ((collapse_eq_point q).mpr hq)))
        exact Or.inl (collapse_injOn hp hq h)
    · rintro (rfl | ⟨hp,hq⟩)
      · rfl
      · exact ((collapse_eq_point p).mpr hp).trans ((collapse_eq_point q).mpr hq).symm
  refine ⟨f,hCont,?_,hOutside,hInside,?_⟩
  · intro x
    by_cases hx : x ∈ D
    · let p := chart.symm ⟨x,hx⟩
      obtain ⟨q,hq⟩ := collapse_surjective p
      exact ⟨χ q, (hInside q).trans ((congrArg χ hq).trans
        (congrArg Subtype.val (chart.apply_symm_apply ⟨x,hx⟩)))⟩
    · exact ⟨x,hOutside x hx⟩
  · intro x y
    constructor
    · intro hxy
      by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
      · let p := chart.symm ⟨x,hx⟩
        let q := chart.symm ⟨y,hy⟩
        have hx' : χ p = x := congrArg Subtype.val (chart.apply_symm_apply ⟨x,hx⟩)
        have hy' : χ q = y := congrArg Subtype.val (chart.apply_symm_apply ⟨y,hy⟩)
        rw [← hx', ← hy', hInside, hInside] at hxy
        rcases (hFib p q).mp (hχ hxy) with h | ⟨hp,hq⟩
        · exact Or.inl (hx'.symm.trans ((congrArg χ h).trans hy'))
        · exact Or.inr ⟨⟨p,hp,hx'⟩,⟨q,hq,hy'⟩⟩
      · let p := chart.symm ⟨x,hx⟩
        have hx' : χ p = x := congrArg Subtype.val (chart.apply_symm_apply ⟨x,hx⟩)
        rw [← hx', hInside, hOutside y hy] at hxy
        exact (hy (hxy ▸ hMem (collapse p))).elim
      · let q := chart.symm ⟨y,hy⟩
        have hy' : χ q = y := congrArg Subtype.val (chart.apply_symm_apply ⟨y,hy⟩)
        rw [← hy', hInside, hOutside x hx] at hxy
        exact (hx (hxy.symm ▸ hMem (collapse q))).elim
      · exact Or.inl ((hOutside x hx).symm.trans (hxy.trans (hOutside y hy)))
    · rintro (rfl | ⟨⟨p,hp,rfl⟩,⟨q,hq,rfl⟩⟩)
      · rfl
      · rw [hInside,hInside,(hFib p q).mpr (Or.inr ⟨hp,hq⟩)]


/-- The supported collapse is a homeomorphism off the inserted edge.
Its inverse transports vertices and open edge arcs from the old drawing. -/
theorem exists_collapse_and_lift {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {D : Set X} (hD : IsClosed D) (chart : Box ≃ₜ D)
    (hRim : ∀ x : D, x.val ∈ frontier D →
      |(chart.symm x).1.val| = 1 ∨ |(chart.symm x).2.val| = 1) :
    ∃ (f : X → X) (lift : ↥(({(chart point).val} : Set X)ᶜ) ≃ₜ
        ↥(((Subtype.val ∘ chart) '' splitEdge)ᶜ)),
      Continuous f ∧ (∀ x ∉ D, f x = x) ∧
      (∀ p : Box, f (chart p).val = (chart (collapse p)).val) ∧
      (∀ x, f (lift x).val = x.val) ∧
      ∀ x, f x = (chart point).val ↔ x ∈ (Subtype.val ∘ chart) '' splitEdge := by
  obtain ⟨f,hf,hSurj,hOutside,hInside,hFib⟩ := exists_supported_collapse hD chart hRim
  let χ : Box → X := Subtype.val ∘ chart
  let B := χ '' splitEdge
  have hImage : f '' B = {χ point} := by
    ext x
    constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      exact (hInside q).trans (congrArg χ ((collapse_eq_point q).mpr hq))
    · rintro rfl
      have hSeg := collapse_segmentPoint (0 : unitInterval)
      exact ⟨χ (segmentPoint 0),⟨segmentPoint 0,(collapse_eq_point _).mp hSeg,rfl⟩,
        (hInside _).trans (congrArg χ hSeg)⟩
  obtain ⟨forward,hForward⟩ := GraphMinor.GM12.exists_homeomorph_collapse_complement
    (A := B) (B := B) Set.Subset.rfl (⟨f,hf⟩ : C(X,X)) hSurj hFib
  let h := forward.trans (Homeomorph.setCongr (congrArg compl hImage))
  refine ⟨f,h.symm,hf,hOutside,hInside,?_,?_⟩
  · intro x
    have hh : (h (h.symm x)).val = f (h.symm x).val := hForward (h.symm x)
    rw [h.apply_symm_apply] at hh
    exact hh.symm
  · intro x
    constructor
    · intro he
      have hq := collapse_segmentPoint 0
      have hn := (hInside (segmentPoint 0)).trans (congrArg χ hq)
      have hMem : χ (segmentPoint 0) ∈ B :=
        mem_image_of_mem χ ((collapse_eq_point _).mp hq)
      rcases (hFib x (χ (segmentPoint 0))).mp (he.trans hn.symm) with hEqual | hBoth
      · exact hEqual.symm ▸ hMem
      · exact hBoth.1
    · intro hx
      have hMem : f x ∈ f '' B := mem_image_of_mem f hx
      rwa [hImage, mem_singleton_iff] at hMem

/-- An ambient inverse lift converges to the assigned end of the split
edge if the original arc approaches within the corresponding chart
side. Only the part of the arc near that end needs to lie in the chart. -/
theorem tendsto_ambient_lift_on_side {X α : Type} [TopologicalSpace X] {D : Set X}
    (chart : Box ≃ₜ D) (right : Bool) (collapseOnSurface : X → X)
    (hInside : ∀ p : Box, collapseOnSurface (chart p).val = (chart (collapse p)).val)
    (hOutside : ∀ x ∉ D, collapseOnSurface x = x)
    {l : Filter α} {old lifted : α → X}
    (hOld : Tendsto old l (𝓝 (chart point).val))
    (hSide : ∀ᶠ t in l, ∃ p : Box, old t = (chart p).val ∧
      (if right then p.2.val ^ 2 < p.1.val else p.1.val < -p.2.val ^ 2))
    (hLifted : ∀ᶠ t in l, collapseOnSurface (lifted t) = old t) :
    Tendsto lifted l (𝓝 (chart (sideLift right point)).val) := by
  classical
  let χ : Box → X := Subtype.val ∘ chart
  let coord (x : X) : Box := if hx : x ∈ D then chart.symm ⟨x,hx⟩ else point
  let p := coord ∘ old
  let q := coord ∘ lifted
  have hCoord (x : X) (hx : x ∈ D) : χ (coord x) = x := by
    simp only [coord, dite_eq_left hx]
    exact congrArg Subtype.val (chart.apply_symm_apply ⟨x,hx⟩)
  have hRep (x : Box) : coord (χ x) = x := by
    have hx : χ x ∈ D := (chart x).property
    simp only [coord, dite_eq_left hx]
    exact chart.symm_apply_apply x
  have hOldRep : χ ∘ p =ᶠ[l] old := by
    filter_upwards [hSide] with t ht
    obtain ⟨p',hp',_⟩ := ht
    exact hCoord (old t) (hp'.symm ▸ (chart p').property)
  have hχ : IsEmbedding χ := IsEmbedding.subtypeVal.comp chart.isEmbedding
  have hPt : Tendsto p l (𝓝 point) :=
    hχ.tendsto_nhds_iff.mpr (hOld.congr' hOldRep.symm)
  have hQt : ∀ᶠ t in l, collapse (q t) = p t ∧ χ (q t) = lifted t := by
    filter_upwards [hLifted,hOldRep,hSide] with t hf ho hs
    obtain ⟨p',hp',_⟩ := hs
    have hOldD : old t ∈ D := hp'.symm ▸ (chart p').property
    have hNewD : lifted t ∈ D := by
      by_contra hn
      have he : lifted t = old t := (hOutside _ hn).symm.trans hf
      exact hn (he.symm ▸ hOldD)
    have hRepQ : χ (q t) = lifted t := hCoord _ hNewD
    refine ⟨hχ.injective ?_,hRepQ⟩
    exact ((hInside (q t)).symm.trans ((congrArg collapseOnSurface hRepQ).trans hf)).trans ho.symm
  have hSideP : ∀ᶠ t in l, if right then (p t).2.val ^ 2 < (p t).1.val
      else (p t).1.val < -(p t).2.val ^ 2 := by
    filter_upwards [hSide] with t ht
    obtain ⟨p',he,hp'⟩ := ht
    have he' : p t = p' := (congrArg coord he).trans (hRep p')
    rwa [he']
  have hQt' := tendsto_lift_of_tendsto_on_side right hPt (hQt.mono fun _ h => h.1) hSideP
  have hχc : Continuous χ := continuous_subtype_val.comp chart.continuous
  exact ((hχc.tendsto _).comp hQt').congr' (hQt.mono fun _ h => h.2)

end Paper2.Surfaces.KleinSplitChart
