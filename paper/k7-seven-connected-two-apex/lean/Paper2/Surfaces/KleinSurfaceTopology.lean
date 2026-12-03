module

public import Paper2.Surfaces.KleinMeshFaces
public import Paper2.Surfaces.PolygonMetric
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.Convex.GaugeRescale

/-! Charts on the Klein quotient, obtained by changing the position of
the seams. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Topology

noncomputable section

private def half : Interval := ⟨1/2,by norm_num,by norm_num⟩

private def plusHalf (t : Interval) : Interval := projIcc 0 1 zero_le_one (t.val + 1/2)
private def minusHalf (t : Interval) : Interval := projIcc 0 1 zero_le_one (t.val - 1/2)

private theorem plusHalf_val (t : Interval) (h : t.val ≤ 1/2) :
    (plusHalf t).val = t.val + 1/2 := by
  unfold plusHalf
  rw [projIcc_of_mem zero_le_one ⟨by linarith [t.property.1],by linarith⟩]

private theorem minusHalf_val (t : Interval) (h : 1/2 ≤ t.val) :
    (minusHalf t).val = t.val - 1/2 := by
  unfold minusHalf
  rw [projIcc_of_mem zero_le_one ⟨by linarith,by linarith [t.property.2]⟩]

private theorem plusHalf_zero : plusHalf 0 = half :=
  Subtype.ext (by rw [plusHalf_val _ (by norm_num)]; norm_num [half])

private theorem minusHalf_one : minusHalf 1 = half :=
  Subtype.ext (by rw [minusHalf_val _ (by norm_num)]; norm_num [half])

private theorem plusHalf_half : plusHalf half = 1 :=
  Subtype.ext (by rw [plusHalf_val _ (by norm_num [half])]; norm_num [half])

private theorem minusHalf_half : minusHalf half = 0 :=
  Subtype.ext (by rw [minusHalf_val _ (by norm_num [half])]; norm_num [half])

private theorem half_off_side : ¬ OnSide half := by
  rintro (h | h) <;> have he := congrArg Subtype.val h <;> norm_num [half] at he

private def shiftXSquare (p : Square) : SurfaceKind.klein.Space :=
  if p.1.val ≤ 1/2 then kleinPoint (plusHalf p.1,p.2) else kleinPoint (minusHalf p.1,p.2)

private def shiftYSquare (p : Square) : SurfaceKind.klein.Space :=
  if p.2.val ≤ 1/2 then kleinPoint (p.1,plusHalf p.2)
  else kleinPoint (unitInterval.symm p.1,minusHalf p.2)

private theorem half_continuous_piecewise {Y : Type} [TopologicalSpace Y]
    (t : Square → Interval) (ht : Continuous t) (f g : Square → Y)
    (hf : Continuous f) (hg : Continuous g) (h : ∀ p, t p = half → f p = g p) :
    Continuous (fun p => if (t p).val ≤ 1/2 then f p else g p) := by
  let L : Set Square := {p | (t p).val ≤ 1/2}
  have hL : IsClosed L := isClosed_le (continuous_subtype_val.comp ht) continuous_const
  have hR : closure Lᶜ ⊆ {p | 1/2 ≤ (t p).val} :=
    closure_minimal (fun p hp => (not_le.mp (show ¬ (t p).val ≤ 1/2 from hp)).le)
      (isClosed_le continuous_const (continuous_subtype_val.comp ht))
  refine continuous_piecewise (s := L) ?_ hf.continuousOn hg.continuousOn
  intro p hp
  have hpR : p ∈ closure Lᶜ := frontier_subset_closure (frontier_compl L ▸ hp)
  exact h p (Subtype.ext ((hL.closure_eq ▸ frontier_subset_closure hp :
    p ∈ L).antisymm (hR hpR)))

private theorem shiftXSquare_continuous : Continuous shiftXSquare := by
  apply half_continuous_piecewise Prod.fst continuous_fst
  · apply continuous_kleinPoint.comp
    exact (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd
  · apply continuous_kleinPoint.comp
    exact (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd
  · intro p hp
    rw [hp,plusHalf_half,minusHalf_half]
    exact kleinPoint_wrap_right _

private theorem shiftYSquare_continuous : Continuous shiftYSquare := by
  apply half_continuous_piecewise Prod.snd continuous_snd
  · apply continuous_kleinPoint.comp
    exact continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))
  · apply continuous_kleinPoint.comp
    exact (unitInterval.symmHomeomorph.continuous.comp continuous_fst).prodMk
      (continuous_projIcc.comp (by fun_prop))
  · intro p hp
    rw [hp,plusHalf_half,minusHalf_half]
    exact kleinPoint_reflect_top _

private theorem shiftX_equiv (p q : Square) (h : kleinSide p q) :
    shiftXSquare p = shiftXSquare q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨x',y'⟩
  rcases h with ⟨hx,hx',hy⟩ | ⟨hy,hy',hx⟩
  · change x = 0 at hx
    change x' = 1 at hx'
    change y = y' at hy
    subst x x' y'
    norm_num [shiftXSquare,plusHalf_zero,minusHalf_one]
  · change y = 0 at hy
    change y' = 1 at hy'
    change x' = unitInterval.symm x at hx
    subst y y' x'
    change (if x.val ≤ 1/2 then kleinPoint (plusHalf x,0) else kleinPoint (minusHalf x,0)) =
      (if (unitInterval.symm x).val ≤ 1/2 then kleinPoint (plusHalf (unitInterval.symm x),1)
        else kleinPoint (minusHalf (unitInterval.symm x),1))
    rcases lt_trichotomy x.val (1/2) with hlo | he | hhi
    · have hsp : ¬ (unitInterval.symm x).val ≤ 1/2 := by
        rw [unitInterval.coe_symm_eq]
        linarith
      rw [ite_eq_left hlo.le,ite_eq_right hsp,kleinPoint_reflect_top]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        rw [plusHalf_val _ hlo.le,unitInterval.coe_symm_eq,minusHalf_val _ (not_le.mp hsp).le,
          unitInterval.coe_symm_eq]
        ring
      · rfl
    · have hx : x = half := Subtype.ext he
      have hsym : unitInterval.symm half = half := Subtype.ext
        (by rw [unitInterval.coe_symm_eq]; norm_num [half])
      rw [hx,hsym,ite_eq_left (by norm_num [half]),ite_eq_left (by norm_num [half]),plusHalf_half,
        kleinPoint_reflect_top,unitInterval.symm_one]
      exact kleinPoint_wrap_right _
    · have hsp : (unitInterval.symm x).val ≤ 1/2 := by
        rw [unitInterval.coe_symm_eq]
        linarith
      rw [ite_eq_right hhi.not_ge,ite_eq_left hsp,kleinPoint_reflect_top]
      congr 1
      apply Prod.ext
      · apply Subtype.ext
        rw [minusHalf_val _ hhi.le,unitInterval.coe_symm_eq,plusHalf_val _ hsp,
          unitInterval.coe_symm_eq]
        ring
      · rfl

private theorem shiftY_equiv (p q : Square) (h : kleinSide p q) :
    shiftYSquare p = shiftYSquare q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨x',y'⟩
  rcases h with ⟨hx,hx',hy⟩ | ⟨hy,hy',hx⟩
  · change x = 0 at hx
    change x' = 1 at hx'
    change y = y' at hy
    subst x x' y'
    unfold shiftYSquare
    split <;> simp [kleinPoint_wrap_right]
  · change y = 0 at hy
    change y' = 1 at hy'
    change x' = unitInterval.symm x at hx
    subst y y' x'
    norm_num [shiftYSquare,plusHalf_zero,minusHalf_one]

private def liftKlein (f : Square → SurfaceKind.klein.Space)
    (hf : ∀ p q, kleinSide p q → f p = f q) : SurfaceKind.klein.Space → SurfaceKind.klein.Space :=
  Quotient.lift f (by
    intro p q h
    induction h with
    | rel p q hp => exact hf p q hp
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂)

private theorem liftKlein_continuous (f : Square → SurfaceKind.klein.Space)
    (hf : ∀ p q, kleinSide p q → f p = f q) (hc : Continuous f) : Continuous (liftKlein f hf) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr hc

private def shiftX := liftKlein shiftXSquare shiftX_equiv
private def shiftY := liftKlein shiftYSquare shiftY_equiv

private theorem slideX_twice (p : Square) : shiftX (shiftX (kleinPoint p)) = kleinPoint p := by
  rcases p with ⟨x,y⟩
  change shiftX (shiftXSquare (x,y)) = _
  rcases lt_trichotomy x.val (1/2) with hlo | he | hhi
  · have h := plusHalf_val x hlo.le
    by_cases hx : x = 0
    · subst x
      simp only [shiftXSquare, ite_eq_left (by norm_num : (0 : Interval).val ≤ 1/2),plusHalf_zero]
      change shiftXSquare (half,y) = kleinPoint (0,y)
      rw [shiftXSquare,ite_eq_left (by norm_num [half]),plusHalf_half]
      exact kleinPoint_wrap_right y
    · have hxpos : 0 < x.val := x.property.1.lt_of_ne (fun he => hx (Subtype.ext he.symm))
      have hh : ¬ (plusHalf x).val ≤ 1/2 := by rw [h]; linarith
      simp only [shiftXSquare, ite_eq_left hlo.le]
      change shiftXSquare (plusHalf x,y) = kleinPoint (x,y)
      simp only [shiftXSquare,ite_eq_right hh]
      have hval : minusHalf (plusHalf x) = x := Subtype.ext
        (by rw [minusHalf_val _ (not_le.mp hh).le,h]; ring)
      rw [hval]
  · have hx : x = half := Subtype.ext he
    subst x
    simp only [shiftXSquare,ite_eq_left (by norm_num [half] : half.val ≤ 1/2),plusHalf_half]
    change shiftXSquare (1,y) = kleinPoint (half,y)
    norm_num [shiftXSquare,minusHalf_one]
  · have h := minusHalf_val x hhi.le
    have hh : (minusHalf x).val ≤ 1/2 := by rw [h]; linarith [x.property.2]
    simp only [shiftXSquare,ite_eq_right hhi.not_ge]
    change shiftXSquare (minusHalf x,y) = kleinPoint (x,y)
    simp only [shiftXSquare,ite_eq_left hh]
    have hval : plusHalf (minusHalf x) = x := Subtype.ext
      (by rw [plusHalf_val _ hh,h]; ring)
    rw [hval]

private theorem slideY_twice (p : Square) :
    shiftY (shiftY (kleinPoint p)) = kleinPoint (unitInterval.symm p.1,p.2) := by
  rcases p with ⟨x,y⟩
  change shiftY (shiftYSquare (x,y)) = _
  rcases lt_trichotomy y.val (1/2) with hlo | he | hhi
  · by_cases hy : y = 0
    · subst y
      simp only [shiftYSquare,ite_eq_left (by norm_num : (0 : Interval).val ≤ 1/2),plusHalf_zero]
      change shiftYSquare (x,half) = kleinPoint (unitInterval.symm x,0)
      rw [shiftYSquare,ite_eq_left (by norm_num [half]),plusHalf_half]
      exact kleinPoint_reflect_top x
    · have h := plusHalf_val y hlo.le
      have hypos : 0 < y.val := y.property.1.lt_of_ne (fun he => hy (Subtype.ext he.symm))
      have hh : ¬ (plusHalf y).val ≤ 1/2 := by rw [h]; linarith
      simp only [shiftYSquare,ite_eq_left hlo.le]
      change shiftYSquare (x,plusHalf y) = kleinPoint (unitInterval.symm x,y)
      simp only [shiftYSquare,ite_eq_right hh]
      have hval : minusHalf (plusHalf y) = y := Subtype.ext
        (by rw [minusHalf_val _ (not_le.mp hh).le,h]; ring)
      rw [hval]
  · have hy : y = half := Subtype.ext he
    subst y
    simp only [shiftYSquare,ite_eq_left (by norm_num [half] : half.val ≤ 1/2),plusHalf_half]
    change shiftYSquare (x,1) = kleinPoint (unitInterval.symm x,half)
    norm_num [shiftYSquare,minusHalf_one]
  · have h := minusHalf_val y hhi.le
    have hh : (minusHalf y).val ≤ 1/2 := by rw [h]; linarith [y.property.2]
    simp only [shiftYSquare,ite_eq_right hhi.not_ge]
    change shiftYSquare (unitInterval.symm x,minusHalf y) = kleinPoint (unitInterval.symm x,y)
    simp only [shiftYSquare,ite_eq_left hh]
    have hval : plusHalf (minusHalf y) = y := Subtype.ext
      (by rw [plusHalf_val _ hh,h]; ring)
    rw [hval]

private def horizontalShift : SurfaceKind.klein.Space ≃ₜ SurfaceKind.klein.Space where
  toFun := shiftX
  invFun := shiftX
  left_inv z := by obtain ⟨p,rfl⟩ := Quotient.exists_rep z; exact slideX_twice p
  right_inv z := by obtain ⟨p,rfl⟩ := Quotient.exists_rep z; exact slideX_twice p
  continuous_toFun := liftKlein_continuous _ _ shiftXSquare_continuous
  continuous_invFun := liftKlein_continuous _ _ shiftXSquare_continuous

private theorem shiftY_four (z : SurfaceKind.klein.Space) :
    shiftY (shiftY (shiftY (shiftY z))) = z := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  change shiftY (shiftY (shiftY (shiftY (kleinPoint p)))) = kleinPoint p
  rw [slideY_twice p,slideY_twice]
  simp

private def verticalShift : SurfaceKind.klein.Space ≃ₜ SurfaceKind.klein.Space where
  toFun := shiftY
  invFun := shiftY ∘ shiftY ∘ shiftY
  left_inv := shiftY_four
  right_inv := shiftY_four
  continuous_toFun := liftKlein_continuous _ _ shiftYSquare_continuous
  continuous_invFun :=
    let h := liftKlein_continuous _ _ shiftYSquare_continuous
    h.comp (h.comp h)

private theorem interior_point_of_off_side (p : Square) (hx : ¬ OnSide p.1)
    (hy : ¬ OnSide p.2) : IsInteriorPoint (kleinPoint p) := by
  open KleinSquareMesh in
  let B : Set EuclideanPlane := {z | z 0 ∈ Ioo (0 : ℝ) 1 ∧ z 1 ∈ Ioo (0 : ℝ) 1}
  let U := KleinSquareMesh.squarePlane ⁻¹' B
  have hB : IsOpen B := (isOpen_Ioo.preimage (by fun_prop)).inter
    (isOpen_Ioo.preimage (by fun_prop))
  have hC : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    exact ⟨convex_Ioo (0 : ℝ) 1 hx.1 hy.1 ha hb hab,
      convex_Ioo (0 : ℝ) 1 hx.2 hy.2 ha hb hab⟩
  have hR : B ⊆ range KleinSquareMesh.squarePlane := fun z hz =>
    (KleinSquareMesh.squarePlane_range z).mpr ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have hstrict (t : Interval) (ht : ¬ OnSide t) : t.val ∈ Ioo (0 : ℝ) 1 :=
    ⟨t.property.1.lt_of_ne (fun he => ht (Or.inl (Subtype.ext he.symm))),
      t.property.2.lt_of_ne (fun he => ht (Or.inr (Subtype.ext he)))⟩
  have hp : p ∈ U := ⟨hstrict _ hx,hstrict _ hy⟩
  have hU : IsOpen U := hB.preimage KleinSquareMesh.squarePlane_continuous
  have hside : ∀ q ∈ U, ¬ OnSide q.1 ∧ ¬ OnSide q.2 := by
    intro q hq
    refine ⟨?_,?_⟩
    · have ht : q.1.val ∈ Ioo (0 : ℝ) 1 := hq.1
      rintro (h | h) <;> have he := congrArg Subtype.val h
      · exact ht.1.ne' he
      · exact ht.2.ne he
    · have ht : q.2.val ∈ Ioo (0 : ℝ) 1 := hq.2
      rintro (h | h) <;> have he := congrArg Subtype.val h
      · exact ht.1.ne' he
      · exact ht.2.ne he
  have hn : (interior B).Nonempty := ⟨KleinSquareMesh.squarePlane p,hB.interior_eq.symm ▸ hp⟩
  obtain ⟨e,he,_,_⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hC hn
    ((isCompact_range KleinSquareMesh.squarePlane_continuous).isBounded.subset hR)
  rw [hB.interior_eq] at he
  let f : U ≃ₜ B :=
    (KleinSquareMesh.squarePlane_continuous.isClosedEmbedding
      KleinSquareMesh.squarePlane_injective).isEmbedding.homeomorphOfSubsetRange hR
  exact ⟨kleinPoint '' U,isOpen_kleinPoint_image_interior hside hU,⟨p,hp,rfl⟩,
    ⟨((kleinPoint_interiorChart hside hU).symm.trans f).trans ((e.image B).trans (Homeomorph.setCongr he))⟩⟩

private theorem interior_point_pull {X : Type} [TopologicalSpace X] (e : X ≃ₜ X)
    (p : X) (h : IsInteriorPoint (e p)) : IsInteriorPoint p := by
  obtain ⟨U,hU,hp,⟨f⟩⟩ := h
  exact ⟨e.symm '' U,e.symm.isOpenMap U hU,⟨e p,hp,e.symm_apply_apply p⟩,
    ⟨(e.symm.image U).symm.trans f⟩⟩

private theorem klein_interior_point (p : Square) : IsInteriorPoint (kleinPoint p) := by
  have horizontal (x y : Interval) (h : ¬ OnSide y) :
      IsInteriorPoint (kleinPoint (x,y)) := by
    by_cases hx : OnSide x
    · apply interior_point_pull horizontalShift
      have he : horizontalShift (kleinPoint (x,y)) = kleinPoint (half,y) := by
        change shiftXSquare (x,y) = _
        rcases hx with rfl | rfl <;> norm_num [shiftXSquare,plusHalf_zero,minusHalf_one]
      rw [he]
      exact interior_point_of_off_side (half,y) half_off_side h
    · exact interior_point_of_off_side (x,y) hx h
  rcases p with ⟨x,y⟩
  by_cases hy : OnSide y
  · apply interior_point_pull verticalShift
    change IsInteriorPoint (shiftYSquare (x,y))
    rcases hy with rfl | rfl
    · rw [shiftYSquare,ite_eq_left (by norm_num),plusHalf_zero]
      exact horizontal x half half_off_side
    · rw [shiftYSquare,ite_eq_right (by norm_num),minusHalf_one]
      exact horizontal (unitInterval.symm x) half half_off_side
  · exact horizontal x y hy

/-- The square quotient for the Klein bottle is a compact surface without
boundary. Half-period shifts move every seam point into an interior chart. -/
theorem klein_isClosedSurface : IsClosedSurface SurfaceKind.klein.Space := by
  refine ⟨inferInstance,inferInstance,?_⟩
  intro z
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  exact klein_interior_point p

end

end Paper2.Surfaces
