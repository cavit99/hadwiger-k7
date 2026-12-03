module

public import Paper2.Integration.KomanDrawing
public import Paper2.Surfaces.External
import GraphMinor.GM11.Section3
import GraphMinor.Surface.PlaneDisc
import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Paper2.Integration.Koman

open GraphMinor Surface Set Topology
open Paper2.Surfaces
open Paper2.ExtLinkages.Koman

private def stripInterior : Set (ℝ × ℝ) := Ioo 0 576 ×ˢ Ioo 0 24

private theorem stripInterior_open : IsOpen stripInterior := isOpen_Ioo.prod isOpen_Ioo

private theorem cutRectangle_inside : cutRectangle ⊆ stripInterior := by
  rintro z ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem stripInterior_subset : stripInterior ⊆ stripRegion :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

private theorem project_eq_of_interior {z w : ℝ × ℝ}
    (hz : z ∈ stripInterior) (hw : w ∈ stripRegion) (h : project z = project w) : z = w := by
  have hz' := clip_coords (stripInterior_subset hz)
  have hw' := clip_coords hw
  change Quotient.mk stripSetoid (clip z) = Quotient.mk stripSetoid (clip w) at h
  have hr : rel (clip z) (clip w) := Quotient.exact h
  have hz₁ : ((clip z).1 : ℝ) = z.1 := congrArg Prod.fst hz'
  have hz₂ : ((clip z).2 : ℝ) = z.2 := congrArg Prod.snd hz'
  have hw₁ : ((clip w).1 : ℝ) = w.1 := congrArg Prod.fst hw'
  have hw₂ : ((clip w).2 : ℝ) = w.2 := congrArg Prod.snd hw'
  unfold rel onCuff at hr
  rw [hz₁,hz₂,hw₁,hw₂] at hr
  obtain ⟨hy,k,hx,hk⟩ := hr
  have hk' := hk.resolve_right (fun h => h.elim hz.2.1.ne' hz.2.2.ne)
  obtain ⟨j,rfl⟩ := hk'
  push_cast at hx
  have hj₁ : (-1 : ℝ) < j := by linarith [hz.1.2, hw.1.1]
  have hj₂ : (j : ℝ) < 1 := by linarith [hz.1.1, hw.1.2]
  have hj₁' : (-1 : ℤ) < j := by exact_mod_cast hj₁
  have hj₂' : j < (1 : ℤ) := by exact_mod_cast hj₂
  have hj : j = 0 := by omega
  subst j
  exact Prod.ext (by simpa only [Int.cast_zero,add_zero,mul_zero] using hx.symm) hy.symm

private theorem project_image_isOpen {A : Set (ℝ × ℝ)} (ho : IsOpen A) (hA : A ⊆ stripInterior) :
    IsOpen (project '' A) := by
  let q : Strip → KleinBottle := Quotient.mk stripSetoid
  have hPre : q ⁻¹' (project '' A) = stripPoint ⁻¹' A := by
    ext x
    have hx : stripPoint x ∈ stripRegion := ⟨x.1.property,x.2.property⟩
    have he : project (stripPoint x) = q x := by
      change Quotient.mk stripSetoid (clip (stripPoint x)) = Quotient.mk stripSetoid x
      congr 1
      have hh := clip_coords hx
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hh)) (Subtype.ext (congrArg Prod.snd hh))
    constructor
    · rintro ⟨p,hp,h⟩
      change stripPoint x ∈ A
      exact project_eq_of_interior (hA hp) hx (h.trans he.symm) ▸ hp
    · intro hp
      exact ⟨stripPoint x,hp,he⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  rw [← hq.isOpen_preimage, hPre]
  exact ho.preimage (continuous_subtype_val.prodMap continuous_subtype_val)

private theorem project_frontier : project '' frontier cutRectangle = frontier crossingDisc := by
  let : T2Space KleinBottle := kleinCoordinates.symm.isEmbedding.t2Space
  have hc : IsClosed cutRectangle := isClosed_Icc.prod isClosed_Icc
  have hd : IsClosed crossingDisc :=
    (((isCompact_Icc : IsCompact (Icc (456 : ℝ) 504)).prod
      (isCompact_Icc : IsCompact (Icc (6 : ℝ) 8))).image continuous_project).isClosed
  have hi : project '' interior cutRectangle = interior crossingDisc := by
    apply subset_antisymm
    · exact interior_maximal (image_mono interior_subset)
        (project_image_isOpen isOpen_interior (interior_subset.trans cutRectangle_inside))
    · intro q hq
      obtain ⟨z,hz,rfl⟩ := interior_subset hq
      refine ⟨z, ?_, rfl⟩
      let U := project ⁻¹' interior crossingDisc ∩ stripInterior
      have hU : IsOpen U := (isOpen_interior.preimage continuous_project).inter stripInterior_open
      have hsub : U ⊆ cutRectangle := by
        intro w ⟨hw,hw'⟩
        obtain ⟨p,hp,h⟩ := interior_subset hw
        exact project_eq_of_interior (cutRectangle_inside hp) (stripInterior_subset hw') h ▸ hp
      exact interior_maximal hsub hU ⟨hq,cutRectangle_inside hz⟩
  rw [frontier, frontier, hc.closure_eq, hd.closure_eq, ← hi]
  have hinj : InjOn project cutRectangle := fun z hz w hw he =>
    project_eq_of_interior (cutRectangle_inside hz) (stripInterior_subset (cutRectangle_inside hw)) he
  exact hinj.image_sdiff_subset interior_subset

private noncomputable def borderPoint (z : ℝ × ℝ) : SurfaceKind.klein.Space :=
  kleinCoordinates.symm (project z)

private noncomputable def mappedDisc : Set SurfaceKind.klein.Space :=
  kleinCoordinates.symm '' crossingDisc

private theorem borderPoint_inj : Set.InjOn borderPoint (frontier cutRectangle) := by
  intro z hz w hw h
  have hc : IsClosed cutRectangle := isClosed_Icc.prod isClosed_Icc
  have hsub : frontier cutRectangle ⊆ cutRectangle := by
    exact (frontier_subset_closure (s := cutRectangle)).trans hc.closure_eq.subset
  exact project_eq_of_interior (cutRectangle_inside (hsub hz))
    (stripInterior_subset (cutRectangle_inside (hsub hw))) (kleinCoordinates.symm.injective h)

private theorem borderPoint_image : borderPoint '' frontier cutRectangle = frontier mappedDisc := by
  rw [mappedDisc, ← kleinCoordinates.symm.image_frontier, ← project_frontier, Set.image_image]
  rfl

private noncomputable def clamp (r a : ℝ) : ℝ := min (max r 0) a

private theorem clamp_of_le_zero {r a : ℝ} (hr : r ≤ 0) (ha : 0 ≤ a) : clamp r a = 0 := by
  rw [clamp,max_eq_right hr,min_eq_left ha]

private theorem clamp_between {r a : ℝ} (hr : 0 ≤ r) (ha : r ≤ a) : clamp r a = r := by
  rw [clamp,max_eq_left hr,min_eq_left ha]

private theorem clamp_at_top {r a : ℝ} (ha : 0 ≤ a) (hr : a ≤ r) : clamp r a = a := by
  rw [clamp,max_eq_left (ha.trans hr),min_eq_right hr]

private noncomputable def perimeter (r : ℝ) : ℝ × ℝ :=
  (456 + clamp r 48 - clamp (r-50) 48, 6 + clamp (r-48) 2 - clamp (r-98) 2)

private theorem perimeter_continuous : Continuous perimeter := by
  unfold perimeter clamp
  fun_prop

private theorem perimeter_bottom {r : ℝ} (hr : 0 ≤ r) (h : r ≤ 48) :
    perimeter r = (456+r,6) := by
  rw [perimeter,clamp_between hr h,
    clamp_of_le_zero (by linarith : r-50 ≤ 0) (by norm_num),
    clamp_of_le_zero (by linarith : r-48 ≤ 0) (by norm_num),
    clamp_of_le_zero (by linarith : r-98 ≤ 0) (by norm_num)]
  simp

private theorem perimeter_right {r : ℝ} (hr : 48 ≤ r) (h : r ≤ 50) :
    perimeter r = (504,r-42) := by
  rw [perimeter,clamp_at_top (by norm_num) hr,
    clamp_of_le_zero (by linarith : r-50 ≤ 0) (by norm_num),
    clamp_between (by linarith : 0 ≤ r-48) (by linarith : r-48 ≤ 2),
    clamp_of_le_zero (by linarith : r-98 ≤ 0) (by norm_num)]
  apply Prod.ext <;> dsimp <;> ring

private theorem perimeter_top {r : ℝ} (hr : 50 ≤ r) (h : r ≤ 98) :
    perimeter r = (554-r,8) := by
  rw [perimeter,clamp_at_top (by norm_num) (by linarith : 48 ≤ r),
    clamp_between (by linarith : 0 ≤ r-50) (by linarith : r-50 ≤ 48),
    clamp_at_top (by norm_num) (by linarith : 2 ≤ r-48),
    clamp_of_le_zero (by linarith : r-98 ≤ 0) (by norm_num)]
  apply Prod.ext <;> dsimp <;> ring

private theorem perimeter_left {r : ℝ} (hr : 98 ≤ r) (h : r ≤ 100) :
    perimeter r = (456,106-r) := by
  rw [perimeter,clamp_at_top (by norm_num) (by linarith : 48 ≤ r),
    clamp_at_top (by norm_num) (by linarith : 48 ≤ r-50),
    clamp_at_top (by norm_num) (by linarith : 2 ≤ r-48),
    clamp_between (by linarith : 0 ≤ r-98) (by linarith : r-98 ≤ 2)]
  apply Prod.ext <;> dsimp <;> ring

private theorem perimeter_cases {r : ℝ} (hr : 0 ≤ r) (hr' : r < 100) :
    (r < 48 ∧ perimeter r = (456+r,6)) ∨
    (48 ≤ r ∧ r < 50 ∧ perimeter r = (504,r-42)) ∨
    (50 ≤ r ∧ r < 98 ∧ perimeter r = (554-r,8)) ∨
    (98 ≤ r ∧ perimeter r = (456,106-r)) := by
  rcases lt_or_ge r 48 with h | h
  · exact Or.inl ⟨h,perimeter_bottom hr h.le⟩
  rcases lt_or_ge r 50 with h' | h'
  · exact Or.inr (Or.inl ⟨h,h',perimeter_right h h'.le⟩)
  rcases lt_or_ge r 98 with h'' | h''
  · exact Or.inr (Or.inr (Or.inl ⟨h',h'',perimeter_top h' h''.le⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h'',perimeter_left h'' hr'.le⟩))

private theorem perimeter_inj : Set.InjOn perimeter (Ico 0 100) := by
  intro r hr t ht he
  rcases perimeter_cases hr.1 hr.2 with ⟨hr₁,er⟩ | ⟨hr₁,hr₂,er⟩ | ⟨hr₁,hr₂,er⟩ | ⟨hr₁,er⟩ <;>
    rcases perimeter_cases ht.1 ht.2 with ⟨ht₁,et⟩ | ⟨ht₁,ht₂,et⟩ | ⟨ht₁,ht₂,et⟩ | ⟨ht₁,et⟩ <;>
    rw [er,et,Prod.mk.injEq] at he <;>
    obtain ⟨hx,hy⟩ := he <;> linarith [hr.1,hr.2,ht.1,ht.2]

private theorem rect_frontier {z : ℝ × ℝ} :
    z ∈ frontier cutRectangle ↔
    (456 ≤ z.1 ∧ z.1 ≤ 504 ∧ z.2 = 6) ∨
    (6 ≤ z.2 ∧ z.2 ≤ 8 ∧ z.1 = 504) ∨
    (456 ≤ z.1 ∧ z.1 ≤ 504 ∧ z.2 = 8) ∨
    (6 ≤ z.2 ∧ z.2 ≤ 8 ∧ z.1 = 456) := by
  have hc : IsClosed cutRectangle := isClosed_Icc.prod isClosed_Icc
  rw [frontier, hc.closure_eq]
  unfold cutRectangle
  rw [interior_prod_eq, interior_Icc, interior_Icc]
  simp only [mem_sdiff, mem_prod, mem_Icc, mem_Ioo]
  rcases z with ⟨x,y⟩
  dsimp
  constructor
  · rintro ⟨⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩⟩,hn⟩
    rcases lt_or_eq_of_le hy₀ with hy | hy
    · rcases lt_or_eq_of_le hx₁ with hx | hx
      · rcases lt_or_eq_of_le hy₁ with hy' | hy'
        · rcases lt_or_eq_of_le hx₀ with hx' | hx'
          · exact (hn ⟨⟨hx',hx⟩,⟨hy,hy'⟩⟩).elim
          · exact Or.inr (Or.inr (Or.inr ⟨hy₀,hy₁,hx'.symm⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hx₀,hx₁,hy'⟩))
      · exact Or.inr (Or.inl ⟨hy₀,hy₁,hx⟩)
    · exact Or.inl ⟨hx₀,hx₁,hy.symm⟩
  · rintro (⟨hx₀,hx₁,rfl⟩ | ⟨hy₀,hy₁,rfl⟩ | ⟨hx₀,hx₁,rfl⟩ | ⟨hy₀,hy₁,rfl⟩)
    · exact ⟨⟨⟨hx₀,hx₁⟩,⟨by norm_num,by norm_num⟩⟩,fun h => (lt_irrefl _) h.2.1⟩
    · exact ⟨⟨⟨by norm_num,by norm_num⟩,⟨hy₀,hy₁⟩⟩,fun h => (lt_irrefl _) h.1.2⟩
    · exact ⟨⟨⟨hx₀,hx₁⟩,⟨by norm_num,by norm_num⟩⟩,fun h => (lt_irrefl _) h.2.2⟩
    · exact ⟨⟨⟨by norm_num,by norm_num⟩,⟨hy₀,hy₁⟩⟩,fun h => (lt_irrefl _) h.1.1⟩

private theorem perimeter_mem {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 100) :
    perimeter r ∈ frontier cutRectangle := by
  apply rect_frontier.mpr
  rcases lt_or_eq_of_le hr' with hh | rfl
  · rcases perimeter_cases hr hh with ⟨h₁,eq⟩ | ⟨h₁,h₂,eq⟩ | ⟨h₁,h₂,eq⟩ | ⟨h₁,eq⟩ <;> rw [eq]
    · exact Or.inl ⟨by dsimp; linarith,by dsimp; linarith,rfl⟩
    · exact Or.inr (Or.inl ⟨by dsimp; linarith,by dsimp; linarith,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by dsimp; linarith,by dsimp; linarith,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by dsimp; linarith,by dsimp; linarith,rfl⟩))
  · rw [perimeter_left (by norm_num) le_rfl]
    exact Or.inl ⟨by norm_num,by norm_num,by norm_num⟩

private theorem perimeter_surj {z : ℝ × ℝ} (hz : z ∈ frontier cutRectangle) :
    ∃ r ∈ Icc (0 : ℝ) 100, perimeter r = z := by
  rcases z with ⟨x,y⟩
  rcases rect_frontier.mp hz with ⟨h₀,h₁,hy⟩ | ⟨h₀,h₁,hx⟩ | ⟨h₀,h₁,hy⟩ | ⟨h₀,h₁,hx⟩
  · refine ⟨x-456,⟨by dsimp at *; linarith,by dsimp at *; linarith⟩,?_⟩
    rw [perimeter_bottom (by dsimp at *; linarith) (by dsimp at *; linarith)]
    exact Prod.ext (by dsimp; ring) hy.symm
  · refine ⟨y+42,⟨by dsimp at *; linarith,by dsimp at *; linarith⟩,?_⟩
    rw [perimeter_right (by dsimp at *; linarith) (by dsimp at *; linarith)]
    exact Prod.ext hx.symm (by dsimp; ring)
  · refine ⟨554-x,⟨by dsimp at *; linarith,by dsimp at *; linarith⟩,?_⟩
    rw [perimeter_top (by dsimp at *; linarith) (by dsimp at *; linarith)]
    exact Prod.ext (by dsimp; ring) hy.symm
  · refine ⟨106-y,⟨by dsimp at *; linarith,by dsimp at *; linarith⟩,?_⟩
    rw [perimeter_left (by dsimp at *; linarith) (by dsimp at *; linarith)]
    exact Prod.ext hx.symm (by dsimp; ring)

private noncomputable def boundaryPath : C(unitInterval, frontier cutRectangle) :=
  ⟨fun t => ⟨perimeter (100*t.val),
    perimeter_mem (by linarith [t.property.1]) (by linarith [t.property.2])⟩,
    (perimeter_continuous.comp (show Continuous (fun t : unitInterval => 100*t.val) by fun_prop)).subtype_mk _⟩

private theorem boundaryPath_closed : boundaryPath 0 = boundaryPath 1 := by
  apply Subtype.ext
  change perimeter (100 * (0 : ℝ)) = perimeter (100 * (1 : ℝ))
  rw [mul_zero,mul_one,perimeter_bottom le_rfl (by norm_num),perimeter_left (by norm_num) le_rfl]
  norm_num

private noncomputable def boundaryLoop : C(Circle, frontier cutRectangle) :=
  GM11.loopLift 1 boundaryPath boundaryPath_closed

private theorem boundaryLoop_inj : Function.Injective boundaryLoop := by
  intro a b h
  obtain ⟨s, rfl⟩ := GM11.arcParam_surjective 1 a
  obtain ⟨t, rfl⟩ := GM11.arcParam_surjective 1 b
  simp only [boundaryLoop,GM11.loopLift_apply] at h
  have hreduce (u : unitInterval) :
      ∃ v : unitInterval, v ≠ 1 ∧ boundaryPath u = boundaryPath v ∧
        GM11.arcParam 1 u = GM11.arcParam 1 v := by
    by_cases h₁ : u = 1
    · subst u
      exact ⟨0,zero_ne_one,boundaryPath_closed.symm,by simp⟩
    · exact ⟨u,h₁,rfl,rfl⟩
  obtain ⟨s',hs',he₁,ha⟩ := hreduce s
  obtain ⟨t',ht',he₂,hb⟩ := hreduce t
  rw [ha,hb]
  have hs : 100 * s'.val ∈ Ico (0 : ℝ) 100 :=
    ⟨by linarith [s'.property.1],by
      linarith [lt_of_le_of_ne s'.property.2 (fun hs => hs' (Subtype.ext hs))]⟩
  have ht : 100 * t'.val ∈ Ico (0 : ℝ) 100 :=
    ⟨by linarith [t'.property.1],by
      linarith [lt_of_le_of_ne t'.property.2 (fun ht => ht' (Subtype.ext ht))]⟩
  have hst := perimeter_inj hs ht (congrArg Subtype.val (he₁.symm.trans (h.trans he₂)))
  have hs_eq : s' = t' := Subtype.ext (by linarith)
  rw [hs_eq]

private theorem boundaryLoop_surj : Function.Surjective boundaryLoop := by
  intro z
  obtain ⟨r,hr,he⟩ := perimeter_surj z.property
  let t : unitInterval := ⟨r/100,by linarith [hr.1],by linarith [hr.2]⟩
  refine ⟨GM11.arcParam 1 t,?_⟩
  rw [boundaryLoop, GM11.loopLift_apply]
  apply Subtype.ext
  change perimeter (100 * (r/100)) = z.val
  rw [show 100 * (r/100) = r by ring]
  exact he

private noncomputable def rectangleRim : Circle ≃ₜ frontier cutRectangle :=
  (Equiv.ofBijective boundaryLoop ⟨boundaryLoop_inj,boundaryLoop_surj⟩).toHomeomorphOfContinuousClosed
    boundaryLoop.continuous boundaryLoop.continuous.isClosedMap

private noncomputable def imageRim : frontier cutRectangle ≃ₜ frontier mappedDisc := by
  let f : frontier cutRectangle → SurfaceKind.klein.Space := borderPoint ∘ Subtype.val
  have hc : Continuous f :=
    kleinCoordinates.symm.continuous.comp (continuous_project.comp continuous_subtype_val)
  have hi : Function.Injective f := fun z w h =>
    Subtype.ext (borderPoint_inj z.property w.property h)
  have hcRect : IsCompact cutRectangle := isCompact_Icc.prod isCompact_Icc
  have hsub : frontier cutRectangle ⊆ cutRectangle :=
    (frontier_subset_closure (s := cutRectangle)).trans hcRect.isClosed.closure_eq.subset
  let : CompactSpace (frontier cutRectangle) := isCompact_iff_compactSpace.mp
    (hcRect.of_isClosed_subset isClosed_frontier hsub)
  exact ((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr ((range_comp borderPoint Subtype.val).trans (by rw [Subtype.range_val, borderPoint_image])))

private noncomputable def portParameter (i : Fin 4) : unitInterval :=
  ⟨(![12/100,18/100,74/100,90/100] : Fin 4 → ℝ) i, by fin_cases i <;> norm_num,
    by fin_cases i <;> norm_num⟩

private noncomputable def portAngle (i : Fin 4) : ℝ := 2 * Real.pi * (portParameter i).val

private theorem portAngle_mono : StrictMono portAngle := by
  intro i j h
  apply mul_lt_mul_of_pos_left _ (by positivity)
  change (![12/100,18/100,74/100,90/100] : Fin 4 → ℝ) i <
    (![12/100,18/100,74/100,90/100] : Fin 4 → ℝ) j
  fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num

private theorem portAngle_wrap (i : Fin 4) : portAngle i < portAngle 0 + 2 * Real.pi := by
  unfold portAngle
  have h₀ : 0 < (portParameter 0).val := by norm_num [portParameter]
  have hᵢ := (portParameter i).property.2
  nlinarith [Real.pi_pos]

private theorem portPoint (i : Fin 4) :
    (rectangleRim (Circle.exp (portAngle i))).val = realPoint (rim[i.val]?.getD (0,0)) := by
  rw [← show GM11.arcParam 1 (portParameter i) = Circle.exp (portAngle i) by
    rw [GM11.arcParam_apply,one_mul,portAngle]]
  change (boundaryLoop (GM11.arcParam 1 (portParameter i))).val = _
  rw [boundaryLoop,GM11.loopLift_apply]
  change perimeter (100 * (portParameter i).val) = _
  fin_cases i
  · change perimeter (100 * (portParameter 0).val) = _
    rw [show 100*(portParameter 0).val = 12 by norm_num [portParameter],
      perimeter_bottom (by norm_num) (by norm_num)]
    norm_num [rim,realPoint]
  · change perimeter (100 * (portParameter 1).val) = _
    rw [show 100*(portParameter 1).val = 18 by norm_num [portParameter],
      perimeter_bottom (by norm_num) (by norm_num)]
    norm_num [rim,realPoint]
  · change perimeter (100 * (portParameter 2).val) = _
    rw [show 100*(portParameter 2).val = 74 by norm_num [portParameter],
      perimeter_top (by norm_num) (by norm_num)]
    norm_num [rim,realPoint]
  · change perimeter (100 * (portParameter 3).val) = _
    rw [show 100*(portParameter 3).val = 90 by norm_num [portParameter],
      perimeter_top (by norm_num) (by norm_num)]
    norm_num [rim,realPoint]

/-- Koman's two templates in the precise surface and label types of Section 3. -/
theorem koman1969 : ∃
    (D : SimpleDrawing .klein kleinCut) (Δ : Set SurfaceKind.klein.Space),
    IsClosedDisc Δ ∧
    Δ ∩ D.drawing.U = range (fun i : Fin 4 => (D.vertex (Fin.natAdd 7 i)).val) ∧
    ∃ (param : Circle ≃ₜ frontier Δ) (angle : Fin 4 → ℝ),
      StrictMono angle ∧ (∀ i, angle i < angle 0 + 2 * Real.pi) ∧
      ∀ i, (param (Circle.exp (angle i))).val = (D.vertex (Fin.natAdd 7 i)).val := by
  obtain ⟨D,hV,hU⟩ := kleinCut_drawing
  have hΔ := (crossingDisc_isClosedDisc.image kleinCoordinates.symm.continuous.continuousOn
    kleinCoordinates.continuous.continuousOn (fun _ _ => kleinCoordinates.apply_symm_apply _)).1
  refine ⟨D,mappedDisc,hΔ,?_,
    rectangleRim.trans imageRim,portAngle,portAngle_mono,portAngle_wrap,?_⟩
  · rw [mappedDisc,hU,← Set.image_inter kleinCoordinates.symm.injective,crossingDisc_contacts]
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      have h : ∃ i : Fin 4, rim[i.val]?.getD (0,0) = p := by
        simp only [rim,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        · exact ⟨3,rfl⟩
      obtain ⟨i,hi⟩ := h
      exact ⟨i,(hV i).trans (congrArg sitePoint hi)⟩
    · rintro ⟨i,rfl⟩
      change (D.vertex (Fin.natAdd 7 i)).val ∈ _
      rw [hV]
      refine ⟨_,⟨rim[i.val]?.getD (0,0),?_,rfl⟩,rfl⟩
      fin_cases i <;> decide
  · intro i
    rw [hV]
    change borderPoint ((rectangleRim (Circle.exp (portAngle i))).val) = _
    rw [portPoint]
    rfl

end Paper2.Integration.Koman
