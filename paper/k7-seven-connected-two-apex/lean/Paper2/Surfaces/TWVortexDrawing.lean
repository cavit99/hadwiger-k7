module

public import Paper2.Surfaces.TWRendition
import GraphMinor.GM12.Section4ChordGeometry
import GraphMinor.GM15.ChordMove
import GraphMinor.Surface.DiscPolygon
import GraphMinor.Surface.DiscMerge
import GraphMinor.Surface.Triangulate

/-! Draw a finite society inside its cell, with crossings and the prescribed
boundary positions. This realises the cell graph without altering its edges. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Function Metric

/-- Straight chords in disc coordinates draw any simple graph whose
vertices have distinct prescribed positions on the disc boundary. -/
theorem TWCrossingDrawing.exists_on_boundary {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (point : V ↪ S) (hPoint : ∀ v, point v ∈ discBd Δ) :
    ∃ D : TWCrossingDrawing S G, D.point = point ∧
      D.support ⊆ Δ ∧ ∀ e, D.line e \ range point ⊆ discInt Δ := by
  obtain ⟨f,g,chart⟩ := hΔ.exists_isChart
  let p := f ∘ point
  have hp (v) : p v ∈ sphere (0 : ℂ) 1 :=
    chart.bd ▸ mem_image_of_mem f (hPoint v)
  have hNorm (v) : ‖p v‖ = 1 := mem_sphere_zero_iff_norm.mp (hp v)
  have hInj : Injective p := fun x y h =>
    point.injective (chart.gh.injOn (discBd_subset Δ (hPoint x)) (discBd_subset Δ (hPoint y)) h)
  have hEnds (e : G.edgeSet) : ∃ x y, e.val = s(x,y) := by
    obtain ⟨⟨x,y⟩,_⟩ := e
    exact ⟨x,y,rfl⟩
  choose u v huv using hEnds
  let L (e : G.edgeSet) := segment ℝ (p (u e)) (p (v e))
  have hNe (e) : p (u e) ≠ p (v e) :=
    hInj.ne (G.mem_edgeSet.mp (huv e ▸ e.property)).ne
  have geom (e) := GM12.unit_chord_geometry (hNorm (u e)) (hNorm (v e)) (hNe e)
  have hLine (e) : IsLineWithEnds (g '' L e) (point (u e)) (point (v e)) := by
    have h := (geom e).1.image_injOn (chart.gc.mono (geom e).2.1) (chart.injOn.mono (geom e).2.1)
    rw [show g (p (u e)) = point (u e) from chart.gh (discBd_subset Δ (hPoint (u e))),
      show g (p (v e)) = point (v e) from chart.gh (discBd_subset Δ (hPoint (v e)))] at h
    exact h
  have hMeet (e) : (g '' L e) ∩ discBd Δ = {point (u e),point (v e)} := by
    rw [← chart.g_sphere,← chart.g_inter (geom e).2.1 sphere_subset_closedBall]
    rw [(geom e).2.2,image_insert_eq,image_singleton]
    rw [show g (p (u e)) = point (u e) from chart.gh (discBd_subset Δ (hPoint (u e))),
      show g (p (v e)) = point (v e) from chart.gh (discBd_subset Δ (hPoint (v e)))]
  let D : TWCrossingDrawing S G := {
    point := point
    line := fun e => g '' L e
    ends := by
      intro e x y h
      rcases Sym2.eq_iff.mp ((huv e).symm.trans h) with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · exact hu ▸ hv ▸ hLine e
      · exact hu ▸ hv ▸ (hLine e).symm
    line_vertices := by
      intro e x
      rw [huv e,Sym2.mem_iff]
      exact ⟨fun h => ((hMeet e).subset ⟨h,hPoint x⟩).imp
        (fun he => point.injective he) (fun he => point.injective he),fun h => by
          rcases h with h | h
          · exact h.symm ▸ (hLine e).left_mem
          · exact h.symm ▸ (hLine e).right_mem⟩
    finite_crossings := by
      intro e e' hne
      have hLines : line[ℝ, p (u e), p (v e)] ≠ line[ℝ, p (u e'), p (v e')] := by
        intro h
        have ha : p (u e') ∈ line[ℝ, p (u e), p (v e)] :=
          h.symm ▸ left_mem_affineSpan_pair ℝ _ _
        have hb : p (v e') ∈ line[ℝ, p (u e), p (v e)] :=
          h.symm ▸ right_mem_affineSpan_pair ℝ _ _
        have hu := (GM12.unit_circle_mem_line_iff (hNorm (u e)) (hNorm (v e)) (hNe e)
          (hNorm (u e'))).mp ha
        have hv := (GM12.unit_circle_mem_line_iff (hNorm (u e)) (hNorm (v e)) (hNe e)
          (hNorm (v e'))).mp hb
        have h' : s(u e,v e) = s(u e',v e') := by
          rcases hu.imp (fun h => hInj h) (fun h => hInj h) with hu | hu <;>
            rcases hv.imp (fun h => hInj h) (fun h => hInj h) with hv | hv
          · exact (hNe e' (congrArg p (hu.trans hv.symm))).elim
          · exact Sym2.eq_iff.mpr (Or.inl ⟨hu.symm,hv.symm⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨hv.symm,hu.symm⟩)
          · exact (hNe e' (congrArg p (hu.trans hv.symm))).elim
        exact hne (Subtype.ext ((huv e).trans (h'.trans (huv e').symm)))
      have hFinite : ((g '' L e) ∩ (g '' L e')).Finite := by
        rw [← chart.g_inter (geom e).2.1 (geom e').2.1]
        exact (GM12.finite_chord_inter_of_ne_lines hLines).image g
      exact hFinite.subset (inter_subset_inter sdiff_subset sdiff_subset) }
  refine ⟨D,rfl,?_,?_⟩
  · rintro x (⟨v,rfl⟩ | hx)
    · exact discBd_subset Δ (hPoint v)
    · obtain ⟨e,he⟩ := mem_iUnion.mp hx
      exact chart.g_subset (geom e).2.1 he
  · rintro e x ⟨hx,hOff⟩
    refine ⟨chart.g_subset (geom e).2.1 hx,fun hB => ?_⟩
    rcases (hMeet e).subset ⟨hx,hB⟩ with h | h
    · exact hOff ⟨u e,h.symm⟩
    · exact hOff ⟨v e,h.symm⟩

/-- Cut away a small cap missing the marked boundary points. Its
straight chord supplies infinitely many positions inside the old disc
that lie on the boundary of the smaller disc. -/
private theorem exists_subdisc_with_contacts {S : Type} [TopologicalSpace S]
    {Δ F : Set S} (hΔ : IsClosedDisc Δ) (hF : F.Finite) (hBd : F ⊆ discBd Δ) :
    ∃ K ⊆ Δ, IsClosedDisc K ∧ F ⊆ discBd K ∧ (discBd K \ discBd Δ).Infinite := by
  obtain ⟨f,g,c⟩ := hΔ.exists_isChart
  have hInfinite : (sphere (0 : ℂ) 1).Infinite :=
    isOArc_infinite (isClosedDisc_closedBall.2 ▸ isClosedDisc_closedBall.1.isOArc_discBd)
  obtain ⟨a,ha,haF⟩ := hInfinite.exists_notMem_finite (hF.image f)
  have hNorm := mem_sphere_zero_iff_norm.mp ha
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (by rw [hNorm]; exact one_ne_zero)
  let f' x := f x / a
  let g' z := g (z * a)
  have hMul (z : ℂ) : ‖z * a‖ = ‖z‖ := by rw [norm_mul,hNorm,mul_one]
  have hDiv (z : ℂ) : ‖z / a‖ = ‖z‖ := by rw [norm_div,hNorm,div_one]
  have hMulMem : MapsTo (· * a) (closedBall (0 : ℂ) 1) (closedBall 0 1) := by
    intro z hz
    exact mem_closedBall_zero_iff.mpr ((hMul z).symm ▸ mem_closedBall_zero_iff.mp hz)
  have c' : IsChart Δ f' g' := {
    hc := c.hc.div_const a
    gc := c.gc.comp (continuous_id.mul continuous_const).continuousOn hMulMem
    hm := fun x hx => mem_closedBall_zero_iff.mpr
      ((hDiv (f x)).symm ▸ mem_closedBall_zero_iff.mp (c.hm hx))
    gm := c.gm.comp hMulMem
    gh := fun x hx => by
      change g (f x / a * a) = x
      rw [div_mul_cancel₀ _ hne]
      exact c.gh hx
    hg := fun z hz => by
      change f (g (z * a)) / a = z
      rw [c.hg (hMulMem hz),mul_div_cancel_right₀ _ hne]
    bd := by
      apply Subset.antisymm
      · rintro z ⟨x,hx,rfl⟩
        exact mem_sphere_zero_iff_norm.mpr
          ((hDiv (f x)).trans (mem_sphere_zero_iff_norm.mp (c.bd ▸ mem_image_of_mem f hx)))
      · intro z hz
        have hz' : z * a ∈ sphere (0 : ℂ) 1 :=
          mem_sphere_zero_iff_norm.mpr ((hMul z).trans (mem_sphere_zero_iff_norm.mp hz))
        obtain ⟨x,hx,he⟩ := c.bd.symm ▸ hz'
        exact ⟨x,hx,by change f x / a = z; rw [he,mul_div_cancel_right₀ _ hne]⟩ }
  have hRe (z : ℂ) (hz : z ∈ f' '' F) : z.re < 1 := by
    obtain ⟨x,hx,rfl⟩ := hz
    have hNorm' := mem_sphere_zero_iff_norm.mp (c'.bd ▸ mem_image_of_mem f' (hBd hx))
    have hLe := (Complex.re_le_norm (f' x)).trans_eq hNorm'
    refine lt_of_le_of_ne hLe fun h => haF ⟨x,hx,?_⟩
    have hIm : (f' x).im = 0 := Complex.abs_re_eq_norm.mp (by simp [h,hNorm'])
    have he : f' x = 1 := Complex.ext (by simpa using h) (by simpa using hIm)
    change f x / a = 1 at he
    exact (div_eq_iff hne).mp he |>.trans (one_mul _)
  have exists_r {P : Set ℂ} (hP : P.Finite) :
      (∀ z ∈ P, z.re < 1) → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ P, z.re ≤ r := by
    induction P, hP using Set.Finite.induction_on with
    | empty =>
      exact fun _ => ⟨1/2,by norm_num,by norm_num,fun _ h => h.elim⟩
    | @insert z P _ _ ih =>
      intro h
      obtain ⟨r,hr,hr',hP⟩ := ih (fun y hy => h y (mem_insert_of_mem _ hy))
      refine ⟨max r z.re,hr.trans_le (le_max_left _ _),
        max_lt hr' (h z (mem_insert _ _)),?_⟩
      rintro y (rfl | hy)
      · exact le_max_right _ _
      · exact (hP y hy).trans (le_max_left _ _)
  obtain ⟨r,hr,hr',hrF⟩ := exists_r (hF.image f') hRe
  let P := GM15.leftClosedCap r
  have hP := GM15.isClosedDisc_leftClosedCap (show -1 < r by linarith) hr'.le
  have hSub := GM15.leftClosedCap_subset_closedBall r
  obtain ⟨hDisc,hDiscBd⟩ := c'.disc_g hSub hP.1
  have hMore : (discBd P \ sphere (0 : ℂ) 1).Infinite := by
    have hInj : Injective (fun t : ℝ => (⟨r,t⟩ : ℂ)) :=
      fun _ _ he => congrArg Complex.im he
    apply ((Set.Ioo_infinite (show -(1-r) < 1-r by linarith)).image hInj.injOn).mono
    rintro _ ⟨t,ht,rfl⟩
    have hLt : ‖(⟨r,t⟩ : ℂ)‖ < 1 := by
      have hEq : (⟨r,t⟩ : ℂ) = (r : ℂ) + (t : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hEq]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr]
      have hAbs : |t| < 1-r := abs_lt.mpr ht
      linarith
    refine ⟨hP.2.symm ▸ GM15.vertChord_subset_frontier
      ⟨mem_closedBall_zero_iff.mpr hLt.le,rfl⟩,?_⟩
    exact fun h => hLt.ne (mem_sphere_zero_iff_norm.mp h)
  refine ⟨g' '' P,c'.g_subset hSub,hDisc,?_,?_⟩
  · intro x hx
    have hF' := mem_image_of_mem f' hx
    have hSphere : f' x ∈ sphere (0 : ℂ) 1 := c'.bd ▸ mem_image_of_mem f' (hBd hx)
    rw [hDiscBd]
    exact ⟨f' x,hP.2.symm ▸ GM15.sphere_inter_subset_frontier
      ⟨hSphere,sphere_subset_closedBall hSphere,hrF _ hF'⟩,c'.gh (discBd_subset Δ (hBd hx))⟩
  · rw [hDiscBd,← c'.g_sphere,← c'.g_sdiff ((discBd_subset _).trans hSub) sphere_subset_closedBall]
    exact hMore.image (c'.injOn.mono (sdiff_subset.trans ((discBd_subset _).trans hSub)))

/-- A society may be drawn in its disc with any prescribed injection
on the boundary vertices. Every other vertex and every open edge
lies in the interior. -/
theorem TWCrossingDrawing.exists_in_disc {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} (hS : IsClosedSurface S)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) {B : Set V}
    (p : V → S) (hInj : InjOn p B) (hP : MapsTo p B (discBd Δ)) :
    ∃ D : TWCrossingDrawing S G,
      D.support ⊆ Δ ∧ (∀ x ∈ B, D.point x = p x) ∧
      (∀ x, D.point x ∈ discBd Δ ↔ x ∈ B) ∧
      ∀ e, D.line e \ range D.point ⊆ discInt Δ := by
  classical
  obtain ⟨K,hKΔ,hK,hBoundary,hPlaces⟩ :=
    exists_subdisc_with_contacts hΔ ((Set.toFinite B).image p) (image_subset_iff.mpr hP)
  let U := discBd K \ discBd Δ
  let : Infinite U := hPlaces.to_subtype
  let chooseInterior : (Bᶜ : Set V) ↪ U :=
    (Finite.equivFin (Bᶜ : Set V)).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding U))
  let q (v : V) := if hv : v ∈ B then p v else (chooseInterior ⟨v,hv⟩).val
  have hOn (v) (hv : v ∈ B) : q v = p v := dite_eq_left hv
  have hOffEq (v) (hv : v ∉ B) : q v = (chooseInterior ⟨v,hv⟩).val := dite_eq_right hv
  have hOff (v) (hv : v ∉ B) : q v ∈ U := (hOffEq v hv).symm ▸ (chooseInterior ⟨v,hv⟩).property
  have hRim (v) : q v ∈ discBd Δ ↔ v ∈ B := by
    constructor
    · intro h
      by_contra hv
      exact (hOff v hv).2 h
    · intro hv
      exact (hOn v hv).symm ▸ hP hv
  have hQ (v) : q v ∈ discBd K := by
    by_cases hv : v ∈ B
    · exact (hOn v hv).symm ▸ hBoundary (mem_image_of_mem p hv)
    · exact (hOff v hv).1
  have hQinj : Injective q := by
    intro x y he
    have hIff : x ∈ B ↔ y ∈ B := (hRim x).symm.trans (he ▸ (hRim y))
    by_cases hx : x ∈ B
    · exact hInj hx (hIff.mp hx) ((hOn x hx).symm.trans (he.trans (hOn y (hIff.mp hx))))
    · have hy := fun hy => hx (hIff.mpr hy)
      have hxy : chooseInterior ⟨x,hx⟩ = chooseInterior ⟨y,hy⟩ :=
        Subtype.ext ((hOffEq x hx).symm.trans (he.trans (hOffEq y hy)))
      exact congrArg Subtype.val (chooseInterior.injective hxy)
  obtain ⟨D,hPoint,hSupport,hEdges⟩ := TWCrossingDrawing.exists_on_boundary (G := G) hK ⟨q,hQinj⟩ hQ
  refine ⟨D,hSupport.trans hKΔ,?_,?_,?_⟩ <;> rw [hPoint]
  · exact hOn
  · exact hRim
  · exact fun e =>
    (hEdges e).trans (discInt_mono (fun x => (hS.2.2 x).isManifoldPoint) hK hKΔ)

end Paper2.Surfaces
