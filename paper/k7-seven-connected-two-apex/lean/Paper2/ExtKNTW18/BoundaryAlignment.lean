module

public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Basic
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM19.DiscRealize
import GraphMinor.GM22.Section7cAnnulus
import GraphMinor.Surface.OrientSign

/-! Align the common boundary of two rural neighbourhoods. The alignment
extends to an ambient map that preserves the direction on every inner disc. -/

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Function Metric GraphMinor GraphMinor.Surface GraphMinor.GM09

private theorem exists_circle_alignment {V : Type} {Ω : CyclicPerm V}
    {A B : Set EuclideanPlane} {ν μ : V → EuclideanPlane}
    {φ : Circle ≃ₜ A} {ψ : Circle ≃ₜ B}
    (hφ : AgreesWithOArcHomeo ν Ω A φ) (hψ : AgreesWithOArcHomeo μ Ω B ψ)
    (hν : InjOn ν Ω.bar) (hμ : InjOn μ Ω.bar) :
    ∃ σ : Circle ≃ₜ Circle, PreservesCircleOrientation σ ∧
      ∀ v (hv : v ∈ Ω.bar), (ψ (σ (φ.symm ⟨ν v, hφ.1 v hv⟩))).val = μ v := by
  let z (v : Ω.bar) := φ.symm ⟨ν v, hφ.1 _ v.2⟩
  let w (v : Ω.bar) := ψ.symm ⟨μ v, hψ.1 _ v.2⟩
  have markz (v : Ω.bar) : (φ (z v)).val = ν v := by simp [z]
  have markw (v : Ω.bar) : (ψ (w v)).val = μ v := by simp [w]
  have iz : Injective z := by
    intro a b he
    exact Subtype.ext (hν a.2 b.2 (by rw [← markz, ← markz, he]))
  have iw : Injective w := by
    intro a b he
    exact Subtype.ext (hμ a.2 b.2 (by rw [← markw, ← markw, he]))
  have hcyc {D : Set EuclideanPlane} {p : V → EuclideanPlane} {α : Circle ≃ₜ D}
      (hα : AgreesWithOArcHomeo p Ω D α) (a b c : Ω.bar)
      (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      GM19.CircleCyclic (α.symm ⟨p a, hα.1 _ a.2⟩)
        (α.symm ⟨p b, hα.1 _ b.2⟩) (α.symm ⟨p c, hα.1 _ c.2⟩) ↔
          Ω.IsClockwise3 a b c := by
    have of_clockwise (x y u : Ω.bar) (h : Ω.IsClockwise3 x y u) :
        GM19.CircleCyclic (α.symm ⟨p x, hα.1 _ x.2⟩)
          (α.symm ⟨p y, hα.1 _ y.2⟩) (α.symm ⟨p u, hα.1 _ u.2⟩) := by
      obtain ⟨x', y', u', hxy, hyu, hux, hx, hy, hu⟩ := hα.2 _ _ _ h
      have point (v : Ω.bar) {t : ℝ} (hv : (α (Circle.exp t)).val = p v) :
          α.symm ⟨p v, hα.1 _ v.2⟩ = Circle.exp t :=
        α.symm_apply_eq.mpr (Subtype.ext hv.symm)
      rw [point x hx, point y hy, point u hu]
      exact Surface.circleCyclic_exp_of_lt hxy hyu hux
    refine ⟨fun h => ?_, of_clockwise a b c⟩
    rcases Ω.isClockwise3_trichotomy a.2 b.2 c.2
      (fun he => hab (Subtype.ext he)) (fun he => hac (Subtype.ext he))
      (fun he => hbc (Subtype.ext he)) with h₀ | h₀
    · exact h₀.1
    · exact (GM19.cyclic_not_swap h (of_clockwise a c b h₀.1)).elim
  let : Finite Ω.bar := Ω.finite_bar.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Ω.bar
  obtain ⟨σ, hσ, he⟩ := GM22.exists_circle_match_of_cyclic (w ∘ e.symm) (z ∘ e.symm)
    (iw.comp e.symm.injective) (iz.comp e.symm.injective) (by
      intro i j k hij hjk hik
      simp only [Function.comp_apply, z, w]
      rw [hcyc hψ _ _ _ (e.symm.injective.ne hij) (e.symm.injective.ne hjk)
        (e.symm.injective.ne hik),
        hcyc hφ _ _ _ (e.symm.injective.ne hij) (e.symm.injective.ne hjk)
        (e.symm.injective.ne hik)])
  refine ⟨σ, hσ, fun v hv => ?_⟩
  have hm := he (e ⟨v, hv⟩)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at hm
  change (ψ (σ (z ⟨v, hv⟩))).val = μ v
  rw [hm, markw]

private theorem sign_same_of_one_disc {ω ω' : GM19.SurfaceOrientation ℂ} {A B : Set ℂ}
    (hA : IsClosedDisc A) (hB : IsClosedDisc B) (h : GM19.SignSame ω ω' A) :
    GM19.SignSame ω ω' B := by
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℂ)) |>.mp
    (hA.isCompact.union hB.isCompact).isBounded
  let R := max r 0 + 1
  have hpos : 0 < R := by dsimp [R]; positivity
  have hlt : r < R := by dsimp [R]; linarith [le_max_left r 0]
  obtain ⟨hd, hbd⟩ := isClosedDisc_closedBall_of_pos (0 : ℂ) hpos
  have hin : A ∪ B ⊆ closedBall (0 : ℂ) R \ discBd (closedBall (0 : ℂ) R) := by
    intro x hx
    have hx' := lt_of_le_of_lt (mem_closedBall.mp (hr hx)) hlt
    exact ⟨mem_closedBall.mpr hx'.le, fun h => hx'.ne (mem_sphere.mp (hbd ▸ h))⟩
  have h₁ := (GM19.sign_of_inner ω ω' hA hd (subset_union_left.trans hin)).1.mp h
  exact (GM19.sign_of_inner ω ω' hB hd (subset_union_right.trans hin)).1.mpr h₁

private theorem plane_homeo_of_boundaries {A B : Set EuclideanPlane}
    (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    {φ : Circle ≃ₜ subBd A} {ψ : Circle ≃ₜ subBd B}
    (hφ : IsClockwiseDiscHomeo A φ) (hψ : IsClockwiseDiscHomeo B ψ)
    {σ : Circle ≃ₜ Circle} (hσ : PreservesCircleOrientation σ) :
    ∃ (g : ℂ ≃ₜ ℂ),
      g '' (complexPlane.symm '' A) = complexPlane.symm '' B ∧
      (∀ w : Circle, g (complexPlane.symm (φ w).val) = complexPlane.symm (ψ (σ w)).val) ∧
      GM19.planeOrientation.IsPreservedBy g := by
  let A' := complexPlane.symm '' A
  let B' := complexPlane.symm '' B
  have haD : IsClosedDisc A' := isClosedDisc_symm_image_complexPlane hA
  have hbD : IsClosedDisc B' := isClosedDisc_symm_image_complexPlane hB
  let a (w : Circle) := complexPlane.symm (φ w).val
  let b (w : Circle) := complexPlane.symm (ψ w).val
  have ha : IsPosParam A' a := (isClockwiseDiscHomeo_iff_isPosParam hA rfl φ).mp hφ
  have hb : IsPosParam B' b := (isClockwiseDiscHomeo_iff_isPosParam hB rfl ψ).mp hψ
  have hbr : range (b ∘ σ) = discBd B' := by rw [range_comp, σ.surjective.range_eq, image_univ, hb.2.2.1]
  obtain ⟨g₁, h₁, hA'⟩ := exists_plane_extension haD ha.1 ha.2.1 ha.2.2.1
  obtain ⟨g₂, h₂, hB'⟩ := exists_plane_extension hbD (hb.1.comp σ.continuous)
    (hb.2.1.comp σ.injective) hbr
  let g := g₁.symm.trans g₂
  have hImg : g '' A' = B' := by
    rw [← hA', ← hB', image_image]
    simp [g]
  have hmap (w : Circle) : g (a w) = b (σ w) := by
    rw [← h₁ w]
    change g₂ (g₁.symm (g₁ w)) = _
    rw [g₁.symm_apply_apply, h₂ w]
    rfl
  have hSign : GM19.SignSame GM19.planeOrientation (GM19.pullOrientation GM19.planeOrientation g) A' := by
    intro x y z hx hy hz _ _ _
    have pre {p : ℂ} (hp : p ∈ discBd A') : ∃ i, a i = p := show p ∈ range a from ha.2.2.1.symm ▸ hp
    obtain ⟨x, rfl⟩ := pre hx
    obtain ⟨y, rfl⟩ := pre hy
    obtain ⟨z, rfl⟩ := pre hz
    change planePos (g '' A') (g (a x)) (g (a y)) (g (a z)) ↔ planePos A' (a x) (a y) (a z)
    rw [hImg, hmap, hmap, hmap, GM19.planePos_iff haD ha, GM19.planePos_iff hbD hb]
    exact GM19.circleCyclic_preserves hσ x y z
  exact ⟨g, hImg, hmap, fun D hd => sign_same_of_one_disc haD hd hSign⟩

private theorem clockwise_of_preserved {g : ℂ ≃ₜ ℂ}
    (hg : GM19.planeOrientation.IsPreservedBy g)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) {φ : Circle ≃ₜ subBd D}
    (hφ : IsClockwiseDiscHomeo D φ) (e : EuclideanPlane ≃ₜ EuclideanPlane)
    (he : ∀ x, complexPlane.symm (e x) = g (complexPlane.symm x))
    (ψ : Circle ≃ₜ subBd (e '' D)) (hψ : ∀ t, (ψ t).val = e (φ t).val) :
    IsClockwiseDiscHomeo (e '' D) ψ := by
  have hd : IsClosedDisc (e '' D) := (GM19.homeo_image_disc e hD).1
  rcases isClockwiseDiscHomeo_or_inv hd rfl ψ with h | h
  · exact h
  let H := complexPlane.symm '' D
  have hpH : IsClosedDisc H := isClosedDisc_symm_image_complexPlane hD
  have himg : complexPlane.symm '' (e '' D) = g '' H := by
    rw [image_image, image_image]
    exact congrArg (fun f : EuclideanPlane → ℂ => f '' D) (funext he)
  let a (t : Circle) := complexPlane.symm (φ t).val
  let b (t : Circle) := complexPlane.symm (((Homeomorph.inv Circle).trans ψ) t).val
  have ha : IsPosParam H a := (isClockwiseDiscHomeo_iff_isPosParam hD rfl φ).mp hφ
  have hb : IsPosParam (g '' H) b := himg ▸ (isClockwiseDiscHomeo_iff_isPosParam hd rfl _).mp h
  let i := Circle.exp 0
  let j := Circle.exp 1
  let k := Circle.exp 2
  have hcy : Surface.CircleCyclic i j k :=
    Surface.circleCyclic_exp_of_lt (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
  have hneq (t u : ℝ) (hne : t ≠ u) (hlt : |t - u| < 2 * Real.pi) :
      a (Circle.exp t) ≠ a (Circle.exp u) := ha.2.1.ne (circle_exp_ne hne hlt)
  have hbd (w : Circle) : a w ∈ discBd H := ha.2.2.1 ▸ mem_range_self w
  have hc := (hg H hpH _ _ _ (hbd i) (hbd j) (hbd k)
    (hneq 0 1 (by norm_num) (by norm_num; linarith [Real.pi_gt_three]))
    (hneq 1 2 (by norm_num) (by norm_num; linarith [Real.pi_gt_three]))
    (hneq 0 2 (by norm_num) (by norm_num; linarith [Real.pi_gt_three]))).mpr
    ((GM19.planePos_iff hpH ha i j k).mpr hcy)
  have hEq (w : Circle) : b w⁻¹ = g (a w) := by
    change complexPlane.symm (ψ ((w⁻¹)⁻¹)).val = _
    rw [inv_inv, hψ, he]
  rw [← hEq, ← hEq, ← hEq] at hc
  have hc' := (GM19.planePos_iff (himg ▸ isClosedDisc_symm_image_complexPlane hd) hb _ _ _).mp hc
  exact (Surface.not_circleCyclic_both hc' (Surface.circleCyclic_inv hcy)).elim

/-- The plane map aligning two marked clockwise boundaries also carries
any clockwise inner boundary to a clockwise boundary of its image disc. -/
theorem exists_plane_alignment {V : Type} {Ω : CyclicPerm V}
    {A B : Set EuclideanPlane} {ν μ : V → EuclideanPlane}
    {φ : Circle ≃ₜ subBd A} {ψ : Circle ≃ₜ subBd B}
    (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    (hcA : IsClockwiseDiscHomeo A φ) (hcB : IsClockwiseDiscHomeo B ψ)
    (hφ : AgreesWithOArcHomeo ν Ω (subBd A) φ) (hψ : AgreesWithOArcHomeo μ Ω (subBd B) ψ)
    (hν : InjOn ν Ω.bar) (hμ : InjOn μ Ω.bar) :
    ∃ e : EuclideanPlane ≃ₜ EuclideanPlane, e '' A = B ∧
      (∀ v ∈ Ω.bar, e (ν v) = μ v) ∧
      ∀ {D : Set EuclideanPlane} (_hD : IsClosedDisc D) {ξ : Circle ≃ₜ subBd D},
        IsClockwiseDiscHomeo D ξ →
        ∃ ξ' : Circle ≃ₜ subBd (e '' D), IsClockwiseDiscHomeo (e '' D) ξ' ∧
          ∀ t, (ξ' t).val = e (ξ t).val := by
  obtain ⟨σ, hσ, hmarks⟩ := exists_circle_alignment hφ hψ hν hμ
  obtain ⟨g, hg, hmap, hsign⟩ := plane_homeo_of_boundaries hA hB hcA hcB hσ
  let e := complexPlane.symm.toHomeomorph.trans (g.trans complexPlane.toHomeomorph)
  have he (x : EuclideanPlane) : complexPlane.symm (e x) = g (complexPlane.symm x) :=
    complexPlane.symm_apply_apply _
  have himg : e '' A = B := by
    rw [show e '' A = complexPlane '' (g '' (complexPlane.symm '' A)) by
      rw [image_image, image_image]; rfl, hg, image_image]
    simp
  refine ⟨e, himg, ?_, ?_⟩
  · intro v hv
    apply complexPlane.symm.injective
    rw [he]
    have hpoint : (φ (φ.symm ⟨ν v, hφ.1 v hv⟩)).val = ν v := by simp
    rw [← hpoint, hmap, hmarks v hv]
  · intro D hD ξ hc
    obtain ⟨hd, hb⟩ := GM19.homeo_image_disc e hD
    have hb' : subBd (e '' D) = e '' subBd D := by
      rw [subBd_eq_discBd_plane hd, subBd_eq_discBd_plane hD, hb]
    let η : subBd D ≃ₜ subBd (e '' D) :=
      (e.image (subBd D)).trans (Homeomorph.setCongr hb'.symm)
    let ξ' := ξ.trans η
    exact ⟨ξ', clockwise_of_preserved hsign hD hc e he ξ' (fun _ => rfl), fun _ => rfl⟩

end Paper2.ExtKNTW18
