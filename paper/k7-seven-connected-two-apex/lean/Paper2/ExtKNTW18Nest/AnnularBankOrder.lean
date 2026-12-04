module

public import GraphMinor.Surface.Circle
public import GraphMinor.GM09.Section9
public import Paper2.ExtKNTW18Nest.EarBoundary
import Paper2.ExtKNTW18Nest.EarSchedule
import Paper2.ExtKNTW18Nest.EarOrder
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Topology Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

private theorem arcFullLength_eq_puncture (a : Circle) :
    arcOfLength a (2 * Real.pi) = ({a} : Set Circle)ᶜ := by
  ext z
  constructor
  · rintro hz hza
    have he : z = a := mem_singleton_iff.mp hza
    subst z
    exact (lt_irrefl (0 : ℝ)) ((circleCoordFrom_self a) ▸ hz.1)
  · intro hz
    exact ⟨Circle.angleDiff_pos (fun h => hz (mem_singleton_iff.mpr h.symm)),
      Circle.angleDiff_lt_two_pi a z⟩

private noncomputable def puncturedCircleChart (a : Circle) :
    (Ioo (0 : ℝ) 1 : Set ℝ) ≃ₜ (({a} : Set Circle)ᶜ : Set Circle) :=
  (homeomorphIooArcOfLength a Real.two_pi_pos le_rfl).trans
    (Homeomorph.setCongr (arcFullLength_eq_puncture a))

private theorem puncturedCircleChart_symm (a : Circle) (z : ↑(({a} : Set Circle)ᶜ)) :
    ((puncturedCircleChart a).symm z).1 = a.angleDiff z.1 / (2 * Real.pi) := rfl

/-- Angular coordinates are continuous away from their basepoint. -/
theorem continuousOn_angleDiff_off_base (a : Circle) :
    ContinuousOn a.angleDiff ({a} : Set Circle)ᶜ := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hc := continuous_subtype_val.comp (puncturedCircleChart a).symm.continuous
  have he : (fun z : ↑(({a} : Set Circle)ᶜ) => a.angleDiff z.1) =
      fun z => ((puncturedCircleChart a).symm z).1 * (2 * Real.pi) := by
    funext z
    rw [puncturedCircleChart_symm, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  rw [show (({a} : Set Circle)ᶜ).domRestrict a.angleDiff = _ from he]
  exact hc.mul continuous_const

/-- The angular order on a punctured bank lifts monotonically, up to
reversal, along any homeomorphism onto an arc of the opened cuff. -/
theorem punctured_bank_angle_order {a b : Circle} {I : Set Circle}
    (e : (({a} : Set Circle)ᶜ : Set Circle) ≃ₜ I) (hb : b ∉ I) :
    (∀ x y : ↑(({a} : Set Circle)ᶜ), a.angleDiff x.1 < a.angleDiff y.1 →
      b.angleDiff (e x).1 < b.angleDiff (e y).1) ∨
    (∀ x y : ↑(({a} : Set Circle)ᶜ), a.angleDiff x.1 < a.angleDiff y.1 →
      b.angleDiff (e y).1 < b.angleDiff (e x).1) := by
  let f (t : Ioo (0 : ℝ) 1) := b.angleDiff (e (puncturedCircleChart a t)).1
  have hmaps (t : Ioo (0 : ℝ) 1) : (e (puncturedCircleChart a t)).1 ∈ ({b} : Set Circle)ᶜ :=
    fun ht => hb ((mem_singleton_iff.mp ht) ▸ (e (puncturedCircleChart a t)).2)
  have hf : Continuous f := (continuousOn_angleDiff_off_base b).comp_continuous
    (continuous_subtype_val.comp (e.continuous.comp (puncturedCircleChart a).continuous)) hmaps
  have hi : Function.Injective f := fun x y h => (puncturedCircleChart a).injective
    (e.injective (Subtype.ext ((circleCoordFrom b).injective h)))
  have ht (x y : ↑(({a} : Set Circle)ᶜ)) (h : a.angleDiff x.1 < a.angleDiff y.1) :
      (puncturedCircleChart a).symm x < (puncturedCircleChart a).symm y := by
    change ((puncturedCircleChart a).symm x).1 < ((puncturedCircleChart a).symm y).1
    rw [puncturedCircleChart_symm, puncturedCircleChart_symm]
    exact div_lt_div_of_pos_right h Real.two_pi_pos
  let g (t : ℝ) := if ht : t ∈ Ioo (0 : ℝ) 1 then f ⟨t, ht⟩ else 0
  have hg_apply (t : Ioo (0 : ℝ) 1) : g t.1 = f t := by
    cases t with
    | mk t ht => simp only [g, dite_eq_left ht]
  have hg : ContinuousOn g (Ioo (0 : ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hf.congr (fun t => (hg_apply t).symm)
  have hgi : InjOn g (Ioo (0 : ℝ) 1) := by
    intro u hu v hv h
    exact congrArg Subtype.val (hi ((hg_apply ⟨u, hu⟩).symm.trans (h.trans (hg_apply ⟨v, hv⟩))))
  rcases hg.strictMonoOn_of_injOn_Ioo zero_lt_one hgi with h | h
  · left
    intro x y hxy
    simpa only [hg_apply, f, Homeomorph.apply_symm_apply] using
      h ((puncturedCircleChart a).symm x).2 ((puncturedCircleChart a).symm y).2 (ht x y hxy)
  · right
    intro x y hxy
    simpa only [hg_apply, f, Homeomorph.apply_symm_apply] using
      h ((puncturedCircleChart a).symm x).2 ((puncturedCircleChart a).symm y).2 (ht x y hxy)

/-- The bank homeomorphism from the opened disc compares its boundary
chart angles to those of the corresponding original bank. -/
theorem punctured_bank_order_under_projection {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    {C : Set T} {F : Set Y} (φ : Circle ≃ₜ C) (ζ : Circle ≃ₜ F) (f : Y → T)
    (a b : Circle) (e : (f ⁻¹' (C \ {(φ a).1}) : Set Y) ≃ₜ (C \ {(φ a).1} : Set T))
    (he : ∀ w, (e w).1 = f w.1) (hF : f ⁻¹' (C \ {(φ a).1}) ⊆ F)
    (hb : f (ζ b).1 ∉ C \ {(φ a).1}) :
    (∀ {x y u v : Circle}, x ≠ a → y ≠ a → f (ζ u).1 = (φ x).1 → f (ζ v).1 = (φ y).1 →
      a.angleDiff x < a.angleDiff y → b.angleDiff u < b.angleDiff v) ∨
    (∀ {x y u v : Circle}, x ≠ a → y ≠ a → f (ζ u).1 = (φ x).1 → f (ζ v).1 = (φ y).1 →
      a.angleDiff x < a.angleDiff y → b.angleDiff v < b.angleDiff u) := by
  let A := C \ {(φ a).1}
  let J := f ⁻¹' A
  let I : Set Circle := {u | (ζ u).1 ∈ J}
  have hφ (x : Circle) (hx : x ≠ a) : (φ x).1 ∈ A :=
    ⟨(φ x).2, fun hh => hx (φ.injective (Subtype.ext (mem_singleton_iff.mp hh)))⟩
  let φ' : (({a} : Set Circle)ᶜ : Set Circle) ≃ₜ A :=
    { toFun := fun x => ⟨(φ x).1, hφ x.1 x.2⟩
      invFun := fun y => ⟨φ.symm ⟨y.1, y.2.1⟩, fun h => y.2.2 (by
        rw [mem_singleton_iff, ← (mem_singleton_iff.mp h)]
        exact (congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, y.2.1⟩)).symm)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (congrArg (fun z : C => z.1)
        (φ.apply_symm_apply ⟨y.1, y.2.1⟩))
      continuous_toFun := (continuous_subtype_val.comp (φ.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  have hζ (y : J) : ζ.symm ⟨y.1, hF y.2⟩ ∈ I := by
    change (ζ (ζ.symm ⟨y.1, hF y.2⟩)).1 ∈ J
    rw [ζ.apply_symm_apply]
    exact y.2
  let ζ' : I ≃ₜ J :=
    { toFun := fun u => ⟨(ζ u).1, u.2⟩
      invFun := fun y => ⟨ζ.symm ⟨y.1, hF y.2⟩, hζ y⟩
      left_inv := fun u => Subtype.ext (ζ.symm_apply_apply u.1)
      right_inv := fun y => Subtype.ext (congrArg (fun z : F => z.1)
        (ζ.apply_symm_apply ⟨y.1, hF y.2⟩))
      continuous_toFun := (continuous_subtype_val.comp (ζ.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := (ζ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun y : J => hF y.2)).subtype_mk hζ }
  let k := (φ'.trans e.symm).trans ζ'.symm
  have hcoord {x u : Circle} (hx : x ≠ a) (hu : f (ζ u).1 = (φ x).1) :
      (k ⟨x, hx⟩).1 = u := by
    have hu' : u ∈ I := by
      change f (ζ u).1 ∈ A
      exact hu.symm ▸ hφ x hx
    have hϕ : φ' ⟨x, hx⟩ = e (ζ' ⟨u, hu'⟩) :=
      Subtype.ext ((he (ζ' ⟨u, hu'⟩)).trans hu).symm
    change (ζ'.symm (e.symm (φ' ⟨x, hx⟩))).1 = u
    rw [hϕ, e.symm_apply_apply, ζ'.symm_apply_apply]
  rcases punctured_bank_angle_order k (show b ∉ I from hb) with h | h
  · left
    intro x y u v hx hy hu hv hxy
    simpa only [hcoord hx hu, hcoord hy hv] using h ⟨x, hx⟩ ⟨y, hy⟩ hxy
  · right
    intro x y u v hx hy hu hv hxy
    simpa only [hcoord hx hu, hcoord hy hv] using h ⟨x, hx⟩ ⟨y, hy⟩ hxy

private theorem separated_ordConnected {I O : Set ℝ} (hI : OrdConnected I)
    (hO : OrdConnected O) (hdis : Disjoint I O) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ O) (hxy : x < y) :
    ∀ u ∈ I, ∀ v ∈ O, u < v := by
  intro u hu v hv
  have huy : u < y := lt_of_not_ge fun h =>
    Set.disjoint_left.mp hdis (hI.out hx hu ⟨hxy.le, h⟩) hy
  exact lt_of_not_ge fun h => Set.disjoint_left.mp hdis hu (hO.out hv hy ⟨h, huy.le⟩)

/-- A circle cut inside a slit line orders all the points of one
connected bank before all the points of the other. -/
theorem separated_bank_angle_orders {a : Circle} {I O : Set Circle}
    (hI : IsConnected I) (hO : IsConnected O) (hdis : Disjoint I O)
    (haI : a ∉ I) (haO : a ∉ O) :
    (∀ x ∈ I, ∀ y ∈ O, a.angleDiff x < a.angleDiff y) ∨
    (∀ x ∈ I, ∀ y ∈ O, a.angleDiff y < a.angleDiff x) := by
  have hI' := (hI.2.image a.angleDiff ((continuousOn_angleDiff_off_base a).mono
    (fun _ hz ht => haI ((mem_singleton_iff.mp ht) ▸ hz)))).ordConnected
  have hO' := (hO.2.image a.angleDiff ((continuousOn_angleDiff_off_base a).mono
    (fun _ hz ht => haO ((mem_singleton_iff.mp ht) ▸ hz)))).ordConnected
  have hd' : Disjoint (a.angleDiff '' I) (a.angleDiff '' O) := Set.disjoint_left.mpr (by
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact Set.disjoint_left.mp hdis hu ((circleCoordFrom a).injective he ▸ hv))
  obtain ⟨x, hx⟩ := hI.1
  obtain ⟨y, hy⟩ := hO.1
  have hxy : a.angleDiff x ≠ a.angleDiff y := fun he =>
    Set.disjoint_left.mp hd' (mem_image_of_mem _ hx) (he.symm ▸ mem_image_of_mem _ hy)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact Or.inl fun u hu v hv => separated_ordConnected hI' hO' hd'
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) h _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)
  · exact Or.inr fun u hu v hv => separated_ordConnected hO' hI' hd'.symm
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hx) h _ (mem_image_of_mem _ hv) _ (mem_image_of_mem _ hu)

private theorem clockwise_of_ordered_angles {V T : Type} [TopologicalSpace T]
    {ν : V → Set T} (hsingle : ∀ {v x y}, x ∈ ν v → y ∈ ν v → x = y)
    {Ω : CyclicPerm V} {C : Set T} {φ : Circle ≃ₜ C}
    (hag : SetAgreesWithOArcHomeo ν Ω C φ) {u v w : V}
    (hu : u ∈ Ω.bar) (hv : v ∈ Ω.bar) (hw : w ∈ Ω.bar) {a x y z : Circle}
    (hx : (φ x).1 ∈ ν u) (hy : (φ y).1 ∈ ν v) (hz : (φ z).1 ∈ ν w)
    (hxy : a.angleDiff x < a.angleDiff y) (hyz : a.angleDiff y < a.angleDiff z) :
    Ω.IsClockwise3 u v w := by
  have hne {v w : V} {y z : Circle} (hy : (φ y).1 ∈ ν v) (hz : (φ z).1 ∈ ν w)
      (hlt : a.angleDiff y < a.angleDiff z) : v ≠ w := by
    rintro rfl
    exact hlt.ne (congrArg a.angleDiff (φ.injective (Subtype.ext (hsingle hy hz))))
  rcases Ω.isClockwise3_trichotomy hu hv hw (hne hx hy hxy) (hne hx hz (hxy.trans hyz))
      (hne hy hz hyz) with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · have he := angleDiff_lt_of_isClockwise3_set hsingle hag h hx hz hy
    rw [angleDiff_eq_of_angleDiff (x := a) (a := x) (b := z),
      angleDiff_eq_of_angleDiff (x := a) (a := x) (b := y),
      ite_eq_left (hxy.trans hyz).le, ite_eq_left hxy.le] at he
    exact ((sub_lt_sub_right hyz _).not_gt he).elim

private theorem crosses_of_ordered_angles {V T : Type} [TopologicalSpace T]
    {ν : V → Set T} (hsingle : ∀ {v x y}, x ∈ ν v → y ∈ ν v → x = y)
    {Ω : CyclicPerm V} {C : Set T} {φ : Circle ≃ₜ C}
    (hag : SetAgreesWithOArcHomeo ν Ω C φ) {u₁ u₂ u₃ u₄ : V}
    (h₁ : u₁ ∈ Ω.bar) (h₂ : u₂ ∈ Ω.bar) (h₃ : u₃ ∈ Ω.bar) (h₄ : u₄ ∈ Ω.bar)
    {a z₁ z₂ z₃ z₄ : Circle} (hz₁ : (φ z₁).1 ∈ ν u₁) (hz₂ : (φ z₂).1 ∈ ν u₂)
    (hz₃ : (φ z₃).1 ∈ ν u₃) (hz₄ : (φ z₄).1 ∈ ν u₄)
    (h₁₂ : a.angleDiff z₁ < a.angleDiff z₂) (h₂₃ : a.angleDiff z₂ < a.angleDiff z₃)
    (h₃₄ : a.angleDiff z₃ < a.angleDiff z₄) : Ω.Crosses u₁ u₃ u₂ u₄ := by
  have h123 := clockwise_of_ordered_angles hsingle hag h₁ h₂ h₃ hz₁ hz₂ hz₃ h₁₂ h₂₃
  have h134 := clockwise_of_ordered_angles hsingle hag h₁ h₃ h₄ hz₁ hz₃ hz₄ (h₁₂.trans h₂₃) h₃₄
  have h341 := Ω.isClockwise3_rotate h134
  have h123' := Ω.isClockwise3_iff.mp h123
  have h341' := Ω.isClockwise3_iff.mp h341
  exact Ω.crosses_iff_interval.mpr (Or.inl
    ⟨⟨⟨h₂, fun h => h.elim h123'.1.symm h123'.2.2.1⟩, h123⟩,
      ⟨⟨h₄, fun h => h.elim h341'.1.symm h341'.2.2.1⟩, h341⟩⟩)

/-- The two crossing tests for a bank schedule follow from opposite
angle orders on separated banks. A seam basepoint may be on either
side of the two banks. -/
theorem ordered_bank_crosses {V T : Type} [TopologicalSpace T]
    {ν : V → Set T} (hsingle : ∀ {v x y}, x ∈ ν v → y ∈ ν v → x = y)
    {Ω : CyclicPerm V} {C : Set T} {φ : Circle ≃ₜ C} (hag : SetAgreesWithOArcHomeo ν Ω C φ)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : ∀ i, s i ∈ Ω.bar) (hr : ∀ i, r i ∈ Ω.bar)
    {a : Circle} (x : Fin (p + 1) → Circle) (y : Fin (q + 1) → Circle)
    (hx : ∀ i, (φ (x i)).1 ∈ ν (s i)) (hy : ∀ i, (φ (y i)).1 ∈ ν (r i))
    (hxx : StrictMono fun i => a.angleDiff (x i)) (hyy : StrictAnti fun i => a.angleDiff (y i))
    (hxy : (∀ i j, a.angleDiff (x i) < a.angleDiff (y j)) ∨
      (∀ i j, a.angleDiff (y j) < a.angleDiff (x i))) :
    (∀ {i j u v}, i < j → v < u → Ω.Crosses (r i) (s u) (r j) (s v)) ∧
    ∀ {i u v w}, u < v → v < w → Ω.Crosses (s u) (s w) (r i) (s v) := by
  rcases hxy with h | h
  · constructor
    · intro i j u v hij hvu
      exact CyclicPerm.Crosses.swap_right Ω (CyclicPerm.Crosses.swap_left Ω (CyclicPerm.Crosses.symm Ω
        (crosses_of_ordered_angles hsingle hag (hs v) (hs u) (hr j) (hr i)
          (hx v) (hx u) (hy j) (hy i) (hxx hvu) (h u j) (hyy hij))))
    · intro i u v w huv hvw
      exact CyclicPerm.Crosses.swap_right Ω
        (crosses_of_ordered_angles hsingle hag (hs u) (hs v) (hs w) (hr i)
          (hx u) (hx v) (hx w) (hy i) (hxx huv) (hxx hvw) (h w i))
  · constructor
    · intro i j u v hij hvu
      exact CyclicPerm.Crosses.symm Ω
        (crosses_of_ordered_angles hsingle hag (hr j) (hr i) (hs v) (hs u)
          (hy j) (hy i) (hx v) (hx u) (hyy hij) (h v i) (hxx hvu))
    · intro i u v w huv hvw
      exact CyclicPerm.Crosses.symm Ω
        (crosses_of_ordered_angles hsingle hag (hr i) (hs u) (hs v) (hs w)
          (hy i) (hx u) (hx v) (hx w) (h u i) (hxx huv) (hxx hvw))

/-- The pulled-back drawing in an opened disc is a rural society.
The cyclic order of this society reads the actual boundary points of
the opened disc in a circle chart. -/
theorem rural_society_of_opened_disc {Y : Type} [TopologicalSpace Y]
    (hY : IsSurface Y) (hdisc : IsClosedDisc (univ : Set Y)) (H : Drawing Y) :
    ∃ T : Society Y (Set Y), T.G = H.toGraph ∧ T.Ω.bar = H.V ∩ bd Y ∧ T.IsRuralSociety ∧
      ∃ φ : Circle ≃ₜ bd Y, SetAgreesWithOArcHomeo (fun y : Y => {y}) T.Ω (bd Y) φ := by
  obtain ⟨e₀⟩ := hdisc
  let e : Y ≃ₜ ClosedUnitDisc := (Homeomorph.Set.univ Y).symm.trans e₀.symm
  let f (y : Y) : EuclideanPlane := (e y).1
  let D := (ClosedUnitDisc : Set EuclideanPlane)
  have : T2Space Y := hY.2.1
  have : CompactSpace Y := hY.1
  have : Nonempty Y := ⟨e.symm ⟨0, by simp [ClosedUnitDisc]⟩⟩
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hD : IsClosedDisc D := ⟨Homeomorph.refl _⟩
  have hfd : range f = D := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).2
    · intro hw
      refine ⟨e.symm ⟨z, hw⟩, ?_⟩
      simp [f]
  have hfb : f '' bd Y = subBd D := by
    rw [subBd_eq_discBd_plane hD]
    rw [discBd]
    change (Subtype.val ∘ e) '' bd Y = _
    rw [image_comp, image_bd_homeomorph]
  let Γ₀ : GraphDrawing H.toGraph Y :=
    ⟨H, ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => Iff.rfl⟩⟩
  obtain ⟨Γ, hΓ, _, hΓv, _, _, _⟩ := GraphDrawing.transportOn Γ₀
    (isCompact_univ.of_isClosed_subset H.isClosed_U (subset_univ _))
    (f := f) hf.continuous.continuousOn hf.injective.injOn
  have hv (v : V(H.toGraph)) : vertexPt Γ v.1 = f v.1 :=
    (vertexEquiv_eq_vertexPt Γ v).symm.trans (hΓv v)
  obtain ⟨ζ, hζ⟩ := exists_isClockwiseDiscHomeo hD
  obtain ⟨Ω, hΩ, hag⟩ := exists_disc_boundary_order Γ H.finite_V hD ζ
  obtain ⟨T, hTG, hTΩ, hTr⟩ := rural_society_in_disc Γ H.finite_V H.finite_edges hD hζ hΩ hag
  have hΓD : graphInDisc Γ D = H.toGraph := by
    refine le_antisymm (graphInDisc_le Γ D) (le_graphInDisc_of_drawing Γ hD.isClosed le_rfl ?_)
    exact (graphDrawingSubgraphU_subset_drawing_U Γ _).trans
      (hΓ.symm ▸ hfd ▸ image_subset_range f _)
  have hpoint (v : Y) (hvV : v ∈ H.V) : graphDrawingVertexSet Γ v = {f v} := by
    rw [vertexSet_eq_vertexPt Γ hvV, hv ⟨v, hvV⟩]
  have hfr : subBd D = frontier D := Surface.subBd_eq_frontier D
  refine ⟨T, hTG.trans hΓD, ?_, hTr, ?_⟩
  · rw [hTΩ, hΩ, ← hfr, ← hfb]
    ext v
    refine ⟨fun ⟨hvV, hvbd⟩ => ⟨hvV, ?_⟩, fun ⟨hvV, hvbd⟩ => ⟨hvV, ?_⟩⟩
    · obtain ⟨w, hw, he⟩ := hvbd ((hpoint v hvV).symm ▸ mem_singleton (f v))
      exact hf.injective he ▸ hw
    · rw [hpoint v hvV]
      exact singleton_subset_iff.mpr (mem_image_of_mem f hvbd)
  · let ζ' := (ζ.trans (Homeomorph.setCongr hfb.symm)).trans (hf.homeomorphImage (bd Y)).symm
    have hpoint' (z : Circle) : f (ζ' z).1 = (ζ z).1 :=
      congrArg Subtype.val ((hf.homeomorphImage (bd Y)).apply_symm_apply _)
    refine ⟨ζ', ?_, ?_⟩
    · intro y hy
      have hy' : y ∈ Ω.bar := hTΩ ▸ hy
      obtain ⟨hyV, hyBd⟩ := hΩ ▸ hy'
      have hz : f y ∈ subBd D := (hfr.symm ▸ hyBd)
        ((hpoint y hyV).symm ▸ mem_singleton (f y))
      obtain ⟨v, hv, he⟩ := hfb.symm ▸ hz
      exact singleton_subset_iff.mpr (hf.injective he ▸ hv)
    · intro u v w h
      have h' : Ω.IsClockwise3 u v w := hTΩ ▸ h
      obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := hag.2 _ _ _ h'
      have point (y : Y) (hy : y ∈ [u, v, w]) (t : ℝ)
          (ht : (ζ (Circle.exp t)).1 ∈ graphDrawingVertexSet Γ y) :
          (ζ' (Circle.exp t)).1 ∈ ({y} : Set Y) := by
        have hyfull : y ∈ {y ∈ V(H.toGraph) | graphDrawingVertexSet Γ y ⊆ frontier D} :=
          hΩ ▸ h'.2.1 y hy
        have hyV : y ∈ H.V := hyfull.1
        rw [hpoint y hyV] at ht
        exact mem_singleton_iff.mpr (hf.injective ((hpoint' _).trans (mem_singleton_iff.mp ht)))
      exact ⟨a, b, c, hab, hbc, hca, point u (by simp) a ha,
        point v (by simp) b hb, point w (by simp) c hc⟩

private theorem clockwise_indexed_triple {V : Type} {Ω : CyclicPerm V} {n : ℕ}
    {t : Fin (n + 1) → V} (ht : Ω.IsClockwiseSeq (List.ofFn t)) {i j : Fin (n + 1)}
    (hi : 0 < i) (hij : i < j) : Ω.IsClockwise3 (t 0) (t i) (t j) := by
  let I : List (Fin (n + 1)) := [0, i, j]
  have hI : I.Pairwise (· < ·) := by simp [I, hi, hij, hi.trans hij]
  change Ω.IsClockwiseSeq (I.map t)
  apply ht.sublist
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have hincr : StrictMono (fun i : Fin I.length => I[i]) := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hI i j i.isLt j.isLt hij
  let e := (Fin.castOrderIso (List.length_map (f := t) (as := I))).toOrderEmbedding
  let f := (Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding
  refine ⟨e.trans ((OrderEmbedding.ofStrictMono _ hincr).trans f), ?_⟩
  intro i
  simp [e, f, -List.ofFn_succ]

/-- Each original clockwise boundary can be enumerated in increasing
angle order starting just after the chosen basepoint, or at the
basepoint when it is a boundary vertex. -/
theorem clockwise_enumeration_from_angle {V T : Type} [TopologicalSpace T]
    {ν : V → Set T} (hsingle : ∀ {v x y}, x ∈ ν v → y ∈ ν v → x = y)
    {Ω : CyclicPerm V} {C : Set T} {φ : Circle ≃ₜ C} (hag : SetAgreesWithOArcHomeo ν Ω C φ)
    (hne : Ω.bar.Nonempty) (a : Circle) (z : V → Circle) (hz : InjOn z Ω.bar)
    (hpoint : ∀ v ∈ Ω.bar, (φ (z v)).1 ∈ ν v) :
    ∃ (n : ℕ) (t : Fin (n + 1) → V), Function.Injective t ∧ range t = Ω.bar ∧
      Ω.IsClockwiseSeq (List.ofFn t) ∧ StrictMono (fun i => a.angleDiff (z (t i))) ∧
      (∀ v ∈ Ω.bar, z v = a → t 0 = v) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, huMin⟩ := exists_min_on_finite
    (Ω.finite_bar.image z) (hne.image z) a.angleDiff
  obtain ⟨n, t, h₀, ht, htr, htc⟩ := exists_clockwise_enumeration_from Ω hu
  have hm (v : V) (hv : v ∈ Ω.bar) : a.angleDiff (z (t 0)) ≤ a.angleDiff (z v) :=
    h₀.symm ▸ huMin (z v) (mem_image_of_mem z hv)
  have hmem (i : Fin (n + 1)) : t i ∈ Ω.bar := htr ▸ mem_range_self i
  refine ⟨n, t, ht, htr, htc, ?_, ?_⟩
  · intro i j hij
    have hdiff := (circleCoordFrom a).injective.ne (hz.ne (hmem i) (hmem j) (ht.ne hij.ne))
    by_cases hi : i = 0
    · subst i
      exact lt_of_le_of_ne (hm _ (hmem j)) hdiff
    · have htri := clockwise_indexed_triple htc (Fin.pos_iff_ne_zero.mpr hi) hij
      have hlt := angleDiff_lt_of_isClockwise3_set hsingle hag htri
        (hpoint _ (hmem 0)) (hpoint _ (hmem i)) (hpoint _ (hmem j))
      rw [angleDiff_eq_of_angleDiff (x := a) (a := z (t 0)) (b := z (t i)),
        angleDiff_eq_of_angleDiff (x := a) (a := z (t 0)) (b := z (t j)),
        ite_eq_left (hm _ (hmem i)), ite_eq_left (hm _ (hmem j))] at hlt
      linarith
  · intro v hv hza
    apply hz (hmem 0) hv
    apply (circleCoordFrom a).injective
    change a.angleDiff (z (t 0)) = a.angleDiff (z v)
    refine le_antisymm (hm v hv) ?_
    rw [hza]
    exact (show a.angleDiff a = 0 from circleCoordFrom_self a) ▸ Circle.angleDiff_nonneg a _

end Paper2.ExtKNTW18Nest
