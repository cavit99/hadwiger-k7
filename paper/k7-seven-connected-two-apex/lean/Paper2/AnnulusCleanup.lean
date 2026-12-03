module

public import Paper2.KNTWSections

/-! Make the two boundary circles of an annular drawing meet only
the prescribed portal points, without moving those points. -/

@[expose] public section

namespace Paper2

open GraphMinor Set SimpleGraph Topology

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

namespace AnnulusCleanup

def band : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

noncomputable def direction (z : ℂ) : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹ * z

theorem direction_norm {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  unfold direction
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

theorem norm_mul_direction {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) * direction z = z := by
  unfold direction
  rw [mul_inv_cancel_left₀]
  exact_mod_cast norm_ne_zero_iff.mpr hz

theorem direction_scalar {r : ℝ} {w : ℂ} (hr : 0 < r) (hw : ‖w‖ = 1) :
    direction ((r : ℂ) * w) = w := by
  unfold direction
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hw, mul_one, inv_mul_cancel_left₀]
  exact_mod_cast hr.ne'

theorem band_nonzero {z : ℂ} (hz : z ∈ band) : z ≠ 0 := by
  intro he
  have h := hz.1
  rw [he, norm_zero] at h
  norm_num at h

theorem direction_continuousOn : ContinuousOn direction band := by
  have hc : Continuous (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) := by fun_prop
  have hi := hc.continuousOn.inv₀ (s := band) (fun z hz => by
    exact_mod_cast norm_ne_zero_iff.mpr (band_nonzero hz))
  exact hi.mul continuous_id.continuousOn

noncomputable def displacement (markers : Fin k → ℂ) (u : ℂ) : ℝ :=
  min 1 (∏ i, ‖u - markers i‖) / 2

theorem displacement_bounds (markers : Fin k → ℂ) (u : ℂ) :
    0 ≤ displacement markers u ∧ displacement markers u ≤ 1 / 2 := by
  unfold displacement
  exact ⟨div_nonneg (le_min zero_le_one (Finset.prod_nonneg (fun _ _ => norm_nonneg _))) (by norm_num),
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)⟩

theorem displacement_zero_iff (markers : Fin k → ℂ) (u : ℂ) :
    displacement markers u = 0 ↔ u ∈ range markers := by
  classical
  unfold displacement
  rw [div_eq_zero_iff, or_iff_left_of_imp (by norm_num : (2 : ℝ) = 0 → _)]
  have hnonneg : 0 ≤ ∏ i, ‖u - markers i‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hmin : min 1 (∏ i, ‖u - markers i‖) = 0 ↔ (∏ i, ‖u - markers i‖) = 0 := by
    constructor
    · intro h
      rcases (lt_or_eq_of_le hnonneg) with hp | hp
      · exact ((lt_min zero_lt_one hp).ne h.symm).elim
      · exact hp.symm
    · intro h
      simp [h]
  rw [hmin, Finset.prod_eq_zero_iff]
  simp [norm_eq_zero, sub_eq_zero, Set.mem_range, eq_comm]

theorem displacement_continuous (markers : Fin k → ℂ) : Continuous (displacement markers) := by
  unfold displacement
  fun_prop

noncomputable def radialPosition (lower upper : Fin k → ℂ) (z : ℂ) : ℝ :=
  1 + (‖z‖ - (1 - displacement lower (direction z))) /
    ((2 + displacement upper (direction z)) - (1 - displacement lower (direction z)))

noncomputable def cleanMap (lower upper : Fin k → ℂ) (z : ℂ) : ℂ :=
  (radialPosition lower upper z : ℂ) * direction z

theorem radialPosition_bounds (lower upper : Fin k → ℂ) {z : ℂ} (hz : z ∈ band) :
    1 ≤ radialPosition lower upper z ∧ radialPosition lower upper z ≤ 2 := by
  change 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 at hz
  have hlo := (displacement_bounds lower (direction z)).1
  have hup := (displacement_bounds upper (direction z)).1
  have hd : 0 < (2 + displacement upper (direction z)) - (1 - displacement lower (direction z)) := by
    linarith
  unfold radialPosition
  constructor
  · have h : 0 ≤ ‖z‖ - (1 - displacement lower (direction z)) := by linarith [hz.1]
    linarith [div_nonneg h hd.le]
  · have h : (‖z‖ - (1 - displacement lower (direction z))) /
        ((2 + displacement upper (direction z)) - (1 - displacement lower (direction z))) ≤ 1 := by
      rw [div_le_iff₀ hd]
      linarith [hz.2]
    linarith

theorem cleanMap_norm (lower upper : Fin k → ℂ) {z : ℂ} (hz : z ∈ band) :
    ‖cleanMap lower upper z‖ = radialPosition lower upper z := by
  unfold cleanMap
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (radialPosition_bounds lower upper hz).1),
    direction_norm (band_nonzero hz), mul_one]

theorem cleanMap_continuousOn (lower upper : Fin k → ℂ) :
    ContinuousOn (cleanMap lower upper) band := by
  have hlo := (displacement_continuous lower).comp_continuousOn direction_continuousOn
  have hup := (displacement_continuous upper).comp_continuousOn direction_continuousOn
  have hL := continuousOn_const (c := (1 : ℝ)) |>.sub hlo
  have hU := continuousOn_const (c := (2 : ℝ)) |>.add hup
  have hden : ∀ z ∈ band, (2 + displacement upper (direction z)) -
      (1 - displacement lower (direction z)) ≠ 0 := by
    intro z _
    have hlo := (displacement_bounds lower (direction z)).1
    have hup := (displacement_bounds upper (direction z)).1
    linarith
  have hp : ContinuousOn (radialPosition lower upper) band :=
    (continuousOn_const (c := (1 : ℝ))).add ((continuous_norm.continuousOn.sub hL).div (hU.sub hL) hden)
  exact (Complex.continuous_ofReal.comp_continuousOn hp).mul direction_continuousOn

theorem cleanMap_injOn (lower upper : Fin k → ℂ) : InjOn (cleanMap lower upper) band := by
  intro x hx y hy he
  have ha : direction (cleanMap lower upper x) = direction x :=
    direction_scalar (zero_lt_one.trans_le (radialPosition_bounds lower upper hx).1)
      (direction_norm (band_nonzero hx))
  have hb : direction (cleanMap lower upper y) = direction y :=
    direction_scalar (zero_lt_one.trans_le (radialPosition_bounds lower upper hy).1)
      (direction_norm (band_nonzero hy))
  have hd := ha.symm.trans ((congrArg direction he).trans hb)
  have hn := (cleanMap_norm lower upper hx).symm.trans
    ((congrArg norm he).trans (cleanMap_norm lower upper hy))
  unfold radialPosition at hn
  rw [hd] at hn
  have hlo := (displacement_bounds lower (direction y)).1
  have hup := (displacement_bounds upper (direction y)).1
  have hden : (2 + displacement upper (direction y)) -
      (1 - displacement lower (direction y)) ≠ 0 := by linarith
  have h := (div_left_inj' hden).mp ((add_left_cancel hn) :
    (‖x‖ - (1 - displacement lower (direction y))) /
        ((2 + displacement upper (direction y)) - (1 - displacement lower (direction y))) =
      (‖y‖ - (1 - displacement lower (direction y))) /
        ((2 + displacement upper (direction y)) - (1 - displacement lower (direction y))))
  have hr : ‖x‖ = ‖y‖ := by linarith
  rw [← norm_mul_direction (band_nonzero hx), ← norm_mul_direction (band_nonzero hy), hd, hr]



theorem cleanMap_left_iff (lower upper : Fin k → ℂ) {z : ℂ} (hz : z ∈ band) :
    ‖cleanMap lower upper z‖ = 1 ↔ ‖z‖ = 1 ∧ direction z ∈ range lower := by
  change 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 at hz
  rw [cleanMap_norm lower upper hz, radialPosition, add_eq_left, div_eq_zero_iff]
  have hlo := (displacement_bounds lower (direction z)).1
  have hup := (displacement_bounds upper (direction z)).1
  have hden : (2 + displacement upper (direction z)) -
      (1 - displacement lower (direction z)) ≠ 0 := by linarith
  rw [or_iff_left hden, ← displacement_zero_iff]
  constructor
  · intro h
    exact ⟨by linarith [hz.1], by linarith [hz.1]⟩
  · rintro ⟨h, h'⟩
    rw [h, h']
    norm_num

theorem cleanMap_right_iff (lower upper : Fin k → ℂ) {z : ℂ} (hz : z ∈ band) :
    ‖cleanMap lower upper z‖ = 2 ↔ ‖z‖ = 2 ∧ direction z ∈ range upper := by
  change 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 at hz
  rw [cleanMap_norm lower upper hz, radialPosition]
  have hlo := (displacement_bounds lower (direction z)).1
  have hup := (displacement_bounds upper (direction z)).1
  have hden : (2 + displacement upper (direction z)) -
      (1 - displacement lower (direction z)) ≠ 0 := by linarith
  rw [← displacement_zero_iff]
  constructor
  · intro h
    have hq : (‖z‖ - (1 - displacement lower (direction z))) /
        ((2 + displacement upper (direction z)) - (1 - displacement lower (direction z))) = 1 := by
      linarith
    rw [div_eq_iff hden, one_mul] at hq
    exact ⟨by linarith [hz.2], by linarith [hz.2]⟩
  · rintro ⟨h, h'⟩
    rw [h, h', add_zero]
    have hd : (2 : ℝ) - (1 - displacement lower (direction z)) ≠ 0 := by linarith
    rw [div_self hd]
    norm_num

theorem cleanMap_fixed {lower upper : Fin k → ℂ} {z : ℂ} (hz : z ∈ band)
    (h : ‖cleanMap lower upper z‖ = ‖z‖) : cleanMap lower upper z = z := by
  rw [cleanMap_norm lower upper hz] at h
  rw [cleanMap, h, norm_mul_direction (band_nonzero hz)]

private theorem image_line {Z : Set ℂ} {x y : ℂ} (h : Surface.IsLineWithEnds Z x y)
    {f : ℂ → ℂ} (hc : ContinuousOn f Z) (hi : InjOn f Z) :
    Surface.IsLineWithEnds (f '' Z) (f x) (f y) := by
  obtain ⟨e, h₀, h₁⟩ := h
  let γ : unitInterval → ℂ := fun t => f (e t).val
  have cont : Continuous γ :=
    hc.comp_continuous (continuous_subtype_val.comp e.continuous) fun t => (e t).property
  have inj : Function.Injective γ := fun a b h =>
    e.injective (Subtype.ext (hi (e a).property (e b).property h))
  have hγ : range γ = f '' Z := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨(e t).val, (e t).property, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨e.symm ⟨z, hz⟩, by simp [γ]⟩
  let homeo := (cont.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hγ)
  exact ⟨homeo, congrArg f h₀, congrArg f h₁⟩

/-- Move a finite plane embedding by a continuous injection defined on
a set containing the entire drawing. -/
def mapEmbedding {A : Set V} (E : HP25.PlaneEmbedding G A) {K : Set ℂ} {f : ℂ → ℂ}
    (hc : ContinuousOn f K) (hi : InjOn f K) (hE : E.U ⊆ K) :
    HP25.PlaneEmbedding G A where
  pt := f ∘ E.pt
  line u v := f '' E.line u v
  finite := E.finite
  injOn := fun x hx y hy h =>
    E.injOn hx hy (hi (hE (Or.inl ⟨x, hx, rfl⟩)) (hE (Or.inl ⟨y, hy, rfl⟩)) h)
  line_comm := fun u v => congrArg (Set.image f) (E.line_comm u v)
  isLine := by
    intro u hu v hv h
    have sub : E.line u v ⊆ K := fun _ hz => hE (Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu,
      mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, mem_iUnion.mpr ⟨h, hz⟩⟩⟩⟩⟩))
    exact image_line (E.isLine u hu v hv h) (hc.mono sub) (hi.mono sub)
  inter := by
    intro u hu v hv x hx y hy h₁ h₂ hn z hz
    obtain ⟨⟨z₁, hz₁, rfl⟩, z₂, hz₂, he⟩ := hz
    have h1 : z₁ ∈ K := hE (Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu,
      mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, mem_iUnion.mpr ⟨h₁, hz₁⟩⟩⟩⟩⟩))
    have h2 : z₂ ∈ K := hE (Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx,
      mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, mem_iUnion.mpr ⟨h₂, hz₂⟩⟩⟩⟩⟩))
    have eq := hi h2 h1 he
    obtain ⟨p, hp, hpz⟩ := E.inter u hu v hv x hx y hy h₁ h₂ hn ⟨hz₁, eq ▸ hz₂⟩
    exact ⟨p, hp, congrArg f hpz⟩
  avoid := by
    intro u hu v hv hadj w hw ⟨z, hz, he⟩
    have h1 : z ∈ K := hE (Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu,
      mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, mem_iUnion.mpr ⟨hadj, hz⟩⟩⟩⟩⟩))
    have h2 : E.pt w ∈ K := hE (Or.inl ⟨w, hw, rfl⟩)
    exact E.avoid u hu v hv hadj w hw (hi h1 h2 he ▸ hz)

theorem mapEmbedding_U {A : Set V} (E : HP25.PlaneEmbedding G A) {K : Set ℂ} {f : ℂ → ℂ}
    (hc : ContinuousOn f K) (hi : InjOn f K) (hE : E.U ⊆ K) :
    (mapEmbedding E hc hi hE).U = f '' E.U := by
  simp only [HP25.PlaneEmbedding.U, mapEmbedding, Set.image_union, Set.image_iUnion,
    Set.image_comp]

end AnnulusCleanup


/-- An annular section drawing with exact intersection at both boundary
circles. The underlying embedding retains the prescribed cyclic orders. -/
structure SectionRailBoundary.CleanCylinderDrawing (R : SectionRailBoundary G k) where
  drawing : R.CylinderDrawing
  left_only : drawing.embedding.U ∩ {z : ℂ | ‖z‖ = 1} = range (drawing.embedding.pt ∘ R.left)
  right_only : drawing.embedding.U ∩ {z : ℂ | ‖z‖ = 2} = range (drawing.embedding.pt ∘ R.right)

namespace SectionRailBoundary

open AnnulusCleanup

variable {R : SectionRailBoundary G k}

theorem norm_of_clockwise {r : ℝ} {p : Fin k → ℂ}
    (h : ClockwiseCircleOrder r p) (hr : 0 ≤ r) (i : Fin k) : ‖p i‖ = r := by
  obtain ⟨θ, _, _, hθ⟩ := h
  rw [hθ i, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, Complex.norm_exp]
  simp [Complex.mul_re]

/-- Clear both circles without changing the prescribed portal points.
This does not match their angular coordinates to those of an adjacent
section. -/
noncomputable def CylinderDrawing.clean (C : R.CylinderDrawing) : R.CleanCylinderDrawing := by
  let E := C.embedding
  let p := E.pt ∘ R.left
  let q := E.pt ∘ R.right
  let lower := direction ∘ p
  let upper := direction ∘ q
  let f := cleanMap lower upper
  let A := mapEmbedding E (cleanMap_continuousOn lower upper)
    (cleanMap_injOn lower upper) C.contained
  have image : A.U = f '' E.U := mapEmbedding_U _ _ _ _
  have hpU (i : Fin k) : p i ∈ E.U :=
    Or.inl ⟨R.left i, R.within i (R.left_mem_rail i), rfl⟩
  have hqU (i : Fin k) : q i ∈ E.U :=
    Or.inl ⟨R.right i, R.within i (R.right_mem_rail i), rfl⟩
  have hp (i : Fin k) : ‖p i‖ = 1 := norm_of_clockwise C.inner_order zero_le_one i
  have hq (i : Fin k) : ‖q i‖ = 2 := norm_of_clockwise C.outer_order (by norm_num) i
  have fixp (i : Fin k) : f (p i) = p i := by
    have h := (cleanMap_left_iff lower upper (C.contained (hpU i))).mpr ⟨hp i, i, rfl⟩
    exact cleanMap_fixed (C.contained (hpU i)) (h.trans (hp i).symm)
  have fixq (i : Fin k) : f (q i) = q i := by
    have h := (cleanMap_right_iff lower upper (C.contained (hqU i))).mpr ⟨hq i, i, rfl⟩
    exact cleanMap_fixed (C.contained (hqU i)) (h.trans (hq i).symm)
  have compL : A.pt ∘ R.left = p := funext fixp
  have compR : A.pt ∘ R.right = q := funext fixq
  refine {
    drawing := {
      embedding := A
      contained := ?_
      inner_order := compL.symm ▸ C.inner_order
      outer_order := compR.symm ▸ C.outer_order }
    left_only := ?_
    right_only := ?_ }
  · rw [image]
    rintro _ ⟨z, hz, rfl⟩
    change f z ∈ band
    change 1 ≤ ‖f z‖ ∧ ‖f z‖ ≤ 2
    change 1 ≤ ‖cleanMap lower upper z‖ ∧ ‖cleanMap lower upper z‖ ≤ 2
    rw [cleanMap_norm lower upper (C.contained hz)]
    exact radialPosition_bounds lower upper (C.contained hz)
  · change A.U ∩ {z : ℂ | ‖z‖ = 1} = range (A.pt ∘ R.left)
    rw [image, compL]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨z, hz, rfl⟩, hr⟩
      obtain ⟨hn, i, ho⟩ := (cleanMap_left_iff lower upper (C.contained hz)).mp hr
      have he : z = p i := by
        calc
          z = (‖z‖ : ℂ) * direction z := (norm_mul_direction (band_nonzero (C.contained hz))).symm
          _ = (‖p i‖ : ℂ) * direction (p i) := by
            change direction (p i) = direction z at ho
            rw [ho, hp i, hn]
          _ = p i := norm_mul_direction (band_nonzero (C.contained (hpU i)))
      exact ⟨i, by rw [he, fixp]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨p i, hpU i, fixp i⟩, hp i⟩
  · change A.U ∩ {z : ℂ | ‖z‖ = 2} = range (A.pt ∘ R.right)
    rw [image, compR]
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨z, hz, rfl⟩, hr⟩
      obtain ⟨hn, i, ho⟩ := (cleanMap_right_iff lower upper (C.contained hz)).mp hr
      have he : z = q i := by
        calc
          z = (‖z‖ : ℂ) * direction z := (norm_mul_direction (band_nonzero (C.contained hz))).symm
          _ = (‖q i‖ : ℂ) * direction (q i) := by
            change direction (q i) = direction z at ho
            rw [ho, hq i, hn]
          _ = q i := norm_mul_direction (band_nonzero (C.contained (hqU i)))
      exact ⟨i, by rw [he, fixq]⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨q i, hqU i, fixq i⟩, hq i⟩

end SectionRailBoundary

end Paper2
