module

public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The local chart that replaces a vertex by an edge. The collapse is
linear on the three intervals of each horizontal fibre. Away from the
horizontal split edge it is a homeomorphism onto the punctured square. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSplitChart

open Set Topology

abbrev Coord := Icc (-1 : ℝ) 1
abbrev Box := Coord × Coord

def point : Box := (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)

def splitEdge : Set Box :=
  {p | p.2.val = 0 ∧ p.1.val ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}

noncomputable section

def gap (y : ℝ) : ℝ := (1 - |y|) / 2

def scale (y : ℝ) : ℝ := 1 - gap y

def cut (y : ℝ) : ℝ := scale y * y ^ 2 + gap y

def clip (b x : ℝ) : ℝ := min b (max (-b) x)

def fibre (y x : ℝ) : ℝ :=
  (x - clip (cut y) x) / scale y + clip (cut y) x * y ^ 2 / cut y

private theorem scale_pos (y : ℝ) : 0 < scale y := by
  unfold scale gap
  linarith [abs_nonneg y]

private theorem gap_nonneg (y : Coord) : 0 ≤ gap y.val := by
  have habs := abs_le.mpr y.property
  unfold gap
  linarith

private theorem cut_pos (y : Coord) : 0 < cut y.val := by
  by_cases hy : y.val = 0
  · simp [cut, gap, hy]
  · exact add_pos_of_pos_of_nonneg (mul_pos (scale_pos _) (sq_pos_of_ne_zero hy))
      (gap_nonneg y)

private theorem cut_le_one (y : Coord) : cut y.val ≤ 1 := by
  have habs : |y.val| ≤ 1 := abs_le.mpr y.property
  have hs : y.val ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (abs_nonneg y.val) (by norm_num : (0 : ℝ) ≤ 1)).mpr habs
  have hm := mul_le_mul_of_nonneg_left hs (scale_pos y.val).le
  unfold cut scale at *
  linarith

private theorem clip_bounds {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : clip b x ∈ Icc (-b) b :=
  ⟨le_min (by linarith) (le_max_left ..), min_le_left ..⟩

private theorem clip_at {b x : ℝ} (hx : x ∈ Icc (-b) b) : clip b x = x := by
  simp [clip, max_eq_right hx.1, min_eq_right hx.2]

private theorem clip_left {b x : ℝ} (hb : 0 ≤ b) (hx : x ≤ -b) : clip b x = -b := by
  rw [clip, max_eq_left hx, min_eq_right (by linarith)]

private theorem clip_right {b x : ℝ} (hx : b ≤ x) : clip b x = b := by
  exact min_eq_left (hx.trans (le_max_right ..))

private theorem clip_neg {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : clip b (-x) = -clip b x := by
  rcases le_or_gt x (-b) with h | h
  · rw [clip_left hb h, clip_right (by linarith)]
    ring
  rcases le_or_gt x b with h' | h'
  · rw [clip_at ⟨h.le,h'⟩, clip_at ⟨by linarith,by linarith⟩]
  · rw [clip_right h'.le, clip_left hb (by linarith)]

private theorem clip_drop {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    x - clip b x = max 0 (x - b) + min 0 (x + b) := by
  rcases le_or_gt x (-b) with h | h
  · rw [clip_left hb h, max_eq_left (by linarith), min_eq_right (by linarith)]
    ring
  rcases le_or_gt x b with h' | h'
  · rw [clip_at ⟨h.le,h'⟩, max_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  · rw [clip_right h'.le, max_eq_right (by linarith), min_eq_left (by linarith)]
    ring

private theorem monotone_fibre (y : Coord) : Monotone (fibre y.val) := by
  intro x x' h
  have hb := (cut_pos y).le
  have hClip : clip (cut y.val) x ≤ clip (cut y.val) x' :=
    min_le_min_left _ (max_le_max_left _ h)
  have hDrop : x - clip (cut y.val) x ≤ x' - clip (cut y.val) x' := by
    rw [clip_drop hb, clip_drop hb]
    exact add_le_add (max_le_max_left _ (sub_le_sub_right h _))
      (min_le_min_left _ (add_le_add h le_rfl))
  exact add_le_add (div_le_div_of_nonneg_right hDrop (scale_pos _).le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hClip (sq_nonneg _)) hb)

private theorem fibre_at_left (y : Coord) : fibre y.val (-1) = -1 := by
  rw [fibre, clip_left (cut_pos y).le (by linarith [cut_le_one y])]
  field_simp [(scale_pos y.val).ne', (cut_pos y).ne']
  unfold cut scale
  ring

private theorem fibre_at_right (y : Coord) : fibre y.val 1 = 1 := by
  rw [fibre, clip_right (cut_le_one y)]
  field_simp [(scale_pos y.val).ne', (cut_pos y).ne']
  unfold cut scale
  ring

theorem continuous_fibre (y : Coord) : Continuous (fibre y.val) := by
  unfold fibre clip
  fun_prop

theorem fibre_eq_iff (y : Coord) (x x' : ℝ) :
    fibre y.val x = fibre y.val x' ↔
      x = x' ∨ y.val = 0 ∧ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧
        x' ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  have ordered : ∀ a b : ℝ, a < b → fibre y.val a = fibre y.val b →
      y.val = 0 ∧ a ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧
        b ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    intro a b h hEq
    let r := cut y.val
    have hr : 0 < r := cut_pos y
    have hClip : clip r a ≤ clip r b := min_le_min_left _ (max_le_max_left _ h.le)
    have hDrop : a - clip r a ≤ b - clip r b := by
      rw [clip_drop hr.le, clip_drop hr.le]
      exact add_le_add (max_le_max_left _ (sub_le_sub_right h.le _))
        (min_le_min_left _ (add_le_add h.le le_rfl))
    have hh : (a - clip r a) / scale y.val = (b - clip r b) / scale y.val ∧
        clip r a * y.val ^ 2 / r = clip r b * y.val ^ 2 / r := by
      have h₁ := div_le_div_of_nonneg_right hDrop (scale_pos y.val).le
      have h₂ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hClip (sq_nonneg y.val)) hr.le
      change (a - clip r a) / scale y.val + clip r a * y.val ^ 2 / r =
        (b - clip r b) / scale y.val + clip r b * y.val ^ 2 / r at hEq
      exact ⟨by linarith, by linarith⟩
    have hDrop' : a - clip r a = b - clip r b :=
      (div_left_inj' (scale_pos y.val).ne').mp hh.1
    have hy : y.val = 0 := by
      by_contra hNe
      have hClip' : clip r a = clip r b := (mul_right_cancel₀ (pow_ne_zero _ hNe))
        ((div_left_inj' hr.ne').mp hh.2)
      linarith
    have hr' : r = 1 / 2 := by norm_num [r, cut, gap, hy]
    have ha : -r ≤ a := by
      by_contra! hNeg
      rw [clip_left hr.le hNeg.le] at hDrop'
      rcases le_or_gt b (-r) with h₁ | h₁
      · rw [clip_left hr.le h₁] at hDrop'
        linarith
      · have hb : -r ≤ clip r b := (clip_bounds hr.le b).1
        have hb' : clip r b ≤ b := min_le_of_right_le (max_le h₁.le le_rfl)
        linarith
    have hb : b ≤ r := by
      by_contra! hPos
      rw [clip_right hPos.le] at hDrop'
      rcases le_or_gt r a with h₁ | h₁
      · rw [clip_right h₁] at hDrop'
        linarith
      · have ha' : clip r a = a := clip_at ⟨ha,h₁.le⟩
        linarith
    rw [hr'] at ha hb
    exact ⟨hy, ⟨ha,h.le.trans hb⟩, ⟨ha.trans h.le,hb⟩⟩
  constructor
  · intro h
    rcases lt_trichotomy x x' with hlt | he | hgt
    · exact Or.inr (ordered x x' hlt h)
    · exact Or.inl he
    · obtain ⟨hy, hx', hx⟩ := ordered x' x hgt h.symm
      exact Or.inr ⟨hy,hx,hx'⟩
  · rintro (rfl | ⟨hy,hx,hx'⟩)
    · rfl
    · have hCut : cut 0 = 1 / 2 := by norm_num [cut, gap]
      rw [hy]
      simp only [fibre, hCut, clip_at hx, clip_at hx', sub_self]
      norm_num

theorem fibre_mapsTo (y : Coord) : MapsTo (fibre y.val) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
  intro x hx
  constructor
  · have h := monotone_fibre y hx.1
    rwa [fibre_at_left] at h
  · have h := monotone_fibre y hx.2
    rwa [fibre_at_right] at h

def collapse (p : Box) : Box :=
  (⟨fibre p.2.val p.1.val, fibre_mapsTo p.2 p.1.property⟩, p.2)

theorem continuous_collapse : Continuous collapse := by
  apply Continuous.prodMk _ continuous_snd
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun p : Box => fibre p.2.val p.1.val)
  have hScale : Continuous fun p : Box => scale p.2.val := by unfold scale gap; fun_prop
  have hCut : Continuous fun p : Box => cut p.2.val := by unfold cut scale gap; fun_prop
  have hClip : Continuous fun p : Box => clip (cut p.2.val) p.1.val := by unfold clip; fun_prop
  have hX : Continuous fun p : Box => p.1.val := continuous_subtype_val.comp continuous_fst
  have hYSq : Continuous fun p : Box => p.2.val ^ 2 := by fun_prop
  unfold fibre
  exact ((hX.sub hClip).div₀ hScale (fun p => (scale_pos p.2.val).ne')).add
    ((hClip.mul hYSq).div₀ hCut (fun p => (cut_pos p.2).ne'))

theorem collapse_surjective : Function.Surjective collapse := by
  intro p
  have h := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    (continuous_fibre p.2).continuousOn
  rw [fibre_at_left, fibre_at_right] at h
  obtain ⟨x,hx,he⟩ := h p.1.property
  exact ⟨(⟨x,hx⟩,p.2), Prod.ext (Subtype.ext he) rfl⟩

private theorem fibre_zero (y : Coord) : fibre y.val 0 = 0 := by
  simp [fibre, clip_at (show (0 : ℝ) ∈ Icc (-cut y.val) (cut y.val) from
    ⟨by linarith [cut_pos y], (cut_pos y).le⟩)]

theorem collapse_first_sign (p : Box) :
    (0 ≤ p.1.val → 0 ≤ (collapse p).1.val) ∧
      (p.1.val ≤ 0 → (collapse p).1.val ≤ 0) := by
  constructor
  · intro h
    simpa only [collapse,fibre_zero] using monotone_fibre p.2 h
  · intro h
    simpa only [collapse,fibre_zero] using monotone_fibre p.2 h

theorem collapse_eq_point (p : Box) : collapse p = point ↔ p ∈ splitEdge := by
  constructor
  · intro h
    have hy : p.2.val = 0 := congrArg (fun p : Box => p.2.val) h
    have hx : fibre p.2.val p.1.val = fibre p.2.val 0 :=
      (congrArg (fun p : Box => p.1.val) h).trans (fibre_zero p.2).symm
    rcases (fibre_eq_iff _ _ _).mp hx with hx | hx
    · simp [splitEdge, hy, hx]
    · exact ⟨hy,hx.2.1⟩
  · rintro ⟨hy,hx⟩
    have he := (fibre_eq_iff p.2 p.1.val 0).mpr (Or.inr ⟨hy,hx,by norm_num⟩)
    exact Prod.ext (Subtype.ext (he.trans (fibre_zero p.2))) (Subtype.ext hy)

theorem collapse_injOn : InjOn collapse (splitEdgeᶜ : Set Box) := by
  rintro ⟨x,y⟩ hp ⟨x',y'⟩ _ h
  have hy : y = y' := congrArg Prod.snd h
  subst y'
  have he : fibre y.val x.val = fibre y.val x'.val :=
    congrArg (fun p : Box => p.1.val) h
  rcases (fibre_eq_iff y _ _).mp he with he | he
  · exact Prod.ext (Subtype.ext he) rfl
  · exact (hp ⟨he.1,he.2.1⟩).elim

/-- Restriction away from the segment gives the inverse of the chart
insertion. The whole collapse is continuous, including on the segment. -/
def collapseHomeomorph : ↥(splitEdgeᶜ : Set Box) ≃ₜ ↥({point}ᶜ : Set Box) := by
  have hPreimage : collapse ⁻¹' ({point}ᶜ : Set Box) = (splitEdgeᶜ : Set Box) := by
    ext p
    simpa only [mem_preimage, mem_compl_iff, mem_singleton_iff] using
      not_congr (collapse_eq_point p)
  let f := ({point}ᶜ : Set Box).restrictPreimage collapse
  have hContinuous : Continuous f := continuous_collapse.restrictPreimage
  have hClosed : IsClosedMap f := continuous_collapse.isClosedMap.restrictPreimage _
  have hBijective : Function.Bijective f := by
    constructor
    · intro p q he
      exact Subtype.ext (collapse_injOn (hPreimage ▸ p.property)
        (hPreimage ▸ q.property) (congrArg Subtype.val he))
    · intro p
      obtain ⟨q,hq⟩ := collapse_surjective p.val
      have hqMem : collapse q ∈ ({point}ᶜ : Set Box) := hq.symm ▸ p.property
      exact ⟨⟨q,hqMem⟩, Subtype.ext hq⟩
  exact (Homeomorph.setCongr hPreimage.symm).trans
    ((Equiv.ofBijective f hBijective).toHomeomorphOfContinuousClosed hContinuous hClosed)

/-- Along a nonvertical ray on the positive side, the first coordinate
of the inverse chart is the affine branch as soon as the original first
coordinate exceeds the square of the height. -/
theorem inverse_right_of_height_sq_lt {p : Box} (h : p.2.val ^ 2 < (collapse p).1.val) :
    p.1.val = scale p.2.val * (collapse p).1.val + gap p.2.val := by
  let y := p.2
  have hr := cut_pos y
  have ha := scale_pos y.val
  have hRight : cut y.val ≤ p.1.val := by
    by_contra! hn
    have he : fibre y.val (cut y.val) = y.val ^ 2 := by
      rw [fibre, clip_right le_rfl, sub_self, zero_div, zero_add, mul_div_cancel_left₀ _ hr.ne']
    exact (not_lt_of_ge (he ▸ monotone_fibre y hn.le)) h
  have he : (collapse p).1.val = (p.1.val - gap y.val) / scale y.val := by
    change fibre y.val p.1.val = _
    rw [fibre, clip_right hRight]
    field_simp [hr.ne', ha.ne']
    unfold cut
    ring
  rw [he]
  field_simp [ha.ne']
  ring

theorem inverse_left_of_lt_neg_height_sq {p : Box} (h : (collapse p).1.val < -p.2.val ^ 2) :
    p.1.val = scale p.2.val * (collapse p).1.val - gap p.2.val := by
  let q : Box := (⟨-p.1.val,⟨by linarith [p.1.property.2],by linarith [p.1.property.1]⟩⟩,p.2)
  have hq : (collapse q).1.val = -(collapse p).1.val := by
    change fibre p.2.val (-p.1.val) = -fibre p.2.val p.1.val
    unfold fibre
    rw [clip_neg (cut_pos p.2).le]
    simp [neg_mul,neg_div]
    ring
  have he := inverse_right_of_height_sq_lt (p := q) (by change p.2.val ^ 2 < _; rw [hq]; linarith)
  change -p.1.val = scale p.2.val * (collapse q).1.val + gap p.2.val at he
  rw [hq, mul_neg] at he
  linarith

/-- The collapse fixes the rim of the chart. -/
theorem collapse_eq_self_of_on_rim (p : Box) (h : |p.1.val| = 1 ∨ |p.2.val| = 1) :
    collapse p = p := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change fibre p.2.val p.1.val = p.1.val
  rcases h with hx | hy
  · rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hx with hx | hx
    · rw [hx, fibre_at_right]
    · rw [hx, fibre_at_left]
  · have hySq : p.2.val ^ 2 = 1 := by nlinarith [sq_abs p.2.val]
    have hg : gap p.2.val = 0 := by simp [gap,hy]
    have hs : scale p.2.val = 1 := by simp [scale,hg]
    have hc : cut p.2.val = 1 := by simp [cut,hs,hySq,hg]
    simp [fibre,hs,hc,hySq]

/-- The points in the middle branch of each fibre approach the split
edge along either crossed sector. This formula gives their original
first coordinate before insertion. -/
theorem fibre_middle (y : Coord) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    fibre y.val (x * cut y.val) = x * y.val ^ 2 := by
  have hr := cut_pos y
  have hBounds : x * cut y.val ∈ Icc (-cut y.val) (cut y.val) := by
    exact ⟨by simpa using mul_le_mul_of_nonneg_right hx.1 hr.le,
      by simpa using mul_le_mul_of_nonneg_right hx.2 hr.le⟩
  rw [fibre, clip_at hBounds, sub_self, zero_div, zero_add, mul_right_comm,
    mul_div_cancel_right₀ _ hr.ne']

end

end Paper2.Surfaces.KleinSplitChart
