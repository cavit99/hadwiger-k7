module

public import Paper2.SurfaceDrawingAdapter
public import GraphMinor.Surface.Gluing
import Mathlib.Analysis.Convex.GaugeRescale

/-! Coordinates for Koman's Figure 5 (1969), unrolled from the annulus.
The strip is `[0,576] × [0,24]`. The vertical sides form a seam, and
points a half turn apart on either horizontal boundary are identified.
The crossing disc is the rectangle `[456,504] × [6,8]` in the strip's interior. -/

@[expose] public section

namespace Paper2.ExtLinkages.Koman

open Set

abbrev Point := ℤ × ℤ
abbrev Segment := Point × Point

def common : List Segment :=
  [((0, 0), (72, 0)), ((72, 0), (144, 0)), ((144, 0), (216, 0)), ((216, 0), (288, 0)),
   ((0, 24), (96, 24)), ((96, 24), (192, 24)), ((192, 24), (288, 24)),
   ((0, 0), (0, 24)), ((0, 0), (96, 24)), ((0, 0), (192, 24)),
   ((144, 0), (192, 24)), ((216, 0), (192, 24)), ((360, 0), (192, 24)),
   ((360, 0), (288, 24)), ((360, 0), (384, 24)), ((432, 0), (384, 24)),
   ((504, 0), (576, 24)), ((0, 0), (72, 3)), ((72, 3), (144, 0)),
   ((216, 0), (288, 3)), ((288, 3), (360, 0))]

/-- The four ends of the excised strands, counterclockwise from the lower left. -/
def rim : List Point := [(468, 6), (474, 6), (480, 8), (464, 8)]

/-- The segments outside the crossing disc. The last four segments end on its rim. -/
def cutSegments : List Segment :=
  common ++ [((432, 0), (468, 6)), ((480, 8), (576, 24)),
    ((504, 0), (474, 6)), ((464, 8), (384, 24))]

/-- The segments obtained by deleting the strand from `(432, 0)` to `(576, 24)`. -/
def deletedSegments : List Segment := common ++ [((504, 0), (384, 24))]

private def dot (d p : Point) : ℤ := d.1 * p.1 + d.2 * p.2

private def normal (S : Segment) : Point := (S.1.2 - S.2.2, S.2.1 - S.1.1)

private def endpoint (p : Point) (S : Segment) : Prop := p = S.1 ∨ p = S.2

private instance (p : Point) (S : Segment) : Decidable (endpoint p S) :=
  inferInstanceAs (Decidable (p = S.1 ∨ p = S.2))

private def separates (d : Point) (S T : Segment) : Prop :=
  let a := dot d S.1
  let b := dot d S.2
  let c := dot d T.1
  let e := dot d T.2
  max a b < min c e ∨ max a b = min c e ∧
    ((a ≠ b ∧ c ≠ e) ∨
      (a ≠ b ∧ (a = max a b → endpoint S.1 T) ∧ (b = max a b → endpoint S.2 T)) ∨
      (c ≠ e ∧ (c = min c e → endpoint T.1 S) ∧ (e = min c e → endpoint T.2 S)))

private instance (d : Point) (S T : Segment) : Decidable (separates d S T) := by
  unfold separates
  infer_instance

private def directions (S T : Segment) : List Point :=
  let ds := [(1, 0), (0, 1), normal S, normal T]
  ds ++ ds.map (fun d => (-d.1, -d.2))

private def checkedPair (S T : Segment) : Prop :=
  ∃ d ∈ directions S T, separates d S T ∨ separates d T S

private instance (S T : Segment) : Decidable (checkedPair S T) :=
  List.decidableBEx (fun d => separates d S T ∨ separates d T S) (directions S T)

private def stepPoint (g : Fin 7) (p : Point) : Point :=
  match g.val with
  | 1 => (p.1 - 576, p.2)
  | 2 => (p.1 + 576, p.2)
  | 3 => (p.1 - 288, -p.2)
  | 4 => (p.1 + 288, -p.2)
  | 5 => (p.1 - 288, 48 - p.2)
  | 6 => (p.1 + 288, 48 - p.2)
  | _ => p

private def stepSegment (g : Fin 7) (S : Segment) : Segment :=
  (stepPoint g S.1, stepPoint g S.2)

private def pairConditions (ss : List Segment) : Prop :=
  ∀ S ∈ ss, ∀ T ∈ ss, ∀ g : Fin 7, (S = T → g ≠ 0) → checkedPair S (stepSegment g T)

private instance (ss : List Segment) : Decidable (pairConditions ss) :=
  letI _check (S T : Segment) : Decidable (∀ g : Fin 7,
      (S = T → g ≠ 0) → checkedPair S (stepSegment g T)) := inferInstance
  letI _inner (S : Segment) := List.decidableBAll
    (fun T => ∀ g : Fin 7, (S = T → g ≠ 0) → checkedPair S (stepSegment g T)) ss
  List.decidableBAll (fun S => ∀ T ∈ ss, ∀ g : Fin 7,
    (S = T → g ≠ 0) → checkedPair S (stepSegment g T)) ss

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checkedCut : pairConditions cutSegments := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checkedDeleted : pairConditions deletedSegments := by decide

/-- Integer coordinates viewed in the real strip. -/
def realPoint (p : Point) : ℝ × ℝ := (p.1, p.2)

/-- The closed line segment between the two listed points. -/
def trace (S : Segment) : Set (ℝ × ℝ) :=
  {z | ∃ u ∈ Icc (0 : ℝ) 1, z = (1 - u) • realPoint S.1 + u • realPoint S.2}

private theorem proj_bounds {a b u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    min a b ≤ (1 - u) * a + u * b ∧ (1 - u) * a + u * b ≤ max a b := by
  have h₁ : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  obtain h | h := le_total a b
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr h), mul_nonneg h₁ (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr h), mul_nonneg h₁ (sub_nonneg.mpr h)]

private theorem weight_extreme {a b u : ℝ} (hne : a ≠ b)
    (h : (1 - u) * a + u * b = a ∨ (1 - u) * a + u * b = b) :
    u = 0 ∨ u = 1 := by
  rcases h with h | h
  · left
    exact (mul_eq_zero.mp (show u * (b - a) = 0 by linarith)).resolve_right (sub_ne_zero.mpr hne.symm)
  · right
    have hz : (u - 1) * (b - a) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne.symm))

private def realDot (d : Point) (z : ℝ × ℝ) : ℝ := d.1 * z.1 + d.2 * z.2

private theorem dot_affine (d a b : Point) (u : ℝ) :
    realDot d ((1 - u) • realPoint a + u • realPoint b) =
      (1 - u) * (dot d a : ℝ) + u * (dot d b : ℝ) := by
  simp only [realDot, realPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, dot, Int.cast_add, Int.cast_mul]
  ring

private theorem trace_dot {S : Segment} {z : ℝ × ℝ} (hz : z ∈ trace S) (d : Point) :
    (min (dot d S.1) (dot d S.2) : ℤ) ≤ realDot d z ∧
      realDot d z ≤ (max (dot d S.1) (dot d S.2) : ℤ) := by
  obtain ⟨u, hu, rfl⟩ := hz
  rw [dot_affine, Int.cast_min, Int.cast_max]
  exact proj_bounds hu

private theorem trace_extreme {S : Segment} {z : ℝ × ℝ} {d : Point}
    (hz : z ∈ trace S) (h : dot d S.1 ≠ dot d S.2)
    (he : realDot d z = (dot d S.1 : ℝ) ∨ realDot d z = (dot d S.2 : ℝ)) :
    ∃ p, endpoint p S ∧ realPoint p = z := by
  obtain ⟨u, _, rfl⟩ := hz
  simp only [dot_affine] at he
  have h' : (dot d S.1 : ℝ) ≠ (dot d S.2 : ℝ) := by exact_mod_cast h
  rcases weight_extreme h' he with rfl | rfl
  · exact ⟨S.1, Or.inl rfl, by simp⟩
  · exact ⟨S.2, Or.inr rfl, by simp⟩

private theorem dot_point (d p : Point) : realDot d (realPoint p) = (dot d p : ℝ) := by
  simp only [realDot, realPoint, dot, Int.cast_add, Int.cast_mul]

private theorem realPoint_injective : Function.Injective realPoint := by
  intro a b h
  apply Prod.ext
  · have hi : (a.1 : ℝ) = b.1 := congrArg Prod.fst h
    exact_mod_cast hi
  · have hi : (a.2 : ℝ) = b.2 := congrArg Prod.snd h
    exact_mod_cast hi

private theorem meeting_of_separates {d : Point} {S T : Segment} (h : separates d S T)
    {z : ℝ × ℝ} (hz : z ∈ trace S) (hw : z ∈ trace T) :
    ∃ p, endpoint p S ∧ endpoint p T ∧ realPoint p = z := by
  have hs := (trace_dot hz d).2
  have ht := (trace_dot hw d).1
  rcases h with h | ⟨he, ha | ha | ha⟩
  · have hc : ((max (dot d S.1) (dot d S.2) : ℤ) : ℝ) <
        ((min (dot d T.1) (dot d T.2) : ℤ) : ℝ) := by
      exact_mod_cast h
    linarith
  all_goals
    have hc : ((max (dot d S.1) (dot d S.2) : ℤ) : ℝ) =
        ((min (dot d T.1) (dot d T.2) : ℤ) : ℝ) := by
      exact_mod_cast he
    have hmax : realDot d z = ((max (dot d S.1) (dot d S.2) : ℤ) : ℝ) := by linarith
    have hmin : realDot d z = ((min (dot d T.1) (dot d T.2) : ℤ) : ℝ) := hmax.trans hc
    have left (hne : dot d S.1 ≠ dot d S.2) :=
      trace_extreme hz hne (by rw [hmax, Int.cast_max]; exact max_choice _ _)
    have right (hne : dot d T.1 ≠ dot d T.2) :=
      trace_extreme hw hne (by rw [hmin, Int.cast_min]; exact min_choice _ _)
  · obtain ⟨p, hp, hpz⟩ := left ha.1
    obtain ⟨q, hq, hqz⟩ := right ha.2
    exact ⟨p, hp, realPoint_injective (hqz.trans hpz.symm) ▸ hq, hpz⟩
  · obtain ⟨p, hp, hpz⟩ := left ha.1
    have hdot : dot d p = max (dot d S.1) (dot d S.2) := by
      exact_mod_cast (dot_point d p).symm.trans ((congrArg (realDot d) hpz).trans hmax)
    exact ⟨p, hp, hp.elim (fun h => h.symm ▸ ha.2.1 (h ▸ hdot))
      (fun h => h.symm ▸ ha.2.2 (h ▸ hdot)), hpz⟩
  · obtain ⟨p, hp, hpz⟩ := right ha.1
    have hdot : dot d p = min (dot d T.1) (dot d T.2) := by
      exact_mod_cast (dot_point d p).symm.trans ((congrArg (realDot d) hpz).trans hmin)
    exact ⟨p, hp.elim (fun h => h.symm ▸ ha.2.1 (h ▸ hdot))
      (fun h => h.symm ▸ ha.2.2 (h ▸ hdot)), hp, hpz⟩

private theorem meeting_of_checked {S T : Segment} (h : checkedPair S T)
    {z : ℝ × ℝ} (hs : z ∈ trace S) (ht : z ∈ trace T) :
    ∃ p, endpoint p S ∧ endpoint p T ∧ realPoint p = z := by
  obtain ⟨d, _, h | h⟩ := h
  · exact meeting_of_separates h hs ht
  · obtain ⟨p, hpt, hps, he⟩ := meeting_of_separates h ht hs
    exact ⟨p, hps, hpt, he⟩


/-- A fundamental strip of the Klein bottle, cut along the two one-sided curves.
An even half-turn is periodic, and an odd half-turn is allowed on the cuffs. -/
abbrev Strip := Set.Icc (0 : ℝ) 576 × Set.Icc (0 : ℝ) 24

def stripPoint (p : Strip) : ℝ × ℝ := (p.1, p.2)

def onCuff (p : Strip) : Prop := (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 24

def rel (p q : Strip) : Prop :=
  (q.2 : ℝ) = p.2 ∧ ∃ k : ℤ, (q.1 : ℝ) = (p.1 : ℝ) + 288 * k ∧ (Even k ∨ onCuff p)

def stripSetoid : Setoid Strip where
  r := rel
  iseqv := by
    constructor
    · intro p
      exact ⟨rfl, 0, by simp, Or.inl (by decide)⟩
    · rintro p q ⟨hy, k, hx, hp | hp⟩
      · refine ⟨hy.symm, -k, ?_, Or.inl hp.neg⟩
        push_cast
        linarith
      · refine ⟨hy.symm, -k, ?_, Or.inr ?_⟩
        · push_cast
          linarith
        · simpa only [onCuff, hy] using hp
    · rintro p q z ⟨hy, k, hx, hk⟩ ⟨hy', l, hx', hl⟩
      refine ⟨hy'.trans hy, k + l, ?_, ?_⟩
      · push_cast
        linarith
      · rcases hk with hk | hk
        · rcases hl with hl | hl
          · exact Or.inl (hk.add hl)
          · exact Or.inr (by simpa only [onCuff, hy] using hl)
        · exact Or.inr hk

/-- The annulus with antipodal points identified separately on its two cuffs. -/
def KleinBottle := Quotient stripSetoid

instance : TopologicalSpace KleinBottle := inferInstanceAs (TopologicalSpace (Quotient stripSetoid))

private def stepReal (g : Fin 7) (p : ℝ × ℝ) : ℝ × ℝ :=
  match g.val with
  | 1 => (p.1 - 576, p.2)
  | 2 => (p.1 + 576, p.2)
  | 3 => (p.1 - 288, -p.2)
  | 4 => (p.1 + 288, -p.2)
  | 5 => (p.1 - 288, 48 - p.2)
  | 6 => (p.1 + 288, 48 - p.2)
  | _ => p

private theorem rel_iff_step (p q : Strip) :
    rel p q ↔ ∃ g : Fin 7, stripPoint q = stepReal g (stripPoint p) := by
  have hpx := p.1.property
  have hqx := q.1.property
  have hpy := p.2.property
  have hqy := q.2.property
  constructor
  · rintro ⟨hy, k, hx, hk⟩
    have hkr : (-2 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 2 :=
      ⟨by linarith [hpx.2, hqx.1], by linarith [hpx.1, hqx.2]⟩
    have hlo : -2 ≤ k := by exact_mod_cast hkr.1
    have hhi : k ≤ 2 := by exact_mod_cast hkr.2
    interval_cases k
    · exact ⟨1, Prod.ext (by change (q.1 : ℝ) = (p.1 : ℝ) - 576; push_cast at hx; linarith) hy⟩
    · rcases hk.resolve_left (by decide) with h | h
      · exact ⟨3, Prod.ext (by change (q.1 : ℝ) = (p.1 : ℝ) - 288; push_cast at hx; linarith)
          (by change (q.2 : ℝ) = -(p.2 : ℝ); linarith)⟩
      · exact ⟨5, Prod.ext (by change (q.1 : ℝ) = (p.1 : ℝ) - 288; push_cast at hx; linarith)
          (by change (q.2 : ℝ) = 48 - (p.2 : ℝ); linarith)⟩
    · exact ⟨0, Prod.ext (by change (q.1 : ℝ) = (p.1 : ℝ); simpa using hx) hy⟩
    · rcases hk.resolve_left (by decide) with h | h
      · exact ⟨4, Prod.ext (by change (q.1 : ℝ) = (p.1 : ℝ) + 288; push_cast at hx; linarith)
          (by change (q.2 : ℝ) = -(p.2 : ℝ); linarith)⟩
      · exact ⟨6, Prod.ext (by change (q.1 : ℝ) = (p.1 : ℝ) + 288; push_cast at hx; linarith)
          (by change (q.2 : ℝ) = 48 - (p.2 : ℝ); linarith)⟩
    · exact ⟨2, Prod.ext (by change (q.1 : ℝ) = (p.1 : ℝ) + 576; push_cast at hx; linarith) hy⟩
  · rintro ⟨g, hg⟩
    have hx := congrArg Prod.fst hg
    have hy := congrArg Prod.snd hg
    fin_cases g
    · change (q.1 : ℝ) = (p.1 : ℝ) at hx
      exact ⟨hy, 0, by simpa using hx, Or.inl (by decide)⟩
    · refine ⟨hy, -2, ?_, Or.inl (by decide)⟩
      change (q.1 : ℝ) = (p.1 : ℝ) - 576 at hx
      norm_num
      linarith
    · refine ⟨hy, 2, ?_, Or.inl (by decide)⟩
      change (q.1 : ℝ) = (p.1 : ℝ) + 576 at hx
      norm_num
      exact hx
    · change (q.1 : ℝ) = (p.1 : ℝ) - 288 at hx
      change (q.2 : ℝ) = -(p.2 : ℝ) at hy
      exact ⟨by linarith [hpy.1, hqy.1], -1, by norm_num; linarith,
        Or.inr (Or.inl (by linarith [hpy.1, hqy.1]))⟩
    · change (q.1 : ℝ) = (p.1 : ℝ) + 288 at hx
      change (q.2 : ℝ) = -(p.2 : ℝ) at hy
      exact ⟨by linarith [hpy.1, hqy.1], 1, by simpa using hx,
        Or.inr (Or.inl (by linarith [hpy.1, hqy.1]))⟩
    · change (q.1 : ℝ) = (p.1 : ℝ) - 288 at hx
      change (q.2 : ℝ) = 48 - (p.2 : ℝ) at hy
      exact ⟨by linarith [hpy.2, hqy.2], -1, by norm_num; linarith,
        Or.inr (Or.inr (by linarith [hpy.2, hqy.2]))⟩
    · change (q.1 : ℝ) = (p.1 : ℝ) + 288 at hx
      change (q.2 : ℝ) = 48 - (p.2 : ℝ) at hy
      exact ⟨by linarith [hpy.2, hqy.2], 1, by simpa using hx,
        Or.inr (Or.inr (by linarith [hpy.2, hqy.2]))⟩

private theorem continuous_step (g : Fin 7) : Continuous (stepReal g) := by
  unfold stepReal
  fin_cases g <;> dsimp <;> fun_prop

instance : T2Space KleinBottle := by
  change T2Space (Quotient stripSetoid)
  refine GraphMinor.Surface.t2Space_quotient_of_isClosed stripSetoid ?_
  have he : {p : Strip × Strip | stripSetoid p.1 p.2} =
      ⋃ g : Fin 7, {p : Strip × Strip | stripPoint p.2 = stepReal g (stripPoint p.1)} := by
    ext p
    rw [mem_iUnion]
    exact rel_iff_step p.1 p.2
  rw [he]
  have h : Continuous stripPoint := continuous_subtype_val.prodMap continuous_subtype_val
  exact isClosed_iUnion_of_finite (fun g => isClosed_eq (h.comp continuous_snd)
    ((continuous_step g).comp (h.comp continuous_fst)))

noncomputable def clip (z : ℝ × ℝ) : Strip :=
  (projIcc 0 576 (by norm_num) z.1, projIcc 0 24 (by norm_num) z.2)

noncomputable def project (z : ℝ × ℝ) : KleinBottle := Quotient.mk stripSetoid (clip z)

theorem continuous_project : Continuous project :=
  continuous_quotient_mk'.comp (continuous_projIcc.prodMap continuous_projIcc)

def stripRegion : Set (ℝ × ℝ) := Set.Icc 0 576 ×ˢ Set.Icc 0 24

private theorem clip_eq {z : ℝ × ℝ} (h : z ∈ stripRegion) : stripPoint (clip z) = z := by
  apply Prod.ext
  · exact congrArg Subtype.val (projIcc_of_mem (by norm_num) h.1)
  · exact congrArg Subtype.val (projIcc_of_mem (by norm_num) h.2)

private theorem project_eq_iff {z w : ℝ × ℝ} (hz : z ∈ stripRegion) (hw : w ∈ stripRegion) :
    project z = project w ↔ ∃ g : Fin 7, w = stepReal g z := by
  change Quotient.mk stripSetoid (clip z) = Quotient.mk stripSetoid (clip w) ↔ _
  rw [Quotient.eq]
  change rel (clip z) (clip w) ↔ _
  rw [rel_iff_step, clip_eq hz, clip_eq hw]

private theorem affine_step (g : Fin 7) (a b : Point) (u : ℝ) :
    stepReal g ((1 - u) • realPoint a + u • realPoint b) =
      (1 - u) • realPoint (stepPoint g a) + u • realPoint (stepPoint g b) := by
  fin_cases g <;> apply Prod.ext <;>
    simp only [stepReal, stepPoint,
      realPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat] <;> ring

private theorem step_mem_trace {S : Segment} {z : ℝ × ℝ} (h : z ∈ trace S) (g : Fin 7) :
    stepReal g z ∈ trace (stepSegment g S) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hu, affine_step g S.1 S.2 u⟩

private def inStrip (p : Point) : Prop := 0 ≤ p.1 ∧ p.1 ≤ 576 ∧ 0 ≤ p.2 ∧ p.2 ≤ 24

private instance (p : Point) : Decidable (inStrip p) := by
  unfold inStrip
  infer_instance

private def goodSegments (ss : List Segment) : Prop :=
  ∀ s ∈ ss, inStrip s.1 ∧ inStrip s.2 ∧ s.1 ≠ s.2 ∧ s.1.1 - s.2.1 < 288 ∧ s.2.1 - s.1.1 < 288

private instance (ss : List Segment) : Decidable (goodSegments ss) :=
  List.decidableBAll (fun s : Segment =>
    inStrip s.1 ∧ inStrip s.2 ∧ s.1 ≠ s.2 ∧ s.1.1 - s.2.1 < 288 ∧ s.2.1 - s.1.1 < 288) ss

private theorem goodCut : goodSegments cutSegments := by decide
private theorem goodDeleted : goodSegments deletedSegments := by decide

private theorem trace_coords {S : Segment} {z : ℝ × ℝ} (h : z ∈ trace S) :
    min (S.1.1 : ℝ) S.2.1 ≤ z.1 ∧ z.1 ≤ max (S.1.1 : ℝ) S.2.1 ∧
      min (S.1.2 : ℝ) S.2.2 ≤ z.2 ∧ z.2 ≤ max (S.1.2 : ℝ) S.2.2 := by
  have hx := trace_dot h (1, 0)
  have hy := trace_dot h (0, 1)
  simpa only [dot, realDot, Int.cast_min, Int.cast_max, Int.cast_zero, Int.cast_one,
    Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, one_mul, zero_mul, add_zero, zero_add, and_assoc]
    using And.intro hx hy

private theorem trace_in_strip {S : Segment} {z : ℝ × ℝ} (h : z ∈ trace S)
    (h₁ : inStrip S.1) (h₂ : inStrip S.2) : z ∈ stripRegion := by
  obtain ⟨hx₁, hx₂, hy₁, hy₂⟩ := trace_coords h
  obtain ⟨hxa, hxb, hya, hyb⟩ := h₁
  obtain ⟨hxc, hxd, hyc, hyd⟩ := h₂
  exact ⟨⟨(le_min (by exact_mod_cast hxa) (by exact_mod_cast hxc)).trans hx₁,
      hx₂.trans (max_le (by exact_mod_cast hxb) (by exact_mod_cast hxd))⟩,
    ⟨(le_min (by exact_mod_cast hya) (by exact_mod_cast hyc)).trans hy₁,
      hy₂.trans (max_le (by exact_mod_cast hyb) (by exact_mod_cast hyd))⟩⟩

/-- Line pieces of either template meet only at their endpoints in the quotient. -/
theorem quotient_segments_meet_at_ends {ss : List Segment}
    (hs : ss = cutSegments ∨ ss = deletedSegments)
    {S T : Segment} (hS : S ∈ ss) (hT : T ∈ ss) (hne : S ≠ T)
    {z w : ℝ × ℝ} (hz : z ∈ trace S) (hw : w ∈ trace T) (he : project z = project w) :
    (z = realPoint S.1 ∨ z = realPoint S.2) ∧ (w = realPoint T.1 ∨ w = realPoint T.2) := by
  have good : goodSegments ss := hs.elim (fun e => e ▸ goodCut) (fun e => e ▸ goodDeleted)
  have checks : pairConditions ss := hs.elim (fun e => e ▸ checkedCut) (fun e => e ▸ checkedDeleted)
  obtain ⟨g, hstep⟩ := (project_eq_iff (trace_in_strip hw (good _ hT).1 (good _ hT).2.1)
    (trace_in_strip hz (good _ hS).1 (good _ hS).2.1)).mp he.symm
  have hgt : z ∈ trace (stepSegment g T) := hstep.symm ▸ step_mem_trace hw g
  obtain ⟨p, hp, hq, rfl⟩ := meeting_of_checked (checks S hS T hT g (fun e => (hne e).elim))
    hz hgt
  have hinj : Function.Injective (stepReal g) := by
    intro u v h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    fin_cases g <;> apply Prod.ext <;>
      simp only [stepReal] at hx hy <;> linarith
  have hx (a : Point) : realPoint (stepPoint g a) = stepReal g (realPoint a) := by
    simpa using (affine_step g a a 0).symm
  refine ⟨hp.elim (fun h => Or.inl (congrArg realPoint h)) (fun h => Or.inr (congrArg realPoint h)), ?_⟩
  rcases hq with hq | hq
  · exact Or.inl (hinj (hstep.symm.trans ((congrArg realPoint hq).trans (hx T.1))))
  · exact Or.inr (hinj (hstep.symm.trans ((congrArg realPoint hq).trans (hx T.2))))


private theorem step_fst {g : Fin 7} (hg : g ≠ 0) (z : ℝ × ℝ) :
    288 ≤ |(stepReal g z).1 - z.1| := by
  fin_cases g <;> simp_all [stepReal] <;> linarith

private theorem project_eq_of_close {z w : ℝ × ℝ}
    (hz : z ∈ stripRegion) (hw : w ∈ stripRegion) (hclose : |w.1 - z.1| < 288)
    (he : project z = project w) : z = w := by
  obtain ⟨g, hg⟩ := (project_eq_iff hz hw).mp he
  by_cases h : g = 0
  · subst g
    exact hg.symm
  · rw [hg] at hclose
    exact (not_le_of_gt hclose (step_fst h z)).elim

/-- Affine parametrisation of each closed straight segment in the quotient. -/
noncomputable def edgePath (S : Segment) (u : unitInterval) : KleinBottle :=
  project ((1 - (u : ℝ)) • realPoint S.1 + (u : ℝ) • realPoint S.2)

theorem continuous_edgePath (S : Segment) : Continuous (edgePath S) := by
  unfold edgePath
  exact continuous_project.comp (by fun_prop)

theorem edgePath_injective {ss : List Segment}
    (hs : ss = cutSegments ∨ ss = deletedSegments) {S : Segment} (hS : S ∈ ss) :
    Function.Injective (edgePath S) := by
  have good : goodSegments ss := hs.elim (fun e => e ▸ goodCut) (fun e => e ▸ goodDeleted)
  obtain ⟨h₁, h₂, hne, hdiff₁, hdiff₂⟩ := good _ hS
  let f (u : unitInterval) := (1 - (u : ℝ)) • realPoint S.1 + (u : ℝ) • realPoint S.2
  have hf (u : unitInterval) : f u ∈ trace S := ⟨u.val, u.property, rfl⟩
  intro u v he
  have hu := trace_coords (hf u)
  have hv := trace_coords (hf v)
  have h₃ : (S.1.1 : ℝ) - S.2.1 < 288 := by exact_mod_cast hdiff₁
  have h₄ : (S.2.1 : ℝ) - S.1.1 < 288 := by exact_mod_cast hdiff₂
  have hclose : |(f v).1 - (f u).1| < 288 := by
    rw [abs_lt]
    rcases le_total (S.1.1 : ℝ) S.2.1 with h | h
    · rw [min_eq_left h] at hu hv
      rw [max_eq_right h] at hu hv
      constructor <;> linarith [hu.1, hu.2.1, hv.1, hv.2.1]
    · rw [min_eq_right h] at hu hv
      rw [max_eq_left h] at hu hv
      constructor <;> linarith [hu.1, hu.2.1, hv.1, hv.2.1]
  have hf_eq := project_eq_of_close (trace_in_strip (hf u) h₁ h₂)
    (trace_in_strip (hf v) h₁ h₂) hclose he
  have calc₁ := congrArg Prod.fst hf_eq
  have calc₂ := congrArg Prod.snd hf_eq
  simp only [f, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    realPoint, smul_eq_mul] at calc₁ calc₂
  apply Subtype.ext
  by_contra h
  apply hne
  apply Prod.ext
  · have hz : ((u : ℝ) - v) * ((S.2.1 : ℝ) - S.1.1) = 0 := by linarith
    have h' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h))
    exact_mod_cast h'.symm
  · have hz : ((u : ℝ) - v) * ((S.2.2 : ℝ) - S.1.2) = 0 := by linarith
    have h' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h))
    exact_mod_cast h'.symm

theorem edgePath_arc {ss : List Segment}
    (hs : ss = cutSegments ∨ ss = deletedSegments) {S : Segment} (hS : S ∈ ss) :
    GraphMinor.Surface.IsLineWithEnds (project '' trace S)
      (project (realPoint S.1)) (project (realPoint S.2)) := by
  have hr : range (edgePath S) = project '' trace S := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u.val, u.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
  let e := ((continuous_edgePath S).isClosedEmbedding (edgePath_injective hs hS)).isEmbedding.toHomeomorph
  refine ⟨e.trans (Homeomorph.setCongr hr), ?_, ?_⟩
  · change edgePath S 0 = _
    simp [edgePath]
  · change edgePath S 1 = _
    simp [edgePath]


/-- The original vertices are in the order `3,2,1,4,7,6,5` of Koman's
labels, followed by two bend vertices and the four ordered rim contacts. -/
def cutSite (i : Fin 13) : Point :=
  ([(0, 0), (72, 0), (144, 0), (216, 0), (0, 24), (96, 24), (192, 24),
    (72, 3), (288, 3)] ++ rim)[i.val]?.getD (0, 0)

def deletedSite (i : Fin 9) : Point := cutSite (Fin.castLE (by decide) i)

private def samePoint (p q : Point) : Prop := ∃ g : Fin 7, q = stepPoint g p

private instance (p q : Point) : Decidable (samePoint p q) := by
  unfold samePoint
  infer_instance

private theorem integer_projection {p q : Point} (hp : inStrip p) (hq : inStrip q) :
    project (realPoint p) = project (realPoint q) ↔ samePoint p q := by
  have hstrip (a : Point) (ha : inStrip a) : realPoint a ∈ stripRegion := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ha
    change ((0 : ℝ) ≤ a.1 ∧ (a.1 : ℝ) ≤ 576) ∧ (0 : ℝ) ≤ a.2 ∧ (a.2 : ℝ) ≤ 24
    exact ⟨⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩, by exact_mod_cast h₃, by exact_mod_cast h₄⟩
  rw [project_eq_iff (hstrip p hp) (hstrip q hq)]
  have hstep (g : Fin 7) : stepReal g (realPoint p) = realPoint (stepPoint g p) := by
    simpa using affine_step g p p 0
  simp only [samePoint, hstep, realPoint_injective.eq_iff]

private theorem all_cutSite_inStrip : ∀ i, inStrip (cutSite i) := by decide
private theorem all_deletedSite_inStrip : ∀ i, inStrip (deletedSite i) := by decide

theorem cutSite_injective : Function.Injective (fun i => project (realPoint (cutSite i))) := by
  intro i j h
  have checked : ∀ i j : Fin 13, samePoint (cutSite i) (cutSite j) → i = j := by decide
  exact checked i j ((integer_projection (all_cutSite_inStrip i) (all_cutSite_inStrip j)).mp h)

theorem deletedSite_injective : Function.Injective (fun i => project (realPoint (deletedSite i))) :=
  cutSite_injective.comp (Fin.castLE_injective _)

private def labelsSegment (p q : Point) (S : Segment) : Prop :=
  (samePoint p S.1 ∧ samePoint q S.2) ∨ (samePoint p S.2 ∧ samePoint q S.1)

private instance (p q : Point) (S : Segment) : Decidable (labelsSegment p q S) := by
  unfold labelsSegment
  infer_instance

private def hasSegment (ss : List Segment) (p q : Point) : Prop :=
  ∃ S ∈ ss, labelsSegment p q S

private instance (ss : List Segment) (p q : Point) : Decidable (hasSegment ss p q) :=
  List.decidableBEx (labelsSegment p q) ss

def pair {α : Type} (a b i j : α) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)

instance {α : Type} [DecidableEq α] (a b i j : α) : Decidable (pair a b i j) := by
  unfold pair
  infer_instance

/-- Two subdivided edges, and both crossing edges replaced by four terminal arms. -/
def cutAdjacent (i j : Fin 13) : Prop :=
  (i.val < 7 ∧ j.val < 7 ∧ i ≠ j ∧ ¬ pair 0 2 i j ∧ ¬ pair 1 3 i j ∧
    ¬ pair 2 4 i j ∧ ¬ pair 3 5 i j) ∨
  pair 0 7 i j ∨ pair 2 7 i j ∨ pair 1 8 i j ∨ pair 3 8 i j ∨
  pair 2 9 i j ∨ pair 3 10 i j ∨ pair 4 11 i j ∨ pair 5 12 i j

/-- The subdivision of the graph obtained by deleting edge `2–4`. -/
def deletedAdjacent (i j : Fin 9) : Prop :=
  (i.val < 7 ∧ j.val < 7 ∧ i ≠ j ∧ ¬ pair 0 2 i j ∧ ¬ pair 1 3 i j ∧
    ¬ pair 2 4 i j) ∨ pair 0 7 i j ∨ pair 2 7 i j ∨ pair 1 8 i j ∨ pair 3 8 i j

instance (i j : Fin 13) : Decidable (cutAdjacent i j) := by
  unfold cutAdjacent
  infer_instance

instance (i j : Fin 9) : Decidable (deletedAdjacent i j) := by
  unfold deletedAdjacent
  infer_instance

set_option maxRecDepth 4096 in
private theorem checked_cut_incidence :
    ∀ i j : Fin 13, hasSegment cutSegments (cutSite i) (cutSite j) ↔ cutAdjacent i j := by decide

set_option maxRecDepth 4096 in
private theorem checked_deleted_incidence :
    ∀ i j : Fin 9, hasSegment deletedSegments (deletedSite i) (deletedSite j) ↔ deletedAdjacent i j := by decide

/-- The edge ends in the quotient have the stated labelled incidences. -/
theorem cut_incidence (i j : Fin 13) : cutAdjacent i j ↔
    ∃ S ∈ cutSegments,
      pair (project (realPoint S.1)) (project (realPoint S.2))
        (project (realPoint (cutSite i))) (project (realPoint (cutSite j))) := by
  rw [← checked_cut_incidence]
  simp only [hasSegment, labelsSegment, pair]
  apply exists_congr
  intro S
  apply and_congr_right
  intro hS
  have good := goodCut S hS
  simp only [← integer_projection (all_cutSite_inStrip _) good.1,
    ← integer_projection (all_cutSite_inStrip _) good.2.1]

/-- The edge ends of the deleted-edge subdivision in the quotient. -/
theorem deleted_incidence (i j : Fin 9) : deletedAdjacent i j ↔
    ∃ S ∈ deletedSegments,
      pair (project (realPoint S.1)) (project (realPoint S.2))
        (project (realPoint (deletedSite i))) (project (realPoint (deletedSite j))) := by
  rw [← checked_deleted_incidence]
  simp only [hasSegment, labelsSegment, pair]
  apply exists_congr
  intro S
  apply and_congr_right
  intro hS
  have good := goodDeleted S hS
  simp only [← integer_projection (all_deletedSite_inStrip _) good.1,
    ← integer_projection (all_deletedSite_inStrip _) good.2.1]


def cutRectangle : Set (ℝ × ℝ) := Icc 456 504 ×ˢ Icc 6 8

noncomputable def crossingDisc : Set KleinBottle := project '' cutRectangle

private def outsideRect (p : Point) : Prop :=
  p.1 < 456 ∨ 504 < p.1 ∨ p.2 < 6 ∨ 8 < p.2

private instance (p : Point) : Decidable (outsideRect p) := by
  unfold outsideRect
  infer_instance

private def clearOnSide (d : Point) (b : ℤ) (S : Segment) : Prop :=
  let a := dot d S.1
  let c := dot d S.2
  max a c < b ∨ max a c = b ∧ a ≠ c ∧
    (a = b → outsideRect S.1 ∨ S.1 ∈ rim) ∧ (c = b → outsideRect S.2 ∨ S.2 ∈ rim)

private instance (d : Point) (b : ℤ) (S : Segment) : Decidable (clearOnSide d b S) := by
  unfold clearOnSide
  infer_instance

private def clearSegment (S : Segment) : Prop :=
  clearOnSide (1, 0) 456 S ∨ clearOnSide (-1, 0) (-504) S ∨
    clearOnSide (0, 1) 6 S ∨ clearOnSide (0, -1) (-8) S

private instance (S : Segment) : Decidable (clearSegment S) := by
  unfold clearSegment
  infer_instance

private theorem checked_clear : ∀ S ∈ cutSegments, clearSegment S :=
  @of_decide_eq_true _ (List.decidableBAll clearSegment cutSegments) (by decide)

private theorem onRim_of_clearOnSide {S : Segment} {d : Point} {b : ℤ}
    (hc : clearOnSide d b S) {z : ℝ × ℝ} (hs : z ∈ trace S)
    (hr : z ∈ cutRectangle) (hb : (b : ℝ) ≤ realDot d z) : z ∈ realPoint '' {p | p ∈ rim} := by
  have ht := (trace_dot hs d).2
  rcases hc with h | ⟨h, hab, ha, hb'⟩
  · have h' : ((max (dot d S.1) (dot d S.2) : ℤ) : ℝ) < b := by exact_mod_cast h
    linarith
  · have h' : ((max (dot d S.1) (dot d S.2) : ℤ) : ℝ) = b := by exact_mod_cast h
    have he : realDot d z = (b : ℝ) := by linarith
    have he' : realDot d z = (dot d S.1 : ℝ) ∨ realDot d z = (dot d S.2 : ℝ) := by
      rw [he, ← h', Int.cast_max]
      exact max_choice _ _
    obtain ⟨p, hp, rfl⟩ := trace_extreme hs hab he'
    have hh : dot d p = b := by exact_mod_cast (dot_point d p).symm.trans he
    have hr' : outsideRect p ∨ p ∈ rim := by
      rcases hp with rfl | rfl
      · exact ha hh
      · exact hb' hh
    have hno : ¬ outsideRect p := by
      rcases hr with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      simp only [realPoint] at h₁ h₂ h₃ h₄
      have ha₁ : 456 ≤ p.1 := by exact_mod_cast h₁
      have ha₂ : p.1 ≤ 504 := by exact_mod_cast h₂
      have ha₃ : 6 ≤ p.2 := by exact_mod_cast h₃
      have ha₄ : p.2 ≤ 8 := by exact_mod_cast h₄
      unfold outsideRect
      omega
    exact ⟨p, hr'.resolve_left hno, rfl⟩

private theorem cutRect_strip : cutRectangle ⊆ stripRegion := by
  rintro z ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem cutRect_project_unique {w z : ℝ × ℝ}
    (hw : w ∈ cutRectangle) (hz : z ∈ stripRegion) (he : project z = project w) : z = w := by
  obtain ⟨g, hg⟩ := (project_eq_iff hz (cutRect_strip hw)).mp he
  obtain ⟨⟨hw₁, hw₂⟩, ⟨hw₃, hw₄⟩⟩ := hw
  obtain ⟨⟨hz₁, hz₂⟩, ⟨hz₃, hz₄⟩⟩ := hz
  have hx := congrArg Prod.fst hg
  have hy := congrArg Prod.snd hg
  fin_cases g
  · exact hg.symm
  all_goals
    simp only [stepReal] at hx hy
    exfalso
    linarith

/-- The cut drawing meets the closed crossing rectangle in exactly its four ports. -/
theorem crossingDisc_contacts :
    crossingDisc ∩ (⋃ S ∈ {S | S ∈ cutSegments}, project '' trace S) =
      (project ∘ realPoint) '' {p | p ∈ rim} := by
  ext p
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hp⟩
    obtain ⟨S, hS, z, hz, he⟩ := mem_iUnion₂.mp hp
    have hgood := goodCut S hS
    have h := cutRect_project_unique hw (trace_in_strip hz hgood.1 hgood.2.1) he
    subst z
    have hm : w ∈ realPoint '' {p | p ∈ rim} := by
      have hx₁ := hw.1.1
      have hx₂ := hw.1.2
      have hy₁ := hw.2.1
      have hy₂ := hw.2.2
      rcases checked_clear S hS with hc | hc | hc | hc
      · exact onRim_of_clearOnSide hc hz hw (by simpa [realDot] using hx₁)
      · exact onRim_of_clearOnSide hc hz hw (by simp [realDot]; linarith)
      · exact onRim_of_clearOnSide hc hz hw (by simpa [realDot] using hy₁)
      · exact onRim_of_clearOnSide hc hz hw (by simp [realDot]; linarith)
    obtain ⟨q, hq, rfl⟩ := hm
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hcoords : ∀ q ∈ rim, 456 ≤ q.1 ∧ q.1 ≤ 504 ∧ 6 ≤ q.2 ∧ q.2 ≤ 8 :=
      @of_decide_eq_true _ (List.decidableBAll
        (fun q : Point => 456 ≤ q.1 ∧ q.1 ≤ 504 ∧ 6 ≤ q.2 ∧ q.2 ≤ 8) rim) (by decide)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hcoords q hq
    have hq_rect : realPoint q ∈ cutRectangle := by
      change ((456 : ℝ) ≤ q.1 ∧ (q.1 : ℝ) ≤ 504) ∧ (6 : ℝ) ≤ q.2 ∧ (q.2 : ℝ) ≤ 8
      exact ⟨⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩,
        by exact_mod_cast h₃, by exact_mod_cast h₄⟩
    refine ⟨⟨realPoint q, hq_rect, rfl⟩, ?_⟩
    have hports : ∀ q ∈ rim, ∃ S ∈ cutSegments, endpoint q S :=
      @of_decide_eq_true _
        (letI _inst (q : Point) := List.decidableBEx (endpoint q) cutSegments
         List.decidableBAll (fun q => ∃ S ∈ cutSegments, endpoint q S) rim) (by decide)
    obtain ⟨S, hS, rfl | rfl⟩ := hports q hq
    · exact mem_iUnion₂.mpr ⟨S, hS, _, ⟨0, by simp, by simp⟩, rfl⟩
    · exact mem_iUnion₂.mpr ⟨S, hS, _, ⟨1, by simp, by simp⟩, rfl⟩

/-- Distance from the lower left corner along the counterclockwise perimeter. -/
def perimeterParameter (p : Point) : ℤ :=
  if p.2 = 6 then p.1 - 456
  else if p.1 = 504 then 48 + (p.2 - 6)
  else if p.2 = 8 then 50 + (504 - p.1)
  else 98 + (8 - p.2)

theorem rim_order :
    StrictMono (fun i : Fin 4 => perimeterParameter (rim[i.val]?.getD (0, 0))) := by
  change ∀ i j : Fin 4, i < j → perimeterParameter (rim[i.val]?.getD (0, 0)) <
    perimeterParameter (rim[j.val]?.getD (0, 0))
  decide


/-- The projected crossing rectangle is a closed topological disc. -/
theorem crossingDisc_isClosedDisc : GraphMinor.Surface.IsClosedDisc crossingDisc := by
  let e : GraphMinor.Surface.EuclideanPlane ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let box := e ⁻¹' cutRectangle
  have hRectCompact : IsCompact cutRectangle := isCompact_Icc.prod isCompact_Icc
  have hboxCompact : IsCompact box := e.toHomeomorph.isCompact_preimage.mpr hRectCompact
  have hboxConvex : Convex ℝ box :=
    ((convex_Icc (456 : ℝ) 504).prod (convex_Icc (6 : ℝ) 8)).linear_preimage e.toLinearMap
  have hne : (interior box).Nonempty := by
    refine ⟨e.symm (480, 7), ?_⟩
    change e.symm (480, 7) ∈ interior (e.toHomeomorph ⁻¹' cutRectangle)
    rw [← e.toHomeomorph.preimage_interior]
    change e (e.symm (480, 7)) ∈ interior cutRectangle
    rw [e.apply_symm_apply, cutRectangle, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨h, _, hbox, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hboxConvex hne hboxCompact.isBounded
  rw [hboxCompact.isClosed.closure_eq] at hbox
  let f (z : box) := project (e z.val)
  have hc : Continuous f := continuous_project.comp (e.continuous.comp continuous_subtype_val)
  have hi : Function.Injective f := by
    intro u v he
    apply Subtype.ext
    exact e.injective (cutRect_project_unique v.property (cutRect_strip u.property) he)
  have hr : range f = crossingDisc := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, u.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hsub : e.symm x ∈ box := by
        change e (e.symm x) ∈ cutRectangle
        rwa [e.apply_symm_apply]
      exact ⟨⟨e.symm x, hsub⟩, by simp [f]⟩
  let _ : CompactSpace box := isCompact_iff_compactSpace.mp hboxCompact
  let e₁ : box ≃ₜ GraphMinor.Surface.ClosedUnitDisc :=
    (h.image box).trans (Homeomorph.setCongr hbox)
  let e₂ : box ≃ₜ crossingDisc :=
    (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  exact ⟨e₁.symm.trans e₂⟩

/-- The two straight chords of the four-port disc, in opposite pairs. -/
def restorationChords : Segment × Segment := (((468, 6), (480, 8)), ((474, 6), (464, 8)))

/-- The two opposite pairs are realised by chords with exactly one interior crossing. -/
theorem restorationChords_intersection :
    trace restorationChords.1 ∩ trace restorationChords.2 =
      {((5184 / 11 : ℝ), (72 / 11 : ℝ))} := by
  ext p
  constructor
  · rintro ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    have h₃ := congrArg Prod.fst hv
    have h₄ := congrArg Prod.snd hv
    simp [restorationChords, realPoint, smul_eq_mul] at h₁ h₂ h₃ h₄
    apply mem_singleton_iff.mpr
    exact Prod.ext (by linarith) (by linarith)
  · rintro rfl
    constructor
    · refine ⟨3 / 11, ⟨by norm_num, by norm_num⟩, ?_⟩
      apply Prod.ext <;> norm_num [restorationChords, realPoint, smul_eq_mul]
    · refine ⟨3 / 11, ⟨by norm_num, by norm_num⟩, ?_⟩
      apply Prod.ext <;> norm_num [restorationChords, realPoint, smul_eq_mul]


/-- Both restoring chords lie in the crossing rectangle. -/
theorem restorationChords_in_disc :
    trace restorationChords.1 ⊆ cutRectangle ∧ trace restorationChords.2 ⊆ cutRectangle := by
  constructor <;> intro z hz
  · obtain ⟨ha, hb, hc, hd⟩ := trace_coords hz
    norm_num [restorationChords] at ha hb hc hd
    exact ⟨⟨by linarith, by linarith⟩, hc, hd⟩
  · obtain ⟨ha, hb, hc, hd⟩ := trace_coords hz
    norm_num [restorationChords] at ha hb hc hd
    exact ⟨⟨by linarith, by linarith⟩, hc, hd⟩

def drawingEdges {n : ℕ} (ss : List Segment) (site : Fin n → Point) (i j : Fin n) : Prop :=
  ∃ S ∈ ss, pair (project (realPoint S.1)) (project (realPoint S.2))
    (project (realPoint (site i))) (project (realPoint (site j)))

/-- A drawing of a subdivided template by straight pieces of the fundamental strip. -/
structure TemplateDrawing {n : ℕ} (site : Fin n → Point) (ss : List Segment)
    (adj : Fin n → Fin n → Prop) : Prop where
  injective_sites : Function.Injective (fun i => project (realPoint (site i)))
  incidence : ∀ i j, adj i j ↔ drawingEdges ss site i j
  arcs : ∀ S ∈ ss, GraphMinor.Surface.IsLineWithEnds (project '' trace S)
    (project (realPoint S.1)) (project (realPoint S.2))
  intersections : ∀ S ∈ ss, ∀ T ∈ ss, S ≠ T → ∀ z ∈ trace S, ∀ w ∈ trace T,
    project z = project w →
    (z = realPoint S.1 ∨ z = realPoint S.2) ∧ (w = realPoint T.1 ∨ w = realPoint T.2)

/-- Koman's deleted-edge template and four-port crossing-cut template. -/
theorem koman1969 :
    TemplateDrawing deletedSite deletedSegments deletedAdjacent ∧
    TemplateDrawing cutSite cutSegments cutAdjacent ∧
    GraphMinor.Surface.IsClosedDisc crossingDisc ∧
    crossingDisc ∩ (⋃ S ∈ {S | S ∈ cutSegments}, project '' trace S) =
      (project ∘ realPoint) '' {p | p ∈ rim} := by
  refine ⟨⟨deletedSite_injective, deleted_incidence, ?_, ?_⟩,
    ⟨cutSite_injective, cut_incidence, ?_, ?_⟩, crossingDisc_isClosedDisc, crossingDisc_contacts⟩
  · intro S hS
    exact edgePath_arc (Or.inr rfl) hS
  · intro S hS T hT hne z hz w hw he
    exact quotient_segments_meet_at_ends (Or.inr rfl) hS hT hne hz hw he
  · intro S hS
    exact edgePath_arc (Or.inl rfl) hS
  · intro S hS T hT hne z hz w hw he
    exact quotient_segments_meet_at_ends (Or.inl rfl) hS hT hne hz hw he


/-- The square with a translation on the vertical sides and a reflection on
the horizontal sides. -/
abbrev UnitSquare := Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1

def squareLeft (p : UnitSquare) : ℝ × ℝ :=
  (288 * (p.2 : ℝ), 48 * (p.1 : ℝ))

def squareRight (p : UnitSquare) : ℝ × ℝ :=
  (288 + 288 * (p.2 : ℝ), 48 * (1 - (p.1 : ℝ)))

/-- Unfold the two halves of the square to the two halves of the annular strip. -/
noncomputable def fromSquare (p : UnitSquare) : KleinBottle :=
  if (p.1 : ℝ) ≤ 1 / 2 then project (squareLeft p) else project (squareRight p)

private theorem squareLeft_mem (p : UnitSquare) (hp : (p.1 : ℝ) ≤ 1 / 2) :
    squareLeft p ∈ stripRegion := by
  have hx := p.1.property
  have hy := p.2.property
  exact ⟨⟨by dsimp [squareLeft]; linarith [hy.1], by dsimp [squareLeft]; linarith [hy.2]⟩,
    ⟨by dsimp [squareLeft]; linarith [hx.1], by dsimp [squareLeft]; linarith⟩⟩

private theorem squareRight_mem (p : UnitSquare) (hp : 1 / 2 ≤ (p.1 : ℝ)) :
    squareRight p ∈ stripRegion := by
  have hx := p.1.property
  have hy := p.2.property
  exact ⟨⟨by dsimp [squareRight]; linarith [hy.1], by dsimp [squareRight]; linarith [hy.2]⟩,
    ⟨by dsimp [squareRight]; linarith [hx.2], by dsimp [squareRight]; linarith⟩⟩

private theorem project_rel_iff {z w : ℝ × ℝ} (hz : z ∈ stripRegion) (hw : w ∈ stripRegion) :
    project z = project w ↔ w.2 = z.2 ∧
      ∃ k : ℤ, w.1 = z.1 + 288 * k ∧ (Even k ∨ z.2 = 0 ∨ z.2 = 24) := by
  change Quotient.mk stripSetoid (clip z) = Quotient.mk stripSetoid (clip w) ↔ _
  rw [Quotient.eq]
  change rel (clip z) (clip w) ↔ _
  have hzx := congrArg Prod.fst (clip_eq hz)
  have hzy := congrArg Prod.snd (clip_eq hz)
  have hwx := congrArg Prod.fst (clip_eq hw)
  have hwy := congrArg Prod.snd (clip_eq hw)
  change (clip z).1.val = z.1 at hzx
  change (clip z).2.val = z.2 at hzy
  change (clip w).1.val = w.1 at hwx
  change (clip w).2.val = w.2 at hwy
  simp only [rel, onCuff, hzx, hzy, hwx, hwy]

private theorem square_halves_agree (p : UnitSquare) (hp : (p.1 : ℝ) = 1 / 2) :
    project (squareLeft p) = project (squareRight p) := by
  refine (project_rel_iff (squareLeft_mem p hp.le) (squareRight_mem p hp.ge)).mpr ?_
  refine ⟨?_, 1, ?_, Or.inr (Or.inr ?_)⟩
  · norm_num [squareRight, squareLeft, hp]
  · simp [squareRight, squareLeft, add_comm]
  · norm_num [squareLeft, hp]

private theorem fromSquare_left (p : UnitSquare) (hp : (p.1 : ℝ) ≤ 1 / 2) :
    fromSquare p = project (squareLeft p) := ite_eq_left hp

private theorem fromSquare_right (p : UnitSquare) (hp : 1 / 2 ≤ (p.1 : ℝ)) :
    fromSquare p = project (squareRight p) := by
  by_cases h : (p.1 : ℝ) ≤ 1 / 2
  · exact (fromSquare_left p h).trans (square_halves_agree p (h.antisymm hp))
  · exact ite_eq_right h

theorem continuous_fromSquare : Continuous fromSquare := by
  have hl : Continuous squareLeft := by unfold squareLeft; fun_prop
  have hr : Continuous squareRight := by unfold squareRight; fun_prop
  exact (continuous_project.comp hl).if_le (continuous_project.comp hr)
    (continuous_subtype_val.comp continuous_fst) continuous_const square_halves_agree

theorem fromSquare_surjective : Function.Surjective fromSquare := by
  intro q
  refine Quotient.inductionOn q (fun p => ?_)
  have hx := p.1.property
  have hy := p.2.property
  have hstrip : stripPoint p ∈ stripRegion := ⟨hx, hy⟩
  have hrep : project (stripPoint p) = Quotient.mk stripSetoid p := by
    exact congrArg (Quotient.mk stripSetoid) (Prod.ext
      (Subtype.ext (congrArg Prod.fst (clip_eq hstrip)))
      (Subtype.ext (congrArg Prod.snd (clip_eq hstrip))))
  by_cases h : (p.1 : ℝ) ≤ 288
  · let z : UnitSquare := ⟨⟨(p.2 : ℝ) / 48, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩,
      ⟨(p.1 : ℝ) / 288, ⟨by linarith [hx.1], by linarith⟩⟩⟩
    refine ⟨z, (fromSquare_left z (by dsimp [z]; linarith [hy.2])).trans ?_⟩
    have he : squareLeft z = stripPoint p := by
      apply Prod.ext <;> dsimp [z, squareLeft, stripPoint] <;> ring
    exact he.symm ▸ hrep
  · let z : UnitSquare := ⟨⟨1 - (p.2 : ℝ) / 48, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩,
      ⟨((p.1 : ℝ) - 288) / 288, ⟨by linarith, by linarith [hx.2]⟩⟩⟩
    refine ⟨z, (fromSquare_right z (by dsimp [z]; linarith [hy.2])).trans ?_⟩
    have he : squareRight z = stripPoint p := by
      apply Prod.ext <;> dsimp [z, squareRight, stripPoint] <;> ring
    exact he.symm ▸ hrep

def opposite (a b : ℝ) : Prop := a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0

def corner (p : UnitSquare) : Prop :=
  ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1)

/-- Exactly the identifications generated by `(0,y) ~ (1,y)` and
`(x,0) ~ (1-x,1)`, including their transitive closure at the corners. -/
def squareRel (p q : UnitSquare) : Prop :=
  p = q ∨ (p.2 = q.2 ∧ opposite p.1 q.1) ∨
    ((p.1 : ℝ) + (q.1 : ℝ) = 1 ∧ opposite p.2 q.2) ∨ (corner p ∧ corner q)

private theorem squareRel_symm {p q : UnitSquare} (h : squareRel p q) : squareRel q p := by
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨h.symm, h'.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(add_comm _ _).trans h,
      h'.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩))
  · exact Or.inr (Or.inr (Or.inr h.symm))

private theorem same_half_rel {p q : UnitSquare} {k : ℤ} {b : ℝ}
    (hx : (p.1 : ℝ) = q.1) (hy : (q.2 : ℝ) = (p.2 : ℝ) + k)
    (hc : Even k ∨ (p.1 : ℝ) = b ∨ (p.1 : ℝ) = 1 / 2) (hb : b = 0 ∨ b = 1) :
    squareRel p q := by
  have hp := p.2.property
  have hq := q.2.property
  have hlo : (-1 : ℤ) ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith [hp.2, hq.1])
  have hhi : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith [hp.1, hq.2])
  have he : k = 0 → squareRel p q := fun h => Or.inl
    (Prod.ext (Subtype.ext hx) (Subtype.ext (by norm_num [h] at hy; exact hy.symm)))
  by_cases hz : k = 0
  · exact he hz
  have opp : opposite p.2 q.2 := by
    interval_cases k <;> norm_num at hy hz
    · exact Or.inr ⟨by linarith [hp.2, hq.1], by linarith [hp.2, hq.1]⟩
    · exact Or.inl ⟨by linarith [hp.1, hq.2], by linarith [hp.1, hq.2]⟩
  have hodd : ¬ Even k := by interval_cases k <;> first | contradiction | decide
  rcases hc.resolve_left hodd with h | h
  · have hpx : (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := hb.imp (h.trans ·) (h.trans ·)
    have hqx : (q.1 : ℝ) = 0 ∨ (q.1 : ℝ) = 1 := hpx.imp (hx.symm.trans ·) (hx.symm.trans ·)
    exact Or.inr (Or.inr (Or.inr ⟨⟨hpx, opp.imp And.left And.left⟩,
      hqx, opp.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, opp⟩))

private theorem cross_half_rel {p q : UnitSquare}
    (hp : (p.1 : ℝ) ≤ 1 / 2) (hq : 1 / 2 < (q.1 : ℝ))
    (h : fromSquare p = fromSquare q) : squareRel p q := by
  rw [fromSquare_left p hp, fromSquare_right q hq.le, project_rel_iff
    (squareLeft_mem p hp) (squareRight_mem q hq.le)] at h
  obtain ⟨hx, k, hy, hc⟩ := h
  dsimp [squareLeft, squareRight] at hx hy hc
  have hxs : (p.1 : ℝ) + (q.1 : ℝ) = 1 := by linarith
  have hy' : (1 : ℝ) + (q.2 : ℝ) = (p.2 : ℝ) + k := by linarith
  have hp' := p.2.property
  have hq' := q.2.property
  have hlo : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith [hp'.2, hq'.1])
  have hhi : k ≤ 2 := by exact_mod_cast (show (k : ℝ) ≤ 2 by linarith [hp'.1, hq'.2])
  interval_cases k
  · norm_num at hy'
    exact Or.inr (Or.inr (Or.inl ⟨hxs, Or.inr ⟨by linarith [hp'.2, hq'.1], by linarith [hp'.2, hq'.1]⟩⟩))
  · norm_num at hy'
    have hc' := hc.resolve_left (by decide : ¬ Even (1 : ℤ))
    have hpx : (p.1 : ℝ) = 0 := hc'.elim (fun h0 => by linarith) (fun h24 => by linarith)
    exact Or.inr (Or.inl ⟨Subtype.ext (by linarith), Or.inl ⟨hpx, by linarith⟩⟩)
  · norm_num at hy'
    exact Or.inr (Or.inr (Or.inl ⟨hxs, Or.inl ⟨by linarith [hp'.1, hq'.2], by linarith [hp'.1, hq'.2]⟩⟩))

private theorem squareRel_of_eq {p q : UnitSquare} (h : fromSquare p = fromSquare q) : squareRel p q := by
  by_cases hp : (p.1 : ℝ) ≤ 1 / 2 <;> by_cases hq : (q.1 : ℝ) ≤ 1 / 2
  · rw [fromSquare_left p hp, fromSquare_left q hq, project_rel_iff
      (squareLeft_mem p hp) (squareLeft_mem q hq)] at h
    obtain ⟨hx, k, hy, hc⟩ := h
    dsimp [squareLeft] at hx hy hc
    exact same_half_rel (by linarith) (by linarith)
      (hc.imp id (fun h => h.imp (fun h => by linarith) (fun h => by linarith))) (Or.inl rfl)
  · exact cross_half_rel hp (lt_of_not_ge hq) h
  · exact squareRel_symm (cross_half_rel hq (lt_of_not_ge hp) h.symm)
  · have hp' := (lt_of_not_ge hp).le
    have hq' := (lt_of_not_ge hq).le
    rw [fromSquare_right p hp', fromSquare_right q hq', project_rel_iff
      (squareRight_mem p hp') (squareRight_mem q hq')] at h
    obtain ⟨hx, k, hy, hc⟩ := h
    dsimp [squareRight] at hx hy hc
    exact same_half_rel (by linarith) (by linarith)
      (hc.imp id (fun h => h.imp (fun h => by linarith) (fun h => by linarith))) (Or.inr rfl)


private theorem square_translate {p q : UnitSquare} (hp : (p.1 : ℝ) = 0)
    (hq : (q.1 : ℝ) = 1) (h : p.2 = q.2) : fromSquare p = fromSquare q := by
  have hp' : (p.1 : ℝ) ≤ 1 / 2 := by rw [hp]; norm_num
  have hq' : 1 / 2 ≤ (q.1 : ℝ) := by rw [hq]; norm_num
  rw [fromSquare_left p hp', fromSquare_right q hq', project_rel_iff
    (squareLeft_mem p hp') (squareRight_mem q hq')]
  exact ⟨by simp [squareLeft, squareRight, hp, hq], 1, by simp [squareLeft, squareRight, h, add_comm],
    Or.inr (Or.inl (by simp [squareLeft, hp]))⟩

private theorem square_twist {p q : UnitSquare} (hp : (p.2 : ℝ) = 0)
    (hq : (q.2 : ℝ) = 1) (h : (p.1 : ℝ) + (q.1 : ℝ) = 1) : fromSquare p = fromSquare q := by
  by_cases hh : (p.1 : ℝ) ≤ 1 / 2
  · have hh' : 1 / 2 ≤ (q.1 : ℝ) := by linarith
    rw [fromSquare_left p hh, fromSquare_right q hh', project_rel_iff
      (squareLeft_mem p hh) (squareRight_mem q hh')]
    exact ⟨by dsimp [squareLeft, squareRight]; linarith, 2,
      by norm_num [squareLeft, squareRight, hp, hq], Or.inl (by decide)⟩
  · have ha := (lt_of_not_ge hh).le
    have hb : (q.1 : ℝ) ≤ 1 / 2 := by linarith
    rw [fromSquare_right p ha, fromSquare_left q hb, project_rel_iff
      (squareRight_mem p ha) (squareLeft_mem q hb)]
    exact ⟨by dsimp [squareLeft, squareRight]; linarith, 0,
      by norm_num [squareLeft, squareRight, hp, hq], Or.inl (by decide)⟩

private def origin : UnitSquare := (⟨0, by norm_num⟩, ⟨0, by norm_num⟩)

private def bottomRight : UnitSquare := (⟨1, by norm_num⟩, ⟨0, by norm_num⟩)

private theorem square_corner {p : UnitSquare} (h : corner p) : fromSquare origin = fromSquare p := by
  have hor : fromSquare origin = fromSquare bottomRight := square_translate rfl rfl rfl
  rcases h with ⟨hx | hx, hy | hy⟩
  · have he : origin = p := Prod.ext (Subtype.ext hx.symm) (Subtype.ext hy.symm)
    rw [he]
  · exact hor.trans (square_twist (p := bottomRight) rfl hy (by change 1 + (p.1 : ℝ) = 1; rw [hx]; norm_num))
  · exact square_translate rfl hx (Subtype.ext hy.symm)
  · exact square_twist rfl hy (by change 0 + (p.1 : ℝ) = 1; rw [hx]; norm_num)

private theorem eq_of_squareRel {p q : UnitSquare} (h : squareRel p q) : fromSquare p = fromSquare q := by
  rcases h with h | ⟨hy, h⟩ | ⟨hx, h⟩ | ⟨hp, hq⟩
  · rw [h]
  · rcases h with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · exact square_translate h₀ h₁ hy
    · exact (square_translate h₀ h₁ hy.symm).symm
  · rcases h with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · exact square_twist h₀ h₁ hx
    · exact (square_twist h₀ h₁ ((add_comm _ _).trans hx)).symm
  · exact (square_corner hp).symm.trans (square_corner hq)

theorem fromSquare_eq_iff (p q : UnitSquare) : fromSquare p = fromSquare q ↔ squareRel p q :=
  ⟨squareRel_of_eq, eq_of_squareRel⟩

def squareSetoid : Setoid UnitSquare where
  r := squareRel
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => (fromSquare_eq_iff _ _).mp ((fromSquare_eq_iff _ _).mpr h).symm
    trans := fun hp hq =>
      (fromSquare_eq_iff _ _).mp (((fromSquare_eq_iff _ _).mpr hp).trans ((fromSquare_eq_iff _ _).mpr hq)) }

/-- The standard square quotient and Koman's annular quotient are homeomorphic. -/
noncomputable def squareHomeomorph : Quotient squareSetoid ≃ₜ KleinBottle := by
  let f : Quotient squareSetoid → KleinBottle := Quotient.lift fromSquare (fun p q => (fromSquare_eq_iff p q).mpr)
  have hf : Continuous f := isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_fromSquare
  have hinj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b (fun p q h => ?_)
    exact Quotient.sound ((fromSquare_eq_iff p q).mp h)
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨p, hp⟩ := fromSquare_surjective a
    exact ⟨Quotient.mk _ p, hp⟩
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

theorem squareHomeomorph_mk (p : UnitSquare) :
    squareHomeomorph (Quotient.mk squareSetoid p) = fromSquare p := rfl

end Paper2.ExtLinkages.Koman
