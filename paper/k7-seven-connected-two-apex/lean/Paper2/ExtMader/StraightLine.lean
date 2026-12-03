module

public import Paper2.Basic

@[expose] public section

namespace Paper2.ExtMader

open GraphMinor Set

private def orient (a b p : ℂ) : ℝ :=
  (b.re - a.re) * (p.im - a.im) - (b.im - a.im) * (p.re - a.re)

private theorem orient_segment {a b : ℂ} {t : ℝ} (p q : ℂ) :
    orient p q ((1 - t) • a + t • b) = (1 - t) * orient p q a + t * orient p q b := by
  simp only [orient, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem orient_self_left (a b : ℂ) : orient a b a = 0 := by simp [orient]

private theorem orient_self_right (a b : ℂ) : orient a b b = 0 := by
  simp only [orient]
  ring

private theorem orient_zero_of_mem_segment {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    orient a b z = 0 := by
  rw [segment_eq_image] at hz
  obtain ⟨t, _, rfl⟩ := hz
  rw [orient_segment, orient_self_left, orient_self_right]
  ring

private theorem segment_disjoint_of_strictSide {a b c d z : ℂ}
    (hz : z ∈ segment ℝ a b) (hw : z ∈ segment ℝ c d)
    (h : 0 < orient a b c ∧ 0 < orient a b d ∨ orient a b c < 0 ∧ orient a b d < 0) :
    False := by
  have hz' := orient_zero_of_mem_segment hz
  rw [segment_eq_image] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  rw [orient_segment] at hz'
  obtain ⟨ht₀, ht₁⟩ := ht
  rcases ht₀.eq_or_lt with ht | ht
  · rw [← ht] at hz'
    rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> linarith
  · have ht' : 0 ≤ 1 - t := by linarith
    rcases h with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · linarith [mul_nonneg ht' hc.le, mul_pos ht hd]
    · linarith [mul_nonpos_of_nonneg_of_nonpos ht' hc.le, mul_neg_of_pos_of_neg ht hd]

private theorem segment_inter_eq_left {a b c z : ℂ} (hz : z ∈ segment ℝ a b)
    (hw : z ∈ segment ℝ a c) (h : orient a b c ≠ 0) : z = a := by
  have hz' := orient_zero_of_mem_segment hz
  rw [segment_eq_image] at hw
  obtain ⟨t, _, rfl⟩ := hw
  rw [orient_segment, orient_self_left, mul_zero, zero_add, mul_eq_zero] at hz'
  simp [hz'.resolve_right h]

private def point (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private theorem point_re (p : ℤ × ℤ) : (point p).re = p.1 := by simp [point, Complex.mul_re]

private theorem point_im (p : ℤ × ℤ) : (point p).im = p.2 := by simp [point, Complex.mul_im]

/-- Signed area computed on integer coordinates. -/
def side (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem orient_point (a b c : ℤ × ℤ) :
    orient (point a) (point b) (point c) = (side a b c : ℝ) := by
  simp [orient, point_re, point_im, side]

private theorem point_injective : Function.Injective point := by
  intro p q h
  exact Prod.ext (by simpa [point_re] using congrArg Complex.re h)
    (by simpa [point_im] using congrArg Complex.im h)

private theorem segment_isLine {a b : ℂ} (hab : a ≠ b) :
    Surface.IsLineWithEnds (segment ℝ a b) a b := by
  let f : unitInterval → ℂ := fun t => AffineMap.lineMap a b (t : ℝ)
  have hc : Continuous f := AffineMap.lineMap_continuous.comp continuous_subtype_val
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (AffineMap.lineMap_injective ℝ hab h)
  have hr : range f = segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    ext z
    exact ⟨fun ⟨t, ht⟩ => ⟨t.1, t.2, ht⟩, fun ⟨t, ht, hz⟩ => ⟨⟨t, ht⟩, hz⟩⟩
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr),
    by change f 0 = a; simp [f], by change f 1 = b; simp [f]⟩

/-- Both endpoints of a segment lie strictly on the same side of a line. -/
def strictSide (a b c d : ℤ × ℤ) : Prop :=
  0 < side a b c ∧ 0 < side a b d ∨ side a b c < 0 ∧ side a b d < 0

instance (a b c d : ℤ × ℤ) : Decidable (strictSide a b c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Integer coordinates with orientation and separation certificates yield a plane embedding. -/
theorem planar_of_coordinates {V : Type} [Finite V] {G : SimpleGraph V} (p : V → ℤ × ℤ)
    (hinj : Function.Injective p)
    (hvertex : ∀ {a b c}, G.Adj a b → c ≠ a → c ≠ b → side (p a) (p b) (p c) ≠ 0)
    (hedge : ∀ {a b c d}, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      strictSide (p a) (p b) (p c) (p d) ∨ strictSide (p c) (p d) (p a) (p b)) :
    IsPlanar G := by
  let q := point ∘ p
  have hq : Function.Injective q := point_injective.comp hinj
  have hne {a b c} (hab : G.Adj a b) (hca : c ≠ a) (hcb : c ≠ b) :
      orient (q a) (q b) (q c) ≠ 0 := by
    change orient (point (p a)) (point (p b)) (point (p c)) ≠ 0
    rw [orient_point, Int.cast_ne_zero]
    exact hvertex hab hca hcb
  have hstrict {a b c d} (h : strictSide (p a) (p b) (p c) (p d)) :
      0 < orient (q a) (q b) (q c) ∧ 0 < orient (q a) (q b) (q d) ∨
        orient (q a) (q b) (q c) < 0 ∧ orient (q a) (q b) (q d) < 0 := by
    simp only [q, Function.comp_apply, orient_point, Int.cast_pos, Int.cast_lt_zero]
    exact h
  refine ⟨{
    pt := q
    line := fun a b => segment ℝ (q a) (q b)
    finite := finite_univ
    injOn := hq.injOn
    line_comm := fun _ _ => segment_symm ℝ _ _
    isLine := fun _ _ _ _ hab => segment_isLine (hq.ne hab.ne)
    inter := ?_
    avoid := ?_ }⟩
  · intro a _ b _ c _ d _ hab hcd he z hz
    obtain ⟨hz₁, hz₂⟩ := hz
    have shared {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hwv : w ≠ v)
        (huv' : z ∈ segment ℝ (q u) (q v)) (huw' : z ∈ segment ℝ (q u) (q w)) :
        z = q u := segment_inter_eq_left huv' huw' (hne huv huw.ne.symm hwv)
    by_cases hac : a = c
    · subst c
      exact ⟨a, by simp, (shared hab hcd (fun he' => he (he' ▸ rfl)) hz₁ hz₂).symm⟩
    by_cases had : a = d
    · subst d
      have hc : c ≠ b := fun h => he (Sym2.eq_iff.mpr (Or.inr ⟨rfl, h.symm⟩))
      rw [segment_symm ℝ (q c) (q a)] at hz₂
      exact ⟨a, by simp, (shared hab hcd.symm hc hz₁ hz₂).symm⟩
    by_cases hbc : b = c
    · subst c
      have hd : d ≠ a := fun h => had h.symm
      rw [segment_symm ℝ (q a) (q b)] at hz₁
      exact ⟨b, by simp, (shared hab.symm hcd hd hz₁ hz₂).symm⟩
    by_cases hbd : b = d
    · subst d
      rw [segment_symm ℝ (q a) (q b)] at hz₁
      rw [segment_symm ℝ (q c) (q b)] at hz₂
      exact ⟨b, by simp, (shared hab.symm hcd.symm (fun h => hac h.symm) hz₁ hz₂).symm⟩
    rcases hedge hab hcd hac had hbc hbd with h | h
    · exact (segment_disjoint_of_strictSide hz₁ hz₂ (hstrict h)).elim
    · exact (segment_disjoint_of_strictSide hz₂ hz₁ (hstrict h)).elim
  · intro a _ b _ hab c _ hc
    by_contra! h
    exact hne hab h.1 h.2 (orient_zero_of_mem_segment hc)

end Paper2.ExtMader
