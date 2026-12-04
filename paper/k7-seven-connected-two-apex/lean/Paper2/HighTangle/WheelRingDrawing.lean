module

public import Paper2.HighTangle.WheelRingTemplate
public import GraphMinor.Surface.Lunes

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

private abbrev Point := ℤ × ℤ

/-- Integer coordinates of the wheel, its eight square rings, and the
port above the outermost ring. -/
def wheelCoordinates : Fin 93 → ℤ × ℤ :=
  ![(-8, 8), (-12, 12), (-7, 9), (-11, 13), (-16, 16), (0, 16), (-20, 20),
    (8, 8), (12, 12), (9, 7), (13, 11), (16, 16), (16, 0), (20, 20),
    (8, -8), (12, -12), (7, -9), (11, -13), (16, -16), (0, -16), (20, -20),
    (-8, -8), (-12, -12), (-9, -7), (-13, -11), (-16, -16), (-16, 0), (-20, -20),
    (-4, 4), (4, 4), (4, -4), (-4, -4), (-2, 4), (0, 4), (-2, 3),
    (0, 3), (2, 4), (2, 1), (1, 0), (3, 0), (0, 20), (20, 0),
    (0, -20), (-20, 0), (-24, 24), (0, 24), (24, 24), (24, 0), (24, -24),
    (0, -24), (-24, -24), (-24, 0), (-28, 28), (0, 28), (28, 28), (28, 0),
    (28, -28), (0, -28), (-28, -28), (-28, 0), (-32, 32), (0, 32), (32, 32),
    (32, 0), (32, -32), (0, -32), (-32, -32), (-32, 0), (-36, 36), (0, 36),
    (36, 36), (36, 0), (36, -36), (0, -36), (-36, -36), (-36, 0), (-40, 40),
    (0, 40), (40, 40), (40, 0), (40, -40), (0, -40), (-40, -40), (-40, 0),
    (-44, 44), (0, 44), (44, 44), (44, 0), (44, -44), (0, -44), (-44, -44),
    (-44, 0), (0, 46)]

private noncomputable def asComplex (p : Point) : ℂ := ⟨p.1, p.2⟩

noncomputable def wheelPoint (v : Fin 93) : ℂ := ⟨(wheelCoordinates v).1, (wheelCoordinates v).2⟩

private def evaluate (d p : Point) : ℤ := d.1 * p.1 + d.2 * p.2

private noncomputable def projection (d : Point) (p : ℂ) : ℝ := d.1 * p.re + d.2 * p.im

private theorem projection_cast (d p : Point) :
    projection d (asComplex p) = (evaluate d p : ℝ) := by
  simp only [projection, asComplex, evaluate, Int.cast_add, Int.cast_mul]

private def normal (p q : Point) : Point := (p.2 - q.2, q.1 - p.1)

private def directions (a b c d : Point) : List Point := [(1, 0), (0, 1), normal a b, normal c d]

private def strictlyBefore (n a b c d : Point) : Prop :=
  evaluate n a < evaluate n c ∧ evaluate n a < evaluate n d ∧
    evaluate n b < evaluate n c ∧ evaluate n b < evaluate n d

private instance (n a b c d : Point) : Decidable (strictlyBefore n a b c d) := by
  unfold strictlyBefore
  infer_instance

private def segmentCertificate (a b c d : Point) : Bool :=
  (directions a b c d).any fun n => decide (strictlyBefore n a b c d ∨ strictlyBefore n c d a b)

private def raysSeparated (n a b c : Point) : Prop :=
  (evaluate n b ≤ evaluate n a ∧ evaluate n a < evaluate n c) ∨
  (evaluate n b < evaluate n a ∧ evaluate n a ≤ evaluate n c) ∨
  (evaluate n c ≤ evaluate n a ∧ evaluate n a < evaluate n b) ∨
  (evaluate n c < evaluate n a ∧ evaluate n a ≤ evaluate n b)

private instance (n a b c : Point) : Decidable (raysSeparated n a b c) := by
  unfold raysSeparated
  infer_instance

private def rayCertificate (a b c : Point) : Bool :=
  (directions a b a c).any fun n => decide (raysSeparated n a b c)

private theorem projection_on_segment (n : Point) {u v z : ℂ} (h : z ∈ segment ℝ u v) :
    min (projection n u) (projection n v) ≤ projection n z ∧
      projection n z ≤ max (projection n u) (projection n v) := by
  obtain ⟨a, b, ha, hb, hsum, rfl⟩ := h
  have he : projection n (a • u + b • v) = a * projection n u + b * projection n v := by
    simp only [projection, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  rw [he]
  constructor
  · calc
      _ = a * min (projection n u) (projection n v) + b * min (projection n u) (projection n v) := by
        rw [← add_mul, hsum, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  · calc
      _ ≤ a * max (projection n u) (projection n v) + b * max (projection n u) (projection n v) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = _ := by rw [← add_mul, hsum, one_mul]

private theorem projection_endpoint (n : Point) {u v z : ℂ} (h : z ∈ segment ℝ u v)
    (hne : projection n u ≠ projection n v) (he : projection n z = projection n u) : z = u := by
  obtain ⟨a, b, _, _, hs, rfl⟩ := h
  have ha : projection n (a • u + b • v) = a * projection n u + b * projection n v := by
    simp only [projection, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    ring
  rw [ha] at he
  have hmul : b * (projection n v - projection n u) = 0 := by
    linear_combination he - projection n u * hs
  have hb : b = 0 := (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.mpr hne.symm)
  subst b
  simp at hs
  simp [hs]

private theorem segmentCertificate_sound {a b c d : Point} (h : segmentCertificate a b c d = true)
    {z : ℂ} (h₁ : z ∈ segment ℝ (asComplex a) (asComplex b))
    (h₂ : z ∈ segment ℝ (asComplex c) (asComplex d)) : False := by
  unfold segmentCertificate at h
  obtain ⟨n, _, hn⟩ := List.any_eq_true.1 h
  have bound {p q r s : Point} (hp : strictlyBefore n p q r s) :
      max (projection n (asComplex p)) (projection n (asComplex q)) <
        min (projection n (asComplex r)) (projection n (asComplex s)) := by
    rcases hp with ⟨hpr, hps, hqr, hqs⟩
    simp only [projection_cast, max_lt_iff, lt_min_iff]
    exact ⟨⟨by exact_mod_cast hpr, by exact_mod_cast hqr⟩,
      ⟨by exact_mod_cast hps, by exact_mod_cast hqs⟩⟩
  rcases of_decide_eq_true hn with h | h
  · exact (not_lt_of_ge ((projection_on_segment n h₂).1.trans (projection_on_segment n h₁).2)) (bound h)
  · exact (not_lt_of_ge ((projection_on_segment n h₁).1.trans (projection_on_segment n h₂).2)) (bound h)

private theorem rayCertificate_sound {a b c : Point} (h : rayCertificate a b c = true)
    {z : ℂ} (h₁ : z ∈ segment ℝ (asComplex a) (asComplex b))
    (h₂ : z ∈ segment ℝ (asComplex a) (asComplex c)) : z = asComplex a := by
  unfold rayCertificate at h
  obtain ⟨n, _, hn⟩ := List.any_eq_true.1 h
  have aux {v w : Point} (hlo : evaluate n v ≤ evaluate n a) (hhi : evaluate n a ≤ evaluate n w)
      (hstrict : evaluate n v < evaluate n a ∨ evaluate n a < evaluate n w)
      (hv : z ∈ segment ℝ (asComplex a) (asComplex v))
      (hw : z ∈ segment ℝ (asComplex a) (asComplex w)) : z = asComplex a := by
    have hle : projection n (asComplex v) ≤ projection n (asComplex a) := by
      simp only [projection_cast]
      exact_mod_cast hlo
    have hge : projection n (asComplex a) ≤ projection n (asComplex w) := by
      simp only [projection_cast]
      exact_mod_cast hhi
    have hh₁ := (projection_on_segment n hv).2
    have hh₂ := (projection_on_segment n hw).1
    rw [max_eq_left hle] at hh₁
    rw [min_eq_left hge] at hh₂
    have he := hh₁.antisymm hh₂
    rcases hstrict with h | h
    · apply projection_endpoint n hv _ he
      simp only [projection_cast]
      exact_mod_cast h.ne'
    · apply projection_endpoint n hw _ he
      simp only [projection_cast]
      exact_mod_cast h.ne
  rcases of_decide_eq_true hn with (⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩)
  · exact aux hl hr.le (Or.inr hr) h₁ h₂
  · exact aux hl.le hr (Or.inl hl) h₁ h₂
  · exact aux hl hr.le (Or.inr hr) h₂ h₁
  · exact aux hl.le hr (Or.inl hl) h₂ h₁

private abbrev WheelEdge := Fin 93 × Fin 93

private def edgeCheck (e f : WheelEdge) : Bool :=
  if s(e.1, e.2) = s(f.1, f.2) then true
  else if e.1 = f.1 then rayCertificate (wheelCoordinates e.1) (wheelCoordinates e.2) (wheelCoordinates f.2)
  else if e.1 = f.2 then rayCertificate (wheelCoordinates e.1) (wheelCoordinates e.2) (wheelCoordinates f.1)
  else if e.2 = f.1 then rayCertificate (wheelCoordinates e.2) (wheelCoordinates e.1) (wheelCoordinates f.2)
  else if e.2 = f.2 then rayCertificate (wheelCoordinates e.2) (wheelCoordinates e.1) (wheelCoordinates f.1)
  else segmentCertificate (wheelCoordinates e.1) (wheelCoordinates e.2)
    (wheelCoordinates f.1) (wheelCoordinates f.2)

private def vertexCheck (e : WheelEdge) (v : Fin 93) : Bool :=
  if v = e.1 ∨ v = e.2 then true
  else segmentCertificate (wheelCoordinates e.1) (wheelCoordinates e.2) (wheelCoordinates v) (wheelCoordinates v)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_edges :
    wheelGadgetEdges.all (fun e => wheelGadgetEdges.all (edgeCheck e)) = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_vertices :
    wheelGadgetEdges.all (fun e => (List.finRange 93).all (vertexCheck e)) = true := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem wheelPoint_injective : Function.Injective wheelPoint := by
  have hi : Function.Injective wheelCoordinates := by decide
  intro u v he
  exact hi (Prod.ext (Int.cast_injective (congrArg Complex.re he))
    (Int.cast_injective (congrArg Complex.im he)))

set_option maxRecDepth 4096 in
theorem wheelPoint_bounds (v : Fin 93) :
    -44 ≤ (wheelPoint v).re ∧ (wheelPoint v).re ≤ 44 ∧ (wheelPoint v).im ≤ 46 := by
  have h : ∀ v, -44 ≤ (wheelCoordinates v).1 ∧ (wheelCoordinates v).1 ≤ 44 ∧
      (wheelCoordinates v).2 ≤ 46 := by decide
  change (-44 : ℝ) ≤ (wheelCoordinates v).1 ∧ (wheelCoordinates v).1 ≤ (44 : ℝ) ∧
    (wheelCoordinates v).2 ≤ (46 : ℝ)
  obtain ⟨hlo, hhi, him⟩ := h v
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, by exact_mod_cast him⟩

set_option maxRecDepth 4096 in
theorem wheelPoint_below_spine (v : Fin 93) (hv : v ≠ wheelSpine) : (wheelPoint v).im < 46 := by
  have h : ∀ v, v ≠ wheelSpine → (wheelCoordinates v).2 < 46 := by decide
  change ((wheelCoordinates v).2 : ℝ) < 46
  exact_mod_cast h v hv

theorem wheelPoint_spine : wheelPoint wheelSpine = ⟨0, 46⟩ := by
  have h : wheelCoordinates wheelSpine = (0, 46) := by decide
  norm_num [wheelPoint, h]

private theorem local_lines_inter (e f : WheelEdge) (he : e ∈ wheelGadgetEdges)
    (hf : f ∈ wheelGadgetEdges) (hne : s(e.1, e.2) ≠ s(f.1, f.2)) {z : ℂ}
    (hz : z ∈ segment ℝ (wheelPoint e.1) (wheelPoint e.2) ∩
      segment ℝ (wheelPoint f.1) (wheelPoint f.2)) :
    ∃ w ∈ ({e.1, e.2} : Set (Fin 93)) ∩ {f.1, f.2}, wheelPoint w = z := by
  have hc : edgeCheck e f = true := List.all_eq_true.1 (List.all_eq_true.1 checked_edges e he) f hf
  by_cases h₁ : e.1 = f.1
  · simp only [edgeCheck, ite_eq_right hne, ite_eq_left h₁] at hc
    refine ⟨e.1, ⟨Or.inl rfl, Or.inl h₁⟩, (rayCertificate_sound hc ?_ ?_).symm⟩
    · exact hz.1
    · exact h₁.symm ▸ hz.2
  by_cases h₂ : e.1 = f.2
  · simp only [edgeCheck, ite_eq_right hne, ite_eq_right h₁, ite_eq_left h₂] at hc
    refine ⟨e.1, ⟨Or.inl rfl, Or.inr h₂⟩, (rayCertificate_sound hc hz.1 ?_).symm⟩
    change z ∈ segment ℝ (wheelPoint e.1) (wheelPoint f.1)
    rw [h₂, segment_symm ℝ (wheelPoint f.2) (wheelPoint f.1)]
    exact hz.2
  by_cases h₃ : e.2 = f.1
  · simp only [edgeCheck, ite_eq_right hne, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left h₃] at hc
    refine ⟨e.2, ⟨Or.inr rfl, Or.inl h₃⟩, (rayCertificate_sound hc ?_ (h₃.symm ▸ hz.2)).symm⟩
    change z ∈ segment ℝ (wheelPoint e.2) (wheelPoint e.1)
    rw [segment_symm ℝ (wheelPoint e.2) (wheelPoint e.1)]
    exact hz.1
  by_cases h₄ : e.2 = f.2
  · simp only [edgeCheck, ite_eq_right hne, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃,
      ite_eq_left h₄] at hc
    refine ⟨e.2, ⟨Or.inr rfl, Or.inr h₄⟩, (rayCertificate_sound hc ?_ ?_).symm⟩
    · change z ∈ segment ℝ (wheelPoint e.2) (wheelPoint e.1)
      rw [segment_symm ℝ (wheelPoint e.2) (wheelPoint e.1)]
      exact hz.1
    · change z ∈ segment ℝ (wheelPoint e.2) (wheelPoint f.1)
      rw [h₄, segment_symm ℝ (wheelPoint f.2) (wheelPoint f.1)]
      exact hz.2
  · simp only [edgeCheck, ite_eq_right hne, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃,
      ite_eq_right h₄] at hc
    exact (segmentCertificate_sound hc hz.1 hz.2).elim

private theorem local_line_avoid (e : WheelEdge) (he : e ∈ wheelGadgetEdges) (v : Fin 93)
    (hv : wheelPoint v ∈ segment ℝ (wheelPoint e.1) (wheelPoint e.2)) :
    v = e.1 ∨ v = e.2 := by
  by_contra h
  have hc : vertexCheck e v = true :=
    List.all_eq_true.1 (List.all_eq_true.1 checked_vertices e he) v (List.mem_finRange _)
  simp only [vertexCheck, ite_eq_right h] at hc
  exact segmentCertificate_sound hc hv (left_mem_segment ℝ (wheelPoint v) (wheelPoint v))

/-- The certified straight-line drawing of a single wheel-and-rings gadget. -/
noncomputable def wheelGadgetPlane : PlaneEmbedding wheelGadget univ where
  pt := wheelPoint
  line a b := segment ℝ (wheelPoint a) (wheelPoint b)
  finite := Set.toFinite _
  injOn := wheelPoint_injective.injOn
  line_comm _ _ := segment_symm ℝ _ _
  isLine _ _ _ _ h := isLineWithEnds_segment (wheelPoint_injective.ne h.ne)
  inter u _ v _ x _ y _ huv hxy hne z hz := by
    rcases ((SimpleGraph.fromRel_adj _ u v).1 huv).2 with h₁ | h₁ <;>
      rcases ((SimpleGraph.fromRel_adj _ x y).1 hxy).2 with h₂ | h₂
    · obtain ⟨w, hw, he⟩ := local_lines_inter (u, v) (x, y) h₁ h₂ hne hz
      exact ⟨w, hw, he⟩
    · obtain ⟨w, hw, he⟩ := local_lines_inter (u, v) (y, x) h₁ h₂
        (by rwa [show s(y, x) = s(x, y) from Sym2.eq_swap])
        ⟨hz.1, by simpa only [segment_symm ℝ (wheelPoint y) (wheelPoint x)] using hz.2⟩
      exact ⟨w, ⟨hw.1, hw.2.symm⟩, he⟩
    · obtain ⟨w, hw, he⟩ := local_lines_inter (v, u) (x, y) h₁ h₂
        (by rwa [show s(v, u) = s(u, v) from Sym2.eq_swap])
        ⟨by simpa only [segment_symm ℝ (wheelPoint v) (wheelPoint u)] using hz.1, hz.2⟩
      exact ⟨w, ⟨hw.1.symm, hw.2⟩, he⟩
    · obtain ⟨w, hw, he⟩ := local_lines_inter (v, u) (y, x) h₁ h₂
        (by rwa [show s(v, u) = s(u, v) from Sym2.eq_swap, show s(y, x) = s(x, y) from Sym2.eq_swap])
        ⟨by simpa only [segment_symm ℝ (wheelPoint v) (wheelPoint u)] using hz.1,
          by simpa only [segment_symm ℝ (wheelPoint y) (wheelPoint x)] using hz.2⟩
      exact ⟨w, ⟨hw.1.symm, hw.2.symm⟩, he⟩
  avoid u _ v _ h w _ hw := by
    rcases ((SimpleGraph.fromRel_adj _ u v).1 h).2 with h₁ | h₂
    · exact local_line_avoid (u, v) h₁ _ hw
    · exact (local_line_avoid (v, u) h₂ _
        (by simpa only [segment_symm ℝ (wheelPoint v) (wheelPoint u)] using hw)).symm

end Paper2.HighTangle
