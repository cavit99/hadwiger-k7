module

public import Paper2.HighTangle.WheelCopies
public import Paper2.HighTangle.WheelRingDrawing
public import Paper2.HighTangle.PlaneSphereDrawing
import GraphMinor.GM05.DrawingSupportTransport

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface

private noncomputable def wheelShift {p : ℕ} (i : Fin p) : ℂ := ⟨100 * (i.val : ℝ), 0⟩

private noncomputable def wheelCopyPoint {p : ℕ} (v : Fin p × Fin 93) : ℂ :=
  wheelShift v.1 + wheelPoint v.2

private theorem spine_point {p : ℕ} (i : Fin p) :
    wheelCopyPoint (i, wheelSpine) = ⟨100 * (i.val : ℝ), 46⟩ := by
  apply Complex.ext <;> simp [wheelCopyPoint, wheelShift, wheelPoint_spine]

private theorem copy_point_re {p : ℕ} (i : Fin p) (v : Fin 93) :
    100 * (i.val : ℝ) - 44 ≤ (wheelCopyPoint (i, v)).re ∧
      (wheelCopyPoint (i, v)).re ≤ 100 * (i.val : ℝ) + 44 := by
  obtain ⟨hlo, hhi, _⟩ := wheelPoint_bounds v
  change _ ≤ 100 * (i.val : ℝ) + (wheelPoint v).re ∧ 100 * (i.val : ℝ) + (wheelPoint v).re ≤ _
  exact ⟨by linarith, by linarith⟩

private theorem copy_point_im {p : ℕ} (i : Fin p) (v : Fin 93) :
    (wheelCopyPoint (i, v)).im = (wheelPoint v).im := by
  change 0 + (wheelPoint v).im = _
  exact zero_add _

private theorem strip_index_eq {p : ℕ} (i j : Fin p) {t : ℝ}
    (hi : 100 * (i.val : ℝ) - 44 ≤ t ∧ t ≤ 100 * (i.val : ℝ) + 44)
    (hj : 100 * (j.val : ℝ) - 44 ≤ t ∧ t ≤ 100 * (j.val : ℝ) + 44) : i = j := by
  by_contra h
  have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne h' with hlt | hlt
  · have hn : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hi.2, hj.1]
  · have hn : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hj.2, hi.1]

private theorem wheelCopyPoint_injective {p : ℕ} : Function.Injective (@wheelCopyPoint p) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ he
  have re := congrArg Complex.re he
  have hij := strip_index_eq i j (copy_point_re i u) (re.symm ▸ copy_point_re j v)
  subst j
  exact Prod.ext rfl (wheelPoint_injective (add_left_cancel he))

private theorem segment_re_bounds {u v z : ℂ} (h : z ∈ segment ℝ u v) :
    min u.re v.re ≤ z.re ∧ z.re ≤ max u.re v.re := by
  obtain ⟨a, b, ha, hb, hs, he⟩ := h
  have h' := congrArg Complex.re he
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at h'
  have hr : z.re ∈ segment ℝ u.re v.re := ⟨a, b, ha, hb, hs, h'⟩
  rw [segment_eq_Icc'] at hr
  exact hr

private theorem segment_im_bounds {u v z : ℂ} (h : z ∈ segment ℝ u v) :
    min u.im v.im ≤ z.im ∧ z.im ≤ max u.im v.im := by
  obtain ⟨a, b, ha, hb, hs, he⟩ := h
  have h' := congrArg Complex.im he
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at h'
  have hr : z.im ∈ segment ℝ u.im v.im := ⟨a, b, ha, hb, hs, h'⟩
  rw [segment_eq_Icc'] at hr
  exact hr

private theorem copy_segment_re {p : ℕ} {i : Fin p} {u v : Fin 93} {z : ℂ}
    (hz : z ∈ segment ℝ (wheelCopyPoint (i, u)) (wheelCopyPoint (i, v))) :
    100 * (i.val : ℝ) - 44 ≤ z.re ∧ z.re ≤ 100 * (i.val : ℝ) + 44 := by
  obtain ⟨h₁, h₂⟩ := segment_re_bounds hz
  obtain ⟨hu₁, hu₂⟩ := copy_point_re i u
  obtain ⟨hv₁, hv₂⟩ := copy_point_re i v
  exact ⟨(le_min hu₁ hv₁).trans h₁, h₂.trans (max_le hu₂ hv₂)⟩

private theorem copy_segment_at_spine {p : ℕ} {i : Fin p} {u v : Fin 93} {z : ℂ}
    (e : wheelGadget.Adj u v)
    (hz : z ∈ segment ℝ (wheelCopyPoint (i, u)) (wheelCopyPoint (i, v))) (hi : z.im = 46) :
    (wheelSpine = u ∨ wheelSpine = v) ∧ z = wheelCopyPoint (i, wheelSpine) := by
  have endpoint {x y : Fin 93} (hx : x = wheelSpine) (hy : y ≠ wheelSpine)
      (hz : z ∈ segment ℝ (wheelCopyPoint (i, x)) (wheelCopyPoint (i, y))) :
      z = wheelCopyPoint (i, wheelSpine) := by
    subst x
    obtain ⟨a, b, _, hb, hs, hEq⟩ := hz
    have hT := congrArg Complex.im hEq
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, spine_point, copy_point_im i y, hi] at hT
    have hbelow := wheelPoint_below_spine y hy
    have hb' : b = 0 := by
      by_contra h
      have hm := mul_pos (lt_of_le_of_ne hb (Ne.symm h)) (sub_pos.mpr hbelow)
      nlinarith
    subst b
    simp at hs
    simpa [hs] using hEq.symm
  by_cases hu : u = wheelSpine
  · exact ⟨Or.inl hu.symm, endpoint hu (fun h => e.ne (hu.trans h.symm)) hz⟩
  by_cases hv : v = wheelSpine
  · exact ⟨Or.inr hv.symm, endpoint hv hu (by rwa [segment_symm])⟩
  have hmax : max (wheelCopyPoint (i, u)).im (wheelCopyPoint (i, v)).im < 46 := by
    rw [copy_point_im, copy_point_im]
    exact max_lt_iff.mpr ⟨wheelPoint_below_spine u hu, wheelPoint_below_spine v hv⟩
  have hle := (segment_im_bounds hz).2
  rw [hi] at hle
  exact (hmax.not_ge hle).elim

private abbrev spineMin {p : ℕ} (i j : Fin p) := min i j
private abbrev spineMax {p : ℕ} (i j : Fin p) := max i j

private theorem spine_sorted_pair {p : ℕ} (i j : Fin p) :
    s(i, j) = s(spineMin i j, spineMax i j) := by
  rcases le_total i j with h | h
  · simp only [min_eq_left h, max_eq_right h]
  · rw [spineMin, spineMax, min_eq_right h, max_eq_left h]
    exact Sym2.eq_swap

private theorem spine_sorted_pair_members {p : ℕ} (i j : Fin p) :
    ({spineMin i j, spineMax i j} : Set (Fin p)) = {i, j} := by
  rcases le_total i j with h | h
  · simp only [min_eq_left h, max_eq_right h]
  · rw [spineMin, spineMax, min_eq_right h, max_eq_left h, pair_comm]

private theorem spine_consecutive {p : ℕ} {i j : Fin p} (e : (pathGraph p).Adj i j) :
    (spineMax i j).val = (spineMin i j).val + 1 := by
  rcases pathGraph_adj.1 e with h | h
  · have hle : i ≤ j := by change i.val ≤ j.val; omega
    simp only [min_eq_left hle, max_eq_right hle, h]
  · have hle : j ≤ i := by change j.val ≤ i.val; omega
    simp only [min_eq_right hle, max_eq_left hle, h]

private theorem spine_segment {p : ℕ} {i j : Fin p} {z : ℂ}
    (h : z ∈ segment ℝ (wheelCopyPoint (i, wheelSpine)) (wheelCopyPoint (j, wheelSpine))) :
    z.im = 46 ∧ (spineMin i j).val ≤ z.re / 100 ∧ z.re / 100 ≤ (spineMax i j).val := by
  have hi := segment_im_bounds h
  simp only [spine_point, min_self, max_self] at hi
  refine ⟨hi.2.antisymm hi.1, ?_⟩
  have hr := segment_re_bounds h
  simp only [spine_point] at hr
  rcases le_total i j with hle | hle
  · have hmul : 100 * (i.val : ℝ) ≤ 100 * (j.val : ℝ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)
    rw [spineMin, spineMax, min_eq_left hle, max_eq_right hle]
    rw [min_eq_left hmul, max_eq_right hmul] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · have hmul : 100 * (j.val : ℝ) ≤ 100 * (i.val : ℝ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)
    rw [spineMin, spineMax, min_eq_right hle, max_eq_left hle]
    rw [min_eq_right hmul, max_eq_left hmul] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

private theorem spine_vertex_on_segment {p : ℕ} {i j k : Fin p} (e : (pathGraph p).Adj i j)
    (h : wheelCopyPoint (k, wheelSpine) ∈
      segment ℝ (wheelCopyPoint (i, wheelSpine)) (wheelCopyPoint (j, wheelSpine))) : k ∈ ({i, j} : Set (Fin p)) := by
  have hh := (spine_segment h).2
  simp only [spine_point] at hh
  have hlo : (spineMin i j).val ≤ k.val := by
    exact_mod_cast (show ((spineMin i j).val : ℝ) ≤ k.val by linarith [hh.1])
  have hhi : k.val ≤ (spineMax i j).val := by
    exact_mod_cast (show (k.val : ℝ) ≤ (spineMax i j).val by linarith [hh.2])
  rw [← spine_sorted_pair_members i j]
  have hc := spine_consecutive e
  by_cases hl : k.val = (spineMin i j).val
  · exact Or.inl (Fin.ext hl)
  · exact Or.inr (Fin.ext (by omega))

private theorem spine_segments_inter {p : ℕ} {i j k l : Fin p} (e : (pathGraph p).Adj i j)
    (f : (pathGraph p).Adj k l) (hne : s(i, j) ≠ s(k, l)) {z : ℂ}
    (he : z ∈ segment ℝ (wheelCopyPoint (i, wheelSpine)) (wheelCopyPoint (j, wheelSpine)))
    (hf : z ∈ segment ℝ (wheelCopyPoint (k, wheelSpine)) (wheelCopyPoint (l, wheelSpine))) :
    ∃ w ∈ ({i, j} : Set (Fin p)) ∩ {k, l}, wheelCopyPoint (w, wheelSpine) = z := by
  have hi := spine_segment he
  have hk := spine_segment hf
  have h₁ := spine_consecutive e
  have h₂ := spine_consecutive f
  have hl : (spineMin i j).val ≠ (spineMin k l).val := by
    intro hh
    apply hne
    rw [spine_sorted_pair i j, spine_sorted_pair k l, Fin.ext hh,
      show spineMax i j = spineMax k l from Fin.ext (by omega)]
  rw [← spine_sorted_pair_members i j, ← spine_sorted_pair_members k l]
  rcases lt_or_gt_of_ne hl with h | h
  · have hn : (spineMax i j).val ≤ (spineMin k l).val := by omega
    have hn' : ((spineMax i j).val : ℝ) ≤ (spineMin k l).val := by exact_mod_cast hn
    have hEq : ((spineMax i j).val : ℝ) = (spineMin k l).val := by
      linarith [hi.2.2, hk.2.1]
    have hw : spineMax i j = spineMin k l := Fin.ext (by exact_mod_cast hEq)
    refine ⟨spineMax i j, ⟨Or.inr rfl, Or.inl hw⟩, ?_⟩
    rw [spine_point]
    exact Complex.ext (by linarith [hi.2.2, hk.2.1]) hi.1.symm
  · have hn : (spineMax k l).val ≤ (spineMin i j).val := by omega
    have hn' : ((spineMax k l).val : ℝ) ≤ (spineMin i j).val := by exact_mod_cast hn
    have hEq : ((spineMax k l).val : ℝ) = (spineMin i j).val := by
      linarith [hk.2.2, hi.2.1]
    have hw : spineMax k l = spineMin i j := Fin.ext (by exact_mod_cast hEq)
    refine ⟨spineMax k l, ⟨Or.inl hw, Or.inr rfl⟩, ?_⟩
    rw [spine_point]
    exact Complex.ext (by linarith [hk.2.2, hi.2.1]) hi.1.symm

private theorem copy_lines_inter {p : ℕ} (i j : Fin p) {a b c d : Fin 93}
    (e : wheelGadget.Adj a b) (f : wheelGadget.Adj c d) (hne : s((i, a), (i, b)) ≠ s((j, c), (j, d)))
    {z : ℂ} (hz : z ∈ segment ℝ (wheelCopyPoint (i, a)) (wheelCopyPoint (i, b)) ∩
      segment ℝ (wheelCopyPoint (j, c)) (wheelCopyPoint (j, d))) :
    ∃ w ∈ ({(i, a), (i, b)} : Set (Fin p × Fin 93)) ∩ {(j, c), (j, d)}, wheelCopyPoint w = z := by
  have h := strip_index_eq i j (copy_segment_re hz.1) (copy_segment_re hz.2)
  subst j
  let z' := z - wheelShift i
  have he : wheelShift i + z' = z := by dsimp [z']; abel
  have hz₁ : z' ∈ segment ℝ (wheelPoint a) (wheelPoint b) :=
    (mem_segment_translate ℝ (wheelShift i)).1 (he.symm ▸ hz.1)
  have hz₂ : z' ∈ segment ℝ (wheelPoint c) (wheelPoint d) :=
    (mem_segment_translate ℝ (wheelShift i)).1 (he.symm ▸ hz.2)
  have hne' : s(a, b) ≠ s(c, d) := fun h => hne (congrArg (Sym2.map fun v => (i, v)) h)
  obtain ⟨w, hw, he'⟩ := wheelGadgetPlane.inter a (mem_univ _) b (mem_univ _) c (mem_univ _)
    d (mem_univ _) e f hne' ⟨hz₁, hz₂⟩
  refine ⟨(i, w), ⟨hw.1.imp (congrArg (Prod.mk i)) (congrArg (Prod.mk i)),
    hw.2.imp (congrArg (Prod.mk i)) (congrArg (Prod.mk i))⟩, ?_⟩
  change wheelShift i + wheelPoint w = z
  exact (congrArg (wheelShift i + ·) he').trans he

private theorem copy_spine_lines_inter {p : ℕ} (i u v : Fin p) {a b : Fin 93}
    (e : wheelGadget.Adj a b) (f : (pathGraph p).Adj u v) {z : ℂ}
    (hz : z ∈ segment ℝ (wheelCopyPoint (i, a)) (wheelCopyPoint (i, b)) ∩
      segment ℝ (wheelCopyPoint (u, wheelSpine)) (wheelCopyPoint (v, wheelSpine))) :
    ∃ w ∈ ({(i, a), (i, b)} : Set (Fin p × Fin 93)) ∩ {(u, wheelSpine), (v, wheelSpine)},
      wheelCopyPoint w = z := by
  have ⟨hw, he⟩ := copy_segment_at_spine e hz.1 (spine_segment hz.2).1
  have hi := spine_vertex_on_segment f (he.symm ▸ hz.2)
  exact ⟨(i, wheelSpine), ⟨hw.imp (congrArg (Prod.mk i)) (congrArg (Prod.mk i)),
    hi.imp (congrArg (·, wheelSpine)) (congrArg (·, wheelSpine))⟩, he.symm⟩

/-- The multicopy template is planar for every number of copies. The
spine lies above each copy, meeting it only at its designated port. -/
private noncomputable def wheelCopiesPlane (p : ℕ) : PlaneEmbedding (wheelCopies p) univ where
  pt := wheelCopyPoint
  line u v := segment ℝ (wheelCopyPoint u) (wheelCopyPoint v)
  finite := Set.toFinite _
  injOn := wheelCopyPoint_injective.injOn
  line_comm _ _ := segment_symm ℝ _ _
  isLine _ _ _ _ e := isLineWithEnds_segment (wheelCopyPoint_injective.ne e.ne)
  inter x _ y _ u _ v _ hxy huv hne z hz := by
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    rcases u with ⟨k, c⟩
    rcases v with ⟨l, d⟩
    rcases hxy with ⟨rfl, e⟩ | ⟨ra, rb, e⟩ <;> rcases huv with ⟨rfl, f⟩ | ⟨rc, rd, f⟩
    · exact copy_lines_inter i k e f hne hz
    · change c = wheelSpine at rc
      change d = wheelSpine at rd
      subst c; subst d
      exact copy_spine_lines_inter i k l e f hz
    · change a = wheelSpine at ra
      change b = wheelSpine at rb
      subst a; subst b
      obtain ⟨w, hw, he⟩ := copy_spine_lines_inter k i j f e ⟨hz.2, hz.1⟩
      exact ⟨w, ⟨hw.2, hw.1⟩, he⟩
    · change a = wheelSpine at ra
      change b = wheelSpine at rb
      change c = wheelSpine at rc
      change d = wheelSpine at rd
      subst a; subst b; subst c; subst d
      have hne' : s(i, j) ≠ s(k, l) := fun h => hne (congrArg (Sym2.map (·, wheelSpine)) h)
      obtain ⟨w, hw, he⟩ := spine_segments_inter e f hne' hz.1 hz.2
      exact ⟨(w, wheelSpine), ⟨hw.1.imp (congrArg (·, wheelSpine)) (congrArg (·, wheelSpine)),
        hw.2.imp (congrArg (·, wheelSpine)) (congrArg (·, wheelSpine))⟩, he⟩
  avoid x _ y _ h w _ hz := by
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    rcases w with ⟨k, c⟩
    rcases h with ⟨rfl, e⟩ | ⟨ra, rb, e⟩
    · have hi := strip_index_eq i k (copy_segment_re hz) (copy_point_re k c)
      subst k
      have hz' : wheelPoint c ∈ segment ℝ (wheelPoint a) (wheelPoint b) :=
        (mem_segment_translate ℝ (wheelShift i)).1 hz
      exact (wheelGadgetPlane.avoid a (mem_univ _) b (mem_univ _) e c (mem_univ _) hz').imp
        (congrArg (Prod.mk i)) (congrArg (Prod.mk i))
    · change a = wheelSpine at ra
      change b = wheelSpine at rb
      subst a; subst b
      have him := (copy_point_im k c).symm.trans (spine_segment hz).1
      have hc : c = wheelSpine := by
        by_contra hn
        exact (wheelPoint_below_spine c hn).ne him
      subst c
      exact (spine_vertex_on_segment e hz).imp (congrArg (·, wheelSpine)) (congrArg (·, wheelSpine))

/-- Use the verified plane drawing as the target template on any sphere. -/
theorem wheelCopies_sphere {S : Type} [TopologicalSpace S] [T2Space S] (hS : IsSphere S) (p : ℕ) :
    Nonempty (SurfaceGraphDrawing S (wheelCopies p)) := by
  obtain ⟨D, _, _⟩ := sphere_drawing_of_plane_embedding (wheelCopiesPlane p)
  obtain ⟨e⟩ := hS
  let : Nonempty S := ⟨e.symm OnePoint.infty⟩
  obtain ⟨P⟩ := GM05.graphDrawing_of_support_embedding D (e.symm ∘ Subtype.val)
    (e.symm.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  exact ⟨SurfaceGraphDrawing.ofGraphDrawing P⟩

end Paper2.HighTangle
