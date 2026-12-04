module

public import Paper2.ExtKNTW18Nest.EarBoundary
import Paper2.ExtKNTW18Nest.CircuitExpansion
import Paper2.ExtKNTW18Nest.EarSchedule
import Paper2.ExtKNTW18Nest.RotateArcs
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section7
import GraphMinor.GM19.CircleLift
import Mathlib.Order.Preorder.Finite

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18Leaps

variable {V E : Type} {G : Graph V E}

private theorem clockwise_of_increasing_slots {Ω : CyclicPerm V} {n : ℕ} {t : Fin n → V}
    (ht : Ω.IsClockwiseSeq (List.ofFn t)) {I : List (Fin n)}
    (hI : I.Pairwise (· < ·)) : Ω.IsClockwiseSeq (I.map t) := by
  apply ht.sublist
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have hincr : StrictMono (fun i : Fin I.length => I[i]) := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hI i j i.isLt j.isLt hij
  let e := (Fin.castOrderIso (List.length_map (f := t) (as := I))).toOrderEmbedding
  let f := (Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding
  refine ⟨e.trans ((OrderEmbedding.ofStrictMono _ hincr).trans f), ?_⟩
  intro i
  simp [e, f]

private theorem strictly_increasing_boundary_angles (Γ : GraphDrawing G EuclideanPlane)
    {F : Set EuclideanPlane} {Ω : CyclicPerm V} {φ : Circle ≃ₜ F}
    (hag : DrawingAgreesWithOArcHomeo Γ Ω F φ)
    {n : ℕ} (t : Fin (n + 1) → V) (hclock : Ω.IsClockwiseSeq (List.ofFn t))
    (z : Fin (n + 1) → Circle) (hz : ∀ j, (φ (z j)).val ∈ graphDrawingVertexSet Γ (t j))
    (hV : ∀ j, t j ∈ V(G)) : StrictMono fun j => (z 0).angleDiff (z j) := by
  have hi : Function.Injective z := by
    intro a b he
    exact (List.nodup_ofFn.mp hclock.1) (graphDrawingVertexSet_inj Γ (hz a) (he.symm ▸ hz b))
  intro a b hab
  by_cases ha : a = 0
  · subst a
    simpa only [show (z 0).angleDiff (z 0) = 0 from circleCoordFrom_self _] using
      Circle.angleDiff_pos (hi.ne (ne_of_lt hab))
  have h0a : (0 : Fin (n + 1)) < a := Fin.pos_iff_ne_zero.mpr ha
  have htrip : Ω.IsClockwise3 (t 0) (t a) (t b) :=
    clockwise_of_increasing_slots hclock (I := [0, a, b]) (by simp [h0a, hab, h0a.trans hab])
  obtain ⟨x, y, w, hxy, hyw, hwx, hx, hy, hw⟩ := hag.2 _ _ _ htrip
  have hpoint (i : Fin (n + 1)) {r : ℝ}
      (h : (φ (Circle.exp r)).val ∈ graphDrawingVertexSet Γ (t i)) : z i = Circle.exp r :=
    φ.injective (Subtype.ext (((mem_vertexSet_iff Γ (hV i)).mp (hz i)).trans
      ((mem_vertexSet_iff Γ (hV i)).mp h).symm))
  change (z 0).angleDiff (z a) < (z 0).angleDiff (z b)
  rw [hpoint 0 hx, hpoint a hy, hpoint b hw]
  have hangle (r : ℝ) (hr₁ : x < r) (hr₂ : r < x + 2 * Real.pi) :
      (Circle.exp x).angleDiff (Circle.exp r) = r - x := by
    have he : Circle.exp r = Circle.exp (r - x) * Circle.exp x := by rw [← Circle.exp_add]; congr 1; ring
    conv_lhs => rw [he]
    exact angleDiff_exp_mul (by linarith) (by linarith)
  rw [hangle y hxy (hyw.trans hwx), hangle w (hxy.trans hyw) hwx]
  linarith

private theorem mem_closed_bank_iff {a b z : Circle} (hab : a ≠ b) :
    z ∈ circleOpenArc a b ∪ {a, b} ↔ a.angleDiff z ≤ a.angleDiff b := by
  have haa : a.angleDiff a = 0 := circleCoordFrom_self _
  have hb0 := Circle.angleDiff_pos hab
  constructor
  · rintro (h | (rfl | rfl))
    · exact ((mem_circleOpenArc_iff_angleDiff hab).mp h).2.le
    · exact haa ▸ hb0.le
    · exact le_rfl
  · intro h
    by_cases hza : z = a
    · exact Or.inr (Or.inl hza)
    by_cases hzb : z = b
    · exact Or.inr (Or.inr hzb)
    exact Or.inl ((mem_circleOpenArc_iff_angleDiff hab).mpr
      ⟨Circle.angleDiff_pos (Ne.symm hza), lt_of_le_of_ne h ((circleCoordFrom a).injective.ne hzb)⟩)

private theorem bank_parameterizes {a b : Circle} (hab : a ≠ b) :
    ∃ u : unitInterval → Circle, IsArcMap u ∧
      (∀ t, a.angleDiff (u t) = t.val * a.angleDiff b) ∧
      u 0 = a ∧ u 1 = b ∧ range u = circleOpenArc a b ∪ {a, b} := by
  have hθ := Circle.angleDiff_pos hab
  obtain ⟨u, _, hu, he, _, _⟩ := circle_two_arcs' a
    ⟨hθ, Circle.angleDiff_lt_two_pi _ _⟩
  have hangle (t : unitInterval) : a.angleDiff (u t) = t.val * a.angleDiff b := by
    rw [he, mul_comm a]
    by_cases h : t = 0
    · subst t
      change a.angleDiff (Circle.exp (0 * a.angleDiff b) * a) = 0 * a.angleDiff b
      simpa only [zero_mul, Circle.exp_zero, one_mul] using
        (show a.angleDiff a = 0 from circleCoordFrom_self a)
    · have ht : 0 < t.val := lt_of_le_of_ne t.property.1 (fun he' => h (Subtype.ext he'.symm))
      exact angleDiff_exp_mul (mul_pos ht hθ)
        ((mul_le_of_le_one_left hθ.le t.property.2).trans_lt (Circle.angleDiff_lt_two_pi _ _))
  refine ⟨u, hu.arc_left, hangle, ?_, ?_, ?_⟩
  · apply (circleCoordFrom a).injective
    change a.angleDiff (u 0) = a.angleDiff a
    rw [hangle, show a.angleDiff a = 0 from circleCoordFrom_self a]
    exact zero_mul _
  · apply (circleCoordFrom a).injective
    change a.angleDiff (u 1) = a.angleDiff b
    rw [hangle]
    change 1 * a.angleDiff b = a.angleDiff b
    rw [one_mul]
  · ext z
    rw [mem_closed_bank_iff hab]
    constructor
    · rintro ⟨t, rfl⟩
      rw [hangle]
      exact mul_le_of_le_one_left hθ.le t.property.2
    · intro hz
      let t : unitInterval :=
        ⟨a.angleDiff z / a.angleDiff b, div_nonneg (Circle.angleDiff_nonneg _ _) hθ.le,
          (div_le_one hθ).mpr hz⟩
      refine ⟨t, (circleCoordFrom a).injective ?_⟩
      change a.angleDiff (u t) = a.angleDiff z
      rw [hangle]
      exact div_mul_cancel₀ _ hθ.ne'

private theorem continuousOn_bank_angle {a b : Circle} (hab : a ≠ b) :
    ContinuousOn a.angleDiff (circleOpenArc a b ∪ {a, b}) := by
  let J := Icc (0 : ℝ) (a.angleDiff b)
  let X := circleOpenArc a b ∪ {a, b}
  let f (r : ℝ) := Circle.exp r * a
  have hf : Continuous f := Circle.exp.continuous.mul continuous_const
  have hangle {r : ℝ} (hr : r ∈ J) : a.angleDiff (f r) = r := by
    rcases hr.1.eq_or_lt with he | hp
    · rw [← he]
      change a.angleDiff (Circle.exp 0 * a) = 0
      rw [Circle.exp_zero, one_mul]
      exact circleCoordFrom_self a
    · exact angleDiff_exp_mul hp (hr.2.trans_lt (Circle.angleDiff_lt_two_pi a b))
  have hm : MapsTo f J X := by
    intro r hr
    apply (mem_closed_bank_iff hab).mpr
    rw [hangle hr]
    exact hr.2
  have hfi : Function.Injective (fun r : J => (⟨f r, hm r.property⟩ : X)) := by
    intro r t h
    apply Subtype.ext
    have he : f r.val = f t.val := congrArg Subtype.val h
    exact (hangle r.property).symm.trans ((congrArg a.angleDiff he).trans (hangle t.property))
  have hfs : Function.Surjective (fun r : J => (⟨f r, hm r.property⟩ : X)) := by
    intro z
    refine ⟨⟨a.angleDiff z, Circle.angleDiff_nonneg _ _, (mem_closed_bank_iff hab).mp z.property⟩, ?_⟩
    exact Subtype.ext Circle.exp_angleDiff_mul
  let e := Equiv.ofBijective (fun r : J => (⟨f r, hm r.property⟩ : X)) ⟨hfi, hfs⟩
  have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  have hfc : Continuous e := (hf.comp continuous_subtype_val).subtype_mk _
  let ψ := e.toHomeomorphOfContinuousClosed hfc hfc.isClosedMap
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_subtype_val.comp ψ.symm.continuous).congr
  intro z
  have he : f (ψ.symm z).val = z.val := congrArg Subtype.val (ψ.apply_symm_apply z)
  exact (hangle (ψ.symm z).property).symm.trans (congrArg a.angleDiff he)

private theorem two_arc_boundary_chart {L : Set EuclideanPlane} (hL : IsClosedDisc L)
    {u v : unitInterval → Circle} (huv : IsTwoArcs u v) (hcover : range u ∪ range v = univ)
    {α β : unitInterval → EuclideanPlane} (hαβ : IsTwoArcs α β)
    (hbd : range α ∪ range β = discBd L) :
    ∃ ζ : Circle ≃ₜ subBd L, ∀ t, (ζ (u t)).val = α t ∧ (ζ (v t)).val = β t := by
  obtain ⟨ζ⟩ := hL.isOArc_discBd
  let l (t : unitInterval) : discBd L := ⟨α t, hbd ▸ Or.inl (mem_range_self t)⟩
  let r (t : unitInterval) : discBd L := ⟨β t, hbd ▸ Or.inr (mem_range_self t)⟩
  let l' := ζ.symm ∘ l
  let r' := ζ.symm ∘ r
  have hseq : IsTwoArcs l' r' :=
    ⟨⟨ζ.symm.continuous.comp (hαβ.arc_left.1.subtype_mk _),
      ζ.symm.injective.comp (fun _ _ h => hαβ.arc_left.2 (congrArg Subtype.val h))⟩,
     ⟨ζ.symm.continuous.comp (hαβ.arc_right.1.subtype_mk _),
      ζ.symm.injective.comp (fun _ _ h => hαβ.arc_right.2 (congrArg Subtype.val h))⟩,
     congrArg ζ.symm (Subtype.ext hαβ.zero), congrArg ζ.symm (Subtype.ext hαβ.one),
     fun _ _ h => hαβ.meet _ _ (congrArg Subtype.val (ζ.symm.injective h))⟩
  have hseqcover : range l' ∪ range r' = univ := by
    apply eq_univ_of_forall
    intro z
    have hz : (ζ z).val ∈ range α ∪ range β := hbd.symm ▸ (ζ z).property
    rcases hz with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨t, (congrArg ζ.symm (Subtype.ext ht)).trans (ζ.symm_apply_apply z)⟩
    · exact Or.inr ⟨t, (congrArg ζ.symm (Subtype.ext ht)).trans (ζ.symm_apply_apply z)⟩
  obtain ⟨e, he⟩ := GraphMinor.GM19.exists_glue huv hseq hcover hseqcover
  refine ⟨e.trans (ζ.trans (Homeomorph.setCongr (subBd_eq_discBd_plane hL).symm)), fun t => ⟨?_, ?_⟩⟩
  · change (ζ (e (u t))).val = α t
    rw [(he t).1]
    exact congrArg Subtype.val (ζ.apply_symm_apply (l t))
  · change (ζ (e (v t))).val = β t
    rw [(he t).2]
    exact congrArg Subtype.val (ζ.apply_symm_apply (r t))

private theorem clockwise_triple_of_angles (Γ : GraphDrawing G EuclideanPlane)
    {F : Set EuclideanPlane} {Ω : CyclicPerm V} {ζ : Circle ≃ₜ F}
    (hag : DrawingAgreesWithOArcHomeo Γ Ω F ζ) {u v w : V}
    (hu : u ∈ Ω.bar) (hv : v ∈ Ω.bar) (hw : w ∈ Ω.bar) {a x y z : Circle}
    (hx : (ζ x).val ∈ graphDrawingVertexSet Γ u)
    (hy : (ζ y).val ∈ graphDrawingVertexSet Γ v)
    (hz : (ζ z).val ∈ graphDrawingVertexSet Γ w)
    (hxy : a.angleDiff x < a.angleDiff y) (hyz : a.angleDiff y < a.angleDiff z) :
    Ω.IsClockwise3 u v w := by
  have hn {u v : V} {x y : Circle} (hx : (ζ x).val ∈ graphDrawingVertexSet Γ u)
      (hy : (ζ y).val ∈ graphDrawingVertexSet Γ v) (h : a.angleDiff x < a.angleDiff y) : u ≠ v := by
    intro he
    have he' : x = y := ζ.injective (Subtype.ext
      (hx.2.symm.trans (he.symm ▸ hy).2))
    exact h.ne (congrArg a.angleDiff he')
  rcases Ω.isClockwise3_trichotomy hu hv hw (hn hx hy hxy) (hn hx hz (hxy.trans hyz))
      (hn hy hz hyz) with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · have hangle {p q : Circle} (hpq : a.angleDiff p < a.angleDiff q) :
        p.angleDiff q = a.angleDiff q - a.angleDiff p := by
      have hrel : q = Circle.exp (a.angleDiff q - a.angleDiff p) * p := by
        calc
          q = Circle.exp (a.angleDiff q) * a := Circle.exp_angleDiff_mul.symm
          _ = Circle.exp (a.angleDiff q - a.angleDiff p) * (Circle.exp (a.angleDiff p) * a) := by
            rw [← mul_assoc, ← Circle.exp_add, sub_add_cancel]
          _ = Circle.exp (a.angleDiff q - a.angleDiff p) * p := by rw [Circle.exp_angleDiff_mul]
      calc
        p.angleDiff q = p.angleDiff (Circle.exp (a.angleDiff q - a.angleDiff p) * p) :=
          congrArg p.angleDiff hrel
        _ = _ := angleDiff_exp_mul (sub_pos.mpr hpq)
          (lt_of_le_of_lt (sub_le_self _ (Circle.angleDiff_nonneg _ _)) (Circle.angleDiff_lt_two_pi _ _))
    have hlt := angleDiff_lt_of_isClockwise3 hag h hx hz hy
    rw [hangle (hxy.trans hyz), hangle hxy] at hlt
    linarith

/-- Two banks parametrised from the same end give opposite orders
around their common disc. Only internal new-bank feet are needed for
the two crossing tests in the bridge schedule. -/
theorem exists_ear_band_crossing_order (Γ : GraphDrawing G EuclideanPlane) (hV : V(G).Finite)
    {L : Set EuclideanPlane} (hL : IsClosedDisc L)
    {α β : unitInterval → EuclideanPlane} (hαβ : IsTwoArcs α β)
    (hbd : range α ∪ range β = discBd L)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hsV : ∀ j, s j ∈ V(G)) (hrV : ∀ j, r j ∈ V(G))
    (σ : Fin (p + 1) → unitInterval) (ρ : Fin (q + 1) → unitInterval)
    (hσ : StrictMono σ) (hρ : StrictMono ρ)
    (hs : ∀ j, α (σ j) = vertexPt Γ (s j)) (hr : ∀ j, β (ρ j) = vertexPt Γ (r j)) :
    ∃ (Ω : CyclicPerm V) (ζ : Circle ≃ₜ subBd L),
      Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier L} ∧
      DrawingAgreesWithOArcHomeo Γ Ω (subBd L) ζ ∧
      (∀ {i j a b}, i ≠ 0 → i ≠ Fin.last q → j ≠ 0 → j ≠ Fin.last q →
        i < j → b < a → Ω.Crosses (r i) (s a) (r j) (s b)) ∧
      ∀ {i a b c}, i ≠ 0 → i ≠ Fin.last q → a < b → b < c →
        Ω.Crosses (s a) (s c) (r i) (s b) := by
  obtain ⟨u, v, huv, hu, hv, hcover⟩ := circle_two_arcs' (1 : Circle)
    (show Real.pi ∈ Ioo 0 (2 * Real.pi) from ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)
  obtain ⟨ζ, hζ⟩ := two_arc_boundary_chart hL huv hcover hαβ hbd
  obtain ⟨Ω, hΩ, hag⟩ := exists_disc_boundary_order Γ hV hL ζ
  let a : Circle := 1
  let x (i : Fin (p + 1)) := u (σ i)
  let y (i : Fin (q + 1)) := v (ρ i)
  have hx i : (ζ (x i)).val ∈ graphDrawingVertexSet Γ (s i) :=
    (mem_vertexSet_iff Γ (hsV i)).mpr ((hζ _).1.trans (hs i))
  have hy i : (ζ (y i)).val ∈ graphDrawingVertexSet Γ (r i) :=
    (mem_vertexSet_iff Γ (hrV i)).mpr ((hζ _).2.trans (hr i))
  have hsbar i : s i ∈ Ω.bar := hΩ.symm ▸ ⟨hsV i, fun z hz => by
    rw [(mem_vertexSet_iff Γ (hsV i)).mp hz, ← (mem_vertexSet_iff Γ (hsV i)).mp (hx i)]
    exact (subBd_eq_discBd_plane hL).trans (frontier_eq_discBd_plane hL).symm ▸ (ζ (x i)).property⟩
  have hrbar i : r i ∈ Ω.bar := hΩ.symm ▸ ⟨hrV i, fun z hz => by
    rw [(mem_vertexSet_iff Γ (hrV i)).mp hz, ← (mem_vertexSet_iff Γ (hrV i)).mp (hy i)]
    exact (subBd_eq_discBd_plane hL).trans (frontier_eq_discBd_plane hL).symm ▸ (ζ (y i)).property⟩
  have hxang i : a.angleDiff (x i) = (σ i).val * Real.pi := by
    change a.angleDiff (u (σ i)) = _
    rw [hu, mul_comm (1 : Circle)]
    by_cases h : σ i = 0
    · rw [h]
      change (1 : Circle).angleDiff (Circle.exp (0 * Real.pi) * 1) = 0 * Real.pi
      simpa only [zero_mul, Circle.exp_zero, one_mul] using
        (show (1 : Circle).angleDiff 1 = 0 from circleCoordFrom_self 1)
    · have hpos : 0 < (σ i).val :=
        lt_of_le_of_ne (σ i).property.1 (fun he => h (Subtype.ext he.symm))
      have hle := (σ i).property.2
      exact angleDiff_exp_mul (mul_pos hpos Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hyang i (hi₀ : i ≠ 0) (hi₁ : i ≠ Fin.last q) :
      a.angleDiff (y i) = 2 * Real.pi - (ρ i).val * (2 * Real.pi - Real.pi) := by
    change a.angleDiff (v (ρ i)) = _
    rw [hv, mul_comm (1 : Circle)]
    have hi := hρ (lt_of_le_of_ne (Fin.zero_le _) hi₀.symm)
    have hi' := hρ (lt_of_le_of_ne (Fin.le_last _) hi₁)
    have h0 : 0 < (ρ i).val := lt_of_le_of_lt (ρ 0).property.1 hi
    have h1 : (ρ i).val < 1 := lt_of_lt_of_le hi' (ρ (Fin.last q)).property.2
    exact angleDiff_exp_mul
      (by nlinarith [Real.pi_pos, mul_pos (sub_pos.mpr h1) Real.pi_pos])
      (by nlinarith [mul_pos h0 Real.pi_pos])
  have hxx {i j} (hij : i < j) : a.angleDiff (x i) < a.angleDiff (x j) := by
    rw [hxang, hxang]
    exact mul_lt_mul_of_pos_right (hσ hij) Real.pi_pos
  have hxy j i (hi₀ : i ≠ 0) (hi₁ : i ≠ Fin.last q) :
      a.angleDiff (x j) < a.angleDiff (y i) := by
    rw [hxang, hyang i hi₀ hi₁]
    have h1 : (ρ i).val < 1 :=
      lt_of_lt_of_le (hρ (lt_of_le_of_ne (Fin.le_last _) hi₁)) (ρ (Fin.last q)).property.2
    nlinarith [mul_pos (sub_pos.mpr h1) Real.pi_pos, (σ j).property.2, Real.pi_pos]
  have hcross {u₁ u₂ u₃ u₄ : V} {z₁ z₂ z₃ z₄ : Circle}
      (h₁ : u₁ ∈ Ω.bar) (h₂ : u₂ ∈ Ω.bar) (h₃ : u₃ ∈ Ω.bar) (h₄ : u₄ ∈ Ω.bar)
      (hz₁ : (ζ z₁).val ∈ graphDrawingVertexSet Γ u₁)
      (hz₂ : (ζ z₂).val ∈ graphDrawingVertexSet Γ u₂)
      (hz₃ : (ζ z₃).val ∈ graphDrawingVertexSet Γ u₃)
      (hz₄ : (ζ z₄).val ∈ graphDrawingVertexSet Γ u₄)
      (h₁₂ : a.angleDiff z₁ < a.angleDiff z₂) (h₂₃ : a.angleDiff z₂ < a.angleDiff z₃)
      (h₃₄ : a.angleDiff z₃ < a.angleDiff z₄) : Ω.Crosses u₁ u₃ u₂ u₄ := by
    have h123 := clockwise_triple_of_angles Γ hag h₁ h₂ h₃ hz₁ hz₂ hz₃ h₁₂ h₂₃
    have h134 := clockwise_triple_of_angles Γ hag h₁ h₃ h₄ hz₁ hz₃ hz₄ (h₁₂.trans h₂₃) h₃₄
    have h341 := Ω.isClockwise3_rotate h134
    have h123' := Ω.isClockwise3_iff.mp h123
    have h341' := Ω.isClockwise3_iff.mp h341
    apply Ω.crosses_iff_interval.mpr
    exact Or.inl ⟨⟨⟨h₂, fun h => h.elim h123'.1.symm h123'.2.2.1⟩, h123⟩,
      ⟨⟨h₄, fun h => h.elim h341'.1.symm h341'.2.2.1⟩, h341⟩⟩
  refine ⟨Ω, ζ, hΩ, hag, ?_, ?_⟩
  · intro i j k l hi₀ hi₁ hj₀ hj₁ hij hlk
    have hy' : a.angleDiff (y j) < a.angleDiff (y i) := by
      rw [hyang i hi₀ hi₁, hyang j hj₀ hj₁]
      have h := mul_lt_mul_of_pos_right (show (ρ i).val < (ρ j).val from hρ hij)
        (show 0 < 2 * Real.pi - Real.pi by linarith [Real.pi_pos])
      linarith
    exact (hcross (hsbar l) (hsbar k) (hrbar j) (hrbar i) (hx l) (hx k) (hy j) (hy i)
      (hxx hlk) (hxy k j hj₀ hj₁) hy').symm.swap_left.swap_right
  · intro i j k l hi₀ hi₁ hjk hkl
    exact (hcross (hsbar j) (hsbar k) (hsbar l) (hrbar i) (hx j) (hx k) (hx l) (hy i)
      (hxx hjk) (hxx hkl) (hxy l i hi₀ hi₁)).swap_right

private theorem ear_bank_crosses_of_angles (Γ : GraphDrawing G EuclideanPlane) (hV : V(G).Finite)
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (φ : Circle ≃ₜ subBd D) (ψ : Circle ≃ₜ subBd (D ∪ L)) {a b : Circle} (hab : a ≠ b)
    (hA : ∀ z, (φ z).val ∈ A ↔ z ∈ circleOpenArc a b ∪ {a, b})
    (hc : ∀ z, (ψ z).val ∈ c ↔ z ∈ circleOpenArc a b ∪ {a, b})
    (hends : ({(φ a).val, (φ b).val} : Set EuclideanPlane) = {x, y})
    (ha : (φ a).val = (ψ a).val) (hb : (φ b).val = (ψ b).val)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hsV : ∀ j, s j ∈ V(G)) (hrV : ∀ j, r j ∈ V(G))
    (z : Fin (p + 1) → Circle) (z' : Fin (q + 1) → Circle)
    (hza : ∀ j, (φ (z j)).val ∈ A) (hzc : ∀ j, (ψ (z' j)).val ∈ c)
    (hz : ∀ j, (φ (z j)).val = vertexPt Γ (s j))
    (hz' : ∀ j, (ψ (z' j)).val = vertexPt Γ (r j))
    (hα : StrictMono fun j => a.angleDiff (z j)) (hβ : StrictMono fun j => a.angleDiff (z' j)) :
    ∃ (Ω : CyclicPerm V) (ζ : Circle ≃ₜ subBd L),
      Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier L} ∧
      DrawingAgreesWithOArcHomeo Γ Ω (subBd L) ζ ∧
      (∀ {i j k l}, i ≠ 0 → i ≠ Fin.last q → j ≠ 0 → j ≠ Fin.last q →
        i < j → l < k → Ω.Crosses (r i) (s k) (r j) (s l)) ∧
      ∀ {i j k l}, i ≠ 0 → i ≠ Fin.last q → j < k → k < l →
        Ω.Crosses (s j) (s l) (r i) (s k) := by
  obtain ⟨u, hu, huangle, hu₀, hu₁, hur⟩ := bank_parameterizes hab
  let α (t : unitInterval) := (φ (u t)).val
  let β (t : unitInterval) := (ψ (u t)).val
  have hαi : Function.Injective α := fun _ _ h => hu.2 (φ.injective (Subtype.ext h))
  have hβi : Function.Injective β := fun _ _ h => hu.2 (ψ.injective (Subtype.ext h))
  have hAα : range α = A := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact (hA _).mpr (hur ▸ mem_range_self t)
    · intro hz
      let w : subBd D := ⟨z, (subBd_eq_discBd_plane H.disc₀).symm ▸ H.A_subset hz⟩
      have hw : (φ (φ.symm w)).val = z := congrArg Subtype.val (φ.apply_symm_apply w)
      obtain ⟨t, ht⟩ := hur.symm ▸ (hA _).mp (hw.symm ▸ hz)
      exact ⟨t, (congrArg (fun j => (φ j).val) ht).trans hw⟩
  have hcβ : range β = c := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact (hc _).mpr (hur ▸ mem_range_self t)
    · intro hz
      let w : subBd (D ∪ L) := ⟨z, (subBd_eq_discBd_plane H.discW).symm ▸ H.bdW.symm ▸ Or.inr hz⟩
      have hw : (ψ (ψ.symm w)).val = z := congrArg Subtype.val (ψ.apply_symm_apply w)
      obtain ⟨t, ht⟩ := hur.symm ▸ (hc _).mp (hw.symm ▸ hz)
      exact ⟨t, (congrArg (fun j => (ψ j).val) ht).trans hw⟩
  have h₀ : β 0 = α 0 := by simpa only [α, β, hu₀] using ha.symm
  have h₁ : β 1 = α 1 := by simpa only [α, β, hu₁] using hb.symm
  have htwo : IsTwoArcs α β := by
    refine ⟨⟨continuous_subtype_val.comp (φ.continuous.comp hu.1), hαi⟩,
      ⟨continuous_subtype_val.comp (ψ.continuous.comp hu.1), hβi⟩, h₀, h₁, ?_⟩
    intro s t h
    have hm : α s ∈ ({α 0, α 1} : Set EuclideanPlane) := by
      have hm' := H.inter_c ⟨h ▸ hcβ ▸ mem_range_self t,
        discBd_subset _ (H.A_subset (hAα ▸ mem_range_self s))⟩
      simpa only [α, hu₀, hu₁, hends] using hm'
    rcases hm with hm | hm
    · exact Or.inl ⟨hαi hm, hβi (h.symm.trans (hm.trans h₀.symm))⟩
    · exact Or.inr ⟨hαi hm, hβi (h.symm.trans (hm.trans h₁.symm))⟩
  have hchoose (z : Circle) (hz : z ∈ circleOpenArc a b ∪ {a, b}) :
      ∃ t : unitInterval, u t = z := show z ∈ range u from hur.symm ▸ hz
  choose σ hσ using fun j => hchoose (z j) ((hA _).mp (hza j))
  choose ρ hρ using fun j => hchoose (z' j) ((hc _).mp (hzc j))
  have hσmono : StrictMono σ := by
    intro i j hij
    have h := hα hij
    change a.angleDiff (z i) < a.angleDiff (z j) at h
    rw [← hσ i, ← hσ j, huangle, huangle] at h
    change (σ i).val < (σ j).val
    exact lt_of_mul_lt_mul_right h (Circle.angleDiff_nonneg _ _)
  have hρmono : StrictMono ρ := by
    intro i j hij
    have h := hβ hij
    change a.angleDiff (z' i) < a.angleDiff (z' j) at h
    rw [← hρ i, ← hρ j, huangle, huangle] at h
    change (ρ i).val < (ρ j).val
    exact lt_of_mul_lt_mul_right h (Circle.angleDiff_nonneg _ _)
  apply exists_ear_band_crossing_order Γ hV H.disc htwo (by rw [hAα, hcβ, H.bdL])
    s r hsV hrV σ ρ hσmono hρmono
  · intro j
    change (φ (u (σ j))).val = _
    rw [hσ, hz]
  · intro j
    change (ψ (u (ρ j))).val = _
    rw [hρ, hz']

private theorem bank_link_no_intermediate_foot (Γ : GraphDrawing G EuclideanPlane)
    {F c : Set EuclideanPlane} (ψ : Circle ≃ₜ F) {a b : Circle} (hab : a ≠ b)
    (hcF : c ⊆ F) (hc : ∀ z, (ψ z).val ∈ c ↔ z ∈ circleOpenArc a b ∪ {a, b})
    {e : E} {u v w : V} (he : G.IsLink e u v) (hec : graphDrawingEdgeSet Γ e ⊆ c)
    (hclosed : IsClosed c) (hw : w ∈ V(G)) {zu zv zw : Circle}
    (hu : (ψ zu).val = vertexPt Γ u) (hv : (ψ zv).val = vertexPt Γ v)
    (hz : (ψ zw).val = vertexPt Γ w)
    (huz : a.angleDiff zu < a.angleDiff zw) (hzv : a.angleDiff zw < a.angleDiff zv) : False := by
  let J := closure (graphDrawingEdgeSet Γ e)
  have hJc : J ⊆ c := closure_minimal hec hclosed
  have hJF : J ⊆ F := hJc.trans hcF
  let K : Set F := Subtype.val ⁻¹' J
  have hK : IsPreconnected K := by
    have hJ := (graphDrawingEdgeSet_mem Γ he.edge_mem).2.2.1.isConnected.isPreconnected.closure
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp (by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hJF]
      exact hJ)
  let L := ψ.symm '' K
  have hL : IsPreconnected L := hK.image _ ψ.symm.continuous.continuousOn
  have hLarc : L ⊆ circleOpenArc a b ∪ {a, b} := by
    rintro z ⟨p, hp, rfl⟩
    apply (hc _).mp
    rw [ψ.apply_symm_apply]
    exact hJc hp
  have hcu : vertexPt Γ u ∈ J :=
    graphDrawingVertexSet_subset_closure_edge Γ he ((mem_vertexSet_iff Γ he.left_mem).mpr rfl)
  have hcv : vertexPt Γ v ∈ J :=
    graphDrawingVertexSet_subset_closure_edge Γ he.symm ((mem_vertexSet_iff Γ he.right_mem).mpr rfl)
  have hzu : zu ∈ L := ⟨ψ zu, show (ψ zu).val ∈ J from hu.symm ▸ hcu, ψ.symm_apply_apply _⟩
  have hzv' : zv ∈ L := ⟨ψ zv, show (ψ zv).val ∈ J from hv.symm ▸ hcv, ψ.symm_apply_apply _⟩
  have hm := (hL.image _ ((continuousOn_bank_angle hab).mono hLarc)).ordConnected.out
    (mem_image_of_mem a.angleDiff hzu) (mem_image_of_mem a.angleDiff hzv')
    (show a.angleDiff zw ∈ Icc (a.angleDiff zu) (a.angleDiff zv) from ⟨huz.le, hzv.le⟩)
  obtain ⟨_, ⟨p, hp, rfl⟩, heq⟩ := hm
  have hp' : p = ψ zw := by
    rw [← ψ.apply_symm_apply p]
    exact congrArg ψ ((circleCoordFrom a).injective heq)
  have hpw : vertexPt Γ w ∈ J := hz ▸ hp' ▸ (show p.val ∈ J from hp)
  have hend : vertexPt Γ w ∈ ({vertexPt Γ u, vertexPt Γ v} : Set EuclideanPlane) :=
    (closure_inter_V_of_isLink Γ he).2 ▸ ⟨hpw, vertexPt_mem_V Γ hw⟩
  rcases hend with h | h
  · exact huz.ne (congrArg a.angleDiff (ψ.injective (Subtype.ext (hu.trans (h.symm.trans hz.symm)))))
  · exact hzv.ne (congrArg a.angleDiff (ψ.injective (Subtype.ext (hz.trans (h.trans hv.symm)))))

private def suffixSlot {n : ℕ} (p : Fin (n + 1)) (j : Fin (n - p.val + 1)) : Fin (n + 1) :=
  ⟨p.val + j.val, by have := p.isLt; have := j.isLt; omega⟩

private theorem suffixSlot_injective {n : ℕ} (p : Fin (n + 1)) :
    Function.Injective (suffixSlot p) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem matching_suffixes {n m : ℕ} (t : Fin (n + 1) → V) (w : Fin (m + 1) → V)
    (ht : Function.Injective t) (hw : Function.Injective w)
    (p : Fin (n + 1)) (q : Fin (m + 1))
    (hrange : range (t ∘ suffixSlot p) = range (w ∘ suffixSlot q))
    (α : Fin (n + 1) → ℝ) (β : Fin (m + 1) → ℝ) (hα : StrictMono α) (hβ : StrictMono β)
    (hangle : ∀ i j, p ≤ i → q ≤ j → t i = w j → α i = β j) :
    n - p.val = m - q.val ∧
      ∀ i j, p ≤ i → q ≤ j → i.val - p.val = j.val - q.val → t i = w j := by
  classical
  have hl (i : Fin (n - p.val + 1)) : ∃ j : Fin (m - q.val + 1), t (suffixSlot p i) = w (suffixSlot q j) := by
    obtain ⟨j, he⟩ := hrange ▸ mem_range_self i
    exact ⟨j, he.symm⟩
  choose f hf using hl
  have hfi : Function.Injective f := by
    intro i j he
    exact suffixSlot_injective p (ht ((hf i).trans (he ▸ (hf j).symm)))
  have hfs : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := hrange.symm ▸ mem_range_self j
    exact ⟨i, suffixSlot_injective q (hw ((hf i).symm.trans hi))⟩
  have hlen : n - p.val + 1 = m - q.val + 1 := by
    simpa using Fintype.card_congr (Equiv.ofBijective f ⟨hfi, hfs⟩)
  have hmono : StrictMono f := by
    intro i j hij
    have he (l : Fin (n - p.val + 1)) : α (suffixSlot p l) = β (suffixSlot q (f l)) :=
      hangle _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hf l)
    have hlt : α (suffixSlot p i) < α (suffixSlot p j) :=
      hα (show p.val + i.val < p.val + j.val from Nat.add_lt_add_left hij _)
    rw [he i, he j] at hlt
    exact Nat.lt_of_add_lt_add_left (hβ.lt_iff_lt.mp hlt)
  have hself (i : Fin (n - p.val + 1)) : (f i).val = i.val := by
    have he : (fun j => Fin.cast hlen.symm (f j)) = id :=
      (show StrictMono (fun j => Fin.cast hlen.symm (f j)) from hmono).eq_id
    exact congrArg Fin.val (congrFun he i)
  refine ⟨by omega, ?_⟩
  intro i j hip hjq he
  let k : Fin (n - p.val + 1) := ⟨i.val - p.val, by have := i.isLt; omega⟩
  have hi : suffixSlot p k = i := Fin.ext (by change p.val + (i.val - p.val) = _; omega)
  have hj : suffixSlot q (f k) = j := Fin.ext (by
    change q.val + (f k).val = j.val
    rw [hself k]
    dsimp [k]
    omega)
  rw [← hi, ← hj]
  exact hf k

/-- A nonempty cyclic boundary can be enumerated clockwise from any foot. -/
theorem exists_clockwise_enumeration_from (Ω : CyclicPerm V) {u : V} (hu : u ∈ Ω.bar) :
    ∃ (n : ℕ) (t : Fin (n + 1) → V), t 0 = u ∧ Function.Injective t ∧
      range t = Ω.bar ∧ Ω.IsClockwiseSeq (List.ofFn t) := by
  obtain ⟨L, _, hset, hhead, hclock⟩ := Ω.exists_isClockwiseSeq_of_subset_bar Subset.rfl hu
  have hpos : 0 < L.length := List.length_pos_of_mem (hset.symm ▸ hu)
  let n := L.length - 1
  have hn : n + 1 = L.length := by dsimp [n]; omega
  let t (i : Fin (n + 1)) := L.get (Fin.cast hn i)
  have hlist : List.ofFn t = L := by
    apply List.ext_getElem (by simpa)
    intro i hi hj
    rw [List.getElem_ofFn]
    rfl
  have hrange : range t = Ω.bar := by
    rw [← hset, ← hlist]
    ext
    exact List.mem_ofFn.symm
  exact ⟨n, t, hhead hpos, List.nodup_ofFn.mp (hlist.symm ▸ hclock.1), hrange, hlist.symm ▸ hclock⟩

private theorem suffix_eq_bank_without_first (Γ : GraphDrawing G EuclideanPlane)
    {A B : Set EuclideanPlane} {n : ℕ} {t : Fin (n + 1) → V} {p : Fin (n + 1)}
    (hp : 0 < p) (ht : Function.Injective t) (htV : ∀ i, t i ∈ V(G))
    (htAB : ∀ i, vertexPt Γ (t i) ∈ A ∪ B)
    (hB : {v ∈ V(G) | vertexPt Γ v ∈ B} ⊆ range t)
    (hpB : vertexPt Γ (t p) ∈ B)
    (hAB : A ∩ B = {vertexPt Γ (t 0), vertexPt Γ (t p)})
    (hbefore : ∀ i, vertexPt Γ (t i) ∈ A ↔ i ≤ p) :
    range (t ∘ suffixSlot p) = {v ∈ V(G) | vertexPt Γ v ∈ B} \ {t 0} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    let j := suffixSlot p i
    have hj : p ≤ j := Nat.le_add_right _ _
    have he : j ≠ 0 := (hp.trans_le hj).ne'
    exact ⟨⟨htV j, by
      rcases eq_or_lt_of_le hj with h | h
      · exact show vertexPt Γ (t j) ∈ B from h ▸ hpB
      · exact (htAB j).resolve_left (fun hz => h.not_ge ((hbefore j).mp hz))⟩, ht.ne he⟩
  · rintro v ⟨⟨hvG, hvB⟩, hv⟩
    obtain ⟨i, rfl⟩ := hB ⟨hvG, hvB⟩
    have hi : p ≤ i := by
      by_contra! h
      have hpoint : vertexPt Γ (t i) ∈ ({vertexPt Γ (t 0), vertexPt Γ (t p)} : Set EuclideanPlane) :=
        hAB ▸ ⟨(hbefore i).mpr h.le, hvB⟩
      rcases hpoint with he | he
      · exact hv (vertexPt_injOn Γ (htV i) (htV 0) he)
      · exact h.ne (ht (vertexPt_injOn Γ (htV i) (htV p) he))
    let j : Fin (n - p.val + 1) := ⟨i.val - p.val, by have := i.isLt; omega⟩
    have he : suffixSlot p j = i := Fin.ext (by change p.val + (i.val - p.val) = i.val; omega)
    exact ⟨j, congrArg t he⟩

/-- The old and new boundaries of an exterior ear have clockwise
enumerations starting at the same ear end. The complementary bank has
the same sequence in the two enumerations, including the other end. -/
theorem exists_aligned_ear_enumerations (Γ : GraphDrawing G EuclideanPlane) (hV : V(G).Finite)
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd D} (hφ : IsClockwiseDiscHomeo D φ)
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd D) φ)
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier D})
    (hfeet : {x, y} ⊆ Γ.drawing.V) :
    ∃ (n m : ℕ) (t : Fin (n + 1) → V) (w : Fin (m + 1) → V)
      (p : Fin (n + 1)) (q : Fin (m + 1)) (Ω' : CyclicPerm V) (ψ : Circle ≃ₜ subBd (D ∪ L)),
      IsClockwiseDiscHomeo (D ∪ L) ψ ∧ DrawingAgreesWithOArcHomeo Γ Ω' (subBd (D ∪ L)) ψ ∧
      Ω'.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier (D ∪ L)} ∧
      Function.Injective t ∧ range t = Ω.bar ∧ Ω.IsClockwiseSeq (List.ofFn t) ∧
      Function.Injective w ∧ range w = Ω'.bar ∧ Ω'.IsClockwiseSeq (List.ofFn w) ∧
      0 < p ∧ 0 < q ∧ t 0 = w 0 ∧
      ({vertexPt Γ (t 0), vertexPt Γ (t p)} : Set EuclideanPlane) = {x, y} ∧
      (∀ j, vertexPt Γ (t j) ∈ A ↔ j ≤ p) ∧
      (∀ j, vertexPt Γ (w j) ∈ c ↔ j ≤ q) ∧
      (∀ e j k, j < k → G.IsLink e (w j) (w k) → graphDrawingEdgeSet Γ e ⊆ c →
        j.val + 1 = k.val) ∧
      n - p.val = m - q.val ∧
      (∀ j k, p ≤ j → q ≤ k → j.val - p.val = k.val - q.val → t j = w k) ∧
      ∃ (ΩL : CyclicPerm V) (ζ : Circle ≃ₜ subBd L),
        ΩL.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier L} ∧
        DrawingAgreesWithOArcHomeo Γ ΩL (subBd L) ζ ∧
        let s := t ∘ Fin.castLE (Nat.succ_le_of_lt p.isLt)
        let r := w ∘ Fin.castLE (Nat.succ_le_of_lt q.isLt)
        ΩL.bar = range s ∪ range r ∧
        (∀ {i j k l}, i ≠ 0 → i ≠ Fin.last q.val → j ≠ 0 → j ≠ Fin.last q.val →
          i < j → l < k → ΩL.Crosses (r i) (s k) (r j) (s l)) ∧
        ∀ {i j k l}, i ≠ 0 → i ≠ Fin.last q.val → j < k → k < l →
          ΩL.Crosses (s j) (s l) (r i) (s k) := by
  obtain ⟨a, b, hab, hpairs, hA⟩ := exists_circle_arc_of_ear_bank H φ
  obtain ⟨ψ, hψ, hfix, hc⟩ := exists_boundary_param_after_ear H hφ
  obtain ⟨Ω', hΩ', hag'⟩ := exists_disc_boundary_order Γ hV H.discW ψ
  have hB {z : Circle} (hz : z = a ∨ z = b) : (φ z).val ∈ B := by
    have h : (φ z).val ∈ ({x, y} : Set EuclideanPlane) := hpairs ▸ hz.imp
      (congrArg (fun j => (φ j).val)) (congrArg (fun j => (φ j).val))
    rcases h with h | h
    · exact h.symm ▸ H.lineB.left_mem
    · exact h.symm ▸ H.lineB.right_mem
  have hdraw {z : Circle} (hz : z = a ∨ z = b) :
      ∃ v ∈ V(G), (φ z).val = vertexPt Γ v :=
    exists_vertexPt_of_mem_V Γ (hfeet (hpairs ▸ hz.imp
      (congrArg (fun j => (φ j).val)) (congrArg (fun j => (φ j).val))))
  obtain ⟨u, hu, hau⟩ := hdraw (Or.inl (show a = a from rfl))
  obtain ⟨v, hv, hbv⟩ := hdraw (Or.inr (show b = b from rfl))
  have huv : u ≠ v := fun h => hab (φ.injective (Subtype.ext (hau.trans (h ▸ hbv.symm))))
  have old_mem {j : Circle} {z : V} (hz : z ∈ V(G)) (he : (φ j).val = vertexPt Γ z) : z ∈ Ω.bar := by
    rw [hΩ, frontier_eq_discBd_plane H.disc₀, ← subBd_eq_discBd_plane H.disc₀]
    exact ⟨hz, fun _ h => ((mem_vertexSet_iff Γ hz).mp h).trans he.symm ▸ (φ j).property⟩
  have new_mem {j : Circle} {z : V} (hz : z ∈ V(G)) (he : (ψ j).val = vertexPt Γ z) : z ∈ Ω'.bar := by
    rw [hΩ', frontier_eq_discBd_plane H.discW, ← subBd_eq_discBd_plane H.discW]
    exact ⟨hz, fun _ h => ((mem_vertexSet_iff Γ hz).mp h).trans he.symm ▸ (ψ j).property⟩
  have hau' := (hfix _ (hB (Or.inl rfl))).trans hau
  have hbv' := (hfix _ (hB (Or.inr rfl))).trans hbv
  obtain ⟨n, t, ht₀, ht, htr, htc⟩ := exists_clockwise_enumeration_from Ω (old_mem hu hau)
  obtain ⟨m, w, hw₀, hw, hwr, hwc⟩ := exists_clockwise_enumeration_from Ω' (new_mem hu hau')
  obtain ⟨p, hp⟩ := htr.symm ▸ old_mem hv hbv
  obtain ⟨q, hq⟩ := hwr.symm ▸ new_mem hv hbv'
  have hpt : 0 < p := Fin.pos_iff_ne_zero.mpr fun h => huv (ht₀.symm.trans (h ▸ hp))
  have hqt : 0 < q := Fin.pos_iff_ne_zero.mpr fun h => huv (hw₀.symm.trans (h ▸ hq))
  have htbar (j : Fin (n + 1)) : t j ∈ Ω.bar := htr ▸ mem_range_self j
  have hwbar (j : Fin (m + 1)) : w j ∈ Ω'.bar := hwr ▸ mem_range_self j
  have htV (j : Fin (n + 1)) : t j ∈ V(G) := (hΩ ▸ htbar j).1
  have hwV (j : Fin (m + 1)) : w j ∈ V(G) := (hΩ' ▸ hwbar j).1
  let z (j : Fin (n + 1)) := φ.symm ⟨vertexPt Γ (t j),
    hag.1 _ (htbar j) ((mem_vertexSet_iff Γ (htV j)).mpr rfl)⟩
  let z' (j : Fin (m + 1)) := ψ.symm ⟨vertexPt Γ (w j),
    hag'.1 _ (hwbar j) ((mem_vertexSet_iff Γ (hwV j)).mpr rfl)⟩
  have hz (j : Fin (n + 1)) : (φ (z j)).val = vertexPt Γ (t j) :=
    congrArg Subtype.val (φ.apply_symm_apply _)
  have hz' (j : Fin (m + 1)) : (ψ (z' j)).val = vertexPt Γ (w j) :=
    congrArg Subtype.val (ψ.apply_symm_apply _)
  have hza : z 0 = a := φ.injective (Subtype.ext ((hz 0).trans ((congrArg (vertexPt Γ) ht₀).trans hau.symm)))
  have hzb : z p = b := φ.injective (Subtype.ext ((hz p).trans ((congrArg (vertexPt Γ) hp).trans hbv.symm)))
  have hza' : z' 0 = a := ψ.injective (Subtype.ext ((hz' 0).trans ((congrArg (vertexPt Γ) hw₀).trans hau'.symm)))
  have hzb' : z' q = b := ψ.injective (Subtype.ext ((hz' q).trans ((congrArg (vertexPt Γ) hq).trans hbv'.symm)))
  have hα : StrictMono (fun j => a.angleDiff (z j)) := by
    rw [← hza]
    exact strictly_increasing_boundary_angles Γ hag t htc z (fun j => (mem_vertexSet_iff Γ (htV j)).mpr (hz j)) htV
  have hβ : StrictMono (fun j => a.angleDiff (z' j)) := by
    rw [← hza']
    exact strictly_increasing_boundary_angles Γ hag' w hwc z' (fun j => (mem_vertexSet_iff Γ (hwV j)).mpr (hz' j)) hwV
  have hta j : vertexPt Γ (t j) ∈ A ↔ j ≤ p := by
    rw [← hz, hA, mem_closed_bank_iff hab, ← hzb]
    exact hα.le_iff_le
  have hwc' j : vertexPt Γ (w j) ∈ c ↔ j ≤ q := by
    rw [← hz', hc, hA, mem_closed_bank_iff hab, ← hzb']
    exact hβ.le_iff_le
  have hBv {j : Circle} (hj : (φ j).val ∈ B) : (ψ j).val ∈ B := hfix _ hj ▸ hj
  have hBt : {v ∈ V(G) | vertexPt Γ v ∈ B} ⊆ range t := by
    rw [htr, hΩ]
    rintro r ⟨hr, hpt⟩
    exact ⟨hr, fun _ he => (mem_vertexSet_iff Γ hr).mp he ▸
      (frontier_eq_discBd_plane H.disc₀).symm ▸ H.B_subset hpt⟩
  have hBw : {v ∈ V(G) | vertexPt Γ v ∈ B} ⊆ range w := by
    rw [hwr, hΩ']
    rintro r ⟨hr, hpt⟩
    exact ⟨hr, fun _ he => (mem_vertexSet_iff Γ hr).mp he ▸
      (frontier_eq_discBd_plane H.discW).symm ▸ H.bdW.symm ▸ Or.inl hpt⟩
  have htAB (j : Fin (n + 1)) : vertexPt Γ (t j) ∈ A ∪ B :=
    H.union.symm ▸ (frontier_eq_discBd_plane H.disc₀) ▸
      (hΩ ▸ htbar j).2 ((mem_vertexSet_iff Γ (htV j)).mpr rfl)
  have hwAB (j : Fin (m + 1)) : vertexPt Γ (w j) ∈ c ∪ B :=
    union_comm B c ▸ H.bdW ▸ (frontier_eq_discBd_plane H.discW) ▸
      (hΩ' ▸ hwbar j).2 ((mem_vertexSet_iff Γ (hwV j)).mpr rfl)
  have htApt : ({vertexPt Γ (t 0), vertexPt Γ (t p)} : Set EuclideanPlane) = {x, y} := by
    rw [← hz, ← hz, hza, hzb, hpairs]
  have hwApt : ({vertexPt Γ (w 0), vertexPt Γ (w q)} : Set EuclideanPlane) = {x, y} := by
    rw [ht₀, hp] at htApt
    rw [hw₀, hq, htApt]
  have hcB : c ∩ B = {x, y} := by
    refine subset_antisymm (fun r hr => H.inter_c ⟨hr.1, discBd_subset _ (H.B_subset hr.2)⟩) ?_
    exact pair_subset ⟨H.line.left_mem, H.lineB.left_mem⟩ ⟨H.line.right_mem, H.lineB.right_mem⟩
  have htsuffix := suffix_eq_bank_without_first Γ hpt ht htV htAB hBt
    (hz p ▸ hzb.symm ▸ hB (Or.inr rfl)) (htApt.symm ▸ H.inter) hta
  have hwsuffix := suffix_eq_bank_without_first Γ hqt hw hwV hwAB hBw
    (hz' q ▸ hzb'.symm ▸ hBv (hB (Or.inr rfl))) (hwApt.symm ▸ hcB) hwc'
  have hrange : range (t ∘ suffixSlot p) = range (w ∘ suffixSlot q) :=
    htsuffix.trans ((ht₀.trans hw₀.symm) ▸ hwsuffix).symm
  have hsame j k (hj : p ≤ j) (_ : q ≤ k) (h : t j = w k) : a.angleDiff (z j) = a.angleDiff (z' k) := by
    have hptB : vertexPt Γ (t j) ∈ B := by
      rcases eq_or_lt_of_le hj with he | he
      · exact he ▸ hz p ▸ hzb.symm ▸ hB (Or.inr rfl)
      · exact (htAB j).resolve_left fun he' => he.not_ge ((hta j).mp he')
    have he : z j = z' k := ψ.injective (Subtype.ext
      ((hfix _ ((hz j).symm ▸ hptB)).trans ((hz j).trans ((congrArg (vertexPt Γ) h).trans (hz' k).symm))))
    rw [he]
  obtain ⟨hsize, htail⟩ := matching_suffixes t w ht hw p q hrange _ _ hα hβ hsame
  have hadj (e : E) (j k : Fin (m + 1)) (hjk : j < k) (he : G.IsLink e (w j) (w k))
      (hec : graphDrawingEdgeSet Γ e ⊆ c) : j.val + 1 = k.val := by
    by_contra hn
    let l : Fin (m + 1) := ⟨j.val + 1, by have := k.isLt; omega⟩
    have hjl : j < l := by simp [Fin.lt_def, l]
    have hlk : l < k := by change j.val + 1 < k.val; omega
    exact bank_link_no_intermediate_foot Γ ψ hab
      (fun z hz => subBd_eq_discBd_plane H.discW ▸ H.bdW.symm ▸ Or.inr hz)
      (fun z => (hc z).trans (hA z)) he hec H.line.isCompact.isClosed (hwV l)
      (hz' j) (hz' k) (hz' l) (hβ hjl) (hβ hlk)
  let is := Fin.castLE (Nat.succ_le_of_lt p.isLt)
  let ir := Fin.castLE (Nat.succ_le_of_lt q.isLt)
  have hsle (j : Fin (p.val + 1)) : is j ≤ p := Nat.le_of_lt_succ j.isLt
  have hrle (j : Fin (q.val + 1)) : ir j ≤ q := Nat.le_of_lt_succ j.isLt
  obtain ⟨ΩL, ζ, hΩL, hagL, hcross₁, hcross₂⟩ :=
    ear_bank_crosses_of_angles Γ hV H φ ψ hab hA (fun z => (hc z).trans (hA z)) hpairs
      (hfix _ (hB (Or.inl rfl))).symm (hfix _ (hB (Or.inr rfl))).symm
      (t ∘ is) (w ∘ ir) (fun j => htV _) (fun j => hwV _) (z ∘ is) (z' ∘ ir)
      (fun j => (hz _).symm ▸ (hta _).mpr (hsle j)) (fun j => (hz' _).symm ▸ (hwc' _).mpr (hrle j))
      (fun _ => hz _) (fun _ => hz' _) (fun _ _ h => hα h) (fun _ _ h => hβ h)
  have hbL : ΩL.bar = range (t ∘ is) ∪ range (w ∘ ir) := by
    have hfront : frontier L = A ∪ c := (frontier_eq_discBd_plane H.disc).trans H.bdL
    ext v
    rw [hΩL]
    constructor
    · rintro ⟨hv, hvL⟩
      have hpt := hvL ((mem_vertexSet_iff Γ hv).mpr rfl)
      rcases show vertexPt Γ v ∈ A ∪ c from hfront ▸ hpt with ha | hc'
      · have hvΩ : v ∈ Ω.bar := hΩ.symm ▸ ⟨hv, fun z hz =>
          (mem_vertexSet_iff Γ hv).mp hz ▸ (frontier_eq_discBd_plane H.disc₀).symm ▸ H.A_subset ha⟩
        obtain ⟨j, rfl⟩ := htr.symm ▸ hvΩ
        exact Or.inl ⟨⟨j.val, Nat.lt_succ_of_le ((hta j).mp ha)⟩, rfl⟩
      · have hvΩ : v ∈ Ω'.bar := hΩ'.symm ▸ ⟨hv, fun z hz =>
          (mem_vertexSet_iff Γ hv).mp hz ▸ (frontier_eq_discBd_plane H.discW).symm ▸ H.bdW.symm ▸ Or.inr hc'⟩
        obtain ⟨j, rfl⟩ := hwr.symm ▸ hvΩ
        exact Or.inr ⟨⟨j.val, Nat.lt_succ_of_le ((hwc' j).mp hc')⟩, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨htV _, fun _ hz => (mem_vertexSet_iff Γ (htV _)).mp hz ▸
          hfront.symm ▸ Or.inl ((hta _).mpr (hsle j))⟩
      · exact ⟨hwV _, fun _ hz => (mem_vertexSet_iff Γ (hwV _)).mp hz ▸
          hfront.symm ▸ Or.inr ((hwc' _).mpr (hrle j))⟩
  exact ⟨n, m, t, w, p, q, Ω', ψ, hψ, hag', hΩ', ht, htr, htc, hw, hwr, hwc,
    hpt, hqt, ht₀.trans hw₀.symm, htApt, hta, hwc', hadj, hsize, htail,
    ΩL, ζ, hΩL, hagL, hbL, hcross₁, hcross₂⟩

private theorem exists_ear_bank_graphs (Γ : GraphDrawing G EuclideanPlane)
    (hV : V(G).Finite) (hE : E(G).Finite)
    {D R L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hR : IsClosedDisc R)
    {C : Graph V E} (hC : IsGraphCircuit G C) (hbd : discBd R = graphDrawingSubgraphU Γ C)
    (hc : c ⊆ discBd R) (hfeet : {x, y} ⊆ Γ.drawing.V)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hfirst : s 0 = r 0) (hlast : s (Fin.last p) = r (Fin.last q))
    (hends : ({vertexPt Γ (r 0), vertexPt Γ (r (Fin.last q))} : Set EuclideanPlane) = {x, y})
    (hsA : ∀ j, vertexPt Γ (s j) ∈ A)
    (hrc : range r = {v ∈ V(G) | vertexPt Γ v ∈ c})
    (hadj : ∀ e j k, j < k → G.IsLink e (r j) (r k) → graphDrawingEdgeSet Γ e ⊆ c →
      j.val + 1 = k.val)
    {Ω : CyclicPerm V} {ζ : Circle ≃ₜ subBd L}
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier L})
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd L) ζ) :
    ∃ (T : Society V E) (P : Graph V E),
      T.G = graphInDisc Γ L ∧ T.Ω = Ω ∧ BandPathsIntersect T ∧
      P ≤ G ∧ c = graphDrawingSubgraphU Γ P ∧ V(P) = range r ∧
      (∀ i j, s i = r j → (i = 0 ∧ j = 0) ∨ (i = Fin.last p ∧ j = Fin.last q)) ∧
      ∀ e ∈ E(P), ∃ k : Fin (q + 1), ∀ v, T.G.Inc e v →
        ∃ j, r j = v ∧ (j = k ∨ j.val + 1 = k.val) := by
  obtain ⟨_, _, P, hPC, hP, _, _, hcP⟩ := ring_subpath_of_bank Γ hC hR hbd hc H.ne H.line hfeet
  obtain ⟨T, hTG, hTΩ, hT⟩ := exists_disc_band Γ hV hE H.disc hΩ hag
  have hRV : V(P) = range r := by
    rw [hrc]
    exact subset_antisymm (fun v hv => ⟨hP.le.vertexSet_mono hv, hcP ▸ vertexPt_mem_subgraphU Γ hv hP.le⟩)
      (fun v hv => mem_vertexSet_of_vertexPt_mem Γ hP.le hv.1 (hcP ▸ hv.2))
  have hrv (i : Fin (q + 1)) : r i ∈ V(G) := (hrc ▸ mem_range_self i :
    r i ∈ {v ∈ V(G) | vertexPt Γ v ∈ c}).1
  have hrpt : Function.Injective (fun i => vertexPt Γ (r i)) :=
    fun i j h => hr (vertexPt_injOn Γ (hrv i) (hrv j) h)
  have hcommon (i : Fin (p + 1)) (j : Fin (q + 1)) (h : s i = r j) :
      (i = 0 ∧ j = 0) ∨ (i = Fin.last p ∧ j = Fin.last q) := by
    have hjc : vertexPt Γ (r j) ∈ c := (hrc ▸ mem_range_self j :
      r j ∈ {v ∈ V(G) | vertexPt Γ v ∈ c}).2
    have hjD := discBd_subset D (H.A_subset (h ▸ hsA i))
    rcases (show vertexPt Γ (r j) ∈ {vertexPt Γ (r 0), vertexPt Γ (r (Fin.last q))}
        from hends.symm ▸ H.inter_c ⟨hjc, hjD⟩) with h₀ | h₁
    · obtain rfl := hrpt h₀
      exact Or.inl ⟨hs (h.trans hfirst.symm), rfl⟩
    · obtain rfl := hrpt h₁
      exact Or.inr ⟨hs (h.trans hlast.symm), rfl⟩
  have hTG' : T.G ≤ G := hTG ▸ graphInDisc_le Γ L
  have hRE (e : E) (he : e ∈ E(P)) : ∃ k : Fin (q + 1), ∀ v, T.G.Inc e v →
      ∃ j, r j = v ∧ (j = k ∨ j.val + 1 = k.val) := by
    obtain ⟨u, v, huv⟩ := P.exists_isLink_of_mem_edgeSet he
    obtain ⟨i, rfl⟩ := hRV ▸ huv.left_mem
    obtain ⟨j, rfl⟩ := hRV ▸ huv.right_mem
    have hg := huv.mono hP.le
    have hec : graphDrawingEdgeSet Γ e ⊆ c :=
      hcP ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem Γ he
    have hinc (w : V) (hw : T.G.Inc e w) : w = r i ∨ w = r j :=
      (isLink_iff_inc.mp hg).2.2 w (hw.mono hTG')
    have hne : i ≠ j := fun h => hP.not_isLoopAt he (r i)
      (by simpa only [← h] using hg)
    rcases lt_or_gt_of_ne hne with hij | hji
    · refine ⟨j, fun w hw => ?_⟩
      rcases hinc w hw with rfl | rfl
      · exact ⟨i, rfl, Or.inr (hadj e i j hij hg hec)⟩
      · exact ⟨j, rfl, Or.inl rfl⟩
    · refine ⟨i, fun w hw => ?_⟩
      rcases hinc w hw with rfl | rfl
      · exact ⟨i, rfl, Or.inl rfl⟩
      · exact ⟨j, rfl, Or.inr (hadj e j i hji hg.symm hec)⟩
  exact ⟨T, P, hTG, hTΩ, hT, hP.le, hcP, hRV, hcommon, hRE⟩

/-- A contained ear's ordered banks give a schedule for its entire
drawn graph, with a two-vertex bound on literal neighbouring bag
intersections. The chart can have either orientation. -/
theorem schedule_contained_ear_from_banks (Γ : GraphDrawing G EuclideanPlane)
    (hV : V(G).Finite) (hE : E(G).Finite)
    {D R L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hR : IsClosedDisc R) (hLR : L ⊆ R) (hn : IsNormal Γ D)
    {C : Graph V E} (hC : IsGraphCircuit G C) (hbd : discBd R = graphDrawingSubgraphU Γ C)
    (hc : c ⊆ discBd R) (hfeet : {x, y} ⊆ Γ.drawing.V)
    (hconv : ∀ {Q : Graph V E} {u v : V}, IsGraphPathWithEnds G Q u v → u ≠ v →
      V(Q) ∩ V(C) = {u, v} → Disjoint E(Q) E(C) → graphDrawingSubgraphU Γ Q ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ Q) → False)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hfirst : s 0 = r 0) (hlast : s (Fin.last p) = r (Fin.last q))
    (hends : ({vertexPt Γ (r 0), vertexPt Γ (r (Fin.last q))} : Set EuclideanPlane) = {x, y})
    (hsA : ∀ j, vertexPt Γ (s j) ∈ A)
    (hrc : range r = {v ∈ V(G) | vertexPt Γ v ∈ c})
    (hadj : ∀ e j k, j < k → G.IsLink e (r j) (r k) → graphDrawingEdgeSet Γ e ⊆ c →
      j.val + 1 = k.val)
    {Ω : CyclicPerm V} {ζ : Circle ≃ₜ subBd L}
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier L})
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd L) ζ) (hbar : Ω.bar = range s ∪ range r)
    (hcross₁ : ∀ {i j k l}, i ≠ 0 → i ≠ Fin.last q → j ≠ 0 → j ≠ Fin.last q →
      i < j → l < k → Ω.Crosses (r i) (s k) (r j) (s l))
    (hcross₂ : ∀ {i j k l}, i ≠ 0 → i ≠ Fin.last q → j < k → k < l →
      Ω.Crosses (s j) (s l) (r i) (s k)) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (a : BoundaryArcs V q),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ a.CoversEdges (graphInDisc Γ L) ∧
      (∀ k, k ∈ a.slots (r k)) ∧
      (∀ j k, j ≤ b k → (∀ k' < k, b k' ≤ j) → k ∈ a.slots (s j)) ∧
      (∀ k, (a.traversers V(graphInDisc Γ L) k).ncard ≤ 2) ∧
      a.traversers V(graphInDisc Γ L) (Fin.last q) = ∅ ∧
      ∀ j, j ≠ j + 1 →
        {v ∈ V(graphInDisc Γ L) | j ∈ a.slots v ∧ j + 1 ∈ a.slots v}.ncard ≤ 2 := by
  obtain ⟨T, P, hTG, hTΩ, hT, hP, hcP, hRV, hcommon, hRE⟩ :=
    exists_ear_bank_graphs Γ hV hE H hR hC hbd hc hfeet s r hs hr hfirst hlast hends
      hsA hrc hadj hΩ hag
  obtain ⟨b, a, hb, hbLast, hcover, hroot, hport, hload, hzero, _⟩ :=
    schedule_contained_ear Γ H hR hLR hn hC.1 hP hbd hc hcP hconv hT hTG
      (hTΩ.symm ▸ hΩ) s r hs hr (hTΩ.symm ▸ hbar) hfirst hlast hcommon
      (fun i₀ i₁ j₀ j₁ hij hkl _ => hTΩ.symm ▸ hcross₁ i₀ i₁ j₀ j₁ hij hkl)
      (fun i₀ i₁ hjk hkl _ => hTΩ.symm ▸ hcross₂ i₀ i₁ hjk hkl) hRV hends hRE
  refine ⟨b, a, hb, hbLast, hTG ▸ hcover, hroot, hport, hTG ▸ hload, hTG ▸ hzero, ?_⟩
  exact hTG ▸ adjacent_bag_intersections_le a T.finite_V hzero hload

/-- The schedule of a retained exterior ear charges each selected old
port either at the initial slot or through a path from the new bank. -/
theorem schedule_retained_ear_from_banks (Γ : GraphDrawing G EuclideanPlane)
    (hV : V(G).Finite) (hE : E(G).Finite)
    {ι : Type*} {D R : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hn : IsNormal Γ D) (hRc : R ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd R)
    {i : ι} (hi : i ∈ I) {C : Graph V E} (hC : IsGraphCircuit G C)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hfeet : {x i, y i} ⊆ Γ.drawing.V)
    (hconv : ∀ {Q : Graph V E} {u v : V}, IsGraphPathWithEnds G Q u v → u ≠ v →
      V(Q) ∩ V(C) = {u, v} → Disjoint E(Q) E(C) → graphDrawingSubgraphU Γ Q ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ Q) → False)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hfirst : s 0 = r 0) (hlast : s (Fin.last p) = r (Fin.last q))
    (hends : ({vertexPt Γ (r 0), vertexPt Γ (r (Fin.last q))} : Set EuclideanPlane) = {x i, y i})
    (hsA : ∀ j, vertexPt Γ (s j) ∈ A i)
    (hrc : range r = {v ∈ V(G) | vertexPt Γ v ∈ c i})
    (hadj : ∀ e j k, j < k → G.IsLink e (r j) (r k) → graphDrawingEdgeSet Γ e ⊆ c i →
      j.val + 1 = k.val)
    {Ω : CyclicPerm V} {ζ : Circle ≃ₜ subBd (L i)}
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier (L i)})
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd (L i)) ζ) (hbar : Ω.bar = range s ∪ range r)
    (hcross₁ : ∀ {i j k l}, i ≠ 0 → i ≠ Fin.last q → j ≠ 0 → j ≠ Fin.last q →
      i < j → l < k → Ω.Crosses (r i) (s k) (r j) (s l))
    (hcross₂ : ∀ {i j k l}, i ≠ 0 → i ≠ Fin.last q → j < k → k < l →
      Ω.Crosses (s j) (s l) (r i) (s k)) :
    ∃ (P : Graph V E) (b : Fin (q + 1) → Fin (p + 1)) (a : BoundaryArcs V q),
      P ≤ G ∧ c i = graphDrawingSubgraphU Γ P ∧ V(P) = range r ∧
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ a.CoversEdges (graphInDisc Γ (L i)) ∧
      (∀ k, k ∈ a.slots (r k)) ∧
      (∀ j k, j ≤ b k → (∀ k' < k, b k' ≤ j) → k ∈ a.slots (s j)) ∧
      (∀ k, (a.traversers V(graphInDisc Γ (L i)) k).ncard ≤ 2) ∧
      a.traversers V(graphInDisc Γ (L i)) (Fin.last q) = ∅ ∧
      (∀ k, k ≠ Fin.last q → b k = 0 ∨
        ∃ j Q, j ≠ 0 ∧ j ≠ Fin.last q ∧ j ≤ k ∧
          IsGraphPathWithEnds (graphInDisc Γ (L i)) Q (r j) (s (b k)) ∧
          V(Q) ⊆ (V(graphInDisc Γ (L i)) \ Ω.bar) ∪ {r j, s (b k)} ∧ Disjoint E(Q) E(P)) ∧
      ∀ j, j ≠ j + 1 →
        {v ∈ V(graphInDisc Γ (L i)) | j ∈ a.slots v ∧ j + 1 ∈ a.slots v}.ncard ≤ 2 := by
  obtain ⟨T, P, hTG, hTΩ, hT, hP, hcP, hRV, hcommon, hRE⟩ :=
    exists_ear_bank_graphs Γ hV hE (F.ear i hi) hR hC hbd (hc i hi) hfeet
      s r hs hr hfirst hlast hends hsA hrc hadj hΩ hag
  obtain ⟨b, a, hb, hbLast, hcover, hroot, hport, hload, hzero, hreach⟩ :=
    schedule_retained_ear Γ F hD hR hn hRc hc hi hC.1 hP hbd hcP hconv hT hTG
      (hTΩ.symm ▸ hΩ) s r hs hr (hTΩ.symm ▸ hbar) hfirst hlast hcommon
      (fun i₀ i₁ j₀ j₁ hij hkl _ => hTΩ.symm ▸ hcross₁ i₀ i₁ j₀ j₁ hij hkl)
      (fun i₀ i₁ hjk hkl _ => hTΩ.symm ▸ hcross₂ i₀ i₁ hjk hkl) hRV hends hRE
  exact ⟨P, b, a, hP, hcP, hRV, hb, hbLast, hTG ▸ hcover, hroot, hport,
    hTG ▸ hload, hTG ▸ hzero, hTG ▸ hTΩ ▸ hreach,
    hTG ▸ adjacent_bag_intersections_le a T.finite_V hzero hload⟩

/-- When the new bank follows a ring, every consecutive pair on the
enumerated bank is joined by an edge drawn along that bank. -/
theorem consecutive_ring_edges_of_bank_order (Γ : GraphDrawing G EuclideanPlane)
    {C : Graph V E} (hC : IsGraphCircuit G C)
    {R c : Set EuclideanPlane} (hR : IsClosedDisc R)
    (hRbd : discBd R = graphDrawingSubgraphU Γ C) (hc : c ⊆ discBd R)
    {n : ℕ} (w : Fin (n + 1) → V) (hw : Function.Injective w)
    (hwV : ∀ j, w j ∈ V(G)) (q : Fin (n + 1)) (hq : 0 < q)
    (hline : IsLineWithEnds c (vertexPt Γ (w 0)) (vertexPt Γ (w q)))
    (hbank : ∀ j, vertexPt Γ (w j) ∈ c ↔ j ≤ q)
    (hcover : ∀ v ∈ V(G), vertexPt Γ v ∈ c → v ∈ range w)
    (hadj : ∀ e j k, j < k → G.IsLink e (w j) (w k) → graphDrawingEdgeSet Γ e ⊆ c →
      j.val + 1 = k.val) :
    ∀ j : Fin (n + 1), j < q → ∃ e, C.IsLink e (w j) (w (j + 1)) ∧
      graphDrawingEdgeSet Γ e ⊆ c := by
  have hne : vertexPt Γ (w 0) ≠ vertexPt Γ (w q) :=
    fun h => hq.ne' (hw (vertexPt_injOn Γ (hwV 0) (hwV q) h)).symm
  have hfeet : {vertexPt Γ (w 0), vertexPt Γ (w q)} ⊆ Γ.drawing.V :=
    pair_subset (vertexPt_mem_V Γ (hwV 0)) (vertexPt_mem_V Γ (hwV q))
  obtain ⟨a, b, Q, hQC, hQ, ha, hb, hdraw⟩ := ring_subpath_of_bank Γ hC hR hRbd hc hne hline hfeet
  have hQG := hQC.trans hC.1
  have ha' : a = w 0 := vertexPt_injOn Γ (hQG.vertexSet_mono hQ.left_mem) (hwV 0) ha
  have hb' : b = w q := vertexPt_injOn Γ (hQG.vertexSet_mono hQ.right_mem) (hwV q) hb
  let ι (k : Fin (q.val + 1)) : Fin (n + 1) := ⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt q.isLt)⟩
  let r := w ∘ ι
  have hι : Function.Injective ι := fun _ _ h => Fin.ext (congrArg (Fin.val (n := n + 1)) h)
  have hQ' : IsGraphPathWithEnds G Q (r 0) (r (Fin.last q.val)) := by
    change IsGraphPathWithEnds G Q (w 0) (w q)
    rwa [← ha', ← hb']
  have hV : V(Q) = range r := by
    apply subset_antisymm
    · intro v hv
      have hvG := hQG.vertexSet_mono hv
      have hvc : vertexPt Γ v ∈ c := hdraw ▸ vertexPt_mem_subgraphU Γ hv hQG
      obtain ⟨j, rfl⟩ := hcover v hvG hvc
      exact ⟨⟨j.val, Nat.lt_succ_of_le ((hbank j).mp hvc)⟩, rfl⟩
    · rintro v ⟨j, rfl⟩
      exact mem_vertexSet_of_vertexPt_mem Γ hQG (hwV (ι j))
        (hdraw ▸ (hbank (ι j)).mpr (Nat.le_of_lt_succ j.isLt))
  have hE (e : E) (he : e ∈ E(Q)) :
      ∃ k : Fin (q.val + 1), ∀ v, Q.Inc e v →
        ∃ j, r j = v ∧ (j = k ∨ j.val + 1 = k.val) := by
    obtain ⟨u, v, huv⟩ := Q.exists_isLink_of_mem_edgeSet he
    obtain ⟨j, rfl⟩ := hV ▸ huv.left_mem
    obtain ⟨k, rfl⟩ := hV ▸ huv.right_mem
    have hne : j ≠ k := fun h =>
      hQ.not_isLoopAt he (r j) (by simpa only [← h] using huv.mono hQG)
    have hec := hdraw.symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem Γ he
    rcases lt_or_gt_of_ne hne with h | h
    · have hjk := hadj e (ι j) (ι k) h (huv.mono hQG) hec
      refine ⟨k, fun z hz => ?_⟩
      rcases (isLink_iff_inc.mp huv).2.2 z hz with rfl | rfl
      · exact ⟨j, rfl, Or.inr hjk⟩
      · exact ⟨k, rfl, Or.inl rfl⟩
    · have hkj := hadj e (ι k) (ι j) h (huv.symm.mono hQG) hec
      refine ⟨j, fun z hz => ?_⟩
      rcases (isLink_iff_inc.mp huv).2.2 z hz with rfl | rfl
      · exact ⟨j, rfl, Or.inl rfl⟩
      · exact ⟨k, rfl, Or.inr hkj⟩
  intro j hj
  let k : Fin q.val := ⟨j.val, hj⟩
  obtain ⟨e, he⟩ := path_has_edge_across_each_gap r (hw.comp hι) hV hQ' hE k
  have hnext : ι k.succ = j + 1 :=
    Fin.ext ((Fin.val_add_one_of_lt' ((Nat.succ_le_of_lt hj).trans_lt q.isLt)).symm)
  have hcur : ι k.castSucc = j := Fin.ext rfl
  have he' := he.mono hQC
  rw [show r k.castSucc = w j from congrArg w hcur, show r k.succ = w (j + 1) from congrArg w hnext] at he'
  exact ⟨e, he', hdraw.symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem Γ he.edge_mem⟩

/-- Edges drawn in the frontier of a disc join consecutive feet in
either orientation of a clockwise enumeration of those feet. -/
theorem frontier_link_consecutive (Γ : GraphDrawing G EuclideanPlane)
    {F : Set EuclideanPlane} (hF : IsClosed F) {Ω : CyclicPerm V} {φ : Circle ≃ₜ F}
    (hag : DrawingAgreesWithOArcHomeo Γ Ω F φ) {n : ℕ} (r : Fin (n + 1) → V)
    (hr : Function.Injective r) (hrV : ∀ j, r j ∈ V(G)) (hbar : range r = Ω.bar)
    (hclock : Ω.IsClockwiseSeq (List.ofFn r)) {e : E} {i j : Fin (n + 1)}
    (hne : i ≠ j) (he : G.IsLink e (r i) (r j)) (heF : graphDrawingEdgeSet Γ e ⊆ F) :
    i + 1 = j ∨ j + 1 = i := by
  let f (z : Circle) := (φ z).val
  have hfi : Function.Injective f := fun _ _ h => φ.injective (Subtype.ext h)
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  let z (k : Fin (n + 1)) := φ.symm ⟨vertexPt Γ (r k),
    hag.1 _ (hbar ▸ mem_range_self k) ((mem_vertexSet_iff Γ (hrV k)).mpr rfl)⟩
  have hz (k : Fin (n + 1)) : f (z k) = vertexPt Γ (r k) :=
    congrArg Subtype.val (φ.apply_symm_apply _)
  have hzi : Function.Injective z := fun a b h => hr (vertexPt_injOn Γ (hrV a) (hrV b)
    ((hz a).symm.trans ((congrArg f h).trans (hz b))))
  have harc {a b c : Fin (n + 1)} (hc : Ω.IsClockwise3 (r a) (r b) (r c)) :
      z b ∈ circleOpenArc (z a) (z c) := by
    obtain ⟨x, y, w, hxy, hyw, hwx, hx, hy, hw⟩ := hag.2 _ _ _ hc
    have hpt (k : Fin (n + 1)) {α : ℝ}
        (h : f (Circle.exp α) ∈ graphDrawingVertexSet Γ (r k)) : z k = Circle.exp α :=
      hfi ((hz k).trans ((mem_vertexSet_iff Γ (hrV k)).mp h).symm)
    have hangle (t : ℝ) (ht : x < t) (ht' : t < x + 2 * Real.pi) :
        (Circle.exp x).angleDiff (Circle.exp t) = t - x := by
      have h : Circle.exp t = Circle.exp (t - x) * Circle.exp x := by
        rw [← Circle.exp_add]
        congr 1
        ring
      conv_lhs => rw [h]
      exact angleDiff_exp_mul (by linarith) (by linarith)
    have hne' : z a ≠ z c := by
      rw [hpt a hx, hpt c hw]
      intro h
      have hl := hangle w (hxy.trans hyw) hwx
      rw [← h, show (Circle.exp x).angleDiff (Circle.exp x) = 0 from circleCoordFrom_self _] at hl
      linarith
    apply (mem_circleOpenArc_iff_angleDiff hne').mpr
    rw [hpt a hx, hpt b hy, hpt c hw, hangle y hxy (hyw.trans hwx), hangle w (hxy.trans hyw) hwx]
    exact ⟨by linarith, by linarith⟩
  have hsorted {a b c : Fin (n + 1)} (hab : a < b) (hbc : b < c) :
      Ω.IsClockwise3 (r a) (r b) (r c) :=
    clockwise_of_increasing_slots hclock (I := [a, b, c]) (by simp [hab, hbc, hab.trans hbc])
  have hforward {a b : Fin (n + 1)} (hab : a < b) (hel : G.IsLink e (r a) (r b)) :
      a + 1 = b ∨ b + 1 = a := by
    by_contra! hn
    have ha : a.val + 1 < n + 1 := (Nat.succ_le_of_lt hab).trans_lt b.isLt
    have hnext := Fin.val_add_one_of_lt' ha
    have hab' : a + 1 < b := lt_of_le_of_ne (by rw [Fin.le_def, hnext]; exact Nat.succ_le_of_lt hab) hn.1
    have hback : ∃ k, Ω.IsClockwise3 (r b) (r k) (r a) := by
      by_cases ha₀ : a = 0
      · have hb : b < Fin.last n := by
          exact lt_of_le_of_ne (Fin.le_last _) fun h => hn.2 (h.symm ▸ ha₀.symm ▸ Fin.last_add_one n)
        exact ⟨Fin.last n, Ω.isClockwise3_rotate (hsorted hab hb)⟩
      · have ha' : 0 < a := Fin.pos_iff_ne_zero.mpr ha₀
        exact ⟨0, Ω.isClockwise3_rotate (Ω.isClockwise3_rotate (hsorted ha' hab))⟩
    obtain ⟨k, hk⟩ := hback
    have hline := isLine_closure_of_isLink Γ hel (hr.ne hab.ne)
    rw [← hz a, ← hz b] at hline
    have hfr : range f = F := (φ.surjective.range_comp _).trans Subtype.range_coe
    have hsub := closure_minimal heF hF
    have havoid {c d l : Fin (n + 1)}
        (h : closure (graphDrawingEdgeSet Γ e) = f '' (circleOpenArc (z c) (z d) ∪ {z c, z d}))
        (hc : Ω.IsClockwise3 (r c) (r l) (r d))
        (hend : ({r c, r d} : Set V) = {r a, r b}) : False := by
      have hp : vertexPt Γ (r l) ∈ closure (graphDrawingEdgeSet Γ e) :=
        h.symm ▸ ⟨z l, Or.inl (harc hc), hz l⟩
      have hv := (closure_inter_V_of_isLink Γ hel).2 ▸
        (show vertexPt Γ (r l) ∈ closure (graphDrawingEdgeSet Γ e) ∩ Γ.drawing.V from
          ⟨hp, vertexPt_mem_V Γ (hrV l)⟩)
      have hv' : r l ∈ ({r c, r d} : Set V) := by
        rw [hend]
        rcases hv with h | h
        · exact Or.inl (vertexPt_injOn Γ (hrV l) (hrV a) h)
        · exact Or.inr (vertexPt_injOn Γ (hrV l) (hrV b) h)
      have hd := CyclicPerm.isClockwise3_iff.mp hc
      exact hv'.elim (fun h => hd.1 h.symm) hd.2.2.1
    rcases boundary_line_eq_image_arc hf hfi (hzi.ne hab.ne) hline (hfr.symm ▸ hsub) with h | h
    · exact havoid h (hsorted (lt_of_le_of_ne (by rw [Fin.le_def, hnext]; omega)
        (fun heq => by have := congrArg Fin.val heq; rw [hnext] at this; omega)) hab') rfl
    · exact havoid h hk (pair_comm _ _)
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hforward hij he
  · exact (hforward hji he.symm).symm

/-- The next foot in the clockwise enumeration of a circuit frontier is
joined to the current foot by a circuit edge. This includes the cyclic
gap from the last slot back to the first. -/
theorem consecutive_ring_links (Γ : GraphDrawing G EuclideanPlane)
    {C : Graph V E} (hC : IsGraphCircuit G C)
    {R : Set EuclideanPlane} (hR : IsClosedDisc R) (hbd : discBd R = graphDrawingSubgraphU Γ C)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd R}
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier R})
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd R) φ)
    {n : ℕ} (hn : 0 < n) (r : Fin (n + 1) → V) (hr : Function.Injective r)
    (hrange : range r = Ω.bar) (hclock : Ω.IsClockwiseSeq (List.ofFn r)) :
    ∀ j, ∃ e, C.IsLink e (r j) (r (j + 1)) := by
  intro j
  have hs (v : V) (hv : v ∈ Ω.bar) : v ∈ V(G) := (hΩ ▸ hv).1
  have hjne : j ≠ j + 1 := by
    intro he
    have he' := congrArg (· - j) he
    rw [sub_self, add_sub_cancel_left] at he'
    have he'' := congrArg Fin.val he'
    simp [Nat.mod_eq_of_lt (show 1 < n + 1 by omega)] at he''
  have hsucc : Ω (r j) = r (j + 1) := by
    have hset : {v | v ∈ List.ofFn r} = Ω.bar := by rw [← hrange]; ext v; exact List.mem_ofFn
    have hhit := hclock.2.2 j.val (by simpa using j.isLt)
    have hnext : (⟨(j.val + 1) % (n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (n + 1)) =
        j + 1 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n + 1 by omega)]
    simp only [List.length_ofFn, List.getElem_ofFn] at hhit
    rw [hnext, hset] at hhit
    exact (hhit.unique ⟨1, le_rfl, by rw [Function.iterate_one],
      Ω.toFun_mem (hrange ▸ mem_range_self j), fun _ h₁ h₂ => (h₁.not_gt h₂).elim⟩).symm
  have hφR : subBd R = discBd R := subBd_eq_discBd_plane hR
  let z (v : V) (hv : v ∈ Ω.bar) := φ.symm ⟨vertexPt Γ v, hag.1 v hv
    ((mem_vertexSet_iff Γ (hs v hv)).mpr rfl)⟩
  have hz (v : V) (hv : v ∈ Ω.bar) : (φ (z v hv)).val = vertexPt Γ v :=
    congrArg Subtype.val (φ.apply_symm_apply _)
  let a := z (r j) (hrange ▸ mem_range_self j)
  let b := z (r (j + 1)) (hrange ▸ mem_range_self (j + 1))
  have ha : (φ a).val = vertexPt Γ (r j) := hz _ (hrange ▸ mem_range_self j)
  have hb : (φ b).val = vertexPt Γ (r (j + 1)) := hz _ (hrange ▸ mem_range_self (j + 1))
  have hab : a ≠ b := fun h =>
    hjne (hr (vertexPt_injOn Γ (hs _ (hrange ▸ mem_range_self j))
      (hs _ (hrange ▸ mem_range_self (j + 1))) (ha.symm.trans (h ▸ hb))))
  let c := (fun z => (φ z).val) '' (circleOpenArc a b ∪ {a, b})
  have hc : c ⊆ discBd R := by
    rintro _ ⟨z, _, rfl⟩
    exact hφR ▸ (φ z).property
  have hline : IsLineWithEnds c (vertexPt Γ (r j)) (vertexPt Γ (r (j + 1))) := by
    rw [← ha, ← hb]
    simpa only [c, image_union, image_pair, Function.comp_apply] using
      isLineWithEnds_image_circle_arc (continuous_subtype_val.comp φ.continuous)
        (fun _ _ h => φ.injective (Subtype.ext h)) hab
  have hfeet : {vertexPt Γ (r j), vertexPt Γ (r (j + 1))} ⊆ Γ.drawing.V :=
    pair_subset (vertexPt_mem_V Γ (hs _ (hrange ▸ mem_range_self j)))
      (vertexPt_mem_V Γ (hs _ (hrange ▸ mem_range_self (j + 1))))
  have hbank {v : V} (hv : v ∈ V(G)) (hvc : vertexPt Γ v ∈ c) :
      v = r j ∨ v = r (j + 1) := by
    obtain ⟨u, hu, huv⟩ := hvc
    have hbar : v ∈ Ω.bar := hΩ.symm ▸ ⟨hv, fun _ h => (mem_vertexSet_iff Γ hv).mp h ▸
      (frontier_eq_discBd_plane hR).symm ▸ hc ⟨u, hu, huv⟩⟩
    rcases hu with hu | (rfl | rfl)
    · exfalso
      obtain ⟨hpos, hlt⟩ := (mem_circleOpenArc_iff_angleDiff hab).mp hu
      have hcw := clockwise_triple_of_angles Γ hag (hrange ▸ mem_range_self j) hbar
        (hrange ▸ mem_range_self (j + 1))
        ((mem_vertexSet_iff Γ (hs _ (hrange ▸ mem_range_self j))).mpr ha)
        ((mem_vertexSet_iff Γ hv).mpr huv)
        ((mem_vertexSet_iff Γ (hs _ (hrange ▸ mem_range_self (j + 1)))).mpr hb)
        (by rwa [show a.angleDiff a = 0 from circleCoordFrom_self a]) hlt
      have hfirst := (Ω.isClockwise3_iff.mp hcw).2.2.2.2.2.2.1
      have hv' := hfirst.unique ⟨1, le_rfl, by rw [Function.iterate_one, hsucc],
        by simp, fun _ h₁ h₂ => (h₁.not_gt h₂).elim⟩
      exact (Ω.isClockwise3_iff.mp hcw).2.2.1 hv'
    · exact Or.inl (vertexPt_injOn Γ hv (hs _ (hrange ▸ mem_range_self j)) (huv.symm.trans ha))
    · exact Or.inr (vertexPt_injOn Γ hv (hs _ (hrange ▸ mem_range_self (j + 1))) (huv.symm.trans hb))
  obtain ⟨u, v, Q, hQC, hQ, hu, hv, hdraw⟩ := ring_subpath_of_bank Γ hC hR hbd hc
    (fun h => hjne (hr (vertexPt_injOn Γ (hs _ (hrange ▸ mem_range_self j))
      (hs _ (hrange ▸ mem_range_self (j + 1))) h))) hline hfeet
  obtain rfl := vertexPt_injOn Γ (hQ.le.vertexSet_mono hQ.left_mem)
    (hs _ (hrange ▸ mem_range_self j)) hu
  obtain rfl := vertexPt_injOn Γ (hQ.le.vertexSet_mono hQ.right_mem)
    (hs _ (hrange ▸ mem_range_self (j + 1))) hv
  have hnoLoop {e : E} (he : e ∈ E(Q)) (v : V) : ¬ G.IsLoopAt e v :=
    hQ.not_isLoopAt he v
  obtain ⟨_, path, _, _, _⟩ := hQ
  have first_link {u v : V} (P : GraphWalk Q u v) (hne : u ≠ v) :
      ∃ e w, Q.IsLink e u w := by
    cases P with
    | nil => exact (hne rfl).elim
    | cons he P => exact ⟨_, _, he⟩
  obtain ⟨e, w, he⟩ := first_link path (hr.ne hjne)
  rcases hbank (hQC.trans hC.1 |>.vertexSet_mono he.right_mem)
    (hdraw ▸ vertexPt_mem_subgraphU Γ he.right_mem (hQC.trans hC.1)) with hz | hz
  · apply (hnoLoop he.edge_mem (r j)).elim
    change G.IsLink e (r j) (r j)
    simpa only [hz] using he.mono (hQC.trans hC.1)
  · exact ⟨e, hz ▸ he.mono hQC⟩

end Paper2.ExtKNTW18Nest
