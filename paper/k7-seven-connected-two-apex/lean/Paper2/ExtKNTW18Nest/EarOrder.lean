module

public import Paper2.ExtKNTW18Nest.EarBoundary
import Paper2.ExtKNTW18Nest.EarSchedule
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section7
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
      ∀ j k, p ≤ j → q ≤ k → j.val - p.val = k.val - q.val → t j = w k := by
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
  exact ⟨n, m, t, w, p, q, Ω', ψ, hψ, hag', hΩ', ht, htr, htc, hw, hwr, hwc,
    hpt, hqt, ht₀.trans hw₀.symm, htApt, hta, hwc', hadj, hsize, htail⟩

/-- When the new bank follows a ring, every consecutive pair on the
enumerated bank is joined by an edge drawn along that bank. -/
theorem consecutive_ring_edges_of_bank_order (Γ : GraphDrawing G EuclideanPlane)
    (hsimple : IsSimpleGraph G) {C : Graph V E} (hC : IsGraphCircuit G C)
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
    have hne : j ≠ k := fun h => hsimple.ne_of_isLink (huv.mono hQG) (congrArg r h)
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

end Paper2.ExtKNTW18Nest
