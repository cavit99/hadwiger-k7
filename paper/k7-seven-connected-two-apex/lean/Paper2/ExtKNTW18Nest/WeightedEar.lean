module

public import Paper2.ExtKNTW18Nest.WeightedCut
import Paper2.ExtKNTW18Nest.RotateArcs
import GraphMinor.GM09.Lawns
import GraphMinor.GM09.Section11b
import GraphMinor.GM09.Section7
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.List.Rotate

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {G : Graph V E} {N : Neighborhood V E} {S U : Society V E}

/-- The first foot of a weighted cut can be chosen anywhere on its
boundary. Rotation keeps the pointwise budget and the drawing. -/
theorem WeightedCut.exists_rotated {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (W : WeightedCut S U P C R d) (k : Fin (W.n + 1)) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = W.disc ∧ W'.Ω = W.Ω ∧
      ∃ hn : W'.n = W.n, ∀ j, W'.t j = W.t (Fin.cast (congrArg (· + 1) hn) j + k) := by
  let t (j : Fin (W.n + 1)) := W.t (j + k)
  obtain ⟨a, ha, hgap⟩ := rotate_arc_assignment W.arcs k
  have ht : Function.Injective t := W.injective.comp fun _ _ h => add_right_cancel h
  have hrange : range t = W.Ω.bar := by
    have hs : Function.Surjective (fun j : Fin (W.n + 1) => j + k) :=
      fun j => ⟨j - k, sub_add_cancel _ _⟩
    change range (W.t ∘ fun j => j + k) = W.Ω.bar
    rw [range_comp, hs.range_eq, image_univ, W.range_t]
  have hlist : List.ofFn t = (List.ofFn W.t).rotate k.val := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_rotate, List.getElem_ofFn]
    unfold t
    apply congrArg W.t
    apply Fin.ext
    simp only [Fin.val_add, List.length_ofFn]
  have hclock : W.Ω.IsClockwiseSeq (List.ofFn t) := by
    rw [hlist, List.rotate_eq_drop_append_take (by simp)]
    have h : W.Ω.IsClockwiseSeq ((List.ofFn W.t).take k.val ++ (List.ofFn W.t).drop k.val) := by
      rw [List.take_append_drop]; exact W.clockwise
    exact h.append_comm
  have hcover : a.CoversEdges (coreInDisc S U P W.disc) := by
    intro e he
    obtain ⟨j, hj⟩ := W.covers e he
    exact ⟨j - k, fun v hv => (ha v _).mpr (by simpa using hj v hv)⟩
  let W' : WeightedCut S U P C R d := {W with
    t := t
    injective := ht
    range_t := hrange
    clockwise := hclock
    arcs := a
    covers := hcover
    root := fun j => (ha _ _).mpr (W.root (j + k))
    gap := by
      intro j
      rw [hgap]
      simpa only [t, add_right_comm j 1 k] using W.gap (j + k) }
  exact ⟨W', rfl, rfl, rfl, fun _ => rfl⟩

private theorem clockwise_step {Ω : CyclicPerm V} {n : ℕ} {t : Fin (n + 1) → V}
    (htr : range t = Ω.bar) (htc : Ω.IsClockwiseSeq (List.ofFn t)) (i : Fin n) :
    t i.succ = Ω (t i.castSucc) := by
  have hset : {v | v ∈ List.ofFn t} = Ω.bar := by
    rw [← htr]
    ext
    exact List.mem_ofFn
  have h := htc.2.2 i.val (by simp)
  simp only [List.length_ofFn, List.getElem_ofFn, Nat.mod_eq_of_lt (show i.val + 1 < n + 1 by omega)] at h
  have h' : Ω.FirstHitIn Ω.bar (t i.castSucc) (t i.succ) := hset ▸ h
  exact h'.unique ⟨1, le_rfl, by rw [Function.iterate_one], Ω.toFun_mem (htr ▸ mem_range_self _),
    fun _ h₁ h₂ => (h₁.not_gt h₂).elim⟩

private theorem clockwise_enum_eq_of_first {Ω : CyclicPerm V} {n : ℕ} {t w : Fin (n + 1) → V}
    (htr : range t = Ω.bar) (hwr : range w = Ω.bar)
    (htc : Ω.IsClockwiseSeq (List.ofFn t)) (hwc : Ω.IsClockwiseSeq (List.ofFn w))
    (hfirst : t 0 = w 0) : t = w := by
  funext i
  suffices ∀ k (hk : k < n + 1), t ⟨k, hk⟩ = w ⟨k, hk⟩ from this i.val i.isLt
  intro k
  induction k with
  | zero => exact fun _ => hfirst
  | succ k ih =>
    intro hk
    let j : Fin n := ⟨k, by omega⟩
    change t j.succ = w j.succ
    rw [clockwise_step htr htc j, clockwise_step hwr hwc j]
    exact congrArg Ω.toFun (ih (by omega))

/-- Enumerations of a fixed cyclic order differ by a rotation. -/
theorem WeightedCut.clockwise_enum_rotation {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (W : WeightedCut S U P C R d) (t : Fin (W.n + 1) → V)
    (ht : range t = W.Ω.bar) (hc : W.Ω.IsClockwiseSeq (List.ofFn t)) :
    ∃ k : Fin (W.n + 1), ∀ j, t j = W.t (j + k) := by
  obtain ⟨k, hk⟩ := W.range_t.symm ▸ ht ▸ mem_range_self (0 : Fin (W.n + 1))
  obtain ⟨Z, _, hΩ, hn, hZ⟩ := W.exists_rotated k
  let f := Fin.cast (congrArg (· + 1) hn.symm)
  let z (j : Fin (W.n + 1)) := Z.t (f j)
  have hzg (j : Fin (W.n + 1)) : z j = W.t (j + k) := by
    simpa only [z, f, Fin.cast_cast, Fin.cast_eq_self] using hZ (f j)
  have hzR : range z = W.Ω.bar := by
    change range (Z.t ∘ f) = W.Ω.bar
    have hf : Function.Surjective f := fun j => ⟨Fin.cast (congrArg (· + 1) hn) j, by simp [f]⟩
    rw [range_comp, hf.range_eq, image_univ, Z.range_t, hΩ]
  have hzL : List.ofFn z = List.ofFn Z.t := by
    apply List.ext_getElem (by simp [hn])
    intro j hj hj'
    simp only [List.getElem_ofFn]
    rfl
  have hzC : W.Ω.IsClockwiseSeq (List.ofFn z) := hzL.symm ▸ hΩ ▸ Z.clockwise
  have he := clockwise_enum_eq_of_first hzR ht hzC hc (by simpa only [hzg, zero_add] using hk)
  exact ⟨k, fun j => he ▸ hzg j⟩

/-- A clockwise enumeration of the same frontier can be used for the
arc assignment, with each budget still charged to its drawn gap. -/
theorem WeightedCut.exists_arcs_for_enumeration {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (W : WeightedCut S U P C R d) {m : ℕ} (t : Fin (m + 1) → V)
    (htr : range t = W.Ω.bar) (htc : W.Ω.IsClockwiseSeq (List.ofFn t)) :
    ∃ a : BoundaryArcs V m, a.CoversEdges (coreInDisc S U P W.disc) ∧
      (∀ j, j ∈ a.slots (t j)) ∧
      ∀ j, (a.traversers V(coreInDisc S U P W.disc) j).ncard ≤
        d + 2 * ringWeight P C R W.disc s(t j, t (j + 1)) := by
  obtain ⟨k, hk⟩ := W.range_t.symm ▸ htr ▸ mem_range_self (0 : Fin (m + 1))
  obtain ⟨Z, hd, ho, hn, hz⟩ := W.exists_rotated k
  have hZr := Z.range_t
  have hZc := Z.clockwise
  have hZn : Z.n + 1 = m + 1 := by
    have h₁ := ncard_range_of_injective Z.injective
    have h₂ := ncard_range_of_injective (List.nodup_ofFn.mp htc.1)
    rw [Z.range_t, ho] at h₁
    rw [htr] at h₂
    simpa only [Nat.card_fin] using h₁.symm.trans h₂
  have hlen : Z.n = m := by omega
  let z (j : Fin (m + 1)) := Z.t (Fin.cast hZn.symm j)
  have hzr : range z = W.Ω.bar := by
    change range (Z.t ∘ Fin.cast hZn.symm) = W.Ω.bar
    have hs : Function.Surjective (Fin.cast hZn.symm) := fun j => ⟨Fin.cast hZn j, by simp⟩
    rw [range_comp, hs.range_eq, image_univ, hZr, ho]
  have hzc : W.Ω.IsClockwiseSeq (List.ofFn z) := by
    have he : List.ofFn z = List.ofFn Z.t := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
    rw [he, ← ho]
    exact hZc
  have hfirst : z 0 = t 0 := by
    rw [show z 0 = Z.t 0 from rfl, hz 0]
    simpa using hk
  have he := clockwise_enum_eq_of_first hzr htr hzc htc hfirst
  cases hlen
  have hzt : Z.t = t := he
  rw [← hzt, ← hd]
  exact ⟨Z.arcs, Z.covers, Z.root, Z.gap⟩

/-- The pointwise weighted bound is a literal intersection bound at
each gap other than an empty gap of the same assignment. -/
theorem WeightedCut.adjacent_bag_intersection_le {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (W : WeightedCut S U P C R d) {j k : Fin (W.n + 1)} (hk : k ≠ j)
    (hempty : W.arcs.traversers V(coreInDisc S U P W.disc) k = ∅) :
    {v ∈ V(coreInDisc S U P W.disc) |
      j ∈ W.arcs.slots v ∧ j + 1 ∈ W.arcs.slots v}.ncard ≤
      d + 2 * ringWeight P C R W.disc s(W.t j, W.t (j + 1)) := by
  rw [adjacent_slots_eq_traversers_of_empty_gap W.arcs hk hempty]
  exact W.gap j

/-- An opened bank can enumerate the old feet in either direction.
Reading the old cut in reverse preserves edge coverage and charges
each reversed gap to the same unordered pair of feet. -/
theorem WeightedCut.exists_reversed_arcs {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (W : WeightedCut S U P C R d) (k : Fin (W.n + 1))
    (t : Fin (W.n + 1) → V) (ht : ∀ i, t i = W.t (k - i)) :
    ∃ a : BoundaryArcs V W.n, a.CoversEdges (coreInDisc S U P W.disc) ∧
      (∀ i, i ∈ a.slots (t i)) ∧
      ∀ i, a.traversers V(coreInDisc S U P W.disc) i =
        W.arcs.traversers V(coreInDisc S U P W.disc) (k - i - 1) := by
  obtain ⟨a, ha, hg⟩ := rotate_arc_assignment W.arcs k
  obtain ⟨b, hb, hbGap⟩ := reverse_arc_assignment a
  have hslots (v : V) (i : Fin (W.n + 1)) :
      i ∈ b.slots v ↔ k - i ∈ W.arcs.slots v := by
    rw [hb, ha, show -i + k = k - i by abel]
  refine ⟨b, ?_, fun i => (hslots _ i).mpr (ht i ▸ W.root (k - i)), ?_⟩
  · intro e he
    obtain ⟨i, hi⟩ := W.covers e he
    exact ⟨k - i, fun v hv => (hslots v (k - i)).mpr (by simpa only [sub_sub_cancel] using hi v hv)⟩
  · intro i
    rw [hbGap, hg, show -i - 1 + k = k - i - 1 by abel]

private theorem edge_on_bank (Γ : GraphDrawing G EuclideanPlane)
    {A B : Set EuclideanPlane} {x y : EuclideanPlane}
    (hA : IsClosed A) (hB : IsLineWithEnds B x y) (hAB : A ∩ B = {x, y})
    (hfeet : {x, y} ⊆ Γ.drawing.V) {e : E} {u v : V} (he : G.IsLink e u v)
    (huv : u ≠ v) (hebd : graphDrawingEdgeSet Γ e ⊆ A ∪ B)
    (hu : vertexPt Γ u ∈ A) (hv : vertexPt Γ v ∈ A)
    (hside : vertexPt Γ u ∉ B ∨ vertexPt Γ v ∉ B ∨
      ((B ∩ Γ.drawing.V) \ {x, y}).Nonempty) :
    graphDrawingEdgeSet Γ e ⊆ A := by
  by_contra h
  obtain ⟨p, hp, hpA⟩ := not_subset.mp h
  have hconn := (graphDrawingEdgeSet_mem Γ he.edge_mem).2.2.1.isConnected.isPreconnected
  have hE : graphDrawingEdgeSet Γ e ⊆ B := by
    intro q hq
    by_contra hqB
    obtain ⟨w, hw, hwA, hwB⟩ := (isPreconnected_closed_iff.mp hconn) A B hA
      hB.isCompact.isClosed hebd ⟨q, hq, (hebd hq).resolve_right hqB⟩ ⟨p, hp, (hebd hp).resolve_left hpA⟩
    exact edgeSet_disjoint_V Γ he.edge_mem hw (hfeet (hAB ▸ ⟨hwA, hwB⟩))
  have hc := closure_minimal hE hB.isCompact.isClosed
  have huc := graphDrawingVertexSet_subset_closure_edge Γ he ((mem_vertexSet_iff Γ he.left_mem).mpr rfl)
  have hvc := graphDrawingVertexSet_subset_closure_edge Γ he.symm ((mem_vertexSet_iff Γ he.right_mem).mpr rfl)
  have hthird := (hside.resolve_left (not_not_intro (hc huc))).resolve_left (not_not_intro (hc hvc))
  have hup : vertexPt Γ u ∈ ({x, y} : Set EuclideanPlane) := hAB ▸ ⟨hu, hc huc⟩
  have hvp : vertexPt Γ v ∈ ({x, y} : Set EuclideanPlane) := hAB ▸ ⟨hv, hc hvc⟩
  have hn : vertexPt Γ u ≠ vertexPt Γ v := fun h' =>
    huv (vertexPt_injOn Γ he.left_mem he.right_mem h')
  have hends : {vertexPt Γ u, vertexPt Γ v} = ({x, y} : Set EuclideanPlane) := by
    rcases hup with hux | huy <;> rcases hvp with hvx | hvy
    · exact (hn (hux.trans hvx.symm)).elim
    · rw [hux, hvy]
    · rw [huy, hvx, pair_comm]
    · exact (hn (huy.trans hvy.symm)).elim
  have hx : x ∈ closure (graphDrawingEdgeSet Γ e) := by
    have h' : x ∈ ({vertexPt Γ u, vertexPt Γ v} : Set EuclideanPlane) := hends.symm ▸ mem_insert _ _
    exact h'.elim (fun hw => hw.symm ▸ huc) (fun hw => hw.symm ▸ hvc)
  have hy : y ∈ closure (graphDrawingEdgeSet Γ e) := by
    have h' : y ∈ ({vertexPt Γ u, vertexPt Γ v} : Set EuclideanPlane) :=
      hends.symm ▸ mem_insert_of_mem _ (mem_singleton _)
    exact h'.elim (fun hw => hw.symm ▸ huc) (fun hw => hw.symm ▸ hvc)
  have hcl := hB.eq_of_subset hconn.closure hc hx hy
  obtain ⟨z, hz, hzne⟩ := hthird
  exact hzne (hends ▸ (closure_inter_V_of_isLink Γ he).2 ▸ ⟨hcl.symm ▸ hz.1, hz.2⟩)

private theorem val_next_of_lt {n : ℕ} (j : Fin (n + 1)) (hj : j.val < n) :
    (j + 1).val = j.val + 1 := by
  exact Fin.val_add_one_of_lt' (by omega)

/-- A frontier edge between consecutive feet lies in the bank that
contains the corresponding gap, provided there are at least three feet. -/
theorem frontier_edge_of_bank_gap (Γ : GraphDrawing G EuclideanPlane)
    {D A B : Set EuclideanPlane} (hD : IsClosedDisc D) {x y : EuclideanPlane}
    (hlineA : IsLineWithEnds A x y) (hlineB : IsLineWithEnds B x y)
    (hunion : A ∪ B = discBd D) (hinter : A ∩ B = {x, y})
    (hfeet : {x, y} ⊆ Γ.drawing.V) {p tail : ℕ} (hsize : 2 ≤ p + tail)
    (t : Fin (p + tail + 1) → V) (ht : Function.Injective t)
    (htV : ∀ j, t j ∈ V(G)) (htbd : ∀ j, vertexPt Γ (t j) ∈ discBd D)
    (hA : ∀ j, vertexPt Γ (t j) ∈ A ↔ j.val ≤ p)
    (hx : vertexPt Γ (t 0) = x) (hy : vertexPt Γ (t (bankIndex tail (Fin.last p))) = y)
    (j : Fin (p + tail + 1)) {e : E} (he : G.IsLink e (t j) (t (j + 1)))
    (hebd : graphDrawingEdgeSet Γ e ⊆ frontier D) :
    (j.val < p → graphDrawingEdgeSet Γ e ⊆ A) ∧
      (p ≤ j.val → graphDrawingEdgeSet Γ e ⊆ B) := by
  let a (k : Fin (p + tail + 1)) := vertexPt Γ (t k)
  have hinj : Function.Injective a := fun k l h => ht (vertexPt_injOn Γ (htV k) (htV l) h)
  have hxy {k : Fin (p + tail + 1)} (hk : a k ∈ ({x, y} : Set EuclideanPlane)) :
      k.val = 0 ∨ k.val = p := by
    rcases hk with h | h
    · exact Or.inl (congrArg Fin.val (hinj (h.trans hx.symm)))
    · exact Or.inr (congrArg Fin.val (hinj (h.trans hy.symm)))
  have hB (k : Fin (p + tail + 1)) (hk : p ≤ k.val ∨ k = 0) : a k ∈ B := by
    rcases hk with hk | rfl
    · by_cases h : k.val = p
      · have heq : k = bankIndex tail (Fin.last p) := Fin.ext h
        rw [heq, show a (bankIndex tail (Fin.last p)) = y from hy]
        exact hlineB.right_mem
      · exact (show a k ∈ A ∪ B from hunion.symm ▸ htbd k).resolve_left
          (fun heq => h (le_antisymm ((hA k).mp heq) hk))
    · rw [show a 0 = x from hx]
      exact hlineB.left_mem
  have hnA {k : Fin (p + tail + 1)} (hk : p < k.val) : a k ∉ A :=
    fun hz => hk.not_ge ((hA k).mp hz)
  have hnB {k : Fin (p + tail + 1)} (hk : 0 < k.val) (hk' : k.val < p) : a k ∉ B := by
    intro heq
    exact (hxy (hinter ▸ ⟨(hA k).mpr hk'.le, heq⟩)).elim hk.ne' hk'.ne
  have hne : t j ≠ t (j + 1) := by
    intro heq
    have hj := ht heq
    by_cases h : j = Fin.last (p + tail)
    · rw [h, Fin.last_add_one] at hj
      have := congrArg Fin.val hj
      simp only [Fin.val_last, Fin.val_zero] at this
      omega
    · have h' : j.val < p + tail := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne h)
      have he := congrArg Fin.val hj
      rw [val_next_of_lt j h'] at he
      omega
  have he' : graphDrawingEdgeSet Γ e ⊆ A ∪ B :=
    hunion.symm ▸ (frontier_eq_discBd_plane hD ▸ hebd)
  constructor
  · intro hj
    have hnext := val_next_of_lt j (by omega)
    apply edge_on_bank Γ hlineA.isCompact.isClosed hlineB hinter hfeet he hne he'
      ((hA j).mpr hj.le) ((hA (j + 1)).mpr (by omega))
    by_cases hj0 : j.val = 0
    · by_cases hp1 : p = 1
      · let k : Fin (p + tail + 1) := ⟨p + 1, by omega⟩
        have hk : p < k.val := by simp [k]
        exact Or.inr (Or.inr ⟨a k, ⟨hB k (Or.inl hk.le), vertexPt_mem_V Γ (htV k)⟩,
          fun hz => (hxy hz).elim (by omega) hk.ne'⟩)
      · exact Or.inr (Or.inl (hnB (by omega) (by omega)))
    · exact Or.inl (hnB (by omega) hj)
  · intro hj
    have hnext : p ≤ (j + 1).val ∨ j + 1 = 0 := by
      by_cases h : j = Fin.last (p + tail)
      · exact Or.inr (h ▸ Fin.last_add_one _)
      · have h' : j.val < p + tail := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne h)
        exact Or.inl (by rw [val_next_of_lt j h']; omega)
    apply edge_on_bank Γ hlineB.isCompact.isClosed hlineA (inter_comm A B ▸ hinter) hfeet he hne
      (union_comm A B ▸ he') (hB j (Or.inl hj)) (hB (j + 1) hnext)
    by_cases htail : tail = 0
    · let k : Fin (p + tail + 1) := ⟨1, by omega⟩
      have hk : k.val < p := by dsimp [k]; omega
      exact Or.inr (Or.inr ⟨a k, ⟨(hA k).mpr hk.le, vertexPt_mem_V Γ (htV k)⟩,
        fun hz => (hxy hz).elim (by simp [k]) hk.ne⟩)
    · by_cases h : j.val = p
      · exact Or.inr (Or.inl (hnA (by rw [val_next_of_lt j (by omega)]; omega)))
      · exact Or.inl (hnA (by omega))

/-- Matched complementary banks have the same pairs at their gaps,
including the gap that returns to the first slot. -/
theorem matching_tail_pairs {p q tail : ℕ} (t : Fin (p + tail + 1) → V)
    (w : Fin (q + tail + 1) → V) (hfirst : t 0 = w 0)
    (hout : ∀ (i : Fin (p + tail + 1)) (j : Fin (q + tail + 1)),
      p ≤ i.val → j.val = q + (i.val - p) → t i = w j)
    {i : Fin (p + tail + 1)} {j : Fin (q + tail + 1)}
    (hjq : q ≤ j.val) (hij : i.val = p + (j.val - q)) :
    s(t i, t (i + 1)) = s(w j, w (j + 1)) := by
  have he := hout i j (by omega) (by omega)
  have hnext : t (i + 1) = w (j + 1) := by
    by_cases h : j = Fin.last (q + tail)
    · have hi : i = Fin.last (p + tail) := Fin.ext (by
        rw [h, Fin.val_last] at hij
        simp only [Fin.val_last]
        omega)
      rw [h, hi, Fin.last_add_one, Fin.last_add_one]
      exact hfirst
    · have hj' : j.val < q + tail :=
        lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne h)
      have hi' : i.val < p + tail := by omega
      apply hout <;> rw [val_next_of_lt i hi']
      · omega
      · rw [val_next_of_lt j hj']
        omega
  rw [he, hnext]

/-- In a simple drawing, the scheduled splice of an exterior ear
contained in its ring is an improving weighted cut. The old enumeration
starts at the ear and has at least three feet. The new enumeration
replaces the old bank and keeps the complementary boundary in order. -/
theorem weighted_splice_of_contained_ear (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀) (hsimple : IsSimpleGraph N.G)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, C j ≤ N.G) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hdisj : Pairwise fun j k => Disjoint V(C j) V(C k))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hinnerD : P.Δ₀ ⊆ D) (houter : D ⊆ P.Δ) (hn : IsNormal P.Γ D)
    {i : Fin s} (hL : L ⊆ R i) (hRout : R i ⊆ P.Δ)
    (hcR : c ⊆ discBd (R i)) (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    {p q tail : ℕ} (hp : 0 < p) (hq : 0 < q) (hsize : 2 ≤ p + tail)
    (t : Fin (p + tail + 1) → V) (w : Fin (q + tail + 1) → V)
    (ht : Function.Injective t)
    (htV : ∀ j, t j ∈ V(N.G)) (htbd : ∀ j, vertexPt P.Γ (t j) ∈ discBd D)
    (hold : range (t ∘ bankIndex tail) = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ A})
    (hx : vertexPt P.Γ (t 0) = x) (hy : vertexPt P.Γ (t (bankIndex tail (Fin.last p))) = y)
    (hfirst : t 0 = w 0)
    (hout : ∀ (j : Fin (p + tail + 1)) (k : Fin (q + tail + 1)),
      p ≤ j.val → k.val = q + (j.val - p) → t j = w k)
    (haNew : ∀ j : Fin (q + 1), w (bankIndex tail j) ∈ V(graphInDisc P.Γ L))
    (hnew : ∀ j : Fin (q + tail + 1), j.val < q →
      ∃ e, (C i).IsLink e (w j) (w (j + 1)) ∧ graphDrawingEdgeSet P.Γ e ⊆ c)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd (D ∪ L)}
    (hφ : IsClockwiseDiscHomeo (D ∪ L) φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier (D ∪ L)})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd (D ∪ L)) φ)
    (hw : Function.Injective w) (hwRange : range w = Ω.bar) (hclock : Ω.IsClockwiseSeq (List.ofFn w))
    (a : BoundaryArcs V (p + tail)) (ha : a.CoversEdges (coreInDisc S U P D))
    (hat : ∀ j, j ∈ a.slots (t j))
    (hgap : ∀ j, (a.traversers V(coreInDisc S U P D) j).ncard ≤
      d + 2 * ringWeight P C R D s(t j, t (j + 1)))
    (hschedule : ∃ (b : Fin (q + 1) → Fin (p + 1)) (aL : BoundaryArcs V q),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ aL.CoversEdges (graphInDisc P.Γ L) ∧
      (∀ j, j ∈ aL.slots (w (bankIndex tail j))) ∧
      (∀ (j : Fin (p + 1)) k, j ≤ b k → (∀ l < k, b l ≤ j) →
        k ∈ aL.slots (t (bankIndex tail j))) ∧
      (∀ j, (aL.traversers V(graphInDisc P.Γ L) j).ncard ≤ 2) ∧
      aL.traversers V(graphInDisc P.Γ L) (Fin.last q) = ∅) :
    ∃ W : WeightedCut S U P C R d, W.disc = D ∪ L ∧
      toColex (fun j : Fin s => (ringBoundaryPairs P D (R j) (C j)).ncard) <
        toColex (fun j : Fin s => (ringBoundaryPairs P W.disc (R j) (C j)).ncard) := by
  have hnL := normal_of_ear P.Γ H (hR i) hn (normal_of_circuit_boundary P.Γ (hC i) (hR i) (hbd i)) hcR hfeet
  have htCore : range t ⊆ V(coreInDisc S U P D) := by
    rintro v ⟨j, rfl⟩
    rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc]
    exact Or.inr ⟨htV j, fun _ hz => (mem_vertexSet_iff P.Γ (htV j)).mp hz ▸ discBd_subset _ (htbd j)⟩
  have hbank j : vertexPt P.Γ (t j) ∈ A ↔ j.val ≤ p := by
    constructor
    · intro hj
      have h : t j ∈ range (t ∘ bankIndex tail) := hold.symm ▸
        ⟨htV j, fun _ hz => (mem_vertexSet_iff P.Γ (htV j)).mp hz ▸ hj⟩
      obtain ⟨k, hk⟩ := h
      have he := ht hk
      exact congrArg Fin.val he ▸ Nat.le_of_lt_succ k.isLt
    · intro hj
      let k : Fin (p + 1) := ⟨j.val, Nat.lt_succ_of_le hj⟩
      have he : bankIndex tail k = j := Fin.ext rfl
      have ha : t j ∈ {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ A} :=
        hold ▸ ⟨k, congrArg t he⟩
      exact ha.2 ((mem_vertexSet_iff P.Γ (htV j)).mpr rfl)
  have hol := frontier_edge_of_bank_gap P.Γ H.disc₀ H.lineA H.lineB H.union H.inter
    hfeet hsize t ht htV htbd hbank hx hy
  have hu j (hj : j.val < p) : ringWeight P C R D s(t j, t (j + 1)) ≤ i.val :=
    ringWeight_lt_of_old_bank P hC hR hbd hnest H hL (fun _ he hf => (hol j he hf).1 hj)
  have hstay j (hj : p ≤ j.val) :
      ringWeight P C R D s(t j, t (j + 1)) ≤ ringWeight P C R (D ∪ L) s(t j, t (j + 1)) := by
    apply ringWeight_le_of_disjoint_edges P hC H.disc.isCompact.isClosed
    intro e he heF
    refine Set.disjoint_left.mpr fun z hz hzL => ?_
    have hzA : z ∈ A := H.L_inter ▸ ⟨hzL, H.disc₀.isCompact.isClosed.frontier_subset (heF hz)⟩
    exact edgeSet_disjoint_V P.Γ he.edge_mem hz (hfeet (H.inter ▸ ⟨hzA, (hol j he heF).2 hj hz⟩))
  have hnewPair j (hj : j.val < q) :
      s(w j, w (j + 1)) ∈ ringBoundaryPairs P (D ∪ L) (R i) (C i) := by
    obtain ⟨e, he, hc⟩ := hnew j hj
    exact new_bank_pair_mem P (hC i) H (hR i) hL hcR hfeet
      (hsimple.ne_of_isLink (he.mono (hC i))) he hc
  obtain ⟨b, aL, hb, hbLast, hcover, hroot, hport, hload, hzero⟩ := hschedule
  obtain ⟨hDL, hnDL, g, a', ha', ha'root, htrans, htail⟩ :=
    splice_at_exterior_ear hcomp P hinner hinnerD H.disc₀ H.disc hn hnL H.lineA H.ne
      (inter_comm D L ▸ H.L_inter) ((frontier_eq_discBd_plane H.disc₀).symm ▸ H.A_subset)
      (by rw [frontier_eq_discBd_plane H.disc, H.bdL]; exact subset_union_left)
      hfeet hp tail t w hold htCore haNew hout a ha hat b hb hbLast aL hcover hroot hport hload hzero
  let W : WeightedCut S U P C R d :=
    ⟨D ∪ L, hDL, hinnerD.trans subset_union_left, union_subset houter (hL.trans hRout), hnDL,
      Ω, hΩ, φ, hφ, hag, q + tail, w, hw, hwRange, hclock, a', ha', ha'root, by
      intro j
      by_cases hj : j.val < q
      · obtain ⟨hgj, hbound⟩ := htrans j hj
        rw [ringWeight_eq_of_mem P hdisj (hnewPair j hj)]
        have hh := hgap (g j)
        have hlt := hu (g j) hgj
        omega
      · have hj' := Nat.le_of_not_gt hj
        obtain ⟨hg, hbound⟩ := htail j hj'
        have he := matching_tail_pairs t w hfirst hout hj' hg
        rw [← he]
        have hh := hgap (g j)
        have hk := hstay (g j) (by omega)
        omega⟩
  refine ⟨W, rfl, ?_⟩
  obtain ⟨e, he, hec⟩ := hnew 0 hq
  have heG := he.mono (hC i)
  have huv := hsimple.ne_of_isLink heG
  apply exterior_ear_improves_score P C R hC hR hbd hnest H hL hcR hfeet huv he hec
  rintro ⟨u, v, f, _, hf, hlink, hfD, _⟩
  have hfG : N.G.IsLink f (w 0) (w (0 + 1)) := by
    rcases Sym2.eq_iff.mp hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlink.mono (hC i)
    · exact hlink.symm.mono (hC i)
  have hef := hsimple.2 e heG.edge_mem f hfG.edge_mem _ _ heG hfG
  obtain ⟨z, hz⟩ := (graphDrawingEdgeSet_mem P.Γ heG.edge_mem).2.2.1.isConnected.nonempty
  have hzD := H.disc₀.isCompact.isClosed.frontier_subset (hfD (hef ▸ hz))
  exact Set.disjoint_left.mp H.disjoint_open
    ⟨hec hz, fun h => edgeSet_disjoint_V P.Γ heG.edge_mem hz (hfeet h)⟩ hzD

end Paper2.ExtKNTW18Nest
