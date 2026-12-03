module

public import Paper2.CycleArcIntervals
public import Paper2.RuralStrip

/-! Cutting a cyclic rim at prescribed positions and retaining the intervening arcs. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {u v : V}

theorem walkInterval_length (c : G.Walk u v) {a b : ℕ} (h : a ≤ b) (hb : b ≤ c.length) :
    (walkInterval c a b h).length = b - a := by
  rw [walkInterval, Walk.length_copy, Walk.take_length, Walk.drop_length, Nat.min_eq_left
    (Nat.sub_le_sub_right hb _)]

theorem walkInterval_append (c : G.Walk u v) {a b d : ℕ} (ab : a ≤ b) (bd : b ≤ d) :
    (walkInterval c a b ab).append (walkInterval c b d bd) =
      walkInterval c a d (ab.trans bd) := by
  apply Walk.ext_support
  have h := congrArg (fun p => p.support) (Walk.take_add_eq (c.drop a) (b - a) (d - b))
  simp only [Walk.support_copy] at h
  rw [show b - a + (d - b) = d - a by omega] at h
  rw [Walk.drop_drop] at h
  simp only [Walk.support_append, Walk.support_take, Walk.support_copy] at h ⊢
  rw [show a + (b - a) = b by omega] at h
  simp only [walkInterval, Walk.support_copy, Walk.support_take]
  exact h.symm

theorem walkInterval_le (c : G.Walk u v) {a b : ℕ} (h : a ≤ b) :
    walkVertices (walkInterval c a b h) ⊆ walkVertices c := by
  intro x hx
  obtain ⟨j, _, _, rfl⟩ := walkInterval_support c a b h hx
  exact c.getVert_mem_support j

theorem walkInterval_mem_dropLast (c : G.Walk u v) {a b j : ℕ}
    (h : a ≤ b) (hb : b ≤ c.length) (ha : a ≤ j) (hj : j < b) :
    c.getVert j ∈ walkVertices (walkInterval c a b h).dropLast := by
  let p := walkInterval c a b h
  have he : p.getVert (j - a) = c.getVert j := by
    dsimp only [p, walkInterval]
    rw [Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert,
      Nat.min_eq_right (Nat.sub_le_sub_right hj.le _), Nat.add_sub_of_le ha]
  have hLen := walkInterval_length c h hb
  change p.length = b - a at hLen
  change c.getVert j ∈ (p.take (p.length - 1)).support
  have h := (p.take (p.length - 1)).getVert_mem_support (j - a)
  rw [Walk.take_getVert, Nat.min_eq_right (by omega), he] at h
  exact h

/-- The complementary arc travels from the second cut back around to the first. -/
def cycleWrap (c : G.Walk u u) (a b : ℕ) :
    G.Walk (c.getVert b) (c.getVert a) :=
  (c.drop b).append (c.take a)

theorem cycleWrap_length (c : G.Walk u u) (a b : ℕ) :
    (cycleWrap c a b).length = c.length - b + min a c.length := by
  simp [cycleWrap]

theorem walkInterval_append_cycleWrap (c : G.Walk u u) {a b d : ℕ} (bd : b ≤ d) :
    (walkInterval c b d bd).append (cycleWrap c a d) = cycleWrap c a b := by
  rw [cycleWrap, Walk.append_assoc]
  have h : (walkInterval c b d bd).append (c.drop d) = c.drop b := by
    apply Walk.ext_support
    have hs := congrArg (fun p => p.support) (Walk.append_take_drop_eq (c.drop b) (d - b))
    rw [Walk.support_append, Walk.drop_drop, Walk.support_copy] at hs
    rw [show b + (d - b) = d by omega] at hs
    simpa only [walkInterval, Walk.support_append, Walk.support_copy] using hs
  rw [h]
  rfl

theorem cycleWrap_contains (c : G.Walk u u) {a b j : ℕ} (hj : b ≤ j) :
    c.getVert j ∈ walkVertices (cycleWrap c a b) := by
  have hm := (c.drop b).getVert_mem_support (j - b)
  rw [Walk.drop_getVert, Nat.add_sub_of_le hj] at hm
  exact Walk.support_subset_support_append_left _ _ hm

theorem Walk.mem_dropLast_of_mem_ne_end {p : G.Walk u v} {x : V}
    (hx : x ∈ walkVertices p) (hne : x ≠ v) : x ∈ walkVertices p.dropLast := by
  have hn : ¬ p.Nil := by
    intro h
    cases h
    exact hne (by simpa [walkVertices] using hx)
  change x ∈ p.dropLast.support
  rw [p.support_dropLast hn]
  have hx' : x ∈ p.support := hx
  rwa [← p.dropLast_support_concat, List.mem_append, List.mem_singleton, or_iff_left hne] at hx'

theorem take_append_walkInterval (c : G.Walk u v) {a b : ℕ} (ab : a ≤ b) :
    (c.take a).append (walkInterval c a b ab) = c.take b := by
  apply Walk.ext_support
  have h := congrArg (fun p => p.support) (Walk.take_add_eq c a (b - a))
  simp only [Walk.support_append, Walk.support_copy] at h
  rw [show a + (b - a) = b by omega] at h
  simpa only [walkInterval, Walk.support_append, Walk.support_copy] using h.symm

theorem cycle_wrap_cover {c : G.Walk u u} {a b : ℕ} (ab : a ≤ b) :
    walkVertices ((walkInterval c a b ab).append (cycleWrap c a b)) = walkVertices c := by
  have split := take_append_walkInterval c ab
  ext x
  change x ∈ ((walkInterval c a b ab).append ((c.drop b).append (c.take a))).support ↔ x ∈ c.support
  conv_rhs =>
    rw [← c.append_take_drop_eq b, ← split, ← Walk.append_assoc]
  simp only [Walk.mem_support_append_iff]
  tauto

theorem cycle_wrap_edges {c : G.Walk u u} {a b : ℕ} (ab : a ≤ b) :
    ((walkInterval c a b ab).append (cycleWrap c a b)).edgeSet = c.edgeSet := by
  have split := take_append_walkInterval c ab
  conv_rhs =>
    rw [← c.append_take_drop_eq b, ← split, ← Walk.append_assoc]
  change ((walkInterval c a b ab).append ((c.drop b).append (c.take a))).edgeSet = _
  simp only [Walk.edgeSet_append]
  ext e
  simp only [mem_union]
  tauto

theorem cycle_wrap_isCycle {c : G.Walk u u} (hc : c.IsCycle) {a b : ℕ} (ab : a ≤ b) :
    ((walkInterval c a b ab).append (cycleWrap c a b)).IsCycle := by
  have split := take_append_walkInterval c ab
  have h : ((c.take a).append ((walkInterval c a b ab).append (c.drop b))).IsCycle := by
    rw [Walk.append_assoc, split, Walk.append_take_drop_eq]
    exact hc
  change ((walkInterval c a b ab).append ((c.drop b).append (c.take a))).IsCycle
  rw [Walk.append_assoc]
  rw [Walk.isCycle_def, Walk.isTrail_append, Walk.tail_support_append] at h ⊢
  exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩,
    fun hn => h.2.1 (Walk.eq_nil_iff_nil.mpr (Walk.nil_append_iff.mpr
      ((Walk.nil_append_iff.mp (Walk.eq_nil_iff_nil.mp hn)).symm))),
    List.perm_append_comm.nodup_iff.mp h.2.2⟩

end Paper2
