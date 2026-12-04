module

public import Paper2.HighTangle.WheelForkTemplate
public import Paper2.HighTangle.CycleSplice

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

/-- The old wheel, fork and feet are kept literally on the first forty vertices. -/
def wheelCentreInclusion : Fin 40 ↪ Fin 93 := Fin.castLEEmb (by decide)

/-- The position `2 * i` receives the preceding spoke, and `2 * i + 1`
sends the next spoke. The feet already belong to the wheel template. -/
def wheelRingVertex (j k : Fin 8) : Fin 93 :=
  let i : Fin 4 := ⟨k.val / 2, by omega⟩
  if j = 0 then
    wheelCentreInclusion (wheelForkRimVertex i ⟨4 + k.val % 2, by omega⟩)
  else if j = 1 then
    if k.val % 2 = 0 then wheelCentreInclusion (wheelForkFoot i)
    else ⟨40 + i.val, by omega⟩
  else ⟨44 + 8 * (j.val - 2) + k.val, by omega⟩

def wheelRingIn (j : Fin 8) (i : Fin 4) : Fin 93 :=
  wheelRingVertex j ⟨2 * i.val, by omega⟩

def wheelRingOut (j : Fin 8) (i : Fin 4) : Fin 93 :=
  wheelRingVertex j ⟨2 * i.val + 1, by omega⟩

/-- Each copy meets the common exterior path at this one vertex. -/
def wheelSpine : Fin 93 := 92

def wheelGadgetEdges : List (Fin 93 × Fin 93) :=
  wheelForkEdges.map (Prod.map wheelCentreInclusion wheelCentreInclusion) ++
  ((List.finRange 7).flatMap fun j => (List.finRange 8).map fun k =>
    (wheelRingVertex j.succ k, wheelRingVertex j.succ (k + 1))) ++
  ((List.finRange 6).flatMap fun j => (List.finRange 4).map fun i =>
    (wheelRingOut j.succ.castSucc i, wheelRingIn j.succ.succ i)) ++
  [(wheelRingOut 7 0, wheelSpine)]

/-- The eight rings with the labelled wheel and fork at their inside end. -/
def wheelGadget : SimpleGraph (Fin 93) :=
  SimpleGraph.fromRel fun v w => (v, w) ∈ wheelGadgetEdges

instance : DecidableRel wheelGadget.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel fun v w => (v, w) ∈ wheelGadgetEdges).Adj)

theorem wheelGadget_includes_wheel {v w : Fin 40} (h : wheelForkTemplate.Adj v w) :
    wheelGadget.Adj (wheelCentreInclusion v) (wheelCentreInclusion w) := by
  rw [wheelForkTemplate, SimpleGraph.fromRel_adj] at h
  rw [wheelGadget, SimpleGraph.fromRel_adj]
  refine ⟨wheelCentreInclusion.injective.ne h.1, h.2.imp ?_ ?_⟩ <;>
    intro he <;> exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.2 ⟨_, he, rfl⟩)))

private def wheelNeighborList (v : Fin 93) : List (Fin 93) :=
  wheelGadgetEdges.filterMap fun e =>
    if e.1 = v ∧ e.2 ≠ v then some e.2
    else if e.2 = v ∧ e.1 ≠ v then some e.1
    else none

private theorem wheelNeighborList_mem (v w : Fin 93) :
    w ∈ wheelNeighborList v ↔ wheelGadget.Adj v w := by
  rw [wheelNeighborList, List.mem_filterMap, wheelGadget, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨⟨a, b⟩, he, hv⟩
    change (if a = v ∧ b ≠ v then some b else if b = v ∧ a ≠ v then some a else none) = some w at hv
    split_ifs at hv with h₁ h₂
    · have hb : b = w := Option.some.inj hv
      obtain ⟨rfl, hne⟩ := h₁
      exact ⟨fun h => hne (hb.trans h.symm), Or.inl (hb ▸ he)⟩
    · have ha : a = w := Option.some.inj hv
      obtain ⟨rfl, hne⟩ := h₂
      exact ⟨fun h => hne (ha.trans h.symm), Or.inr (ha ▸ he)⟩
  · rintro ⟨hne, he | he⟩
    · exact ⟨(v, w), he, ite_eq_left (show v = v ∧ w ≠ v from ⟨rfl, hne.symm⟩)⟩
    · have hn : ¬ (w = v ∧ v ≠ v) := fun h => h.2 rfl
      exact ⟨(w, v), he, (ite_eq_right hn).trans (ite_eq_left (show v = v ∧ w ≠ v from ⟨rfl, hne.symm⟩))⟩

private theorem wheelDegree_eq_neighborList (v : Fin 93) :
    degree wheelGadget v = (wheelNeighborList v).toFinset.card := by
  have h : (↑(wheelNeighborList v).toFinset : Set (Fin 93)) = wheelGadget.neighborSet v := by
    ext w
    exact List.mem_toFinset.trans (wheelNeighborList_mem v w)
  rw [degree, ← h, Set.ncard_coe_finset]

set_option maxHeartbeats 1000000 in
theorem wheelGadget_degree (v : Fin 93) :
    degree wheelGadget v ≤ (if v = wheelSpine then 1 else 3) := by
  rw [wheelDegree_eq_neighborList]
  refine (wheelNeighborList v).toFinset_card_le.trans ?_
  fin_cases v <;> decide

set_option maxHeartbeats 1000000 in
theorem wheelGadget_leaf_degree (i : Fin 6) (a : Fin 2) :
    degree wheelGadget (wheelCentreInclusion (wheelForkLeaf i a)) = 1 := by
  rw [wheelDegree_eq_neighborList]
  fin_cases i <;> fin_cases a <;> decide

theorem wheelGadget_ring_adj (j k : Fin 8) :
    wheelGadget.Adj (wheelRingVertex j k) (wheelRingVertex j (k + 1)) := by
  fin_cases j <;> fin_cases k <;> decide

theorem wheelGadget_spoke_adj (j : Fin 7) (i : Fin 4) :
    wheelGadget.Adj (wheelRingOut j.castSucc i) (wheelRingIn j.succ i) := by
  fin_cases j <;> fin_cases i <;> decide

/-- The ring starts with its first inward attachment, followed by its
first outward attachment, and proceeds in that alternating order. -/
def wheelGadgetRing (j : Fin 8) : wheelGadget.Walk (wheelRingVertex j 0) (wheelRingVertex j 0) :=
  .cons (wheelGadget_ring_adj j 0) (.cons (wheelGadget_ring_adj j 1)
    (.cons (wheelGadget_ring_adj j 2) (.cons (wheelGadget_ring_adj j 3)
    (.cons (wheelGadget_ring_adj j 4) (.cons (wheelGadget_ring_adj j 5)
    (.cons (wheelGadget_ring_adj j 6) (.cons (wheelGadget_ring_adj j 7) .nil)))))))

theorem wheelGadgetRing_isCycle (j : Fin 8) : (wheelGadgetRing j).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def]
    fin_cases j <;> decide
  · intro h
    have he := congrArg Walk.length h
    change 8 = 0 at he
    omega
  · fin_cases j <;> decide

/-- A vertex belongs to the layer of its ring, or to layer zero for the
inner wheel and fork. The spine is in layer eight. -/
def wheelLayer (v : Fin 93) : ℕ :=
  if v.val < 28 then if v.val % 7 = 6 then 1 else 0
  else if v.val < 40 then 0
  else if v.val < 44 then 1
  else if v.val < 92 then 2 + (v.val - 44) / 8
  else 8

theorem wheelRing_layer (j k : Fin 8) : wheelLayer (wheelRingVertex j k) = j.val := by
  fin_cases j <;> fin_cases k <;> decide

theorem wheelGadgetRing_vertices (j : Fin 8) (hj : j ≠ 0) :
    walkVertices (wheelGadgetRing j) = {v | wheelLayer v = j.val} := by
  ext v
  change v ∈ (wheelGadgetRing j).support ↔ _
  revert v
  fin_cases j
  · exact (hj rfl).elim
  all_goals decide

theorem wheelGadget_leaf_inner (i : Fin 6) (a : Fin 2) :
    wheelLayer (wheelCentreInclusion (wheelForkLeaf i a)) = 0 := by
  fin_cases i <;> fin_cases a <;> decide

theorem wheelCentre_foot_layer (i : Fin 4) :
    wheelRingIn 1 i = wheelCentreInclusion (wheelForkFoot i) := by
  fin_cases i <;> decide

end Paper2.HighTangle
