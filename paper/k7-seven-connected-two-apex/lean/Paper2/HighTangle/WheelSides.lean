module

public import Paper2.HighTangle.WheelCopies

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

/- The two directed spanning trees certify connectivity after taking any
initial or final interval of layers. Their parents never leave that interval. -/
private def inwardParent : Fin 93 → Fin 93 :=
  ![28, 0, 0, 1, 1, 4, 5, 29, 7, 7, 8, 5, 11, 12, 30, 14, 14, 15, 15, 25, 19, 31, 21,
    21, 22, 22, 4, 26, 28, 30, 31, 28, 28, 32, 32, 33, 33, 36, 37, 37, 6, 20, 27, 6, 40, 44,
    41, 48, 42, 50, 43, 44, 45, 52, 47, 56, 49, 58, 51, 52, 53, 60, 55, 64, 57, 66, 59, 60, 61,
    68, 63, 72, 65, 74, 67, 68, 69, 76, 71, 80, 73, 82, 75, 76, 77, 84, 79, 88, 81, 90, 83, 84,
    85]
private def inwardDepth : Fin 93 → ℕ :=
  ![1, 2, 2, 3, 3, 4, 5, 4, 5, 5, 6, 5, 6, 7, 3, 4, 4, 5, 5, 5, 6, 2, 3,
    3, 4, 4, 4, 5, 0, 3, 2, 1, 1, 2, 2, 3, 3, 4, 5, 5, 6, 7, 6, 6, 7, 8,
    8, 8, 7, 8, 7, 8, 9, 10, 9, 10, 9, 10, 9, 10, 11, 12, 11, 12, 11, 12, 11, 12, 13,
    14, 13, 14, 13, 14, 13, 14, 15, 16, 15, 16, 15, 16, 15, 16, 17, 18, 17, 18, 17, 18, 17, 18,
    19]
private def outwardParent : Fin 93 → Fin 93 :=
  ![1, 4, 0, 1, 5, 6, 40, 8, 11, 7, 8, 5, 13, 40, 15, 18, 14, 15, 12, 20, 41, 22, 25,
    21, 22, 19, 27, 42, 0, 7, 14, 21, 28, 32, 32, 33, 29, 36, 37, 37, 44, 46, 48, 50, 45, 52,
    45, 54, 47, 56, 49, 58, 53, 60, 53, 62, 55, 64, 57, 66, 61, 68, 61, 70, 63, 72, 65, 74, 69,
    76, 69, 78, 71, 80, 73, 82, 77, 84, 77, 86, 79, 88, 83, 90, 85, 92, 85, 86, 87, 90, 91, 84,
    92]
private def outwardDepth : Fin 93 → ℕ :=
  ![18, 17, 19, 18, 16, 15, 14, 18, 17, 19, 18, 16, 15, 14, 18, 17, 19, 18, 16, 15, 14, 18, 17,
    19, 18, 16, 15, 14, 19, 19, 19, 19, 20, 21, 21, 22, 20, 21, 22, 22, 13, 13, 13, 13, 12, 11,
    12, 11, 12, 11, 12, 11, 10, 9, 10, 9, 10, 9, 10, 9, 8, 7, 8, 7, 8, 7, 8, 7, 6,
    5, 6, 5, 6, 5, 6, 7, 4, 3, 4, 3, 4, 5, 6, 5, 2, 1, 2, 3, 4, 5, 4, 3,
    0]

private theorem inward_step (v : Fin 93) (hne : v ≠ 28) :
    wheelGadget.Adj (inwardParent v) v ∧ inwardDepth (inwardParent v) < inwardDepth v ∧
      wheelLayer (inwardParent v) ≤ wheelLayer v := by
  revert hne
  fin_cases v <;> decide

private theorem outward_step (v : Fin 93) (hne : v ≠ wheelSpine) :
    wheelGadget.Adj (outwardParent v) v ∧ outwardDepth (outwardParent v) < outwardDepth v ∧
      wheelLayer v ≤ wheelLayer (outwardParent v) := by
  revert hne
  fin_cases v <;> decide

private theorem reachable_by_decreasing_rank (U : Set (Fin 93)) (root : U)
    (parent : Fin 93 → Fin 93) (rank : Fin 93 → ℕ)
    (step : ∀ v : U, v.val ≠ root.val →
      parent v.val ∈ U ∧ wheelGadget.Adj (parent v.val) v.val ∧ rank (parent v.val) < rank v.val) :
    ∀ v : U, (wheelGadget.induce U).Reachable root v := by
  have h : ∀ n : ℕ, ∀ v : U, rank v.val = n → (wheelGadget.induce U).Reachable root v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases he : v.val = root.val
      · exact (Subtype.ext he.symm : root = v) ▸ Reachable.rfl
      · obtain ⟨hm, ha, hd⟩ := step v he
        let next : U := ⟨parent v.val, hm⟩
        exact (ih _ (hv ▸ hd) next rfl).trans
          (show (wheelGadget.induce U).Adj next v from ha).reachable
  exact fun v => h _ v rfl

theorem wheelGadget_inside_connected {j : ℕ} (hj : 0 < j) :
    (wheelGadget.induce {v | wheelLayer v < j}).Connected := by
  let U : Set (Fin 93) := {v | wheelLayer v < j}
  let root : U := ⟨28, hj⟩
  refine (connected_iff_exists_forall_reachable _).2 ⟨root, ?_⟩
  apply reachable_by_decreasing_rank U root inwardParent inwardDepth
  intro v hv
  obtain ⟨he, hd, hl⟩ := inward_step v.val hv
  exact ⟨hl.trans_lt v.2, he, hd⟩

theorem wheelGadget_reaches_spine {j : ℕ} (hj : j < 8) (v : {v | j < wheelLayer v}) :
    (wheelGadget.induce {v | j < wheelLayer v}).Reachable v ⟨wheelSpine, hj⟩ := by
  let U : Set (Fin 93) := {v | j < wheelLayer v}
  let root : U := ⟨wheelSpine, hj⟩
  apply Reachable.symm
  apply reachable_by_decreasing_rank U root outwardParent outwardDepth _ v
  intro x hx
  obtain ⟨he, hd, hl⟩ := outward_step x.val hx
  exact ⟨x.2.trans_le hl, he, hd⟩

theorem wheelGadget_reaches_spine_all (v : Fin 93) : wheelGadget.Reachable v wheelSpine := by
  let root : (univ : Set (Fin 93)) := ⟨wheelSpine, mem_univ _⟩
  have h := reachable_by_decreasing_rank univ root outwardParent outwardDepth (fun x hx => by
    obtain ⟨he, hd, _⟩ := outward_step x.val hx
    exact ⟨mem_univ _, he, hd⟩) ⟨v, mem_univ _⟩
  exact h.symm.map (Embedding.induce _).toHom

def wheelInside {p : ℕ} (i : Fin p) (j : Fin 8) : Set (Fin p × Fin 93) :=
  {v | v.1 = i ∧ wheelLayer v.2 < j.val}

def wheelOutside {p : ℕ} (i : Fin p) (j : Fin 8) : Set (Fin p × Fin 93) :=
  {v | v.1 ≠ i ∨ j.val < wheelLayer v.2}

theorem wheelInside_connected {p : ℕ} (i : Fin p) (j : Fin 8) (hj : 0 < j.val) :
    ((wheelCopies p).induce (wheelInside i j)).Connected := by
  let U : Set (Fin 93) := {v | wheelLayer v < j.val}
  let f : wheelGadget.induce U →g (wheelCopies p).induce (wheelInside i j) :=
    ⟨fun v => ⟨(i, v.val), rfl, v.2⟩, fun h => Or.inl ⟨rfl, h⟩⟩
  apply (wheelGadget_inside_connected hj).map f
  rintro ⟨⟨k, v⟩, h, hv⟩
  exact ⟨⟨v, hv⟩, Subtype.ext (Prod.ext h.symm rfl)⟩

theorem wheelOutside_connected {p : ℕ} (i : Fin p) (j : Fin 8) :
    ((wheelCopies p).induce (wheelOutside i j)).Connected := by
  let U := wheelOutside i j
  let port (k : Fin p) : U := ⟨(k, wheelSpine), Or.inr j.isLt⟩
  let spine : pathGraph p →g (wheelCopies p).induce U :=
    ⟨port, fun h => Or.inr ⟨rfl, rfl, h⟩⟩
  refine (connected_iff_exists_forall_reachable _).2 ⟨port i, ?_⟩
  rintro ⟨⟨k, v⟩, hv⟩
  refine ((preconnected_pathGraph p i k).map spine).trans ?_
  rcases hv with hne | hv
  · let f : wheelGadget →g (wheelCopies p).induce U :=
      ⟨fun w => ⟨(k, w), Or.inl hne⟩, fun h => Or.inl ⟨rfl, h⟩⟩
    exact (wheelGadget_reaches_spine_all v).symm.map f
  · let Y : Set (Fin 93) := {w | j.val < wheelLayer w}
    let f : wheelGadget.induce Y →g (wheelCopies p).induce U :=
      ⟨fun w => ⟨(k, w.val), Or.inr w.2⟩, fun h => Or.inl ⟨rfl, h⟩⟩
    exact (wheelGadget_reaches_spine j.isLt ⟨v, hv⟩).symm.map f

def wheelMiddle (j : Fin 6) : Fin 8 := j.succ.castSucc
def wheelBelow (j : Fin 6) : Fin 8 := (Fin.castLE (by decide : 6 ≤ 7) j).castSucc
def wheelAbove (j : Fin 6) : Fin 8 := j.succ.succ

def wheelInDetour (j : Fin 6) :
    wheelGadget.Walk (wheelRingVertex (wheelMiddle j) 0) (wheelRingVertex (wheelMiddle j) 2) :=
  .cons (wheelGadget_spoke_adj (Fin.castLE (by decide : 6 ≤ 7) j) 0).symm
    (.cons (wheelGadget_ring_adj (wheelBelow j) 1) (.cons (wheelGadget_ring_adj (wheelBelow j) 2)
      (.cons (wheelGadget_spoke_adj (Fin.castLE (by decide : 6 ≤ 7) j) 1) .nil)))

def wheelOutDetour (j : Fin 6) :
    wheelGadget.Walk (wheelRingVertex (wheelMiddle j) 1) (wheelRingVertex (wheelMiddle j) 3) :=
  .cons (wheelGadget_spoke_adj j.succ 0)
    (.cons (wheelGadget_ring_adj (wheelAbove j) 0) (.cons (wheelGadget_ring_adj (wheelAbove j) 1)
      (.cons (wheelGadget_spoke_adj j.succ 1).symm .nil)))

theorem wheelInDetour_path (j : Fin 6) : (wheelInDetour j).IsPath := by
  rw [Walk.isPath_def]
  fin_cases j <;> decide

theorem wheelOutDetour_path (j : Fin 6) : (wheelOutDetour j).IsPath := by
  rw [Walk.isPath_def]
  fin_cases j <;> decide

theorem wheelInDetour_inside (j : Fin 6) :
    walkInterior (wheelInDetour j) ⊆ {v | wheelLayer v < (wheelMiddle j).val} := by
  change ∀ v : Fin 93, (v ∈ (wheelInDetour j).support ∧
    ¬ (v = wheelRingVertex (wheelMiddle j) 0 ∨ v = wheelRingVertex (wheelMiddle j) 2)) →
    wheelLayer v < (wheelMiddle j).val
  fin_cases j <;> decide

theorem wheelOutDetour_outside (j : Fin 6) :
    walkInterior (wheelOutDetour j) ⊆ {v | (wheelMiddle j).val < wheelLayer v} := by
  change ∀ v : Fin 93, (v ∈ (wheelOutDetour j).support ∧
    ¬ (v = wheelRingVertex (wheelMiddle j) 1 ∨ v = wheelRingVertex (wheelMiddle j) 3)) →
    (wheelMiddle j).val < wheelLayer v
  fin_cases j <;> decide

theorem wheelDetours_disjoint (j : Fin 6) :
    Disjoint (walkVertices (wheelInDetour j)) (walkVertices (wheelOutDetour j)) := by
  refine Set.disjoint_left.2 ?_
  change ∀ v : Fin 93, v ∈ (wheelInDetour j).support → v ∈ (wheelOutDetour j).support → False
  fin_cases j <;> decide

theorem wheelDetours_ends_nonadjacent (j : Fin 6) :
    ¬ wheelGadget.Adj (wheelRingVertex (wheelMiddle j) 0) (wheelRingVertex (wheelMiddle j) 2) ∧
    ¬ wheelGadget.Adj (wheelRingVertex (wheelMiddle j) 1) (wheelRingVertex (wheelMiddle j) 3) := by
  fin_cases j <;> decide

end Paper2.HighTangle
