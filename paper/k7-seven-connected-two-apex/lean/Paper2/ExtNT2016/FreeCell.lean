module

public import Paper2.ExtNT2016.FaceBoundaries
public import Paper2.ExtNT2016.CrossLift
public import Paper2.ExtNT2016.PatchCross

/-! The ownership and cut indices of feet of a free cross in a cell. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {i : Fin 104}

namespace CellPosition

theorem can_own (p : CellPosition S i) (r : Fin 4) :
    cellSlotCanOwn p.slot r ↔ r = p.step ∨ (p.offset ≠ 0 ∧ r = p.step + 1) := by
  have := p.step.isLt
  simp only [cellSlotCanOwn, slot, Fin.ext_iff, Fin.val_add, Fin.val_one]
  split <;> omega

def assignedFinish (p : CellPosition S i) (r : Fin 4) : Bool :=
  if r = p.step then (cellStep i p.step).2 else !(cellStep i p.step).2

theorem assigned_corner (p : CellPosition S i) (r : Fin 4) (hr : cellSlotCanOwn p.slot r) :
    segmentEnd (cellStep i p.step).1 (p.assignedFinish r) = cellCorner i r := by
  rcases (p.can_own r).mp hr with h | ⟨_, h⟩
  · subst r
    simp only [assignedFinish, ite_true, cellCorner, DirectedSegment.start]
    cases (cellStep i p.step).2 <;> rfl
  · have hn : r ≠ p.step := by
      intro he
      have := p.step.isLt
      simp only [he, Fin.ext_iff, Fin.val_add, Fin.val_one] at h
      omega
    rw [assignedFinish, ite_eq_right hn, h, ← cellStep_finish]
    unfold DirectedSegment.finish
    cases (cellStep i p.step).2 <;> rfl

theorem assigned_index (p : CellPosition S i) (r : Fin 4) (hr : cellSlotCanOwn p.slot r) :
    (p.assignedFinish r = false → p.originalIndex < (S.path (cellStep i p.step).1).length) ∧
      (p.assignedFinish r = true → 0 < p.originalIndex) := by
  have hp := p.isLt
  simp only [assignedFinish, originalIndex]
  by_cases he : r = p.step
  · cases (cellStep i p.step).2 <;> simp [he] <;> omega
  · have hpos := Nat.pos_of_ne_zero (((p.can_own r).mp hr).resolve_left he).1
    cases (cellStep i p.step).2 <;> simp [he] <;> omega

end CellPosition

private theorem successive_feet {steps : Fin 4 → Fin 4} (hm : Monotone steps)
    (h₀ : steps 0 ≠ steps 2) (h₁ : steps 1 ≠ steps 3) {j k : Fin 4}
    (hjk : j < k) (he : steps j = steps k) : j + 1 = k := by
  fin_cases j <;> fin_cases k
  all_goals try (first | decide | (exfalso; revert hjk; decide))
  · exact (h₀ he).elim
  · have hm' : steps 2 ≤ steps 3 := hm (by decide)
    have hle : steps 0 ≤ steps 2 := hm (by decide)
    exact (h₀ (le_antisymm hle (he.symm ▸ hm'))).elim
  · exact (h₁ he).elim

private theorem assigned_in_order (p : Fin 4 → CellPosition S i)
    (hm : StrictMono fun j => (p j).index)
    (h₀ : (p 0).step ≠ (p 2).step) (h₁ : (p 1).step ≠ (p 3).step)
    (r : Fin 4) (hr : ∀ j, cellSlotCanOwn (p j).slot (r + j))
    {j k : Fin 4} (hjk : j < k) (he : (p j).step = (p k).step) :
    r + j = (p j).step ∧ r + k = (p k).step + 1 := by
  have hmono : Monotone fun j => (p j).step := by
    intro a b hab
    rcases lt_or_eq_of_le hab with h | rfl
    · exact ((CellPosition.order (hm h)).imp le_of_lt (fun e => e.1.le)).elim id id
    · exact le_rfl
  have hk : j + 1 = k := successive_feet hmono h₀ h₁ hjk he
  have hnext : r + k = (r + j) + 1 := by rw [← hk, add_assoc]
  have hpos (s : Fin 4) : s + 1 ≠ s := by
    intro h
    have := s.isLt
    simp only [Fin.ext_iff, Fin.val_add, Fin.val_one] at h
    omega
  have hpos₂ (s : Fin 4) : s + 1 + 1 ≠ s := by
    intro h
    have := s.isLt
    simp only [Fin.ext_iff, Fin.val_add, Fin.val_one] at h
    omega
  rcases ((p j).can_own _).mp (hr j) with h | ⟨_, h⟩
  · exact ⟨h, hnext.trans (congrArg (· + 1) (h.trans he))⟩
  · rcases ((p k).can_own _).mp (hr k) with h' | ⟨_, h'⟩
    · exact (hpos₂ (p j).step ((congrArg (· + 1) h.symm).trans (hnext.symm.trans (h'.trans he.symm)))).elim
    · exact (hpos ((p j).step + 1) ((congrArg (· + 1) h.symm).trans
        (hnext.symm.trans (h'.trans (congrArg (· + 1) he.symm))))).elim

private theorem assigned_same_edge_order (p : Fin 4 → CellPosition S i)
    (hm : StrictMono fun j => (p j).index)
    (h₀ : (p 0).step ≠ (p 2).step) (h₁ : (p 1).step ≠ (p 3).step)
    (r : Fin 4) (hr : ∀ j, cellSlotCanOwn (p j).slot (r + j))
    {j k : Fin 4} (he : (cellStep i (p j).step).1 = (cellStep i (p k).step).1)
    (hj : (p j).assignedFinish (r + j) = false) (hk : (p k).assignedFinish (r + k) = true) :
    (p j).originalIndex < (p k).originalIndex := by
  have hs := cellStep_edge_injective i he
  rcases lt_trichotomy j k with h | rfl | h
  · obtain ⟨hj', hk'⟩ := assigned_in_order p hm h₀ h₁ r hr h hs
    have hb : (cellStep i (p j).step).2 = false := by simpa [CellPosition.assignedFinish, hj'] using hj
    have hb' : (cellStep i (p k).step).2 = false := hs ▸ hb
    have ho := ((CellPosition.order (hm h)).resolve_left (fun h => h.ne hs)).2
    simpa [CellPosition.originalIndex, hb, hb'] using ho
  · exact (Bool.false_ne_true (hj.symm.trans hk)).elim
  · obtain ⟨hk', _⟩ := assigned_in_order p hm h₀ h₁ r hr h hs.symm
    have hb : (cellStep i (p k).step).2 = true := by simpa [CellPosition.assignedFinish, hk'] using hk
    have hb' : (cellStep i (p j).step).2 = true := hs.symm ▸ hb
    have ho := ((CellPosition.order (hm h)).resolve_left (fun h => h.ne hs.symm)).2
    have hj₀ := (p j).isLt
    simp only [CellPosition.originalIndex, hb, hb', ite_true]
    rw [he] at hj₀ ⊢
    omega

/-- Four ordered feet satisfying the two free-cross conditions have
corner owners and compatible cut indices. -/
theorem exists_free_cell_foot_assignment (p : Fin 4 → CellPosition S i)
    (hm : StrictMono fun j => (p j).index)
    (h₀ : ∀ j, ¬ ((p 0).vertex ∈ (S.path (cellStep i j).1).support ∧
      (p 2).vertex ∈ (S.path (cellStep i j).1).support))
    (h₁ : ∀ j, ¬ ((p 1).vertex ∈ (S.path (cellStep i j).1).support ∧
      (p 3).vertex ∈ (S.path (cellStep i j).1).support))
    (hfree : ∀ j, ¬ (∀ k, (p k).vertex ∈ (S.path (cellStep i j).1).support ∨
      (p k).vertex ∈ (S.path (cellStep i (j + 1)).1).support)) :
    ∃ r : Fin 4, (∀ j, cellSlotCanOwn (p j).slot (r + j)) ∧
      ∀ j k, (cellStep i (p j).step).1 = (cellStep i (p k).step).1 →
        (p j).assignedFinish (r + j) = false → (p k).assignedFinish (r + k) = true →
        (p j).originalIndex < (p k).originalIndex := by
  have hpos (j : Fin 4) : (p j).vertex ∈ (S.path (cellStep i (p j).step).1).support :=
    (S.path _).getVert_mem_support _
  have hne₀ : (p 0).step ≠ (p 2).step := fun he => h₀ _ ⟨hpos 0, he.symm ▸ hpos 2⟩
  have hne₁ : (p 1).step ≠ (p 3).step := fun he => h₁ _ ⟨hpos 1, he.symm ▸ hpos 3⟩
  have ha := CellPosition.slot_order (hm (show (0 : Fin 4) < 1 by decide))
  have hb := CellPosition.slot_order (hm (show (1 : Fin 4) < 2 by decide))
  have hc := CellPosition.slot_order (hm (show (2 : Fin 4) < 3 by decide))
  obtain ⟨r, hR₀, hR₁, hR₂, hR₃⟩ := exists_ordered_cell_assignment _ _ _ _
    ha.1 hb.1 hc.1 ha.2 hb.2 hc.2
    (fun j h => h₀ j ⟨((p 0).on_segment j).mpr h.1, ((p 2).on_segment j).mpr h.2⟩)
    (fun j h => h₁ j ⟨((p 1).on_segment j).mpr h.1, ((p 3).on_segment j).mpr h.2⟩)
    (by
      intro j ⟨h₀', h₁', h₂', h₃'⟩
      apply hfree j
      intro k
      have aux {p : CellPosition S i} :
          (cellSlotOnSegment p.slot j ∨ cellSlotOnSegment p.slot (j + 1)) → _ :=
        Or.imp ((p.on_segment j).mpr) ((p.on_segment (j + 1)).mpr)
      fin_cases k
      · exact aux h₀'
      · exact aux h₁'
      · exact aux h₂'
      · exact aux h₃')
  have hr (k : Fin 4) : cellSlotCanOwn (p k).slot (r + k) := by
    fin_cases k
    · change cellSlotCanOwn (p 0).slot (r + 0)
      rwa [add_zero]
    · exact hR₁
    · exact hR₂
    · exact hR₃
  exact ⟨r, hr, fun j k => assigned_same_edge_order p hm hne₀ hne₁ r hr⟩

private def reversePath (p : OffLadderPath S u v) : OffLadderPath S v u where
  walk := p.walk.reverse
  isPath := p.isPath.reverse
  start_mem := p.end_mem
  end_mem := p.start_mem
  nontrivial := fun h => p.nontrivial (Walk.nil_reverse.mp h)
  internal_off := by
    intro x hx hv hu
    exact p.internal_off x (by simpa using hx) hu hv
  chord_if_short := fun h he => p.chord_if_short (by simpa using h) he.symm

private def orientCross (x : Fin 4 → V) (P : OffLadderPath S (x 0) (x 2))
    (Q : OffLadderPath S (x 1) (x 3)) (j : Fin 4) : OffLadderPath S (x j) (x (j + 2)) :=
  match j with
  | ⟨0, _⟩ => P
  | ⟨1, _⟩ => Q
  | ⟨2, _⟩ => reversePath P
  | ⟨3, _⟩ => reversePath Q

private def leftCorner (s : Fin 2) : Fin 4 := if s = 0 then 0 else 3

private theorem cellCorner_left (i : Fin 104) (s : Fin 2) :
    cellCorner i (leftCorner s) = (s, i) := by
  fin_cases s <;> rfl

private theorem cellCorner_right (i : Fin 104) (s : Fin 2) :
    cellCorner i (leftCorner s + 2) = (1 - s, i + 1) := by
  fin_cases s <;> rfl

private theorem cell_rung_exclusions (i : Fin 104) :
    ∃ E : Finset (Fin 52), E.card ≤ 1 ∧ ∀ j k, (cellStep i j).1 = markedRung k → k ∈ E := by
  classical
  let E := Finset.univ.filter fun j : Fin 52 => markedColumn j = i ∨ markedColumn j = i + 1
  have hE (j : Fin 52) : j ∈ E ↔ markedColumn j = i ∨ markedColumn j = i + 1 := by
    simp [E]
  refine ⟨E, Finset.card_le_one_iff.mpr ?_, ?_⟩
  · intro a b ha hb
    have ha' := (hE a).mp ha
    have hb' := (hE b).mp hb
    have := a.isLt
    have := b.isLt
    have := i.isLt
    simp only [markedColumn, Fin.ext_iff, Fin.val_add, Fin.val_one] at ha' hb' ⊢
    omega
  · intro j k h
    apply (hE k).mpr
    fin_cases j
    · exact LadderEdge.noConfusion h
    · exact Or.inr (LadderEdge.rung.inj h).symm
    · exact LadderEdge.noConfusion h
    · exact Or.inl (LadderEdge.rung.inj h).symm

private theorem support_reversePath {u v : V} (P : OffLadderPath S u v) :
    {x | x ∈ (reversePath P).walk.support} = {x | x ∈ P.walk.support} := by
  ext x
  simp [reversePath]

/-- A free cell cross lifts after at most one prior vane omission,
with the cell's marked rung among the omissions. -/
theorem RetainedVanes.hasK7Minor_of_free_cell_cross {hubs : Fin 2 ↪ V} {kept : Set (Fin 52)}
    (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1)
    (hcell : ∀ j, unmarked kept (cellStep i j).1)
    (p : Fin 4 → CellPosition S i) (hm : StrictMono fun j => (p j).index)
    (P : OffLadderPath S (p 0).vertex (p 2).vertex) (Q : OffLadderPath S (p 1).vertex (p 3).vertex)
    (hP : ∀ x ∈ P.walk.support, x ∉ range hubs) (hQ : ∀ x ∈ Q.walk.support, x ∉ range hubs)
    (hdisj : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (h₀ : ∀ j, ¬ ((p 0).vertex ∈ (S.path (cellStep i j).1).support ∧
      (p 2).vertex ∈ (S.path (cellStep i j).1).support))
    (h₁ : ∀ j, ¬ ((p 1).vertex ∈ (S.path (cellStep i j).1).support ∧
      (p 3).vertex ∈ (S.path (cellStep i j).1).support))
    (hfree : ∀ j, ¬ (∀ k, (p k).vertex ∈ (S.path (cellStep i j).1).support ∨
      (p k).vertex ∈ (S.path (cellStep i (j + 1)).1).support)) : HasK7Minor G := by
  obtain ⟨r, hr, ho⟩ := exists_free_cell_foot_assignment p hm h₀ h₁ hfree
  let k (s : Fin 2) := leftCorner s - r
  let f (a : Fin 2 × Bool) : Fin 4 := if a.2 then k a.1 + 2 else k a.1
  let A (s : Fin 2) := orientCross (fun j => (p j).vertex) P Q (k s)
  have Ah {j : Fin 4} (x : V) (hx : x ∈ (orientCross (fun n => (p n).vertex) P Q j).walk.support) :
      x ∉ range hubs := by
    fin_cases j
    · exact hP x hx
    · exact hQ x hx
    · exact hP x (by simpa [orientCross, reversePath] using hx)
    · exact hQ x (by simpa [orientCross, reversePath] using hx)
  have hpair : Disjoint {z | z ∈ (A 0).walk.support} {z | z ∈ (A 1).walk.support} := by
    fin_cases r
    · change Disjoint {z | z ∈ P.walk.support} {z | z ∈ (reversePath Q).walk.support}
      rwa [support_reversePath]
    · change Disjoint {z | z ∈ (reversePath Q).walk.support} {z | z ∈ (reversePath P).walk.support}
      rw [support_reversePath, support_reversePath]
      exact hdisj.symm
    · change Disjoint {z | z ∈ (reversePath P).walk.support} {z | z ∈ Q.walk.support}
      rwa [support_reversePath]
    · change Disjoint {z | z ∈ Q.walk.support} {z | z ∈ P.walk.support}
      exact hdisj.symm
  have hleft (s : Fin 2) : r + f (s, false) = leftCorner s := by
    dsimp only [f, k]
    simp [add_comm r, sub_add_cancel]
  have hright (s : Fin 2) : r + f (s, true) = leftCorner s + 2 := by
    change r + (k s + 2) = leftCorner s + 2
    rw [← add_assoc]
    exact congrArg (· + 2) (hleft s)
  refine B.hasK7Minor_of_ordered_cell_feet_with_reservations hkept i (fun s => (A s).walk)
    (fun s => (A s).isPath) (fun s => (A s).nontrivial) hpair ?_
    (fun a => (cellStep i (p (f a)).step).1) (fun a => (p (f a)).originalIndex)
    (fun a => (p (f a)).assignedFinish (r + f a))
    (fun a => hcell (p (f a)).step)
    (fun a => ((p (f a)).assigned_index _ (hr (f a))).2)
    (fun a => ((p (f a)).assigned_index _ (hr (f a))).1)
    (fun a b => ho (f a) (f b)) ?_ ?_
  · rintro s z ⟨hz, hu, hv⟩
    exact fun h => h.elim ((A s).internal_off z hz hu hv) (Ah z hz)
  · intro s
    exact ⟨rfl, ((p (f (s, false))).assigned_corner _ (hr _)).trans
      ((congrArg (cellCorner i) (hleft s)).trans (cellCorner_left i s))⟩
  · intro s
    exact ⟨rfl, ((p (f (s, true))).assigned_corner _ (hr _)).trans
      ((congrArg (cellCorner i) (hright s)).trans (cellCorner_right i s))⟩

private theorem exists_retained_vanes_off_cell {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs)
    (i : Fin 104) : ∃ kept : Set (Fin 52), keptᶜ.ncard ≤ 1 ∧
      Nonempty (RetainedVanes S hubs kept) ∧ ∀ j, unmarked kept (cellStep i j).1 := by
  classical
  obtain ⟨excluded, hcount, hEX⟩ := cell_rung_exclusions i
  let kept : Set (Fin 52) := (↑excluded : Set (Fin 52))ᶜ
  have hkept : keptᶜ.ncard ≤ 1 := by
    rw [show keptᶜ = (↑excluded : Set (Fin 52)) from compl_compl _, ncard_coe_finset]
    exact hcount
  let B (j : kept) : VaneBag M j.val := Classical.choice (exists_vaneBag M j.val)
  exact ⟨kept, hkept, ⟨RetainedVanes.ofCast M B⟩, fun j a h => a.property (hEX j a.val h)⟩

/-- A free cross on a quadrilateral of the subdivided ladder gives a
seven-clique minor. The one marked rung of the cell may be discarded. -/
theorem hasK7Minor_of_free_cell_cross {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs) (_hn : ¬ United M)
    (p : Fin 4 → CellPosition S i) (hm : StrictMono fun j => (p j).index)
    (P : OffLadderPath S (p 0).vertex (p 2).vertex) (Q : OffLadderPath S (p 1).vertex (p 3).vertex)
    (hP : ∀ x ∈ P.walk.support, x ∉ range hubs) (hQ : ∀ x ∈ Q.walk.support, x ∉ range hubs)
    (hdisj : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (h₀ : ∀ j, ¬ ((p 0).vertex ∈ (S.path (cellStep i j).1).support ∧
      (p 2).vertex ∈ (S.path (cellStep i j).1).support))
    (h₁ : ∀ j, ¬ ((p 1).vertex ∈ (S.path (cellStep i j).1).support ∧
      (p 3).vertex ∈ (S.path (cellStep i j).1).support))
    (hfree : ∀ j, ¬ (∀ k, (p k).vertex ∈ (S.path (cellStep i j).1).support ∨
      (p k).vertex ∈ (S.path (cellStep i (j + 1)).1).support)) : HasK7Minor G := by
  obtain ⟨_, hcount, ⟨B⟩, hcell⟩ := exists_retained_vanes_off_cell M i
  exact B.hasK7Minor_of_free_cell_cross hcount hcell p hm P Q hP hQ hdisj h₀ h₁ hfree

theorem OffLadderPath.support_transport {u v u' v' : V} (P : OffLadderPath S u v)
    (hu : u = u') (hv : v = v') : (hu ▸ hv ▸ P : OffLadderPath S u' v').walk.support =
      P.walk.support := by
  subst u' v'
  rfl

/-- A free cell cross in boundary-list order uses the retained vanes
after clearing its marked rung. -/
theorem RetainedVanes.hasK7Minor_of_free_boundary_cross {hubs : Fin 2 ↪ V} {kept : Set (Fin 52)}
    (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1)
    (hcell : ∀ j, unmarked kept (cellStep i j).1)
    (q : Fin 4 → Fin ((LadderFace.cell i).boundaryList S).length) (hq : StrictMono q)
    (P : OffLadderPath S (((LadderFace.cell i).boundaryList S).get (q 0))
      (((LadderFace.cell i).boundaryList S).get (q 2)))
    (Q : OffLadderPath S (((LadderFace.cell i).boundaryList S).get (q 1))
      (((LadderFace.cell i).boundaryList S).get (q 3)))
    (hP : ∀ x ∈ P.walk.support, x ∉ range hubs) (hQ : ∀ x ∈ Q.walk.support, x ∉ range hubs)
    (hd : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hsep : ∀ j k : Fin 4, (k = 0 ∨ k = 1) →
      ¬ (((LadderFace.cell i).boundaryList S).get (q k) ∈ (S.path (cellStep i j).1).support ∧
        ((LadderFace.cell i).boundaryList S).get (q (k + 2)) ∈ (S.path (cellStep i j).1).support))
    (hfree : ∀ j, ¬ (∀ k, ((LadderFace.cell i).boundaryList S).get (q k) ∈
      (S.path (cellStep i j).1).support ∨ ((LadderFace.cell i).boundaryList S).get (q k) ∈
      (S.path (cellStep i (j + 1)).1).support)) : HasK7Minor G := by
  classical
  let p (j : Fin 4) : CellPosition S i := Classical.choose (CellPosition.exists_index _ (q j).isLt)
  have hp (j : Fin 4) : (p j).index = (q j).val := Classical.choose_spec (CellPosition.exists_index _ (q j).isLt)
  have hget (j : Fin 4) : (p j).vertex = ((LadderFace.cell i).boundaryList S).get (q j) := by
    have he : (⟨(p j).index, (p j).index_lt⟩ : Fin ((LadderFace.cell i).boundaryList S).length) = q j :=
      Fin.ext (hp j)
    exact ((p j).get_index.symm : (p j).vertex = ((LadderFace.cell i).boundaryList S).get
      ⟨(p j).index, (p j).index_lt⟩).trans (congrArg _ he)
  let P' : OffLadderPath S (p 0).vertex (p 2).vertex := (hget 0).symm ▸ (hget 2).symm ▸ P
  let Q' : OffLadderPath S (p 1).vertex (p 3).vertex := (hget 1).symm ▸ (hget 3).symm ▸ Q
  have hPs : P'.walk.support = P.walk.support := P.support_transport _ _
  have hQs : Q'.walk.support = Q.walk.support := Q.support_transport _ _
  have hm : StrictMono fun j => (p j).index := by
    intro j k hjk
    change (p j).index < (p k).index
    rw [hp, hp]
    exact hq hjk
  apply B.hasK7Minor_of_free_cell_cross hkept hcell p hm P' Q'
  · simpa only [hPs] using hP
  · simpa only [hQs] using hQ
  · simpa only [hPs, hQs] using hd
  · intro j
    simpa only [hget, show (0 : Fin 4) + 2 = 2 by decide] using hsep j 0 (Or.inl rfl)
  · intro j
    simpa only [hget, show (1 : Fin 4) + 2 = 3 by decide] using hsep j 1 (Or.inr rfl)
  · simpa only [hget] using hfree

/-- The free cell-cross conclusion stated using the boundary list that
underlies the face society's cyclic order. -/
theorem hasK7Minor_of_free_boundary_cross {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (_hn : ¬ United M)
    (q : Fin 4 → Fin ((LadderFace.cell i).boundaryList S).length) (hq : StrictMono q)
    (P : OffLadderPath S (((LadderFace.cell i).boundaryList S).get (q 0))
      (((LadderFace.cell i).boundaryList S).get (q 2)))
    (Q : OffLadderPath S (((LadderFace.cell i).boundaryList S).get (q 1))
      (((LadderFace.cell i).boundaryList S).get (q 3)))
    (hP : ∀ x ∈ P.walk.support, x ∉ range hubs) (hQ : ∀ x ∈ Q.walk.support, x ∉ range hubs)
    (hd : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hsep : ∀ j k : Fin 4, (k = 0 ∨ k = 1) →
      ¬ (((LadderFace.cell i).boundaryList S).get (q k) ∈ (S.path (cellStep i j).1).support ∧
        ((LadderFace.cell i).boundaryList S).get (q (k + 2)) ∈ (S.path (cellStep i j).1).support))
    (hfree : ∀ j, ¬ (∀ k, ((LadderFace.cell i).boundaryList S).get (q k) ∈
      (S.path (cellStep i j).1).support ∨ ((LadderFace.cell i).boundaryList S).get (q k) ∈
      (S.path (cellStep i (j + 1)).1).support)) : HasK7Minor G := by
  obtain ⟨_, hcount, ⟨B⟩, hcell⟩ := exists_retained_vanes_off_cell M i
  exact B.hasK7Minor_of_free_boundary_cross hcount hcell q hq P Q hP hQ hd hsep hfree

end Paper2.ExtNT2016
