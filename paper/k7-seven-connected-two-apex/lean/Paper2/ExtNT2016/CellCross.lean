module

public import Paper2.ExtNT2016.PinwheelMinor
public import Paper2.MobiusPinwheel

/-! Opposite joins across a rectangular face close the complementary
ladder strip with a twist. The strip has room to select six consecutive
retained vanes and to contract both unused rail intervals. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {kept : Set (Fin 52)}

/-- Number the columns starting at the even end of the selected cell,
moving away from the cell. The other end is column 103. -/
def cellColumn (c k : Fin 104) : Fin 104 :=
  if c.val % 2 = 0 then c - k else (c + 1) + k

@[simp] theorem cellColumn_zero (c : Fin 104) :
    cellColumn c 0 = if c.val % 2 = 0 then c else c + 1 := by
  simp only [cellColumn]
  split <;> simp

@[simp] theorem cellColumn_last (c : Fin 104) :
    cellColumn c 103 = if c.val % 2 = 0 then c + 1 else c := by
  simp only [cellColumn]
  split
  · rw [sub_eq_add_neg, show -(103 : Fin 104) = 1 by decide]
  · rw [add_assoc, show (1 : Fin 104) + 103 = 0 by decide, add_zero]

private theorem cellColumn_injective (c : Fin 104) : Function.Injective (cellColumn c) := by
  intro a b h
  unfold cellColumn at h
  split at h
  · exact sub_right_inj.mp h
  · exact add_left_cancel h

private theorem cellColumn_parity (c k : Fin 104) :
    (cellColumn c k).val % 2 = k.val % 2 := by
  unfold cellColumn
  split
  · rw [Fin.val_sub]
    have := k.isLt
    omega
  · simp only [Fin.val_add, Fin.val_one]
    omega

private theorem cellColumn_step (c k : Fin 104) :
    cellColumn c (k + 1) = cellColumn c k + 1 ∨
      cellColumn c (k + 1) + 1 = cellColumn c k := by
  unfold cellColumn
  split
  · exact Or.inr (by rw [← sub_sub, sub_add_cancel])
  · exact Or.inl (by simp only [add_assoc])

private abbrev rail (kept : Set (Fin 52)) (s : Fin 2) (j : Fin 104) :
    PinwheelVertex kept := .inl (s, j)

private abbrev vane (j : kept) : PinwheelVertex kept := .inr (.inl j)

private abbrev hub (kept : Set (Fin 52)) (a : Fin 2) : PinwheelVertex kept :=
  .inr (.inr a)

private theorem rim_adj (kept : Set (Fin 52)) (s : Fin 2) (i : Fin 104) :
    (pinwheel kept).Adj (rail kept s i) (rail kept s (i + 1)) :=
  ⟨fun h => LadderEdge.ends_ne (.rim s i) (Sum.inl.inj h),
    Or.inl ⟨.rim s i, fun _ h => LadderEdge.noConfusion h, rfl, rfl⟩⟩

private theorem column_step_adj (kept : Set (Fin 52)) (c : Fin 104) (s : Fin 2)
    (i : Fin 104) :
    (pinwheel kept).Adj (rail kept s (cellColumn c i)) (rail kept s (cellColumn c (i + 1))) := by
  rcases cellColumn_step c i with h | h
  · rw [h]
    exact rim_adj kept s _
  · simpa only [h] using (rim_adj kept s (cellColumn c (i + 1))).symm

private theorem even_rung_adj (kept : Set (Fin 52)) (i : Fin 104) (he : i.val % 2 = 0) :
    (pinwheel kept).Adj (rail kept 0 i) (rail kept 1 i) := by
  refine ⟨by simp, Or.inl ⟨.rung i, ?_, rfl, rfl⟩⟩
  intro j h
  have hv := congrArg Fin.val (OrdinaryPinwheel.LadderEdge.rung.inj h)
  change i.val = 2 * j.val.val + 1 at hv
  omega

def markedColumn (a : Fin 52) : Fin 104 :=
  ⟨2 * a.val + 1, by omega⟩

private theorem vane_adj (s : Fin 2) (a : kept) :
    (pinwheel kept).Adj (rail kept s (markedColumn a.val)) (vane a) := by
  refine ⟨by simp, Or.inl ?_⟩
  fin_cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem hub_adj (a : kept) (s : Fin 2) :
    (pinwheel kept).Adj (vane a) (hub kept s) :=
  ⟨by simp, Or.inl trivial⟩

/-- One side of a crossed cell either uses an edge or passes through a
marked vertex of that cell. The assignment of an intermediate vertex
records the rail branch set into which it is contracted. -/
structure CrossedCell (kept : Set (Fin 52)) (J : SimpleGraph (PinwheelVertex kept))
    (c : Fin 104) where
  via : Fin 2 → Option kept
  location : ∀ s a, via s = some a →
    markedColumn a.val = cellColumn c 0 ∨ markedColumn a.val = cellColumn c 103
  disjoint : ∀ ⦃s t⦄, s ≠ t → ∀ a, via s = some a → via t ≠ some a
  join : ∀ s : Fin 2, match via s with
    | none => J.Adj (.inl (s, cellColumn c 103)) (.inl (1 - s, cellColumn c 0))
    | some a => J.Adj (.inl (s, cellColumn c 103)) (.inr (.inl a)) ∧
      J.Adj (.inr (.inl a)) (.inl (1 - s, cellColumn c 0))

private def CrossedCell.ofOrientedDiagonals {c : Fin 104}
    {J : SimpleGraph (PinwheelVertex kept)}
    (h : ∀ s : Fin 2, J.Adj (rail kept s (cellColumn c 103)) (rail kept (1 - s) (cellColumn c 0))) :
    CrossedCell kept J c where
  via := fun _ => none
  location := by simp
  disjoint := by simp
  join := h

/-- In particular, the two diagonals between the original branch vertices
give a crossed cell, regardless of which marked rung was kept. -/
@[no_expose] def CrossedCell.ofDiagonals (c : Fin 104) {J : SimpleGraph (PinwheelVertex kept)}
    (h : ∀ s : Fin 2, J.Adj (Sum.inl (s, c)) (Sum.inl (1 - s, c + 1))) :
    CrossedCell kept J c :=
  CrossedCell.ofOrientedDiagonals (by
    intro s
    rw [cellColumn_zero, cellColumn_last]
    by_cases he : c.val % 2 = 0
    · rw [ite_eq_left he, ite_eq_left he]
      have hs : 1 - (1 - s) = s := by fin_cases s <;> decide
      simpa only [hs] using (h (1 - s)).symm
    · rw [ite_eq_right he, ite_eq_right he]
      exact h s)

private theorem cell_side_other (s t : Fin 2) (hne : s ≠ t) : 1 - s = t := by
  fin_cases s <;> fin_cases t <;> simp_all

private noncomputable def CrossedCell.ofSingleVane {J : SimpleGraph (PinwheelVertex kept)}
    {c : Fin 104} (hJ : pinwheel kept ≤ J) (s : Fin 2) (q : kept)
    (hq : markedColumn q.val = cellColumn c 103)
    (hv : J.Adj (vane q) (rail kept (1 - s) (cellColumn c 0)))
    (hd : J.Adj (rail kept (1 - s) (cellColumn c 103)) (rail kept s (cellColumn c 0))) :
    CrossedCell kept J c where
  via := fun t => if t = s then some q else none
  location := by
    intro t r ht
    split at ht
    · exact Or.inr ((Option.some.inj ht) ▸ hq)
    · cases ht
  disjoint := by
    intro t u hne r ht hu
    split at ht
    · rename_i hs
      have h' : u ≠ s := fun hu => hne (hs.trans hu.symm)
      simp [h'] at hu
    · cases ht
  join := by
    intro t
    by_cases ht : t = s
    · subst t
      have ha := vane_adj s q
      rw [hq] at ha
      simpa using And.intro (hJ ha) hv
    · have he : 1 - s = t := cell_side_other s t (fun h => ht h.symm)
      have he' : 1 - t = s := cell_side_other t s ht
      have hd' : J.Adj (rail kept t (cellColumn c 103)) (rail kept s (cellColumn c 0)) := he ▸ hd
      simpa only [ite_eq_right ht, he'] using hd'

/-- Cyclic order of the five vertices on a cell with a retained vane.
The marked rung is the last column in the complementary strip order. -/
def markedCellFoot (c : Fin 104) (q : kept) : Fin 5 → PinwheelVertex kept :=
  ![.inl (0, cellColumn c 103), .inl (0, cellColumn c 0),
    .inl (1, cellColumn c 0), .inl (1, cellColumn c 103), .inr (.inl q)]

/-- Whether two pinwheel vertices are the ends of an original edge of the
circular ladder, before any rung is subdivided. -/
def ladderEdgeBetween (x y : PinwheelVertex kept) : Prop :=
  ∃ e : LadderEdge, (x = .inl e.start ∧ y = .inl e.finish) ∨
    (y = .inl e.start ∧ x = .inl e.finish)

private theorem marked_cell_cross_order {i j k l : Fin 5}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    (i, j, k, l) = (0, 1, 2, 3) ∨ (i, j, k, l) = (0, 1, 2, 4) ∨
      (i, j, k, l) = (0, 1, 3, 4) ∨ (i, j, k, l) = (0, 2, 3, 4) ∨ (i, j, k, l) = (1, 2, 3, 4) := by
  change i.val < j.val at hij
  change j.val < k.val at hjk
  change k.val < l.val at hkl
  simp only [Prod.mk.injEq, Fin.ext_iff]
  have := l.isLt
  omega

/-- The five possible ordered selections of four feet on the marked
cell give either opposite joins or a chord which is an original rung.
The latter cannot occur in the extension outcome of Norin–Thomas (9.9). -/
theorem crossedCell_of_markedFace {J : SimpleGraph (PinwheelVertex kept)} {c : Fin 104}
    (hJ : pinwheel kept ≤ J) (q : kept) (hq : markedColumn q.val = cellColumn c 103)
    {i j k l : Fin 5} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (h₁ : J.Adj (markedCellFoot c q i) (markedCellFoot c q k))
    (h₂ : J.Adj (markedCellFoot c q j) (markedCellFoot c q l))
    (hn : ¬ ladderEdgeBetween (markedCellFoot c q i) (markedCellFoot c q k)) :
    Nonempty (CrossedCell kept J c) := by
  have h := marked_cell_cross_order hij hjk hkl
  -- The index set has five tuples, but the branch-set construction below
  -- uses either the two corner diagonals or a single assigned vane.
  have blocked : ladderEdgeBetween (markedCellFoot c q 0) (markedCellFoot c q 3) :=
    ⟨.rung (cellColumn c 103), Or.inl ⟨rfl, rfl⟩⟩
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨CrossedCell.ofOrientedDiagonals ?_⟩
    intro s
    fin_cases s
    · exact h₁
    · exact h₂.symm
  · exact ⟨CrossedCell.ofSingleVane hJ 1 q hq h₂.symm h₁⟩
  · exact (hn blocked).elim
  · exact (hn blocked).elim
  · exact ⟨CrossedCell.ofSingleVane hJ 0 q hq h₂.symm h₁.symm⟩

private def windowColumn (a : Fin 46) (j : Fin 12) : Fin 104 :=
  ⟨2 * a.val + j.val, by omega⟩

private abbrev vanePosition (a : Fin 46) (j : Fin 6) : Fin 104 :=
  windowColumn a ⟨2 * j.val + 1, by omega⟩

private def windowMark (c : Fin 104) (a : Fin 46) (j : Fin 6) : Fin 52 :=
  ⟨(cellColumn c (vanePosition a j)).val / 2, by
    have := (cellColumn c (vanePosition a j)).isLt
    omega⟩

private theorem mark_eq_column (c : Fin 104) (a : Fin 46) (j : Fin 6) :
    markedColumn (windowMark c a j) = cellColumn c (vanePosition a j) := by
  have h := cellColumn_parity c (vanePosition a j)
  apply Fin.ext
  change (cellColumn c (vanePosition a j)).val % 2 = (2 * a.val + (2 * j.val + 1)) % 2 at h
  change 2 * ((cellColumn c (vanePosition a j)).val / 2) + 1 = _
  omega

private theorem windowMark_injective (c : Fin 104) (a : Fin 46) :
    Function.Injective (windowMark c a) := by
  intro i j h
  have he := congrArg markedColumn h
  rw [mark_eq_column, mark_eq_column] at he
  have hn := congrArg Fin.val (cellColumn_injective c he)
  change 2 * a.val + (2 * i.val + 1) = 2 * a.val + (2 * j.val + 1) at hn
  exact Fin.ext (by omega)

private theorem disjoint_window_marks (c : Fin 104) {a b : Fin 46}
    (hab : a.val + 6 ≤ b.val) (i j : Fin 6) :
    windowMark c a i ≠ windowMark c b j := by
  intro h
  have he := congrArg markedColumn h
  rw [mark_eq_column, mark_eq_column] at he
  have hn := congrArg Fin.val (cellColumn_injective c he)
  change 2 * a.val + (2 * i.val + 1) = 2 * b.val + (2 * j.val + 1) at hn
  omega

private theorem exists_window (c : Fin 104) (h : keptᶜ.ncard ≤ 2) :
    ∃ a : Fin 46, ∀ j, windowMark c a j ∈ kept := by
  classical
  by_contra! hn
  obtain ⟨i, hi⟩ := hn 0
  obtain ⟨j, hj⟩ := hn 6
  obtain ⟨k, hk⟩ := hn 12
  let x := windowMark c 0 i
  let y := windowMark c 6 j
  let z := windowMark c 12 k
  have hxy : x ≠ y := disjoint_window_marks c (by decide : (0 : Fin 46).val + 6 ≤ (6 : Fin 46).val) i j
  have hxz : x ≠ z := disjoint_window_marks c (by decide : (0 : Fin 46).val + 6 ≤ (12 : Fin 46).val) i k
  have hyz : y ≠ z := disjoint_window_marks c (by decide : (6 : Fin 46).val + 6 ≤ (12 : Fin 46).val) j k
  have hl : ({x, y, z} : Set (Fin 52)) ⊆ keptᶜ := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  have hc : ({x, y, z} : Set (Fin 52)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]
  exact (by omega : ¬ ({x, y, z} : Set (Fin 52)).ncard ≤ keptᶜ.ncard) (Set.ncard_le_ncard hl)

private def clip (a : Fin 46) (k : Fin 104) : Fin 12 :=
  ⟨min (k.val - 2 * a.val) 11, by omega⟩

private def first (a : Fin 46) (j : Fin 12) : Fin 104 :=
  if j.val = 0 then 0 else windowColumn a j

private def last (a : Fin 46) (j : Fin 12) : Fin 104 :=
  if j.val = 11 then 103 else windowColumn a j

private theorem clip_iff (a : Fin 46) (k : Fin 104) (j : Fin 12) :
    clip a k = j ↔ (first a j).val ≤ k.val ∧ k.val ≤ (last a j).val := by
  simp only [clip, first, last, windowColumn, Fin.ext_iff]
  split <;> split
  all_goals first | omega | (simp only; omega)

private theorem clip_window (a : Fin 46) (j : Fin 12) :
    clip a (windowColumn a j) = j := by
  apply Fin.ext
  change min (2 * a.val + j.val - 2 * a.val) 11 = j.val
  omega

private theorem clip_first (a : Fin 46) : clip a 0 = 0 := by
  apply Fin.ext
  simp [clip]

private theorem clip_last (a : Fin 46) : clip a 103 = 11 := by
  apply Fin.ext
  change min (103 - 2 * a.val) 11 = 11
  omega

private def railFibre (kept : Set (Fin 52)) (c : Fin 104) (a : Fin 46) (s : Fin 2)
    (j : Fin 12) : Set (PinwheelVertex kept) :=
  {x | ∃ k : Fin 104, clip a k = j ∧ x = rail kept s (cellColumn c k)}

private theorem railFibre_mem (kept : Set (Fin 52)) {c : Fin 104} {a : Fin 46}
    (s : Fin 2) {j : Fin 12} {k : Fin 104} (h : clip a k = j) :
    rail kept s (cellColumn c k) ∈ railFibre kept c a s j :=
  ⟨k, h, rfl⟩

private theorem railFibre_connected {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    (c : Fin 104) (a : Fin 46) (s : Fin 2) (j : Fin 12) :
    (J.induce (railFibre kept c a s j)).Connected := by
  have hle : (first a j).val ≤ (last a j).val :=
    le_trans ((clip_iff a _ j).mp (clip_window a j)).1 ((clip_iff a _ j).mp (clip_window a j)).2
  let lift (k : Fin 104) (hk : clip a k = j) : railFibre kept c a s j :=
    ⟨rail kept s (cellColumn c k), railFibre_mem kept s hk⟩
  let root := lift (first a j) ((clip_iff a _ j).mpr ⟨le_rfl, hle⟩)
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, ?_⟩
  have reach (n : ℕ) : ∀ (k : Fin 104) (hk : clip a k = j), k.val = n →
      (J.induce (railFibre kept c a s j)).Reachable root (lift k hk) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k hk hn
      by_cases h : k = first a j
      · subst k
        exact Reachable.rfl
      · obtain ⟨hl, hu⟩ := (clip_iff a k j).mp hk
        have hne : k.val ≠ (first a j).val := fun he => h (Fin.ext he)
        let p : Fin 104 := ⟨k.val - 1, by omega⟩
        have hp : clip a p = j := (clip_iff a p j).mpr (by dsimp [p]; omega)
        have hstep : p + 1 = k := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one]
          dsimp [p]
          omega
        have he := column_step_adj kept c s p
        rw [hstep] at he
        have hadj : (J.induce (railFibre kept c a s j)).Adj (lift p hp) (lift k hk) := hJ he
        exact (ih p.val (by dsimp [p]; omega) p hp rfl).trans hadj.reachable
  intro x
  obtain ⟨k, hk, hx⟩ := x.property
  have he : x = lift k hk := Subtype.ext hx
  rw [he]
  exact reach k.val k hk rfl

private theorem singleton_connected {X : Type} (J : SimpleGraph X) (x : X) :
    (J.induce ({x} : Set X)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  let root : ↥({x} : Set X) := ⟨x, rfl⟩
  refine ⟨root, fun y => ?_⟩
  rw [show y = root from Subtype.ext y.property]

variable {J : SimpleGraph (PinwheelVertex kept)} {c : Fin 104}

private def railBag (X : CrossedCell kept J c) (a : Fin 46) (s : Fin 2) (j : Fin 12) :
    Set (PinwheelVertex kept) :=
  railFibre kept c a s j ∪ {x | j = 11 ∧ ∃ q : kept, X.via s = some q ∧ x = vane q}

private theorem railBag_connected (hJ : pinwheel kept ≤ J) (X : CrossedCell kept J c)
    (a : Fin 46) (s : Fin 2) (j : Fin 12) : (J.induce (railBag X a s j)).Connected := by
  by_cases hj : j = 11
  · subst j
    cases hq : X.via s with
    | none =>
      have he : railBag X a s 11 = railFibre kept c a s 11 := by
        ext x
        simp [railBag, hq]
      rw [he]
      exact railFibre_connected hJ c a s 11
    | some q =>
      have he : railBag X a s 11 = railFibre kept c a s 11 ∪ {vane q} := by
        ext x
        simp [railBag, hq]
      rw [he]
      have h := X.join s
      rw [hq] at h
      exact connected_induce_union (railFibre_connected hJ c a s 11).preconnected
        (singleton_connected J (vane q)).preconnected (railFibre_mem kept s (clip_last a)) rfl h.1
  · have he : railBag X a s j = railFibre kept c a s j := by
      ext x
      simp [railBag, hj]
    rw [he]
    exact railFibre_connected hJ c a s j

private def windowVane (c : Fin 104) (a : Fin 46) (h : ∀ j, windowMark c a j ∈ kept)
    (j : Fin 6) : kept :=
  ⟨windowMark c a j, h j⟩

private theorem seam_vane_ne_window (X : CrossedCell kept J c) (a : Fin 46)
    {s : Fin 2} {q : kept} (hs : X.via s = some q) (j : Fin 6)
    (hw : ∀ j, windowMark c a j ∈ kept) : q ≠ windowVane c a hw j := by
  intro he
  subst q
  have H := X.location s _ hs
  change markedColumn (windowMark c a j) = cellColumn c 0 ∨
    markedColumn (windowMark c a j) = cellColumn c 103 at H
  rw [mark_eq_column] at H
  rcases H with h | h
  · have hn := congrArg Fin.val (cellColumn_injective c h)
    change 2 * a.val + (2 * j.val + 1) = 0 at hn
    omega
  · have hn := congrArg Fin.val (cellColumn_injective c h)
    change 2 * a.val + (2 * j.val + 1) = 103 at hn
    omega

private theorem railBag_disjoint (X : CrossedCell kept J c) (a : Fin 46)
    {s t : Fin 2} {i j : Fin 12} (hne : (s, i) ≠ (t, j)) :
    Disjoint (railBag X a s i) (railBag X a t j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with ⟨p, hp, rfl⟩ | ⟨rfl, p, hp, rfl⟩
  · rcases hy with ⟨q, hq, he⟩ | ⟨_, q, _, he⟩
    · have he' := Prod.mk.inj (Sum.inl.inj he)
      have hpq := cellColumn_injective c he'.2
      exact hne (Prod.ext he'.1 (hp.symm.trans (hpq ▸ hq)))
    · cases he
  · rcases hy with ⟨q, _, he⟩ | ⟨rfl, q, hq, he⟩
    · cases he
    · obtain rfl := Sum.inl.inj (Sum.inr.inj he)
      exact X.disjoint (fun h => hne (Prod.ext h rfl)) p hp hq

private def bag (X : CrossedCell kept J c) (a : Fin 46) (h : ∀ j, windowMark c a j ∈ kept) :
    MobiusPinwheel.Vertex 12 → Set (PinwheelVertex kept)
  | .inl (s, j) => railBag X a s j
  | .inr (.inl j) => {vane (windowVane c a h j)}
  | .inr (.inr s) => {hub kept s}

private theorem railBag_disjoint_vane (X : CrossedCell kept J c) (a : Fin 46) (s : Fin 2)
    (j : Fin 12) (h : ∀ j, windowMark c a j ∈ kept) (i : Fin 6) :
    Disjoint (railBag X a s j) {vane (windowVane c a h i)} := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change x = vane (windowVane c a h i) at hy
  rcases hx with ⟨k, _, rfl⟩ | ⟨_, q, hq, rfl⟩
  · cases hy
  · exact seam_vane_ne_window X a hq i h (Sum.inl.inj (Sum.inr.inj hy))

private theorem railBag_disjoint_hub (X : CrossedCell kept J c) (a : Fin 46) (s : Fin 2)
    (j : Fin 12) (t : Fin 2) :
    Disjoint (railBag X a s j) {hub kept t} := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change x = hub kept t at hy
  rcases hx with ⟨k, _, rfl⟩ | ⟨_, q, hq, rfl⟩ <;> cases hy

private theorem bags_disjoint (X : CrossedCell kept J c) (a : Fin 46)
    (h : ∀ j, windowMark c a j ∈ kept) {u v : MobiusPinwheel.Vertex 12} (hne : u ≠ v) :
    Disjoint (bag X a h u) (bag X a h v) := by
  rcases u with ⟨s, i⟩ | (i | s) <;> rcases v with ⟨t, j⟩ | (j | t)
  · exact railBag_disjoint X a (fun he => hne (congrArg Sum.inl he))
  · exact railBag_disjoint_vane X a s i h j
  · exact railBag_disjoint_hub X a s i t
  · exact (railBag_disjoint_vane X a t j h i).symm
  · apply Set.disjoint_singleton.mpr
    intro he
    have hij := windowMark_injective c a (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj he)))
    exact hne (hij ▸ rfl)
  · apply Set.disjoint_singleton.mpr
    intro he
    cases he
  · exact (railBag_disjoint_hub X a t j s).symm
  · apply Set.disjoint_singleton.mpr
    intro he
    cases he
  · apply Set.disjoint_singleton.mpr
    intro he
    have hst := Sum.inr.inj (Sum.inr.inj he)
    exact hne (hst ▸ rfl)

private theorem rail_root (X : CrossedCell kept J c) (a : Fin 46) (s : Fin 2) (j : Fin 12) :
    rail kept s (cellColumn c (windowColumn a j)) ∈ railBag X a s j :=
  Or.inl (railFibre_mem kept s (clip_window a j))

private theorem seam_contact (X : CrossedCell kept J c) (a : Fin 46) (s t : Fin 2) (hst : s ≠ t) :
    ∃ x ∈ railBag X a s 11, ∃ y ∈ railBag X a t 0, J.Adj x y := by
  have he : 1 - s = t := cell_side_other s t hst
  subst t
  have hy : rail kept (1 - s) (cellColumn c 0) ∈ railBag X a (1 - s) 0 :=
    Or.inl (railFibre_mem kept _ (clip_first a))
  have h := X.join s
  cases hq : X.via s with
  | none =>
    rw [hq] at h
    exact ⟨_, Or.inl (railFibre_mem kept s (clip_last a)), _, hy, h⟩
  | some q =>
    rw [hq] at h
    exact ⟨_, Or.inr ⟨rfl, q, hq, rfl⟩, _, hy, h.2⟩

private theorem bag_contact (hJ : pinwheel kept ≤ J) (X : CrossedCell kept J c) (a : Fin 46)
    (h : ∀ j, windowMark c a j ∈ kept) {u v : MobiusPinwheel.Vertex 12}
    (huv : MobiusPinwheel.relation u v) : ∃ x ∈ bag X a h u, ∃ y ∈ bag X a h v, J.Adj x y := by
  rcases u with ⟨s, i⟩ | (i | s) <;> rcases v with ⟨t, j⟩ | (j | t) <;>
    try exact False.elim huv
  · rcases huv with ⟨rfl, hs⟩ | ⟨hst, hi, hj⟩ | ⟨rfl, rfl, rfl, hp⟩
    · have hw : windowColumn a i + 1 = windowColumn a j := by
        apply Fin.ext
        simp only [windowColumn, Fin.val_add, Fin.val_one]
        have := a.isLt
        have := j.isLt
        omega
      have hx := column_step_adj kept c s (windowColumn a i)
      rw [hw] at hx
      exact ⟨_, rail_root X a s i, _, rail_root X a s j, hJ hx⟩
    · have hi' : i = 11 := Fin.ext (by omega)
      have hj' : j = 0 := Fin.ext hj
      subst i j
      exact seam_contact X a s t hst
    · have he : (cellColumn c (windowColumn a i)).val % 2 = 0 := by
        rw [cellColumn_parity]
        change (2 * a.val + i.val) % 2 = 0
        omega
      exact ⟨_, rail_root X a 0 i, _, rail_root X a 1 i, hJ (even_rung_adj kept _ he)⟩
  · have hi : i = (⟨2 * j.val + 1, by omega⟩ : Fin 12) := Fin.ext huv
    have he : markedColumn (windowVane c a h j).val = cellColumn c (windowColumn a i) := by
      subst i
      exact mark_eq_column c a j
    have hx := vane_adj s (windowVane c a h j)
    rw [he] at hx
    exact ⟨_, rail_root X a s i, _, rfl, hJ hx⟩
  · exact ⟨_, rfl, _, rfl, hJ (hub_adj (windowVane c a h i) t)⟩

/-- A crossed cell supplies a twelve-rung Möbius pinwheel even after
omitting two of the original marked rungs. -/
theorem mobius_of_crossedCell (hJ : pinwheel kept ≤ J) (hkept : keptᶜ.ncard ≤ 2)
    (X : CrossedCell kept J c) : IsMinor (MobiusPinwheel.graph 12) J := by
  obtain ⟨a, h⟩ := exists_window c hkept
  refine ⟨⟨bag X a h, ?_, fun _ _ hne => bags_disjoint X a h hne, ?_⟩⟩
  · rintro (⟨s, j⟩ | (i | s))
    · exact railBag_connected hJ X a s j
    · exact singleton_connected J _
    · exact singleton_connected J _
  · intro u v huv
    rcases huv.2 with hrel | hrel
    · exact bag_contact hJ X a h hrel
    · obtain ⟨y, hy, x, hx, hadj⟩ := bag_contact hJ X a h hrel
      exact ⟨x, hx, y, hy, hadj.symm⟩

theorem hasK7Minor_of_crossedCell (hJ : pinwheel kept ≤ J) (hkept : keptᶜ.ncard ≤ 2)
    (X : CrossedCell kept J c) : HasK7Minor J :=
  MobiusPinwheel.twelve_hasK7Minor.trans (mobius_of_crossedCell hJ hkept X)

end Paper2.ExtNT2016
