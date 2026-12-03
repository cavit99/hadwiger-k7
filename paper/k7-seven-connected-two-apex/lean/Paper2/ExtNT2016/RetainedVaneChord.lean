module

public import Paper2.ExtNT2016.RemoteRailJump

/-! A chord between retained vanes becomes an opposite-rail jump by
contracting its two ends towards opposite rails. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {kept : Set (Fin 52)}

private def remaining (i j : kept) : Set (Fin 52) := kept \ {i.val, j.val}

private abbrev rv (i j : kept) := PinwheelVertex (remaining i j)

private abbrev rail (s : Fin 2) (k : Fin 104) : PinwheelVertex kept := .inl (s, k)
private abbrev vane (q : kept) : PinwheelVertex kept := .inr (.inl q)
private abbrev hub (s : Fin 2) : PinwheelVertex kept := .inr (.inr s)

private def first (i : kept) : LadderVertex := (0, markedColumn i.val)
private def second (j : kept) : LadderVertex := (1, markedColumn j.val)

private theorem first_ne_second (i j : kept) : first i ≠ second j := by
  intro h
  have : (0 : Fin 2) = 1 := congrArg Prod.fst h
  exact (by decide : (0 : Fin 2) ≠ 1) this

private def includeVane (i j : kept) (q : remaining i j) : kept :=
  ⟨q.val, q.property.1⟩

private def bag (i j : kept) : rv i j → Set (PinwheelVertex kept)
  | .inl x =>
      {Sum.inl x} ∪ {w | (x = first i ∧ w = vane i) ∨ (x = second j ∧ w = vane j)}
  | .inr (.inl q) => {vane (includeVane i j q)}
  | .inr (.inr s) => {hub s}

private def owner (i j : kept) : PinwheelVertex kept → rv i j
  | .inl x => .inl x
  | .inr (.inl q) =>
      if hi : q = i then .inl (first i)
      else if hj : q = j then .inl (second j)
      else .inr (.inl ⟨q.val, q.property, fun h =>
        h.elim (fun hi' => hi (Subtype.ext hi')) (fun hj' => hj (Subtype.ext hj'))⟩)
  | .inr (.inr s) => .inr (.inr s)

private theorem owner_of_mem (i j : kept) (hne : i ≠ j) {x : rv i j}
    {w : PinwheelVertex kept} (h : w ∈ bag i j x) : owner i j w = x := by
  rcases x with x | (q | s)
  · rcases h with rfl | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · simp [owner]
    · simp [owner, hne.symm]
  · have he : w = vane (includeVane i j q) := h
    subst w
    have hi : q.val ≠ i.val := fun h => q.property.2 (Or.inl h)
    have hj : q.val ≠ j.val := fun h => q.property.2 (Or.inr h)
    simp [owner, includeVane, Subtype.ext_iff, hi, hj]
  · have he : w = hub s := h
    subst w
    rfl

private theorem bag_connected (i j : kept) (x : rv i j) :
    ((pinwheelWithVaneChord kept i j).induce (bag i j x)).Connected := by
  let H := pinwheelWithVaneChord kept i j
  have hJ : pinwheel kept ≤ H := le_sup_left
  rcases x with x | (q | s)
  · by_cases hi : x = first i
    · subst x
      change (H.induce (bag i j (.inl (first i)))).Connected
      have he : bag i j (.inl (first i)) = {Sum.inl (first i)} ∪ {vane i} := by
        ext w
        simp [bag, first_ne_second i j]
      rw [he]
      exact connected_induce_union (pinwheel_singleton_connected H (Sum.inl (first i))).preconnected
        (pinwheel_singleton_connected H (vane i)).preconnected rfl rfl (hJ (pinwheel_vane_adj 0 i))
    · by_cases hj : x = second j
      · subst x
        change (H.induce (bag i j (.inl (second j)))).Connected
        have he : bag i j (.inl (second j)) = {Sum.inl (second j)} ∪ {vane j} := by
          ext w
          simp [bag, (first_ne_second i j).symm]
        rw [he]
        exact connected_induce_union (pinwheel_singleton_connected H (Sum.inl (second j))).preconnected
          (pinwheel_singleton_connected H (vane j)).preconnected rfl rfl (hJ (pinwheel_vane_adj 1 j))
      · have he : bag i j (.inl x) = {Sum.inl x} := by
          ext w
          simp [bag, hi, hj]
        rw [he]
        exact pinwheel_singleton_connected H _
  · exact pinwheel_singleton_connected H (vane (includeVane i j q))
  · exact pinwheel_singleton_connected H (hub s)

private theorem base_contact (i j : kept) {x y : rv i j}
    (h : pinwheelRelation (remaining i j) x y) :
    ∃ u ∈ bag i j x, ∃ v ∈ bag i j y, (pinwheelWithVaneChord kept i j).Adj u v := by
  rcases x with x | (q | a) <;> rcases y with y | (r | b) <;> try exact False.elim h
  · obtain ⟨e, he, rfl, rfl⟩ := h
    by_cases hU : unmarked kept e
    · exact ⟨.inl e.start, Or.inl rfl, .inl e.finish, Or.inl rfl,
        Or.inl ⟨fun h => LadderEdge.ends_ne e (Sum.inl.inj h), Or.inl ⟨e, hU, rfl, rfl⟩⟩⟩
    · unfold unmarked at hU
      push Not at hU
      obtain ⟨q, rfl⟩ := hU
      have hq : q.val ∈ ({i.val, j.val} : Set (Fin 52)) := by
        by_contra hq
        exact he ⟨q.val, q.property, hq⟩ rfl
      rcases hq with hi | hj
      · have : q = i := Subtype.ext hi
        subst q
        exact ⟨vane i, Or.inr (Or.inl ⟨rfl, rfl⟩), rail 1 (markedColumn i.val),
          Or.inl rfl, Or.inl (pinwheel_vane_adj 1 i).symm⟩
      · have : q = j := Subtype.ext hj
        subst q
        exact ⟨rail 0 (markedColumn j.val), Or.inl rfl, vane j, Or.inr (Or.inr ⟨rfl, rfl⟩),
          Or.inl (pinwheel_vane_adj 0 j)⟩
  · exact ⟨.inl x, Or.inl rfl, vane (includeVane i j r), rfl,
      Or.inl ⟨by simp, Or.inl h⟩⟩
  · exact ⟨vane (includeVane i j q), rfl, hub b, rfl,
      Or.inl (pinwheel_hub_adj (includeVane i j q) b)⟩

private def withRailJump (i j : kept) : SimpleGraph (rv i j) :=
  pinwheel (remaining i j) ⊔ fromEdgeSet {s(Sum.inl (first i), Sum.inl (second j))}

private theorem railJump_minor_of_vaneChord (i j : kept) (hne : i ≠ j) :
    IsMinor (withRailJump i j) (pinwheelWithVaneChord kept i j) := by
  refine ⟨⟨bag i j, bag_connected i j, ?_, ?_⟩⟩
  · intro x y hxy
    exact Set.disjoint_left.mpr (fun _ hx hy =>
      hxy ((owner_of_mem i j hne hx).symm.trans (owner_of_mem i j hne hy)))
  · intro x y h
    rcases h with h | h
    · rcases h.2 with h | h
      · exact base_contact i j h
      · obtain ⟨v, hv, u, hu, hvu⟩ := base_contact i j h
        exact ⟨u, hu, v, hv, hvu.symm⟩
    · have hv : (pinwheelWithVaneChord kept i j).Adj (vane i) (vane j) :=
        Or.inr ⟨rfl, fun h => hne (Sum.inl.inj (Sum.inr.inj h))⟩
      rcases Sym2.eq_iff.mp h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨vane i, Or.inr (Or.inl ⟨rfl, rfl⟩), vane j, Or.inr (Or.inr ⟨rfl, rfl⟩), hv⟩
      · exact ⟨vane j, Or.inr (Or.inr ⟨rfl, rfl⟩), vane i, Or.inr (Or.inl ⟨rfl, rfl⟩), hv.symm⟩

private theorem markedColumn_far {i j : Fin 52} (h : i ≠ j) :
    2 ≤ (markedColumn j - markedColumn i).val := by
  rw [Fin.val_sub]
  change 2 ≤ ((104 - (2 * i.val + 1)) + (2 * j.val + 1)) % 104
  have hi := i.isLt
  have hj := j.isLt
  have hij : i.val ≠ j.val := fun he => h (Fin.ext he)
  omega

theorem pinwheelMinor_with_vaneChord_as_jump (i j : kept) (hne : i ≠ j) :
    ∃ J : SimpleGraph (PinwheelVertex (kept \ {i.val, j.val})),
      pinwheel (kept \ {i.val, j.val}) ≤ J ∧
      J.Adj (.inl (0, markedColumn i.val)) (.inl (1, markedColumn j.val)) ∧
      2 ≤ (markedColumn j.val - markedColumn i.val).val ∧
      2 ≤ (markedColumn i.val - markedColumn j.val).val ∧
      IsMinor J (pinwheelWithVaneChord kept i j) := by
  have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
  refine ⟨withRailJump i j, le_sup_left, ?_, markedColumn_far hne', markedColumn_far hne'.symm,
    railJump_minor_of_vaneChord i j hne⟩
  exact Or.inr ⟨rfl, fun he => first_ne_second i j (Sum.inl.inj he)⟩

/-- A vane chord gives a seven-clique minor even when one other
marked rung has already lost its vane. -/
theorem hasK7Minor_of_retained_vaneChord (i j : kept) (hne : i ≠ j)
    (hkept : keptᶜ.ncard ≤ 1) : HasK7Minor (pinwheelWithVaneChord kept i j) := by
  have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
  have hrest : (remaining i j)ᶜ.ncard ≤ 3 := by
    have hs : (remaining i j)ᶜ ⊆ keptᶜ ∪ {i.val, j.val} := by
      intro x hx
      by_cases hk : x ∈ kept
      · exact Or.inr (by
          by_contra hp
          exact hx ⟨hk, hp⟩)
      · exact Or.inl hk
    have hc := (ncard_le_ncard hs).trans (ncard_union_le keptᶜ {i.val, j.val})
    rw [ncard_pair hne'] at hc
    omega
  have hJ : pinwheel (remaining i j) ≤ withRailJump i j := le_sup_left
  have hjump : (withRailJump i j).Adj (.inl (0, markedColumn i.val)) (.inl (1, markedColumn j.val)) :=
    Or.inr ⟨rfl, fun he => first_ne_second i j (Sum.inl.inj he)⟩
  exact (hasK7Minor_of_remote_rail_jump hJ (markedColumn_far hne') (markedColumn_far hne'.symm)
    hrest hjump).trans (railJump_minor_of_vaneChord i j hne)

end Paper2.ExtNT2016
