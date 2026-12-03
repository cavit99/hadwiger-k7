module

public import Paper2.ExtNT2016.RailJump
import Paper2.Elementary

/-! Parity-preserving cyclic coordinates for an arbitrary remote jump
between opposite rails of the abstract pinwheel. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {kept : Set (Fin 52)}

def evenColumn (a : Fin 52) : Fin 104 := ⟨2 * a.val, by omega⟩

def shiftedKept (kept : Set (Fin 52)) (a : Fin 52) : Set (Fin 52) :=
  {i | i + a ∈ kept}

private def turn (flip : Bool) (s : Fin 2) : Fin 2 :=
  if flip then 1 - s else s

private theorem turn_injective (flip : Bool) : Function.Injective (turn flip) := by
  cases flip
  · exact fun _ _ h => h
  · intro s t h
    exact sub_right_inj.mp h

private theorem shift_markedColumn (i a : Fin 52) :
    markedColumn (i + a) = markedColumn i + evenColumn a := by
  apply Fin.ext
  simp only [markedColumn, evenColumn, Fin.val_add]
  have := i.isLt
  have := a.isLt
  omega

private def shiftedVane (a : Fin 52) (q : shiftedKept kept a) : kept :=
  ⟨q.val + a, q.property⟩

@[no_expose] def shiftPinwheel (a : Fin 52) (flip : Bool) :
    PinwheelVertex (shiftedKept kept a) → PinwheelVertex kept
  | .inl (s, i) => .inl (turn flip s, i + evenColumn a)
  | .inr (.inl i) => .inr (.inl (shiftedVane a i))
  | .inr (.inr s) => .inr (.inr s)

theorem shiftPinwheel_rail (a : Fin 52) (flip : Bool) (s : Fin 2) (i : Fin 104) :
    shiftPinwheel (kept := kept) a flip (.inl (s, i)) =
      .inl ((if flip then 1 - s else s), i + evenColumn a) := by
  unfold shiftPinwheel turn
  rfl

theorem shiftPinwheel_injective (a : Fin 52) (flip : Bool) :
    Function.Injective (shiftPinwheel (kept := kept) a flip) := by
  rintro (⟨s, i⟩ | (q | u)) (⟨t, j⟩ | (r | v)) h
  all_goals simp [shiftPinwheel, shiftedVane, Subtype.ext_iff] at h ⊢
  · exact ⟨turn_injective flip h.1, h.2⟩
  · exact h
  · exact h

private theorem rung_unmarked_shift (a : Fin 52) (k : Fin 104)
    (h : unmarked (shiftedKept kept a) (.rung k)) :
    unmarked kept (.rung (k + evenColumn a)) := by
  intro r hr
  let q : shiftedKept kept a := ⟨r.val - a, by
    change r.val - a + a ∈ kept
    rw [sub_add_cancel]
    exact r.property⟩
  have hq : q.val + a = r.val := sub_add_cancel _ _
  have he : k + evenColumn a = markedColumn r.val := OrdinaryPinwheel.LadderEdge.rung.inj hr
  rw [← hq, shift_markedColumn] at he
  exact h q (congrArg OrdinaryPinwheel.LadderEdge.rung (add_right_cancel he))

private theorem shiftPinwheel_relation (a : Fin 52) (flip : Bool)
    {u v : PinwheelVertex (shiftedKept kept a)}
    (h : pinwheelRelation (shiftedKept kept a) u v) :
    (pinwheel kept).Adj (shiftPinwheel a flip u) (shiftPinwheel a flip v) := by
  rcases u with u | (q | s) <;> rcases v with v | (r | t) <;> try exact False.elim h
  · obtain ⟨e, he, rfl, rfl⟩ := h
    cases e with
    | rim s i =>
      simpa only [shiftPinwheel, LadderEdge.start, LadderEdge.finish, add_right_comm i 1 (evenColumn a)]
        using pinwheel_rim_adj kept (turn flip s) (i + evenColumn a)
    | rung i =>
      have hadj : (pinwheel kept).Adj (.inl (0, i + evenColumn a)) (.inl (1, i + evenColumn a)) :=
        ⟨by simp, Or.inl ⟨.rung (i + evenColumn a), rung_unmarked_shift a i he, rfl, rfl⟩⟩
      cases flip
      · exact hadj
      · exact hadj.symm
  · have hadj (s : Fin 2) : (pinwheel kept).Adj
        (.inl (turn flip s, markedColumn r.val + evenColumn a))
        (.inr (.inl (shiftedVane a r))) := by
      have hshift : markedColumn (shiftedVane a r).val = markedColumn r.val + evenColumn a :=
        shift_markedColumn r.val a
      rw [← hshift]
      exact pinwheel_vane_adj (turn flip s) (shiftedVane a r)
    rcases h with rfl | rfl
    · exact hadj 0
    · exact hadj 1
  · exact pinwheel_hub_adj (shiftedVane a q) t

theorem pinwheel_le_shift_comap {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) (a : Fin 52) (flip : Bool) :
    pinwheel (shiftedKept kept a) ≤ J.comap (shiftPinwheel a flip) := by
  intro u v h
  rcases h.2 with h | h
  · exact hJ (shiftPinwheel_relation a flip h)
  · exact (hJ (shiftPinwheel_relation a flip h)).symm

private def blockOffset (d : Fin 4) : Fin 52 := ⟨6 * d.val, by omega⟩
private def blockMark (a : Fin 52) (d : Fin 4) (q : Fin 6) : Fin 52 :=
  a + ⟨6 * d.val + q.val, by omega⟩

private theorem full_block_of_few_omissions (a : Fin 52) (hkept : keptᶜ.ncard ≤ 3) :
    ∃ d : Fin 4, ∀ q : Fin 6, blockMark a d q ∈ kept := by
  classical
  by_contra! h
  choose q hq using h
  let f (d : Fin 4) := blockMark a d (q d)
  have hinj : Function.Injective f := by
    intro d e he
    have he' : 6 * d.val + (q d).val = 6 * e.val + (q e).val := by
      change (a + _) = (a + _) at he
      exact congrArg Fin.val (add_left_cancel he)
    have := (q d).isLt
    have := (q e).isLt
    exact Fin.ext (by omega)
  have hn := ncard_le_ncard (show range f ⊆ keptᶜ from by
    rintro _ ⟨d, rfl⟩
    exact hq d)
  rw [ncard_range_of_injective hinj, Nat.card_fin] at hn
  omega

private theorem shifted_blockMark (a : Fin 52) (d : Fin 4) (q : Fin 6) :
    q.castLE (by decide : 6 ≤ 52) + (a + blockOffset d) = blockMark a d q := by
  rw [add_left_comm]
  congr 1
  apply Fin.ext
  simp only [blockOffset, Fin.val_add, Fin.val_castLE]
  have := q.isLt
  have := d.isLt
  omega

private theorem evenColumn_add (a b : Fin 52) :
    evenColumn (a + b) = evenColumn a + evenColumn b := by
  apply Fin.ext
  simp only [evenColumn, Fin.val_add]
  have := a.isLt
  have := b.isLt
  omega

private theorem window_shift_val (d : Fin 4) (u : Fin 104) (hu : 12 * d.val ≤ u.val) :
    (u - evenColumn (blockOffset d)).val = u.val - 12 * d.val := by
  rw [Fin.val_sub]
  change ((104 - 2 * (6 * d.val)) + u.val) % 104 = u.val - 12 * d.val
  have h : (104 - 2 * (6 * d.val)) + u.val = (u.val - 12 * d.val) + 104 := by
    have := d.isLt
    omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := u.isLt; omega)]

private theorem exists_jump_rotation {i j : Fin 104}
    (hlo : 2 ≤ (j - i).val) (hhi : (j - i).val ≤ 52) (hkept : keptᶜ.ncard ≤ 3) :
    ∃ a : Fin 52, 12 ≤ (i - evenColumn a).val ∧
      (i - evenColumn a).val + 2 ≤ (j - evenColumn a).val ∧
      ∀ q : Fin 6, q.castLE (by decide : 6 ≤ 52) ∈ shiftedKept kept a := by
  let a₀ : Fin 52 := ⟨((j.val + 2) / 2) % 52, by omega⟩
  let i₀ := i - evenColumn a₀
  let j₀ := j - evenColumn a₀
  have hj₀ : 102 ≤ j₀.val := by
    simp only [j₀, Fin.val_sub, evenColumn, a₀]
    have := j.isLt
    omega
  have hsum : i₀ + (j - i) = j₀ := by dsimp [i₀, j₀]; abel
  have hsum' := congrArg Fin.val hsum
  rw [Fin.val_add] at hsum'
  have hi₀ : 50 ≤ i₀.val := by have := i₀.isLt; have := j₀.isLt; omega
  have hgap : i₀.val + 2 ≤ j₀.val := by have := i₀.isLt; have := j₀.isLt; omega
  obtain ⟨d, hd⟩ := full_block_of_few_omissions a₀ hkept
  let a := a₀ + blockOffset d
  have hd' := d.isLt
  have hiShift := window_shift_val d i₀ (by omega)
  have hjShift := window_shift_val d j₀ (by omega)
  refine ⟨a, ?_, ?_, ?_⟩
  · simp only [a, evenColumn_add, ← sub_sub]
    change 12 ≤ (i₀ - evenColumn (blockOffset d)).val
    rw [hiShift]
    omega
  · simp only [a, evenColumn_add, ← sub_sub]
    change (i₀ - evenColumn (blockOffset d)).val + 2 ≤
      (j₀ - evenColumn (blockOffset d)).val
    rw [hiShift, hjShift]
    omega
  · intro q
    change q.castLE (by decide : 6 ≤ 52) + (a₀ + blockOffset d) ∈ kept
    rw [shifted_blockMark]
    exact hd q

private theorem mobius_of_short_arc_rail_jump {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {i j : Fin 104} (flip : Bool)
    (hlo : 2 ≤ (j - i).val) (hhi : (j - i).val ≤ 52) (hkept : keptᶜ.ncard ≤ 3)
    (hjump : J.Adj (.inl (turn flip 0, i)) (.inl (turn flip 1, j))) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  obtain ⟨a, hb, hbm, hM⟩ := exists_jump_rotation hlo hhi hkept
  let f := shiftPinwheel (kept := kept) a flip
  have h' : (J.comap f).Adj (.inl (0, i - evenColumn a)) (.inl (1, j - evenColumn a)) := by
    change J.Adj (.inl (turn flip 0, (i - evenColumn a) + evenColumn a))
      (.inl (turn flip 1, (j - evenColumn a) + evenColumn a))
    rw [sub_add_cancel, sub_add_cancel]
    exact hjump
  exact (mobius_of_normalized_remote_rail_jump (pinwheel_le_shift_comap hJ a flip) hb hbm hM h').trans
    ⟨MinorModel.ofHom (Hom.comap f J) (shiftPinwheel_injective a flip)⟩

/-- Opposite-rail vertices whose columns have cyclic distance at
least two give a Möbius two-pinwheel when joined by an extra edge. -/
theorem mobius_of_remote_rail_jump {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {i j : Fin 104}
    (hij : 2 ≤ (j - i).val) (hji : 2 ≤ (i - j).val) (hkept : keptᶜ.ncard ≤ 3)
    (hjump : J.Adj (.inl (0, i)) (.inl (1, j))) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  by_cases h : (j - i).val ≤ 52
  · exact mobius_of_short_arc_rail_jump hJ false hij h hkept hjump
  · have hzero : (j - i) + (i - j) = 0 := by abel
    have hsum := congrArg Fin.val hzero
    simp only [Fin.val_add, Fin.val_zero] at hsum
    have hshort : (i - j).val ≤ 52 := by
      have := (j - i).isLt
      have := (i - j).isLt
      omega
    exact mobius_of_short_arc_rail_jump hJ true hji hshort hkept hjump.symm

theorem hasK7Minor_of_remote_rail_jump {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {i j : Fin 104}
    (hij : 2 ≤ (j - i).val) (hji : 2 ≤ (i - j).val) (hkept : keptᶜ.ncard ≤ 3)
    (hjump : J.Adj (.inl (0, i)) (.inl (1, j))) : HasK7Minor J :=
  MobiusPinwheel.twelve_hasK7Minor.trans (mobius_of_remote_rail_jump hJ hij hji hkept hjump)

end Paper2.ExtNT2016
