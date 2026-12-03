module

public import Paper2.ExtNT2016.CellCross

/-! A jump between remote opposite rails can supply one swapped return
of a Möbius ladder. A spare rung supplies the other swapped return. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {kept : Set (Fin 52)}

private abbrev rail (s : Fin 2) (i : Fin 104) : PinwheelVertex kept := .inl (s, i)
private abbrev vane (a : kept) : PinwheelVertex kept := .inr (.inl a)
private abbrev hub (s : Fin 2) : PinwheelVertex kept := .inr (.inr s)

private abbrev out := MobiusPinwheel.Vertex 12

def railInterval (s : Fin 2) (l r : ℕ) : Set (PinwheelVertex kept) :=
  {x | ∃ i : Fin 104, l ≤ i.val ∧ i.val ≤ r ∧ x = .inl (s, i)}

theorem pinwheel_rail_mem_railInterval {s t : Fin 2} {i : Fin 104} {l r : ℕ} :
    (Sum.inl (t, i) : PinwheelVertex kept) ∈ railInterval s l r ↔
      t = s ∧ l ≤ i.val ∧ i.val ≤ r := by
  change (∃ j : Fin 104, l ≤ j.val ∧ j.val ≤ r ∧ rail t i = rail s j) ↔ _
  simp only [Sum.inl.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨j, hj, hj', ht, h⟩ => h ▸ ⟨ht, hj, hj'⟩,
    fun ⟨ht, hi, hi'⟩ => ⟨i, hi, hi', ht, rfl⟩⟩

theorem pinwheel_railInterval_connected {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    (s : Fin 2) (l r : Fin 104) (h : l.val ≤ r.val) :
    (J.induce (railInterval s l.val r.val)).Connected := by
  let lift (i : Fin 104) (hi : l.val ≤ i.val) (hi' : i.val ≤ r.val) :
      railInterval (kept := kept) s l.val r.val :=
    ⟨rail s i, pinwheel_rail_mem_railInterval.mpr ⟨rfl, hi, hi'⟩⟩
  let root := lift l le_rfl h
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, ?_⟩
  have reach (n : ℕ) : ∀ (i : Fin 104) (hi : l.val ≤ i.val) (hi' : i.val ≤ r.val),
      i.val = n → (J.induce (railInterval s l.val r.val)).Reachable root (lift i hi hi') := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi hi' hn
      by_cases he : i = l
      · subst i
        exact Reachable.rfl
      · have hne : i.val ≠ l.val := fun hv => he (Fin.ext hv)
        let p : Fin 104 := ⟨i.val - 1, by omega⟩
        have hp : p.val + 1 = i.val := by dsimp [p]; omega
        have hstep : p + 1 = i := by
          apply Fin.ext
          rw [Fin.val_add, Fin.val_one, hp, Nat.mod_eq_of_lt i.isLt]
        have hadj := pinwheel_rim_adj kept s p
        rw [hstep] at hadj
        have hlink : (J.induce (railInterval s l.val r.val)).Adj
            (lift p (by omega) (by omega)) (lift i hi hi') := hJ hadj
        exact (ih p.val (by omega) p (by omega) (by omega) rfl).trans hlink.reachable
  rintro ⟨_, i, hi, hi', rfl⟩
  exact reach i.val i hi hi' rfl

theorem pinwheel_singleton_connected {V : Type} (J : SimpleGraph V) (v : V) :
    (J.induce ({v} : Set V)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  let root : ({v} : Set V) := ⟨v, rfl⟩
  exact ⟨root, fun w => (Subtype.ext w.property : w = root) ▸ Reachable.rfl⟩

private def owner (b k m : Fin 104) (via : Option kept) : PinwheelVertex kept → Option out
  | .inl (s, i) =>
    if hi : i.val < 11 then some (MobiusPinwheel.rail s ⟨i.val, by omega⟩)
    else if s = 0 then
      if i.val ≤ b.val then some (MobiusPinwheel.rail 0 11)
      else if k.val ≤ i.val then some (MobiusPinwheel.rail 1 11) else none
    else if i.val ≤ k.val then some (MobiusPinwheel.rail 1 11)
    else if m.val ≤ i.val then some (MobiusPinwheel.rail 0 11) else none
  | .inr (.inl a) =>
    if ha : a.val.val < 6 then some (MobiusPinwheel.vane ⟨a.val.val, ha⟩)
    else if via = some a then some (MobiusPinwheel.rail 1 11) else none
  | .inr (.inr s) => some (MobiusPinwheel.hub s)

private def owned (b k m : Fin 104) (via : Option kept) (u : out) : Set (PinwheelVertex kept) :=
  {v | owner b k m via v = some u}

private def top (b m : Fin 104) : Set (PinwheelVertex kept) :=
  railInterval 0 11 b.val ∪ railInterval 1 m.val 103

private def bottom (k : Fin 104) (via : Option kept) : Set (PinwheelVertex kept) :=
  (railInterval 1 11 k.val ∪ {x | ∃ a : kept, via = some a ∧ x = vane a}) ∪ railInterval 0 k.val 103

private theorem sides (s : Fin 2) : s = 0 ∨ s = 1 := by fin_cases s <;> decide

private theorem owned_top (b k m : Fin 104) (via : Option kept) (hb : 12 ≤ b.val)
    (hbk : b.val < k.val) (hkm : k.val < m.val) :
    owned b k m via (MobiusPinwheel.rail 0 11) = top b m := by
  ext x
  rcases x with ⟨s, i⟩ | (a | s)
  · have hi := i.isLt
    rcases sides s with rfl | rfl <;>
      simp only [owned, mem_ofPred_eq, owner, top, mem_union, pinwheel_rail_mem_railInterval] <;>
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · simp only [owned, mem_ofPred_eq, owner, top, mem_union, railInterval]
    split_ifs <;> simp
  · simp [owned, owner, top, railInterval]

private theorem owned_bottom (b k m : Fin 104) (via : Option kept) (hbk : b.val < k.val)
    (hv : ∀ a, via = some a → 6 ≤ a.val.val)
    (hb : 12 ≤ b.val) :
    owned b k m via (MobiusPinwheel.rail 1 11) = bottom k via := by
  ext x
  rcases x with ⟨s, i⟩ | (a | s)
  · have hi := i.isLt
    rcases sides s with rfl | rfl <;>
      simp only [owned, mem_ofPred_eq, owner, bottom, mem_union, pinwheel_rail_mem_railInterval] <;>
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · have hmem : vane a ∈ bottom k via ↔ via = some a := by
      constructor
      · rintro ((⟨_, _, _, he⟩ | ⟨q, hq, he⟩) | ⟨_, _, _, he⟩)
        · cases he
        · exact (Sum.inl.inj (Sum.inr.inj he) : a = q).symm ▸ hq
        · cases he
      · intro h
        exact Or.inl (Or.inr ⟨a, h, rfl⟩)
    rw [hmem]
    by_cases ha : a.val.val < 6
    · have hv' : via ≠ some a := fun h => (Nat.not_lt_of_ge (hv a h)) ha
      simp [owned, owner, ha, hv']
    · by_cases hv' : via = some a <;> simp [owned, owner, ha, hv']
  · simp [owned, owner, bottom, railInterval]

private def column (i : Fin 12) : Fin 104 := i.castLE (by decide)
private def firstMark (i : Fin 6) : Fin 52 := i.castLE (by decide)

@[simp] private theorem column_val (i : Fin 12) : (column i).val = i.val := rfl

private theorem owned_early (b k m : Fin 104) (via : Option kept)
    (s : Fin 2) (j : Fin 12) (hj : j.val < 11) :
    owned b k m via (MobiusPinwheel.rail s j) = {rail s (column j)} := by
  have hLast : (11 : Fin 12) ≠ j := by intro h; subst j; omega
  ext x
  rcases x with ⟨t, i⟩ | (a | t)
  · simp only [owned, mem_ofPred_eq, owner, mem_singleton_iff]
    by_cases hi : i.val < 11
    · simp only [dite_eq_left hi, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq]
      simp only [Fin.ext_iff, column_val]
    · have hne : i ≠ column j := fun h => hi (h.symm ▸ show (column j).val < 11 from hj)
      simp only [dite_eq_right hi]
      split_ifs <;> simp [hLast, hne]
  · simp only [owned, mem_ofPred_eq, owner, mem_singleton_iff]
    split_ifs <;> simp [hLast]
  · simp [owned, owner]

private theorem owned_mark (b k m : Fin 104) (via : Option kept) (i : Fin 6)
    (hi : firstMark i ∈ kept) :
    owned b k m via (MobiusPinwheel.vane i) = {vane ⟨firstMark i, hi⟩} := by
  ext x
  rcases x with ⟨s, j⟩ | (a | s)
  · simp only [owned, mem_ofPred_eq, owner, mem_singleton_iff]
    split_ifs <;> simp
  · simp only [owned, mem_ofPred_eq, owner, mem_singleton_iff]
    split_ifs <;> simp_all [firstMark, Subtype.ext_iff, Fin.ext_iff] <;> omega
  · simp [owned, owner]

private theorem owned_hub (b k m : Fin 104) (via : Option kept) (s : Fin 2) :
    owned b k m via (MobiusPinwheel.hub s) = {hub s} := by
  ext x
  rcases x with ⟨t, j⟩ | (a | t) <;> simp only [owned, mem_ofPred_eq, owner, mem_singleton_iff]
  · split_ifs <;> simp
  · split_ifs <;> simp
  · simp

private theorem owned_rail (b k m : Fin 104) (via : Option kept)
    (hb : 12 ≤ b.val) (hbk : b.val < k.val) (hkm : k.val < m.val)
    (hv : ∀ a, via = some a → 6 ≤ a.val.val) (s : Fin 2) (j : Fin 12) :
    rail s (column j) ∈ owned b k m via (MobiusPinwheel.rail s j) := by
  by_cases hj : j.val < 11
  · rw [owned_early b k m via s j hj]
    exact rfl
  · have hj' : j = 11 := Fin.ext (by have := j.isLt; omega)
    subst j
    rcases sides s with rfl | rfl
    · rw [owned_top b k m via hb hbk hkm]
      exact Or.inl (pinwheel_rail_mem_railInterval.mpr ⟨rfl, by decide, by change 11 ≤ b.val; omega⟩)
    · rw [owned_bottom b k m via hbk hv hb]
      exact Or.inl (Or.inl (pinwheel_rail_mem_railInterval.mpr ⟨rfl, by decide, by change 11 ≤ k.val; omega⟩))

private theorem top_connected {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    {b m : Fin 104} (hb : 12 ≤ b.val) (hjump : J.Adj (rail 0 b) (rail 1 m)) :
    (J.induce (top b m)).Connected := by
  have hm : m.val ≤ 103 := by have := m.isLt; omega
  exact connected_induce_union
    (pinwheel_railInterval_connected hJ 0 11 b (by omega)).preconnected
    (pinwheel_railInterval_connected hJ 1 m 103 hm).preconnected
    (pinwheel_rail_mem_railInterval.mpr ⟨rfl, by omega, le_rfl⟩) (pinwheel_rail_mem_railInterval.mpr ⟨rfl, le_rfl, hm⟩) hjump

private def returnAdj (J : SimpleGraph (PinwheelVertex kept)) (k : Fin 104) :
    Option kept → Prop
  | none => J.Adj (rail 1 k) (rail 0 k)
  | some a => J.Adj (rail 1 k) (vane a) ∧ J.Adj (vane a) (rail 0 k)

private theorem bottom_connected {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {k : Fin 104} (hk : 11 ≤ k.val) (via : Option kept)
    (h : returnAdj J k via) :
    (J.induce (bottom k via)).Connected := by
  have hk' : k.val ≤ 103 := by have := k.isLt; omega
  have hl := pinwheel_railInterval_connected hJ 1 11 k hk
  have hr := pinwheel_railInterval_connected hJ 0 k 103 hk'
  have hlmem : rail (kept := kept) 1 k ∈ railInterval 1 11 k.val := pinwheel_rail_mem_railInterval.mpr ⟨rfl, hk, le_rfl⟩
  have hrmem : rail (kept := kept) 0 k ∈ railInterval 0 k.val 103 := pinwheel_rail_mem_railInterval.mpr ⟨rfl, le_rfl, hk'⟩
  cases via with
  | none =>
    have he : bottom (kept := kept) k none = railInterval 1 11 k.val ∪ railInterval 0 k.val 103 := by
      ext x
      simp [bottom]
    rw [he]
    exact connected_induce_union hl.preconnected hr.preconnected hlmem hrmem h
  | some a =>
    change J.Adj (rail 1 k) (vane a) ∧ J.Adj (vane a) (rail 0 k) at h
    have he : bottom k (some a) = (railInterval 1 11 k.val ∪ {vane a}) ∪ railInterval 0 k.val 103 := by
      ext x
      simp [bottom]
    rw [he]
    have hL := connected_induce_union hl.preconnected (pinwheel_singleton_connected J (vane a)).preconnected
      hlmem (mem_singleton _) h.1
    exact connected_induce_union hL.preconnected hr.preconnected (Or.inr rfl) hrmem h.2

private theorem model_contact {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    (b k m : Fin 104) (via : Option kept) (hb : 12 ≤ b.val) (hbk : b.val < k.val)
    (hkm : k.val < m.val) (hv : ∀ a, via = some a → 6 ≤ a.val.val)
    (hM : ∀ i : Fin 6, firstMark i ∈ kept) {u v : out} (h : MobiusPinwheel.relation u v) :
    ∃ x ∈ owned b k m via u, ∃ y ∈ owned b k m via v, J.Adj x y := by
  rcases u with ⟨s, i⟩ | (i | a) <;> rcases v with ⟨t, j⟩ | (j | c) <;>
    try exact False.elim h
  · rcases h with ⟨rfl, hstep⟩ | ⟨hst, hi, hj⟩ | ⟨rfl, rfl, rfl, he⟩
    · have heq : column i + 1 = column j := by
        apply Fin.ext
        simp only [column, Fin.val_add, Fin.val_one, Fin.val_castLE, hstep]
        exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
      exact ⟨_, owned_rail b k m via hb hbk hkm hv s i, _,
        owned_rail b k m via hb hbk hkm hv s j, hJ (heq ▸ pinwheel_rim_adj kept s (column i))⟩
    · have hi' : i = 11 := Fin.ext (by omega)
      have hj' : j = 0 := Fin.ext hj
      subst i j
      refine ⟨rail t 103, ?_, _, owned_rail b k m via hb hbk hkm hv t 0,
        hJ (pinwheel_rim_adj kept t 103)⟩
      rcases sides s with rfl | rfl <;> rcases sides t with rfl | rfl
      · exact (hst rfl).elim
      · rw [owned_top b k m via hb hbk hkm]
        exact Or.inr (pinwheel_rail_mem_railInterval.mpr ⟨rfl, by have := m.isLt; omega, le_rfl⟩)
      · rw [owned_bottom b k m via hbk hv hb]
        exact Or.inr (pinwheel_rail_mem_railInterval.mpr ⟨rfl, by have := k.isLt; omega, le_rfl⟩)
      · exact (hst rfl).elim
    · exact ⟨_, owned_rail b k m via hb hbk hkm hv 0 i, _,
        owned_rail b k m via hb hbk hkm hv 1 i, hJ (pinwheel_even_rung_adj kept _ he)⟩
  · have heq : column i = markedColumn (firstMark j) := Fin.ext h
    refine ⟨_, owned_rail b k m via hb hbk hkm hv s i, vane ⟨firstMark j, hM j⟩, ?_, ?_⟩
    · rw [owned_mark b k m via j (hM j)]
      exact rfl
    · exact hJ (heq.symm ▸ pinwheel_vane_adj s ⟨firstMark j, hM j⟩)
  · refine ⟨vane ⟨firstMark i, hM i⟩, ?_, hub c, ?_, hJ (pinwheel_hub_adj ⟨firstMark i, hM i⟩ c)⟩
    · rw [owned_mark b k m via i (hM i)]
      exact rfl
    · rw [owned_hub b k m via c]
      exact rfl

private theorem mobius_of_rail_jump_with_return
    {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J) {b k m : Fin 104}
    (hb : 12 ≤ b.val) (hbk : b.val < k.val) (hkm : k.val < m.val)
    (hM : ∀ i : Fin 6, firstMark i ∈ kept)
    (hjump : J.Adj (rail 0 b) (rail 1 m))
    (via : Option kept) (hv : ∀ a, via = some a → 6 ≤ a.val.val)
    (hret : returnAdj J k via) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  refine ⟨⟨owned b k m via, ?_, ?_, ?_⟩⟩
  · rintro (⟨s, j⟩ | (i | a))
    · by_cases hj : j.val < 11
      · rw [owned_early b k m via s j hj]
        exact pinwheel_singleton_connected _ _
      · have hj' : j = 11 := Fin.ext (by have := j.isLt; omega)
        subst j
        rcases sides s with rfl | rfl
        · rw [owned_top b k m via hb hbk hkm]
          exact top_connected hJ hb hjump
        · rw [owned_bottom b k m via hbk hv hb]
          exact bottom_connected hJ (by omega) via hret
    · rw [owned_mark b k m via i (hM i)]
      exact pinwheel_singleton_connected _ _
    · rw [owned_hub b k m via a]
      exact pinwheel_singleton_connected _ _
  · intro i j hij
    exact Set.disjoint_left.mpr (fun _ hi hj => hij (Option.some.inj (hi.symm.trans hj)))
  · intro u v h
    rcases h.2 with h | h
    · exact model_contact hJ b k m via hb hbk hkm hv hM h
    · obtain ⟨y, hy, x, hx, hyx⟩ := model_contact hJ b k m via hb hbk hkm hv hM h
      exact ⟨x, hx, y, hy, hyx.symm⟩

/-- An opposite-rail jump at columns `b` and `m` gives a Möbius
two-pinwheel if the first six vanes survive and a rung between
`b` and `m` can be used for the other return. -/
theorem mobius_of_normalized_rail_jump {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {b k m : Fin 104} (hb : 12 ≤ b.val)
    (hbk : b.val < k.val) (hkm : k.val < m.val)
    (hM : ∀ i : Fin 6, (i.castLE (by decide : 6 ≤ 52)) ∈ kept)
    (hjump : J.Adj (.inl (0, b)) (.inl (1, m)))
    (hSpare : k.val % 2 = 0 ∨ ∃ a : kept, markedColumn a.val = k) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  rcases hSpare with he | ⟨a, ha⟩
  · exact mobius_of_rail_jump_with_return hJ hb hbk hkm hM hjump none (by simp)
      (hJ (pinwheel_even_rung_adj kept k he).symm)
  · refine mobius_of_rail_jump_with_return hJ hb hbk hkm hM hjump (some a) ?_ ?_
    · intro a' h
      have hEq : a = a' := Option.some.inj h
      subst a'
      have hk' := congrArg Fin.val ha
      change 2 * a.val.val + 1 = k.val at hk'
      omega
    · exact ⟨hJ (ha ▸ pinwheel_vane_adj 1 a), hJ (ha ▸ (pinwheel_vane_adj 0 a).symm)⟩

theorem hasK7Minor_of_normalized_rail_jump {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {b k m : Fin 104} (hb : 12 ≤ b.val)
    (hbk : b.val < k.val) (hkm : k.val < m.val)
    (hM : ∀ i : Fin 6, (i.castLE (by decide : 6 ≤ 52)) ∈ kept)
    (hjump : J.Adj (.inl (0, b)) (.inl (1, m)))
    (hSpare : k.val % 2 = 0 ∨ ∃ a : kept, markedColumn a.val = k) : HasK7Minor J :=
  MobiusPinwheel.twelve_hasK7Minor.trans (mobius_of_normalized_rail_jump hJ hb hbk hkm hM hjump hSpare)

/-- Every intervening column supplies a return. A marked column
whose vane was omitted has its ordinary rung available. -/
theorem mobius_of_normalized_remote_rail_jump {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {b m : Fin 104} (hb : 12 ≤ b.val)
    (hbm : b.val + 2 ≤ m.val)
    (hM : ∀ i : Fin 6, (i.castLE (by decide : 6 ≤ 52)) ∈ kept)
    (hjump : J.Adj (.inl (0, b)) (.inl (1, m))) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  let k : Fin 104 := ⟨b.val + 1, by have := m.isLt; omega⟩
  have hbk : b.val < k.val := by dsimp [k]; omega
  have hkm : k.val < m.val := by dsimp [k]; omega
  by_cases he : ∃ a : kept, markedColumn a.val = k
  · exact mobius_of_normalized_rail_jump hJ hb hbk hkm hM hjump (Or.inr he)
  · have hu : unmarked kept (.rung k) := by
      intro a ha
      exact he ⟨a, (OrdinaryPinwheel.LadderEdge.rung.inj ha).symm⟩
    have hadj : (pinwheel kept).Adj (rail 0 k) (rail 1 k) :=
      ⟨by simp, Or.inl ⟨.rung k, hu, rfl, rfl⟩⟩
    exact mobius_of_rail_jump_with_return hJ hb hbk hkm hM hjump none (by simp) (hJ hadj.symm)

end Paper2.ExtNT2016
