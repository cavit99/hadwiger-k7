module

public import Paper2.ExtNT2016.RailJump

/-! A pair of crossing joins on one ring supplies both twisted
returns, preserving any six chosen vanes on the complementary strip. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {kept : Set (Fin 52)}

private abbrev rail (s : Fin 2) (i : Fin 104) : PinwheelVertex kept := .inl (s, i)
private abbrev vane (q : kept) : PinwheelVertex kept := .inr (.inl q)
private abbrev hub (s : Fin 2) : PinwheelVertex kept := .inr (.inr s)
private abbrev out := MobiusPinwheel.Vertex 12

private theorem side_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  fin_cases s <;> decide

private def rungCore (k : Fin 104) : Set (PinwheelVertex kept) :=
  ({rail 0 k} ∪ {rail 1 k}) ∪ {x | ∃ q : kept, markedColumn q.val = k ∧ x = vane q}

private theorem rail_mem_rungCore (s : Fin 2) {i k : Fin 104} :
    rail (kept := kept) s i ∈ rungCore k ↔ i = k := by
  rcases side_cases s with rfl | rfl <;> simp [rungCore]

private theorem vane_mem_rungCore (q : kept) (k : Fin 104) :
    vane q ∈ rungCore k ↔ markedColumn q.val = k := by
  constructor
  · rintro ((h | h) | ⟨q', hq, he⟩)
    · cases h
    · cases h
    · exact (Sum.inl.inj (Sum.inr.inj he) : q = q').symm ▸ hq
  · intro h
    exact Or.inr ⟨q, h, rfl⟩

private theorem hub_not_mem_rungCore (s : Fin 2) (k : Fin 104) :
    hub (kept := kept) s ∉ rungCore k := by
  rintro ((h | h) | ⟨q, _, h⟩) <;> cases h

private theorem markedColumn_inj : Function.Injective markedColumn := by
  intro q r h
  have he := congrArg Fin.val h
  change 2 * q.val + 1 = 2 * r.val + 1 at he
  exact Fin.ext (by omega)

private theorem rungCore_connected {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) (k : Fin 104) : (J.induce (rungCore k)).Connected := by
  by_cases h : ∃ q : kept, markedColumn q.val = k
  · obtain ⟨q, hq⟩ := h
    have he : rungCore k = ({rail 0 k} ∪ {vane q}) ∪ {rail 1 k} := by
      ext x
      rcases x with ⟨s, i⟩ | (r | t)
      · rcases side_cases s with rfl | rfl <;> simp [rail_mem_rungCore]
      · rw [vane_mem_rungCore]
        simp only [mem_union, mem_singleton_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          false_or, or_false]
        exact ⟨fun h => Subtype.ext (markedColumn_inj (h.trans hq.symm)),
          fun h => h.symm ▸ hq⟩
      · simp [hub_not_mem_rungCore]
    rw [he]
    have h₀ := hJ (hq ▸ pinwheel_vane_adj 0 q)
    have h₁ := hJ (hq ▸ pinwheel_vane_adj 1 q)
    have hL := connected_induce_union (pinwheel_singleton_connected J (rail 0 k)).preconnected
      (pinwheel_singleton_connected J (vane q)).preconnected rfl rfl h₀
    exact connected_induce_union hL.preconnected
      (pinwheel_singleton_connected J (rail 1 k)).preconnected (Or.inr rfl) rfl h₁.symm
  · have hu : unmarked kept (.rung k) := by
      intro q hq
      exact h ⟨q, (OrdinaryPinwheel.LadderEdge.rung.inj hq).symm⟩
    have ha : (pinwheel kept).Adj (rail 0 k) (rail 1 k) :=
      ⟨by simp, Or.inl ⟨.rung k, hu, rfl, rfl⟩⟩
    have he : rungCore (kept := kept) k = {rail 0 k} ∪ {rail 1 k} := by
      ext x
      simp only [rungCore, mem_union, mem_ofPred_eq]
      exact ⟨fun hx => hx.resolve_right (fun ⟨q, hq, _⟩ => h ⟨q, hq⟩), Or.inl⟩
    rw [he]
    exact connected_induce_union (pinwheel_singleton_connected J (rail 0 k)).preconnected
      (pinwheel_singleton_connected J (rail 1 k)).preconnected rfl rfl (hJ ha)

private def markAt (i : Fin 12) : Fin 6 := ⟨i.val / 2, by omega⟩

private def column (m : Fin 6 → kept) (i : Fin 12) : Fin 104 :=
  ⟨2 * (m (markAt i)).val.val + i.val % 2, by
    have := (m (markAt i)).val.isLt
    omega⟩

@[simp] private theorem column_val (m : Fin 6 → kept) (i : Fin 12) :
    (column m i).val = 2 * (m (markAt i)).val.val + i.val % 2 := rfl

private theorem column_mono (m : Fin 6 → kept) (hm : StrictMono fun i : Fin 6 => (m i).val.val) :
    StrictMono (column m) := by
  intro i j hij
  have h : i.val < j.val := hij
  change (column m i).val < (column m j).val
  simp only [column_val]
  by_cases he : i.val / 2 = j.val / 2
  · rw [show markAt i = markAt j from Fin.ext he]
    omega
  · have hidx : markAt i < markAt j := show i.val / 2 < j.val / 2 by omega
    have ha := hm hidx
    change (m (markAt i)).val.val < (m (markAt j)).val.val at ha
    omega

private theorem column_mark (m : Fin 6 → kept) {i : Fin 12} {q : Fin 6}
    (he : i.val = 2 * q.val + 1) : column m i = markedColumn (m q).val := by
  have hq : markAt i = q := Fin.ext (by change i.val / 2 = q.val; omega)
  apply Fin.ext
  rw [column_val, hq]
  change 2 * (m q).val.val + i.val % 2 = 2 * (m q).val.val + 1
  omega

private theorem column_even (m : Fin 6 → kept) (i : Fin 12)
    (he : i.val % 2 = 0) : (column m i).val % 2 = 0 := by
  rw [column_val, he]
  omega

private theorem next_val {i : Fin 12} (hi : i.val < 11) :
    (i + 1).val = i.val + 1 := by
  rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]

private def left (m : Fin 6 → kept) (i : Fin 12) : Fin 104 :=
  if i = 0 then 0 else column m i

private def right (m : Fin 6 → kept) (i : Fin 12) : Fin 104 :=
  ⟨(column m (i + 1)).val - 1, (Nat.sub_le _ _).trans_lt (column m (i + 1)).isLt⟩

private theorem left_le_column (m : Fin 6 → kept) (i : Fin 12) :
    (left m i).val ≤ (column m i).val := by
  by_cases hi : i = 0 <;> simp [left, hi]

private theorem column_le_right (m : Fin 6 → kept) (hm : StrictMono fun i : Fin 6 => (m i).val.val)
    (i : Fin 12) (hi : i.val < 11) :
    (column m i).val ≤ (right m i).val := by
  have hs : i < i + 1 := by change i.val < (i + 1).val; rw [next_val hi]; omega
  exact Nat.le_sub_one_of_lt (column_mono m hm hs)

private theorem right_lt_last (m : Fin 6 → kept) (hm : StrictMono fun i : Fin 6 => (m i).val.val)
    (i : Fin 12) (hi : i.val < 11) :
    (right m i).val < (column m 11).val := by
  have hnext : i + 1 ≤ (11 : Fin 12) := by change (i + 1).val ≤ 11; rw [next_val hi]; omega
  have hle := column_mono m hm |>.monotone hnext
  have hpos := column_mono m hm (show i < 11 from hi)
  change (column m (i + 1)).val - 1 < (column m 11).val
  change (column m (i + 1)).val ≤ (column m 11).val at hle
  change (column m i).val < (column m 11).val at hpos
  omega

private structure RimFrame (kept : Set (Fin 52)) where
  mark : Fin 6 → kept
  mono : StrictMono fun i : Fin 6 => (mark i).val.val
  a : Fin 104
  b : Fin 104
  c : Fin 104
  d : Fin 104
  last_le_a : (markedColumn (mark 5).val).val ≤ a.val
  ab : a.val < b.val
  bc : b.val < c.val
  cd : c.val < d.val

namespace RimFrame

private theorem last_le (F : RimFrame kept) : (column F.mark 11).val ≤ F.a.val :=
  (column_mark F.mark (i := 11) (q := 5) (by decide)).symm ▸ F.last_le_a

private def firstTail (F : RimFrame kept) : Set (PinwheelVertex kept) :=
  (railInterval 0 (column F.mark 11).val F.a.val ∪ rungCore F.c) ∪ railInterval 1 F.c.val 103

private def secondTail (F : RimFrame kept) : Set (PinwheelVertex kept) :=
  (railInterval 1 (column F.mark 11).val F.b.val ∪ rungCore F.b) ∪ railInterval 0 F.d.val 103

private def railBag (F : RimFrame kept) (s : Fin 2) (i : Fin 12) : Set (PinwheelVertex kept) :=
  if i.val < 11 then railInterval s (left F.mark i).val (right F.mark i).val
  else if s = 0 then F.firstTail else F.secondTail

private def bag (F : RimFrame kept) : out → Set (PinwheelVertex kept)
  | .inl (s, i) => F.railBag s i
  | .inr (.inl q) => {vane (F.mark q)}
  | .inr (.inr s) => {hub s}

private theorem rail_mem_firstTail (F : RimFrame kept) (s : Fin 2) (i : Fin 104) :
    rail (kept := kept) s i ∈ F.firstTail ↔
      (s = 0 ∧ (column F.mark 11).val ≤ i.val ∧ i.val ≤ F.a.val) ∨ i = F.c ∨
        (s = 1 ∧ F.c.val ≤ i.val ∧ i.val ≤ 103) := by
  simp only [firstTail, mem_union, pinwheel_rail_mem_railInterval, rail_mem_rungCore, or_assoc]

private theorem rail_mem_secondTail (F : RimFrame kept) (s : Fin 2) (i : Fin 104) :
    rail (kept := kept) s i ∈ F.secondTail ↔
      (s = 1 ∧ (column F.mark 11).val ≤ i.val ∧ i.val ≤ F.b.val) ∨ i = F.b ∨
        (s = 0 ∧ F.d.val ≤ i.val ∧ i.val ≤ 103) := by
  simp only [secondTail, mem_union, pinwheel_rail_mem_railInterval, rail_mem_rungCore, or_assoc]

private theorem vane_not_mem_railInterval (q : kept) (s : Fin 2) (l r : ℕ) :
    vane q ∉ railInterval s l r := by
  rintro ⟨i, _, _, h⟩
  cases h

private theorem hub_not_mem_railInterval (t s : Fin 2) (l r : ℕ) :
    hub (kept := kept) t ∉ railInterval s l r := by
  rintro ⟨i, _, _, h⟩
  cases h

private theorem vane_mem_firstTail (F : RimFrame kept) (q : kept) :
    vane q ∈ F.firstTail ↔ markedColumn q.val = F.c := by
  simp [firstTail, vane_not_mem_railInterval, vane_mem_rungCore]

private theorem vane_mem_secondTail (F : RimFrame kept) (q : kept) :
    vane q ∈ F.secondTail ↔ markedColumn q.val = F.b := by
  simp [secondTail, vane_not_mem_railInterval, vane_mem_rungCore]

private theorem hub_not_mem_railBag (F : RimFrame kept) (t s : Fin 2) (i : Fin 12) :
    hub (kept := kept) t ∉ F.railBag s i := by
  simp only [railBag]
  split_ifs <;> simp [firstTail, secondTail, hub_not_mem_railInterval, hub_not_mem_rungCore]

private theorem mark_not_mem_railBag (F : RimFrame kept) (q : Fin 6) (s : Fin 2) (i : Fin 12) :
    vane (F.mark q) ∉ F.railBag s i := by
  have hm : (markedColumn (F.mark q).val).val ≤ F.a.val := by
    have hle := F.mono.monotone (show q ≤ 5 from by have := q.isLt; omega)
    have ha := F.last_le_a
    change 2 * (F.mark q).val.val + 1 ≤ F.a.val
    change 2 * (F.mark 5).val.val + 1 ≤ F.a.val at ha
    omega
  have hb := F.ab
  have hc := F.bc
  simp only [railBag]
  split_ifs
  · exact vane_not_mem_railInterval _ _ _ _
  · rw [vane_mem_firstTail]
    intro h
    have := congrArg Fin.val h
    omega
  · rw [vane_mem_secondTail]
    intro h
    have := congrArg Fin.val h
    omega

private theorem early_disjoint_lt (F : RimFrame kept) {s t : Fin 2} {i j : Fin 12} (hi : i.val < 11)
    (hj : j.val < 11) (hij : i < j) : Disjoint (F.railBag s i) (F.railBag t j) := by
  have hnext : i + 1 ≤ j := by
    change (i + 1).val ≤ j.val
    rw [next_val hi]
    exact hij
  have hj' : j ≠ 0 := fun h => by have h' : i.val < j.val := hij; subst j; omega
  have hlt : (right F.mark i).val < (left F.mark j).val := by
    have hmono := (column_mono F.mark F.mono).monotone hnext
    have hstrict := column_mono F.mark F.mono hij
    rw [left, ite_eq_right hj']
    change (column F.mark (i + 1)).val - 1 < (column F.mark j).val
    change (column F.mark (i + 1)).val ≤ (column F.mark j).val at hmono
    change (column F.mark i).val < (column F.mark j).val at hstrict
    omega
  rw [railBag, ite_eq_left hi, railBag, ite_eq_left hj]
  apply Set.disjoint_left.mpr
  rintro x ⟨k, _, hk, rfl⟩ hx
  exact (hlt.trans_le (pinwheel_rail_mem_railInterval.mp hx).2.1).not_ge hk

private theorem early_disjoint_last (F : RimFrame kept) {s t : Fin 2} {i : Fin 12} (hi : i.val < 11) :
    Disjoint (F.railBag s i) (F.railBag t 11) := by
  have hi' := right_lt_last F.mark F.mono i hi
  have ht := F.last_le
  have hab := F.ab
  have hbc := F.bc
  have hcd := F.cd
  rw [railBag, ite_eq_left hi, railBag]
  simp only [show ¬ (11 : Fin 12).val < 11 by decide, ite_false]
  apply Set.disjoint_left.mpr
  rintro x ⟨k, _, hk, rfl⟩ hx
  by_cases he : t = 0
  · rw [ite_eq_left he, rail_mem_firstTail] at hx
    rcases hx with ⟨_, hl, _⟩ | h | ⟨_, hl, _⟩
    · omega
    · have := congrArg Fin.val h
      omega
    · omega
  · rw [ite_eq_right he, rail_mem_secondTail] at hx
    rcases hx with ⟨_, hl, _⟩ | h | ⟨_, hl, _⟩
    · omega
    · have := congrArg Fin.val h
      omega
    · omega

private theorem tails_disjoint (F : RimFrame kept) : Disjoint F.firstTail F.secondTail := by
  have hab := F.ab
  have hbc := F.bc
  have hcd := F.cd
  apply Set.disjoint_left.mpr
  rintro (⟨s, i⟩ | (q | t)) hx hy
  · rw [rail_mem_firstTail] at hx
    rw [rail_mem_secondTail] at hy
    rcases hx with ⟨rfl, _, hx⟩ | rfl | ⟨rfl, hx, _⟩ <;>
      rcases hy with ⟨he, hy, hy'⟩ | he | ⟨he, hy, hy'⟩
    all_goals first | contradiction | (have := congrArg Fin.val he; omega)
  · have h₁ := (F.vane_mem_firstTail q).mp hx
    have h₂ := (F.vane_mem_secondTail q).mp hy
    have := congrArg Fin.val (h₁.symm.trans h₂)
    omega
  · simp [firstTail, hub_not_mem_railInterval, hub_not_mem_rungCore] at hx

private theorem railBags_disjoint (F : RimFrame kept) {s t : Fin 2} {i j : Fin 12}
    (h : (s, i) ≠ (t, j)) : Disjoint (F.railBag s i) (F.railBag t j) := by
  by_cases hi : i.val < 11
  · by_cases hj : j.val < 11
    · by_cases he : i = j
      · subst j
        have hs : s ≠ t := fun he => h (congrArg (fun s => (s, i)) he)
        rw [railBag, ite_eq_left hi, railBag, ite_eq_left hi]
        exact Set.disjoint_left.mpr (by
          rintro x ⟨k, _, _, rfl⟩ hx
          exact hs (pinwheel_rail_mem_railInterval.mp hx).1)
      · rcases lt_or_gt_of_ne he with hij | hji
        · exact F.early_disjoint_lt hi hj hij
        · exact (F.early_disjoint_lt hj hi hji).symm
    · have hj' : j = 11 := Fin.ext (by have := j.isLt; omega)
      subst j
      exact F.early_disjoint_last hi
  · have hi' : i = 11 := Fin.ext (by have := i.isLt; omega)
    subst i
    by_cases hj : j.val < 11
    · exact (F.early_disjoint_last hj).symm
    · have hj' : j = 11 := Fin.ext (by have := j.isLt; omega)
      subst j
      have hst : s ≠ t := fun he => h (congrArg (fun s => (s, 11)) he)
      rcases side_cases s with rfl | rfl <;> rcases side_cases t with rfl | rfl
      · exact (hst rfl).elim
      · exact F.tails_disjoint
      · exact F.tails_disjoint.symm
      · exact (hst rfl).elim

private theorem bag_disjoint (F : RimFrame kept) : Pairwise (fun u v : out => Disjoint (F.bag u) (F.bag v)) := by
  rintro (⟨s, i⟩ | (q | t)) (⟨r, j⟩ | (p | v)) h
  · exact F.railBags_disjoint (fun he => h (congrArg Sum.inl he))
  · exact Set.disjoint_left.mpr (fun _ hx hy => F.mark_not_mem_railBag p s i (hy ▸ hx))
  · exact Set.disjoint_left.mpr (fun _ hx hy => F.hub_not_mem_railBag v s i (hy ▸ hx))
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have he : x = vane (F.mark q) := hx
    exact F.mark_not_mem_railBag q r j (he ▸ hy)
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have he : F.mark q = F.mark p := Sum.inl.inj (Sum.inr.inj (hx.symm.trans hy))
    exact h (congrArg MobiusPinwheel.vane (F.mono.injective (congrArg (fun a : kept => a.val.val) he)))
  · apply Set.disjoint_left.mpr
    intro x hx hy
    cases (show vane (F.mark q) = hub v from hx.symm.trans hy)
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have he : x = hub t := hx
    exact F.hub_not_mem_railBag t r j (he ▸ hy)
  · apply Set.disjoint_left.mpr
    intro x hx hy
    cases (show hub t = vane (F.mark p) from hx.symm.trans hy)
  · exact Set.disjoint_left.mpr (by
      rintro x hx hy
      exact h (congrArg MobiusPinwheel.hub (Sum.inr.inj (Sum.inr.inj (hx.symm.trans hy)))))

private theorem anchor_mem (F : RimFrame kept) (s : Fin 2) (i : Fin 12) :
    rail s (column F.mark i) ∈ F.railBag s i := by
  by_cases hi : i.val < 11
  · rw [railBag, ite_eq_left hi]
    exact pinwheel_rail_mem_railInterval.mpr
      ⟨rfl, left_le_column F.mark i, column_le_right F.mark F.mono i hi⟩
  · have hi' : i = 11 := Fin.ext (by have := i.isLt; omega)
    subst i
    have hL := F.last_le
    have hab := F.ab
    rcases side_cases s with rfl | rfl
    · exact (F.rail_mem_firstTail 0 _).mpr (Or.inl ⟨rfl, le_rfl, hL⟩)
    · exact (F.rail_mem_secondTail 1 _).mpr (Or.inl ⟨rfl, le_rfl, hL.trans hab.le⟩)

private theorem first_connected (F : RimFrame kept) {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    (hc : J.Adj (rail 0 F.a) (rail 0 F.c)) : (J.induce F.firstTail).Connected := by
  have hc' : F.c.val ≤ 103 := by have := F.c.isLt; omega
  have hL := pinwheel_railInterval_connected hJ 0 (column F.mark 11) F.a F.last_le
  have hR := pinwheel_railInterval_connected hJ 1 F.c 103 hc'
  have hM := rungCore_connected hJ F.c
  have hLM := connected_induce_union hL.preconnected hM.preconnected
    (pinwheel_rail_mem_railInterval.mpr ⟨rfl, F.last_le, le_rfl⟩)
    ((rail_mem_rungCore 0).mpr rfl) hc
  exact induce_union_connected hLM.preconnected hR.preconnected
    ⟨rail 1 F.c, Or.inr ((rail_mem_rungCore 1).mpr rfl),
      pinwheel_rail_mem_railInterval.mpr ⟨rfl, le_rfl, hc'⟩⟩

private theorem second_connected (F : RimFrame kept) {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    (hd : J.Adj (rail 0 F.b) (rail 0 F.d)) : (J.induce F.secondTail).Connected := by
  have hab := F.last_le.trans F.ab.le
  have hd' : F.d.val ≤ 103 := by have := F.d.isLt; omega
  have hL := pinwheel_railInterval_connected hJ 1 (column F.mark 11) F.b hab
  have hR := pinwheel_railInterval_connected hJ 0 F.d 103 hd'
  have hM := rungCore_connected hJ F.b
  have hLM := induce_union_connected hL.preconnected hM.preconnected
    ⟨rail 1 F.b, pinwheel_rail_mem_railInterval.mpr ⟨rfl, hab, le_rfl⟩,
      (rail_mem_rungCore 1).mpr rfl⟩
  exact connected_induce_union hLM.preconnected hR.preconnected
    (Or.inr ((rail_mem_rungCore 0).mpr rfl)) (pinwheel_rail_mem_railInterval.mpr ⟨rfl, le_rfl, hd'⟩) hd

private theorem bag_connected (F : RimFrame kept) {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    (hc : J.Adj (rail 0 F.a) (rail 0 F.c)) (hd : J.Adj (rail 0 F.b) (rail 0 F.d)) (x : out) :
    (J.induce (F.bag x)).Connected := by
  rcases x with ⟨s, i⟩ | (q | t)
  · change (J.induce (F.railBag s i)).Connected
    by_cases hi : i.val < 11
    · rw [railBag, ite_eq_left hi]
      exact pinwheel_railInterval_connected hJ s _ _
        ((left_le_column F.mark i).trans (column_le_right F.mark F.mono i hi))
    · have hi' : i = 11 := Fin.ext (by have := i.isLt; omega)
      subst i
      rcases side_cases s with rfl | rfl
      · exact F.first_connected hJ hc
      · exact F.second_connected hJ hd
  · exact pinwheel_singleton_connected J (vane (F.mark q))
  · exact pinwheel_singleton_connected J (hub t)

private theorem step_contact (F : RimFrame kept) {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    (s : Fin 2) {i j : Fin 12} (h : i.val + 1 = j.val) :
    ∃ x ∈ F.railBag s i, ∃ y ∈ F.railBag s j, J.Adj x y := by
  have hi : i.val < 11 := by have := j.isLt; omega
  have hj : i + 1 = j := Fin.ext ((next_val hi).trans h)
  have hpos := column_mono F.mark F.mono (show i < j from by change i.val < j.val; omega)
  have hr : right F.mark i + 1 = column F.mark j := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one]
    change (((column F.mark (i + 1)).val - 1) + 1) % 104 = (column F.mark j).val
    rw [hj]
    have hp : 0 < (column F.mark j).val := Nat.zero_lt_of_lt hpos
    rw [Nat.sub_add_cancel hp, Nat.mod_eq_of_lt (column F.mark j).isLt]
  refine ⟨rail s (right F.mark i), ?_, rail s (column F.mark j), F.anchor_mem s j, ?_⟩
  · rw [railBag, ite_eq_left hi]
    exact pinwheel_rail_mem_railInterval.mpr
      ⟨rfl, (left_le_column F.mark i).trans (column_le_right F.mark F.mono i hi), le_rfl⟩
  · exact hJ (hr ▸ pinwheel_rim_adj kept s (right F.mark i))

private theorem wrap_contact (F : RimFrame kept) {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    {s t : Fin 2} (hst : s ≠ t) :
    ∃ x ∈ F.railBag s 11, ∃ y ∈ F.railBag t 0, J.Adj x y := by
  have hzero : rail t (0 : Fin 104) ∈ F.railBag t 0 := by
    exact pinwheel_rail_mem_railInterval.mpr ⟨rfl, le_rfl, Nat.zero_le _⟩
  refine ⟨rail t 103, ?_, rail t 0, hzero, hJ (pinwheel_rim_adj kept t 103)⟩
  rcases side_cases s with rfl | rfl <;> rcases side_cases t with rfl | rfl
  · exact (hst rfl).elim
  · exact (F.rail_mem_firstTail 1 103).mpr (Or.inr (Or.inr ⟨rfl, by have := F.c.isLt; omega, le_rfl⟩))
  · exact (F.rail_mem_secondTail 0 103).mpr (Or.inr (Or.inr ⟨rfl, by have := F.d.isLt; omega, le_rfl⟩))
  · exact (hst rfl).elim

private theorem bag_contact (F : RimFrame kept) {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    {u v : out} (h : MobiusPinwheel.relation u v) :
    ∃ x ∈ F.bag u, ∃ y ∈ F.bag v, J.Adj x y := by
  rcases u with ⟨s, i⟩ | (i | a) <;> rcases v with ⟨t, j⟩ | (j | b) <;>
    try exact False.elim h
  · rcases h with ⟨rfl, hstep⟩ | ⟨hst, hi, hj⟩ | ⟨rfl, rfl, rfl, he⟩
    · exact F.step_contact hJ s hstep
    · have hi' : i = 11 := Fin.ext (by omega)
      have hj' : j = 0 := Fin.ext hj
      subst i j
      exact F.wrap_contact hJ hst
    · exact ⟨_, F.anchor_mem 0 i, _, F.anchor_mem 1 i,
        hJ (pinwheel_even_rung_adj kept _ (column_even F.mark i he))⟩
  · have he := column_mark F.mark h
    exact ⟨_, F.anchor_mem s i, vane (F.mark j), rfl,
      hJ (he.symm ▸ pinwheel_vane_adj s (F.mark j))⟩
  · exact ⟨vane (F.mark i), rfl, hub b, rfl, hJ (pinwheel_hub_adj (F.mark i) b)⟩

end RimFrame

/-- A normalized ring cross admits a Möbius two-pinwheel once six
retained marked rungs in order precede its first foot. -/
theorem mobius_of_ordered_ring_cross {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {a b c d : Fin 104}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (m : Fin 6 → kept) (hm : StrictMono fun i : Fin 6 => (m i).val.val)
    (hmark : (markedColumn (m 5).val).val ≤ a.val)
    (h₀ : J.Adj (.inl (0, a)) (.inl (0, c)))
    (h₁ : J.Adj (.inl (0, b)) (.inl (0, d))) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  let F : RimFrame kept := ⟨m, hm, a, b, c, d, hmark, hab, hbc, hcd⟩
  refine ⟨⟨F.bag, F.bag_connected hJ h₀ h₁, F.bag_disjoint, ?_⟩⟩
  intro u v h
  rcases h.2 with h | h
  · exact F.bag_contact hJ h
  · obtain ⟨y, hy, x, hx, he⟩ := F.bag_contact hJ h
    exact ⟨x, hx, y, hy, he.symm⟩

theorem hasK7Minor_of_ordered_ring_cross {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {a b c d : Fin 104}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (m : Fin 6 → kept) (hm : StrictMono fun i : Fin 6 => (m i).val.val)
    (hmark : (markedColumn (m 5).val).val ≤ a.val)
    (h₀ : J.Adj (.inl (0, a)) (.inl (0, c)))
    (h₁ : J.Adj (.inl (0, b)) (.inl (0, d))) : HasK7Minor J :=
  MobiusPinwheel.twelve_hasK7Minor.trans (mobius_of_ordered_ring_cross hJ hab hbc hcd m hm hmark h₀ h₁)

/-- The first twelve marked columns contain six usable vanes when
at most three vanes were omitted. -/
theorem mobius_of_ordered_ring_cross_of_few_omissions {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {a b c d : Fin 104} (ha : 23 ≤ a.val)
    (hab : a.val < b.val) (hbc : b.val < c.val) (hcd : c.val < d.val)
    (hkept : keptᶜ.ncard ≤ 3)
    (h₀ : J.Adj (.inl (0, a)) (.inl (0, c)))
    (h₁ : J.Adj (.inl (0, b)) (.inl (0, d))) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  classical
  let cols := Finset.univ.map (Fin.castLEEmb (by decide : 12 ≤ 52))
  let good := cols.filter (· ∈ kept)
  have hcols : cols.card = 12 := by simp [cols]
  have hbad : (cols.filter (· ∉ kept)).card ≤ 3 := by
    have hsub : (↑(cols.filter (· ∉ kept)) : Set (Fin 52)) ⊆ keptᶜ := by
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hcard := Set.ncard_le_ncard hsub
    rw [ncard_coe_finset] at hcard
    exact hcard.trans hkept
  have hparts := Finset.card_filter_add_card_filter_not (s := cols) (· ∈ kept)
  have hgood : 6 ≤ good.card := by
    change 6 ≤ (cols.filter (· ∈ kept)).card
    omega
  let emb := good.orderEmbOfFin (rfl : good.card = good.card)
  let pick (i : Fin 6) := emb (i.castLE hgood)
  have hmem (i : Fin 6) : pick i ∈ good := good.orderEmbOfFin_mem rfl _
  let m (i : Fin 6) : kept := ⟨pick i, (Finset.mem_filter.mp (hmem i)).2⟩
  have hm : StrictMono fun i : Fin 6 => (m i).val.val := by
    intro i j hij
    exact emb.strictMono (show i.castLE hgood < j.castLE hgood from hij)
  have hmark : (markedColumn (m 5).val).val ≤ a.val := by
    obtain ⟨j, _, he⟩ := Finset.mem_map.mp (Finset.mem_filter.mp (hmem 5)).1
    have hj := j.isLt
    have he := congrArg Fin.val he
    change j.val = (m 5).val.val at he
    change 2 * (m 5).val.val + 1 ≤ a.val
    omega
  exact mobius_of_ordered_ring_cross hJ hab hbc hcd m hm hmark h₀ h₁

end Paper2.ExtNT2016
