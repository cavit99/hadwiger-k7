import Section6Pilot.SlotCheck
import Section6Pilot.BasicExact
import Section6Pilot.BasicSpare
import Section6Pilot.TradeIndexSelector

/-! Fast bitmask-based filtering on `Attach<g>.raw` for exact-block, spare,
trade-selector, and stable-end opposite-side clauses. Avoids evaluating Finset
predicates over `decode ws`. -/
namespace Section6Pilot.RawIndex
open C21 C21.Graph Finset Family Section6Pilot.Membership IndexBasic SlotCheck Section6Pilot.Hub
open scoped Classical

theorem decode_key (x : Nat) : Joint.decode (key x) = Joint.decode x := by
  ext i
  simp only [Joint.mem_decode, key, Nat.testBit_and]
  have h : (127 : Nat).testBit i.val = true := by fin_cases i <;> decide
  simp [h]

theorem key_eq_of_decode_eq {x y : Nat} (h : Joint.decode x = Joint.decode y) :
    key x = key y := by
  have h127 : Joint.decode 127 = univ := by decide
  have := SlotCheck.intersect (x := x) (a := 127) (p := y) (by rw [h127, inter_univ]; exact h)
  simpa [key, Nat.and_assoc] using this

theorem mem_of_ok {w : Raw} {p : Partition} (h : ok w p) (s : Labels) :
    s ∈ p ↔ ∃ x ∈ w, Joint.decode x = s := by
  rw [← h.2]
  simp [parts]

def rawRows (raw : List Raw) (test : Raw → Bool) (off : Nat) : List Nat :=
  ((List.range raw.length).filter fun i => raw[i]?.any test).map fun i => off + i + 1

theorem positive_of_raw {G : Graph} {T : Finset (Fin G.n)} {t : V ≃ ↥T}
    {m off : Nat} {ws : List Word} {raw : List Raw} {v : Nat → Prop}
    {X : Finset (Fin G.n)}
    (agree : Realizes G t m) (cert : IndexBasic.valid m ws = true)
    (good : Matched raw (IndexBasic.decode ws))
    (out : ∀ k (h : k < (IndexBasic.decode ws).length),
      (IndexBasic.decode ws)[k] ∈ family G t X → v (off + k + 1))
    (test : Raw → Bool) (P : Partition → Prop)
    (sound : ∀ w p, ok w p → P p → test w = true)
    (ids : List Nat)
    (cover : (rawRows raw test off).all (fun i => ids.contains i) = true)
    (wit : ∃ p ∈ family G t X, P p) :
    positive v ids := by
  obtain ⟨p, hp, hP⟩ := wit
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (certified cert agree hp)
  have hk' : k < raw.length := good.1.symm ▸ hk
  have mem : off + k + 1 ∈ rawRows raw test off :=
    List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hk', by
      rw [List.getElem?_eq_getElem hk']; exact sound _ _ (good.2 k hk' hk) hP⟩, rfl⟩
  exact positive_of_mem (List.contains_iff_mem.mp (List.all_eq_true.mp cover _ mem)) (out k hk hp)

-- 1. Exact block predicate (BasicExact.exact_block)
def hasBlockRaw (u : Nat) (w : Raw) : Bool :=
  w.any fun x => key x == key u

theorem hasBlockRaw_sound {u : Nat} {w : Raw} {p : Partition}
    (h : ok w p) (hu : Joint.decode u ∈ p) : hasBlockRaw u w = true := by
  obtain ⟨x, hx, heq⟩ := (mem_of_ok h _).mp hu
  exact List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr (key_eq_of_decode_eq heq)⟩

-- 2. Subset / inclusion helper on bitmasks
theorem sub_key_eq {x s : Nat} (h : Joint.decode s ⊆ Joint.decode x) :
    key (x &&& s) = key s :=
  SlotCheck.intersect (inter_eq_right.mpr h)

theorem disj_key_zero {a b : Nat} (h : Disjoint (Joint.decode a) (Joint.decode b)) :
    key (a &&& b) = 0 := by
  have hz : Joint.decode 0 = ∅ := by decide
  have := SlotCheck.intersect (x := a) (a := b) (p := 0) (by rw [hz]; exact disjoint_iff_inter_eq_empty.mp h)
  simpa [key] using this

theorem union_key_eq {a b s : Nat} (h : Joint.decode a ∪ Joint.decode b = Joint.decode s) :
    key (a ||| b) = key s := by
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 7
  · have e : (⟨n, hn⟩ : Fin 7) ∈ Joint.decode a ∪ Joint.decode b ↔
        (⟨n, hn⟩ : Fin 7) ∈ Joint.decode s := by rw [h]
    simp only [mem_union, Joint.mem_decode] at e
    have eq : (a.testBit n || b.testBit n) = s.testBit n := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true]; exact e
    simp only [key, Nat.testBit_and, Nat.testBit_or, eq]
  · have nh : (127 : Nat).testBit n = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 127 < 2^7)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [key, nh]

theorem nonempty_key_ne_zero {a : Nat} (h : (Joint.decode a).Nonempty) : key a ≠ 0 := by
  intro hk
  obtain ⟨i, hi⟩ := h
  have := congrArg (fun z => z.testBit i.val) hk
  simp only [key, Nat.testBit_and, Nat.zero_testBit] at this
  have h127 : (127 : Nat).testBit i.val = true := by fin_cases i <;> decide
  rw [h127, Bool.and_true] at this
  exact Bool.false_ne_true (this.symm.trans (by simpa [Joint.mem_decode] using hi))

-- 3. Spare split and opposite-support predicates (BasicSpare)
def isSplitRaw (w0 w : Raw) : Bool :=
  w0.any fun s0 =>
    w.any fun a =>
      w.any fun b =>
        key a != 0 && key b != 0 && key (a &&& b) == 0 && key (a ||| b) == key s0 &&
        w0.all (fun x => key x == key s0 || w.any fun y => key y == key x) &&
        w.all (fun y => key y == key a || key y == key b || w0.any fun x => key x == key y)

theorem isSplitRaw_sound {w0 w : Raw} {p q : Partition}
    (h0 : ok w0 p) (hq : ok w q)
    (hs : ∃ s ∈ p, ∃ hne : s.Nonempty, ∃ r : Labels, r.Nonempty ∧
      r ⊆ s.erase (s.min' hne) ∧ q = insert (s \ r) (insert r (p.erase s))) :
    isSplitRaw w0 w = true := by
  obtain ⟨s, hsp, hne, r, hrne, hrsub, rfl⟩ := hs
  obtain ⟨s0, hs0, es0⟩ := (mem_of_ok h0 s).mp hsp
  have ha_mem : s \ r ∈ insert (s \ r) (insert r (p.erase s)) := mem_insert_self _ _
  have hb_mem : r ∈ insert (s \ r) (insert r (p.erase s)) := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨a, ha, ea⟩ := (mem_of_ok hq _).mp ha_mem
  obtain ⟨b, hb, eb⟩ := (mem_of_ok hq _).mp hb_mem
  have ha_ne : (Joint.decode a).Nonempty := by
    rw [ea]
    refine ⟨s.min' hne, mem_sdiff.mpr ⟨min'_mem _ _, fun hr => (mem_erase.mp (hrsub hr)).1 rfl⟩⟩
  have hb_ne : (Joint.decode b).Nonempty := eb.symm ▸ hrne
  have hab_disj : Disjoint (Joint.decode a) (Joint.decode b) := by
    rw [ea, eb]; exact sdiff_disjoint
  have hab_uni : Joint.decode a ∪ Joint.decode b = Joint.decode s0 := by
    rw [ea, eb, es0]
    exact sdiff_union_of_subset (hrsub.trans (erase_subset _ _))
  simp only [isSplitRaw, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq]
  refine ⟨s0, hs0, a, ha, b, hb,
    ⟨⟨⟨⟨⟨nonempty_key_ne_zero ha_ne, nonempty_key_ne_zero hb_ne⟩,
      disj_key_zero hab_disj⟩, union_key_eq hab_uni⟩, ?_⟩, ?_⟩⟩
  · intro x hx
    by_cases hxs : Joint.decode x = s
    · exact .inl (key_eq_of_decode_eq (hxs.trans es0.symm))
    · right
      have hxp : Joint.decode x ∈ p := (mem_of_ok h0 _).mpr ⟨x, hx, rfl⟩
      have hxq : Joint.decode x ∈ insert (s \ r) (insert r (p.erase s)) :=
        mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hxs, hxp⟩))
      obtain ⟨y, hy, ey⟩ := (mem_of_ok hq _).mp hxq
      exact ⟨y, hy, key_eq_of_decode_eq ey⟩
  · intro y hy
    have hyq : Joint.decode y ∈ insert (s \ r) (insert r (p.erase s)) := (mem_of_ok hq _).mpr ⟨y, hy, rfl⟩
    simp only [mem_insert, mem_erase] at hyq
    rcases hyq with h1 | h2 | ⟨_, h3⟩
    · exact .inl (.inl (key_eq_of_decode_eq (h1.trans ea.symm)))
    · exact .inl (.inr (key_eq_of_decode_eq (h2.trans eb.symm)))
    · right
      obtain ⟨x, hx, ex⟩ := (mem_of_ok h0 _).mp h3
      exact ⟨x, hx, key_eq_of_decode_eq ex⟩

def supportsRaw (chosen : List Nat) (w : Raw) : Bool :=
  chosen.all fun s => w.any fun b => key (b &&& s) == key s

theorem supportsRaw_sound {chosen : List Nat} {w : Raw} {q : Partition}
    (hq : ok w q) (hs : ∀ s ∈ chosen, ∃ b ∈ q, Joint.decode s ⊆ b) :
    supportsRaw chosen w = true := by
  simp only [supportsRaw, List.all_eq_true, List.any_eq_true, beq_iff_eq]
  intro s hsc
  obtain ⟨b, hbq, hsub⟩ := hs s hsc
  obtain ⟨x, hx, ex⟩ := (mem_of_ok hq b).mp hbq
  exact ⟨x, hx, sub_key_eq (ex.symm ▸ hsub)⟩

-- 4. TradeIndexSelector predicates on raw
def commonRaw (pq : Nat) (us : List Nat) (w : Raw) : Bool :=
  w.any (fun x => key x == key pq) && us.all (fun u => w.any (fun x => key x == key u))

theorem commonRaw_sound {r : TradeIndex.Frame} {pq : Nat} {us : List Nat}
    {w : Raw} {p : Partition} (h : ok w p)
    (hpq : Joint.decode pq = {r.p, r.q})
    (hus : ∀ u ∈ us, ∃ i ∈ univ \ TradeIndex.W r, Joint.decode u = {i})
    (hc : TradeIndex.commonTest r p = true) : commonRaw pq us w = true := by
  have ⟨h1, h2⟩ := of_decide_eq_true hc
  simp only [commonRaw, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, ex⟩ := (mem_of_ok h _).mp (hpq ▸ h1)
    exact ⟨x, hx, key_eq_of_decode_eq ex⟩
  · intro u hu
    obtain ⟨i, hi, ei⟩ := hus u hu
    obtain ⟨x, hx, ex⟩ := (mem_of_ok h _).mp (ei ▸ h2 i hi)
    exact ⟨x, hx, key_eq_of_decode_eq ex⟩

def armRaw (uMask dtMask : Nat) (w : Raw) : Bool :=
  w.any (fun x => key x == key uMask) && w.any (fun x => key (x &&& dtMask) == key dtMask)

theorem armRaw_sound {r : TradeIndex.Frame} {d : V} {uMask dtMask : Nat}
    {w : Raw} {p : Partition} (h : ok w p)
    (hu : Joint.decode uMask = univ \ TradeIndex.W r)
    (hdt : Joint.decode dtMask = {d, r.t})
    (ha : TradeIndex.armTest r d p = true) : armRaw uMask dtMask w = true := by
  have ⟨h1, s, hs, hd, ht⟩ := of_decide_eq_true ha
  simp only [armRaw, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, ex⟩ := (mem_of_ok h _).mp (hu ▸ h1)
    exact ⟨x, hx, key_eq_of_decode_eq ex⟩
  · obtain ⟨x, hx, ex⟩ := (mem_of_ok h _).mp hs
    refine ⟨x, hx, sub_key_eq ?_⟩
    rw [ex, hdt]
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

-- 5. Stable-end opposite-side predicates on raw
def endC2Raw (wMask dMask tMask : Nat) (w : Raw) : Bool :=
  w.any (fun x => key x == key wMask) &&
  w.any (fun x => key (x &&& dMask) == key dMask) &&
  w.all (fun x => key (x &&& wMask) == 0 || key (x &&& tMask) == 0)

theorem endC2Raw_sound {wMask dMask tMask : Nat} {w : Raw} {q : Partition}
    (hq : ok w q)
    (hW : Joint.decode wMask ∈ q)
    (hD : ∃ s ∈ q, Joint.decode dMask ⊆ s)
    (hsep : ∀ s ∈ q, ¬ ((s ∩ Joint.decode wMask).Nonempty ∧ (s ∩ Joint.decode tMask).Nonempty)) :
    endC2Raw wMask dMask tMask w = true := by
  simp only [endC2Raw, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x, hx, ex⟩ := (mem_of_ok hq _).mp hW
    exact ⟨x, hx, key_eq_of_decode_eq ex⟩
  · obtain ⟨s, hsq, hsub⟩ := hD
    obtain ⟨x, hx, ex⟩ := (mem_of_ok hq _).mp hsq
    exact ⟨x, hx, sub_key_eq (ex.symm ▸ hsub)⟩
  · intro x hx
    have hxq : Joint.decode x ∈ q := (mem_of_ok hq _).mpr ⟨x, hx, rfl⟩
    by_cases hw : (Joint.decode x ∩ Joint.decode wMask).Nonempty
    · right
      have hnt : ¬ (Joint.decode x ∩ Joint.decode tMask).Nonempty := fun ht => hsep _ hxq ⟨hw, ht⟩
      exact disj_key_zero (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnt))
    · left
      exact disj_key_zero (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hw))

def endC3bRaw (wMask tMask : Nat) (w : Raw) : Bool :=
  w.any (fun x => key x == key wMask) &&
  w.all (fun x => key (x &&& wMask) == 0 || key (x &&& tMask) == 0)

theorem endC3bRaw_sound {wMask tMask : Nat} {w : Raw} {q : Partition}
    (hq : ok w q)
    (hW : Joint.decode wMask ∈ q)
    (hsep : ∀ s ∈ q, ¬ ((s ∩ Joint.decode wMask).Nonempty ∧ (s ∩ Joint.decode tMask).Nonempty)) :
    endC3bRaw wMask tMask w = true := by
  simp only [endC3bRaw, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, ex⟩ := (mem_of_ok hq _).mp hW
    exact ⟨x, hx, key_eq_of_decode_eq ex⟩
  · intro x hx
    have hxq : Joint.decode x ∈ q := (mem_of_ok hq _).mpr ⟨x, hx, rfl⟩
    by_cases hw : (Joint.decode x ∩ Joint.decode wMask).Nonempty
    · right
      have hnt : ¬ (Joint.decode x ∩ Joint.decode tMask).Nonempty := fun ht => hsep _ hxq ⟨hw, ht⟩
      exact disj_key_zero (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnt))
    · left
      exact disj_key_zero (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hw))

-- 6. Convenient Spare Clause Driver
theorem spare_raw {G : Graph} {T : Finset (Fin G.n)} {t : V ≃ ↥T}
    {m offX offY : Nat} {ws : List Word} {raw : List Raw} {v : Nat → Prop}
    {X Y : Finset (Fin G.n)}
    (agree : Realizes G t m) (cert : IndexBasic.valid m ws = true)
    (good : Matched raw (IndexBasic.decode ws))
    (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated X Y) (cut : ∀ x, x ∈ T ↔ x ∉ X ∧ x ∉ Y)
    (hx : X.Nonempty) (hy : Y.Nonempty)
    (outX : ∀ k (h : k < (IndexBasic.decode ws).length),
      (IndexBasic.decode ws)[k] ∈ family G t X → v (offX + k + 1))
    (outY : ∀ k (h : k < (IndexBasic.decode ws).length),
      (IndexBasic.decode ws)[k] ∈ family G t Y → v (offY + k + 1))
    {i : Nat} (hi : i < raw.length) (hi' : i < (IndexBasic.decode ws).length)
    (hp : (IndexBasic.decode ws)[i] ∈ family G t X)
    (chosen : List Nat)
    (hsub : ∀ s ∈ chosen, Joint.decode s ∈ (IndexBasic.decode ws)[i] ∧ 2 ≤ (Joint.decode s).card)
    (hbud : (chosen.map Joint.decode).toFinset.card ≤ 6 - (IndexBasic.decode ws)[i].card)
    (ids : List Nat)
    (covSplit : (rawRows raw (isSplitRaw raw[i]) offX).all (fun k => ids.contains k) = true)
    (covSupp : (rawRows raw (supportsRaw chosen) offY).all (fun k => ids.contains k) = true) :
    positive v ids := by
  let ch : Finset Labels := (chosen.map Joint.decode).toFinset
  have hch_sub : ch ⊆ (IndexBasic.decode ws)[i] := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact (hsub u hu).1
  have hch_rep : ∀ s ∈ ch, 2 ≤ s.card := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact (hsub u hu).2
  rcases simultaneous_spare crit sep cut hx hy hp hch_sub hch_rep hbud with
    ⟨s, hs, hne, r, hrne, hrsub, hq⟩ | ⟨q, hq, hcov⟩
  · exact positive_of_raw agree cert good outX (isSplitRaw raw[i])
      (fun q => ∃ s ∈ (IndexBasic.decode ws)[i], ∃ hne : s.Nonempty, ∃ r : Labels,
        r.Nonempty ∧ r ⊆ s.erase (s.min' hne) ∧ q = insert (s \ r) (insert r ((IndexBasic.decode ws)[i].erase s)))
      (fun w q hok hsp => isSplitRaw_sound (good.2 i hi hi') hok hsp)
      ids covSplit ⟨_, hq, s, hch_sub hs, hne, r, hrne, hrsub, rfl⟩
  · exact positive_of_raw agree cert good outY (supportsRaw chosen)
      (fun q => ∀ u ∈ chosen, ∃ b ∈ q, Joint.decode u ⊆ b)
      (fun w q hok hsp => supportsRaw_sound hok hsp)
      ids covSupp ⟨q, hq, fun u hu => hcov (Joint.decode u) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))⟩

theorem literalWord {ws : List Word} {a b : Set Partition} {aux : Nat → Prop}
    (rev : Bool) (i : Nat) (w : Word) (p : Partition) (hi : i < (decode ws).length)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = p) :
    assign (decode ws) a b aux ((if rev then (decode ws).length else 0) + i + 1) ↔
      p ∈ (if rev then b else a) := by
  have he : (decode ws)[i] = p := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi]
    simp [decode, hw, eq]
  exact TradeIndex.literal rev i p hi he

#print axioms positive_of_raw
#print axioms spare_raw
#print axioms literalWord
end Section6Pilot.RawIndex
