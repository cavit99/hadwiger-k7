import Section6Pilot.Paired
import Section6Pilot.RawIndex

/-! Indexed bridge for `Paired.paired_colours`. Uses `forestExt` to enumerate
only acyclic extra-edge masks per pairing (matching `rules.py:options` with zero
exponential blowup) and `pairedSuppRaw` on `Attach<g>.raw` for opposite-side
projection clauses. -/
namespace Section6Pilot.PairedIndex
open C21 C21.Graph Finset Family IndexBasic SlotCheck RawIndex Paired Section6Pilot.Membership
open scoped Classical

def edgeOf (b : Fin 21) : Edge :=
  match b.val with
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (1, 2)
  | 3  => (0, 3) | 4  => (1, 3) | 5  => (2, 3)
  | 6  => (0, 4) | 7  => (1, 4) | 8  => (2, 4) | 9  => (3, 4)
  | 10 => (0, 5) | 11 => (1, 5) | 12 => (2, 5) | 13 => (3, 5) | 14 => (4, 5)
  | 15 => (0, 6) | 16 => (1, 6) | 17 => (2, 6) | 18 => (3, 6) | 19 => (4, 6)
  | _  => (5, 6)

theorem edgeOf_lt (b : Fin 21) : (edgeOf b).1 < (edgeOf b).2 := by
  revert b; decide

theorem edgeOf_inj : Function.Injective edgeOf :=
  by decide

theorem edgeOf_surj (e : Edge) (hlt : e.1 < e.2) : ∃ b : Fin 21, edgeOf b = e := by
  revert e hlt; decide

private theorem testBit_one_shiftLeft (a n : Nat) : (1 <<< a).testBit n = decide (n = a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : n = a
  · subst h; simp
  · by_cases hle : a ≤ n
    · have hne : n - a ≠ 0 := by omega
      cases h0 : (1 : Nat).testBit (n - a)
      · simp [hle, h, h0]
      · exfalso; exact hne (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h0)
    · simp [hle, h]

def edgeSet (mask : Nat) : Finset Edge :=
  (univ : Finset (Fin 21)).filter (fun b => mask.testBit b.val = true) |>.image edgeOf

theorem mem_edgeSet_iff (mask : Nat) (b : Fin 21) :
    edgeOf b ∈ edgeSet mask ↔ mask.testBit b.val = true := by
  simp only [edgeSet, mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨a, ha, he⟩ => edgeOf_inj he ▸ ha, fun hb => ⟨b, hb, rfl⟩⟩

def encodeEdges (E : Finset Edge) : Nat :=
  (List.finRange 21).foldl (fun acc b => if edgeOf b ∈ E then acc ||| (1 <<< b.val) else acc) 0

private theorem testBit_foldl_or (P : Fin 21 → Bool) (xs : List (Fin 21)) (acc : Nat) (k : Fin 21) :
    (xs.foldl (fun a b => if P b then a ||| (1 <<< b.val) else a) acc).testBit k.val =
      (acc.testBit k.val || (decide (k ∈ xs) && P k)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih]
    by_cases hp : P x = true
    · simp only [hp, ite_true, Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hkx : k = x
      · subst hkx; simp [hp]
      · have hne : k.val ≠ x.val := fun h => hkx (Fin.ext h)
        simp [hne, hkx]
    · simp only [hp, Bool.false_eq_true, ite_false]
      by_cases hkx : k = x
      · subst hkx; simp [hp]
      · simp [hkx]

theorem testBit_encodeEdges (E : Finset Edge) (b : Fin 21) :
    (encodeEdges E).testBit b.val = decide (edgeOf b ∈ E) := by
  unfold encodeEdges
  have h := testBit_foldl_or (fun x => decide (edgeOf x ∈ E)) (List.finRange 21) 0 b
  simpa using h

theorem edgeSet_encodeEdges (E : Finset Edge) (hlt : ∀ e ∈ E, e.1 < e.2) :
    edgeSet (encodeEdges E) = E := by
  ext e
  constructor
  · intro he
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    have ht := (mem_filter.mp hb).2
    rw [testBit_encodeEdges] at ht
    exact of_decide_eq_true ht
  · intro he
    obtain ⟨b, rfl⟩ := edgeOf_surj e (hlt e he)
    rw [mem_edgeSet_iff, testBit_encodeEdges]
    exact decide_eq_true he

-- Base edges of graph m within same pair color l
def baseMask (m : Nat) (l : V → Fin 3) : Nat :=
  (List.finRange 21).foldl (fun acc b =>
    let e := edgeOf b
    if l e.1 == l e.2 && Census.bit m e.1 e.2 then acc ||| (1 <<< b.val) else acc) 0

theorem testBit_baseMask (m : Nat) (l : V → Fin 3) (b : Fin 21) :
    (baseMask m l).testBit b.val = (l (edgeOf b).1 == l (edgeOf b).2 && Census.bit m (edgeOf b).1 (edgeOf b).2) := by
  unfold baseMask
  have h := testBit_foldl_or
    (fun x => l (edgeOf x).1 == l (edgeOf x).2 && Census.bit m (edgeOf x).1 (edgeOf x).2)
    (List.finRange 21) 0 b
  simpa using h

-- 7-vertex reachability on a 21-bit edge mask
def stepReach (g : Nat) (reach : Nat) : Nat :=
  (List.finRange 21).foldl (fun acc b =>
    if g.testBit b.val then
      let e := edgeOf b
      let bi := 1 <<< e.1.val
      let bj := 1 <<< e.2.val
      if (acc &&& bi) != 0 || (acc &&& bj) != 0 then acc ||| bi ||| bj else acc
    else acc) reach

def sameComp (g : Nat) (i j : V) : Bool :=
  let r0 := 1 <<< i.val
  let r := Nat.repeat (stepReach g) 6 r0
  (r &&& (1 <<< j.val)) != 0

private theorem bit_and_ne_zero (r : Nat) (k : V) :
    ((r &&& (1 <<< k.val)) != 0) = r.testBit k.val := by
  cases h : r.testBit k.val
  · simp only [bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_cases hn : n = k.val
    · subst hn; exact .inl h
    · exact .inr (decide_eq_false hn)
  · simp only [bne_iff_ne, ne_eq]
    intro hz
    have h1 := congrArg (fun z => z.testBit k.val) hz
    simp only [Nat.testBit_and, testBit_one_shiftLeft, h, decide_eq_true_eq, Bool.and_true, Nat.zero_testBit] at h1
    exact Bool.false_ne_true (by simpa using h1.symm)

private theorem stepReach_respects (g : Nat) (u : V → Bool) (r : Nat) (c : Bool)
    (hg : ∀ b : Fin 21, g.testBit b.val = true → u (edgeOf b).1 = u (edgeOf b).2)
    (hr : ∀ k : V, r.testBit k.val = true → u k = c) :
    ∀ k : V, (stepReach g r).testBit k.val = true → u k = c := by
  unfold stepReach
  suffices ∀ (xs : List (Fin 21)) (acc : Nat),
      (∀ k : V, acc.testBit k.val = true → u k = c) →
      ∀ k : V, (xs.foldl (fun acc b =>
        if g.testBit b.val then
          let e := edgeOf b
          let bi := 1 <<< e.1.val
          let bj := 1 <<< e.2.val
          if (acc &&& bi) != 0 || (acc &&& bj) != 0 then acc ||| bi ||| bj else acc
        else acc) acc).testBit k.val = true → u k = c by
    exact this (List.finRange 21) r hr
  intro xs
  induction xs with
  | nil => intro acc hacc k hk; exact hacc k hk
  | cons b xs ih =>
    intro acc hacc
    apply ih
    intro k hk
    by_cases hgb : g.testBit b.val = true
    · simp only [hgb, ite_true] at hk
      by_cases hcond : ((acc &&& (1 <<< (edgeOf b).1.val)) != 0 || (acc &&& (1 <<< (edgeOf b).2.val)) != 0) = true
      · simp only [hcond, ite_true, Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hk
        have hue : u (edgeOf b).1 = u (edgeOf b).2 := hg b hgb
        have huc : u (edgeOf b).1 = c ∧ u (edgeOf b).2 = c := by
          simp only [Bool.or_eq_true, bit_and_ne_zero] at hcond
          rcases hcond with h1 | h2
          · have h1' := hacc _ h1; exact ⟨h1', hue.symm.trans h1'⟩
          · have h2' := hacc _ h2; exact ⟨hue.trans h2', h2'⟩
        rcases hk with (hk1 | hk2) | hk3
        · exact hacc k hk1
        · exact (Fin.ext hk2) ▸ huc.1
        · exact (Fin.ext hk3) ▸ huc.2
      · simp only [hcond, Bool.false_eq_true, ite_false] at hk
        exact hacc k hk
    · simp only [hgb, Bool.false_eq_true, ite_false] at hk
      exact hacc k hk

theorem sameComp_sound (g : Nat) (i j : V) (u : V → Bool)
    (hg : ∀ b : Fin 21, g.testBit b.val = true → u (edgeOf b).1 = u (edgeOf b).2)
    (hsc : sameComp g i j = true) : u i = u j := by
  unfold sameComp at hsc
  rw [bit_and_ne_zero] at hsc
  have h0 : ∀ k : V, (1 <<< i.val).testBit k.val = true → u k = u i := by
    intro k hk
    rw [testBit_one_shiftLeft, decide_eq_true_eq] at hk
    rw [Fin.ext hk]
  have hn : ∀ n, ∀ k : V, (Nat.repeat (stepReach g) n (1 <<< i.val)).testBit k.val = true → u k = u i := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact stepReach_respects g u _ (u i) hg ih
  exact (hn 6 j hsc).symm

-- Acyclic extra-edge forest enumerator (matches rules.py:options)
def forestExt (base : Nat) : List (Fin 21) → Nat → List Nat
  | [], acc => [acc]
  | b :: bs, acc =>
    let without := forestExt base bs acc
    if sameComp (base ||| acc) (edgeOf b).1 (edgeOf b).2 then without
    else without ++ forestExt base bs (acc ||| (1 <<< b.val))

def availBits (m : Nat) (l : V → Fin 3) : List (Fin 21) :=
  (List.finRange 21).filter fun b =>
    let e := edgeOf b
    l e.1 == l e.2 && !Census.bit m e.1 e.2

theorem mem_forestExt {G : Graph} {T : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}
    {l : V → Fin 3} {E : Finset Edge}
    (agree : Realizes G t m) (F : Forest G t l E)
    (bs : List (Fin 21)) (acc : Nat)
    (hacc_lt : ∀ n, 21 ≤ n → acc.testBit n = false)
    (hacc_sub : ∀ b : Fin 21, acc.testBit b.val = true → edgeOf b ∈ E)
    (hacc_disj : ∀ b ∈ bs, acc.testBit b.val = false)
    (hcov : ∀ b : Fin 21, edgeOf b ∈ E → acc.testBit b.val = true ∨ b ∈ bs)
    (hnodup : bs.Nodup) :
    encodeEdges E ∈ forestExt (baseMask m l) bs acc := by
  induction bs generalizing acc with
  | nil =>
    simp only [forestExt, List.mem_singleton]
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < 21
    · let b : Fin 21 := ⟨n, hn⟩
      change (encodeEdges E).testBit b.val = acc.testBit b.val
      rw [testBit_encodeEdges]
      cases h : acc.testBit b.val
      · simp only [decide_eq_false_iff_not]
        intro hmem
        rcases hcov b hmem with htrue | hnil
        · exact Bool.false_ne_true (h.symm.trans htrue)
        · exact List.not_mem_nil hnil
      · exact decide_eq_true (hacc_sub b h)
    · have h1 : (encodeEdges E).testBit n = false := by
        unfold encodeEdges
        suffices ∀ (xs : List (Fin 21)) (a : Nat), a.testBit n = false →
            (xs.foldl (fun a b => if edgeOf b ∈ E then a ||| (1 <<< b.val) else a) a).testBit n = false by
          exact this (List.finRange 21) 0 (Nat.zero_testBit n)
        intro xs
        induction xs with
        | nil => intro a ha; exact ha
        | cons x xs ih =>
          intro a ha
          apply ih
          by_cases hx : edgeOf x ∈ E
          · simp only [hx, ite_true, Nat.testBit_or, ha, Bool.false_or, testBit_one_shiftLeft]
            exact decide_eq_false (by omega)
          · simp [hx, ha]
      rw [h1, hacc_lt n (by omega)]
  | cons b bs ih =>
    obtain ⟨hb_not, hnd_bs⟩ := List.nodup_cons.mp hnodup
    unfold forestExt
    by_cases hmem : edgeOf b ∈ E
    · obtain ⟨u, hub, huf, hdiff⟩ := F.bridge (edgeOf b) hmem
      have hsc_false : sameComp (baseMask m l ||| acc) (edgeOf b).1 (edgeOf b).2 = false := by
        cases hsc : sameComp (baseMask m l ||| acc) (edgeOf b).1 (edgeOf b).2
        · rfl
        · exfalso
          apply hdiff
          apply sameComp_sound (baseMask m l ||| acc) (edgeOf b).1 (edgeOf b).2 u _ hsc
          intro d hd
          rw [Nat.testBit_or, Bool.or_eq_true] at hd
          rcases hd with hbase | hacc
          · rw [testBit_baseMask, Bool.and_eq_true, beq_iff_eq] at hbase
            exact hub _ _ ⟨hbase.1, (agree _ _).mp hbase.2⟩
          · have hdE : edgeOf d ∈ E := hacc_sub d hacc
            have hdb : d ≠ b := by
              intro h; subst h
              exact Bool.false_ne_true ((hacc_disj d (List.mem_cons_self ..)).symm.trans hacc)
            exact huf (edgeOf d) (mem_erase.mpr ⟨fun heq => hdb (edgeOf_inj heq), hdE⟩)
      simp only [hsc_false, Bool.false_eq_true, ite_false, List.mem_append]
      right
      apply ih (acc ||| (1 <<< b.val))
      · intro n hn
        simp only [Nat.testBit_or, hacc_lt n hn, Bool.false_or, testBit_one_shiftLeft]
        exact decide_eq_false (by omega)
      · intro d hd
        rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hd
        rcases hd with h1 | h2
        · exact hacc_sub d h1
        · exact (Fin.ext h2) ▸ hmem
      · intro d hd
        have hdb : d ≠ b := fun h => hb_not (h ▸ hd)
        have hne : d.val ≠ b.val := fun h => hdb (Fin.ext h)
        rw [Nat.testBit_or, hacc_disj d (List.mem_cons_of_mem _ hd), testBit_one_shiftLeft, decide_eq_false hne]
        rfl
      · intro d hdE
        rcases hcov d hdE with h1 | h2
        · exact .inl (by simp [Nat.testBit_or, h1])
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact .inl (by simp [Nat.testBit_or, testBit_one_shiftLeft])
          · exact .inr h2'
      · exact hnd_bs
    · have hrec : encodeEdges E ∈ forestExt (baseMask m l) bs acc := by
        apply ih acc hacc_lt hacc_sub (fun d hd => hacc_disj d (List.mem_cons_of_mem _ hd)) _ hnd_bs
        intro d hdE
        rcases hcov d hdE with h1 | h2
        · exact .inl h1
        · rcases List.mem_cons.mp h2 with rfl | h2'
          · exact (hmem hdE).elim
          · exact .inr h2'
      split
      · exact hrec
      · exact List.mem_append_left _ hrec

theorem forest_mem_list {G : Graph} {T : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}
    {l : V → Fin 3} {E : Finset Edge}
    (agree : Realizes G t m) (F : Forest G t l E) :
    encodeEdges E ∈ forestExt (baseMask m l) (availBits m l) 0 := by
  apply mem_forestExt agree F (availBits m l) 0
    (fun n _ => Nat.zero_testBit n)
    (fun b h => by simp at h)
    (fun b _ => Nat.zero_testBit b.val)
    _
    ((List.nodup_finRange 21).filter _)
  intro b hb
  right
  obtain ⟨_, hl, hna⟩ := F.valid (edgeOf b) hb
  simp only [availBits, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true']
  refine ⟨hl, ?_⟩
  cases hc : Census.bit m (edgeOf b).1 (edgeOf b).2
  · rfl
  · exact (hna ((agree _ _).mp hc)).elim

theorem paired_step {G : Graph} {T A B : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}
    (agree : Realizes G t m) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (w : V → Fin 6) (own : blocks w ∈ family G t A) (p : Pairing) :
    ∃ k ∈ forestExt (baseMask m (pair p ∘ w)) (availBits m (pair p ∘ w)) 0,
      Switches G t A w p (edgeSet k) ∧ Projects G t B (edgeSet k) := by
  obtain ⟨E, F, hsw, hpr⟩ := Paired.paired_colours crit sep cut ha hb own p
  have heq : edgeSet (encodeEdges E) = E := edgeSet_encodeEdges E (fun e he => (F.valid e he).1)
  exact ⟨encodeEdges E, forest_mem_list agree F, heq.symm ▸ hsw, heq.symm ▸ hpr⟩

theorem respects_of_bit {G : Graph} {T : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}
    (agree : Realizes G t m) (l : V → Fin 3) (u : V → Bool)
    (h : ∀ i j : V, l i = l j → Census.bit m i j = true → u i = u j) :
    Respects (Base G t l) u :=
  fun i j ⟨hl, hadj⟩ => h i j hl ((agree i j).mpr hadj)

theorem indep_of_comp {G : Graph} {T : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}
    (agree : Realizes G t m) (hMask : Nat) (comp : V → Fin 7)
    (hflat : ∀ b : Fin 21, hMask.testBit b.val = true → comp (edgeOf b).1 = comp (edgeOf b).2)
    (hind : ∀ i j : V, comp i = comp j → Census.bit m i j ≠ true) :
    ∀ i j : V, Linked (edgeSet hMask) i j → ¬ G.graph.Adj (t i) (t j) := by
  intro i j hlink hadj
  have hcomp : comp i = comp j := by
    have p := (Paired.linked_iff (edgeSet hMask) i j).mp hlink
    clear hlink hadj
    induction p with
    | rel a b hab =>
      obtain ⟨c, hc, hce⟩ := mem_image.mp hab
      have htb := (mem_filter.mp hc).2
      have h := hflat c htb
      rw [hce] at h
      exact h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hind i j hcomp ((agree i j).mpr hadj)

theorem edgeSet_subset {hMask extra : Nat}
    (h : ∀ b : Fin 21, hMask.testBit b.val = true → extra.testBit b.val = true) :
    edgeSet hMask ⊆ edgeSet extra := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := mem_image.mp he
  exact (mem_edgeSet_iff extra b).mpr (h b (mem_filter.mp hb).2)

theorem flat_of_bit {extra : Nat} (u : V → Bool)
    (h : ∀ b : Fin 21, extra.testBit b.val = true → u (edgeOf b).1 = u (edgeOf b).2) :
    Flat (edgeSet extra) u := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := mem_image.mp he
  exact h b (mem_filter.mp hb).2

def pairedSuppRaw (hMask diffMask : Nat) (w : Raw) : Bool :=
  (List.finRange 21).all fun b =>
    let e := edgeOf b
    let pairMask := (1 <<< e.1.val) ||| (1 <<< e.2.val)
    if hMask.testBit b.val then
      w.any fun x => key (x &&& pairMask) == pairMask
    else if diffMask.testBit b.val then
      w.all fun x => key (x &&& pairMask) != pairMask
    else true

theorem pairedSuppRaw_sound {extra hMask diffMask : Nat} {w : Raw} {q : Partition}
    (hq : ok w q)
    (hdiff : ∀ b : Fin 21, diffMask.testBit b.val = true →
      extra.testBit b.val = true ∧ hMask.testBit b.val = false)
    (hs : Supports (edgeSet extra) (edgeSet hMask) q) :
    pairedSuppRaw hMask diffMask w = true := by
  simp only [pairedSuppRaw, List.all_eq_true, List.mem_finRange]
  intro b _
  let e := edgeOf b
  let pairMask := (1 <<< e.1.val) ||| (1 <<< e.2.val)
  have hdec : Joint.decode pairMask = {e.1, e.2} := by
    ext k
    simp only [pairMask, Joint.mem_decode, mem_insert, mem_singleton, Nat.testBit_or,
      testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨fun h => h.imp Fin.ext Fin.ext, fun h => h.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  have hkp : key pairMask = pairMask := by
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [key, pairMask, Nat.testBit_and, Nat.testBit_or, testBit_one_shiftLeft]
    by_cases hn : n < 7
    · have h127 : (127 : Nat).testBit n = true :=
        (by decide : ∀ k : Fin 7, (127 : Nat).testBit k.val = true) ⟨n, hn⟩
      simp [h127]
    · simp [decide_eq_false (show n ≠ e.1.val by omega), decide_eq_false (show n ≠ e.2.val by omega)]
  by_cases hh : hMask.testBit b.val = true
  · simp only [hh, ite_true, List.any_eq_true, beq_iff_eq]
    have hlink : Linked (edgeSet hMask) e.1 e.2 :=
      fun u hu => hu e ((mem_edgeSet_iff hMask b).mpr hh)
    obtain ⟨s, hsq, hi, hj⟩ := hs.1 e.1 e.2 hlink
    obtain ⟨x, hx, ex⟩ := (mem_of_ok hq s).mp hsq
    refine ⟨x, hx, ?_⟩
    change key (x &&& pairMask) = pairMask
    refine (sub_key_eq ?_).trans hkp
    rw [ex, hdec]
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · simp only [hh, Bool.false_eq_true, ite_false]
    by_cases hd : diffMask.testBit b.val = true
    · simp only [hd, ite_true, List.all_eq_true, bne_iff_ne]
      intro x hx heq
      obtain ⟨hext, hnh⟩ := hdiff b hd
      have hmem : e ∈ edgeSet extra \ edgeSet hMask :=
        mem_sdiff.mpr ⟨(mem_edgeSet_iff extra b).mpr hext, by rw [mem_edgeSet_iff, hnh]; decide⟩
      apply hs.2 e hmem
      have hsub : Joint.decode pairMask ⊆ Joint.decode x := by
        intro z hz
        have h1 : (key (x &&& pairMask)).testBit z.val = true := by
          change (key (x &&& pairMask)) = pairMask at heq
          rw [heq]
          exact (by simpa [Joint.mem_decode] using hz)
        simp only [key, Nat.testBit_and, Bool.and_eq_true] at h1
        exact (by simpa [Joint.mem_decode] using h1.1.1)
      refine ⟨Joint.decode x, (mem_of_ok hq _).mpr ⟨x, hx, rfl⟩,
        hsub (hdec ▸ mem_insert_self _ _), hsub (hdec ▸ mem_insert_of_mem (mem_singleton_self _))⟩
    · simp [hd]

#print axioms paired_step
#print axioms pairedSuppRaw_sound
#print axioms indep_of_comp
end Section6Pilot.PairedIndex
