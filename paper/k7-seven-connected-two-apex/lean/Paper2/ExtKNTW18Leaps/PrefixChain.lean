module

public import Paper2.ExtKNTW18Leaps.AugmentationShortcuts

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.OrderedLinkage

open Set Graph GraphMinor.GM09

variable {V E : Type} {G : Graph V E} {A B B' : Set V} {n : ℕ}
variable {R : OrderedLinkage G A B n}

/-- Retain the prefix of each spoke up to its first contact with the
replacement target set. -/
def truncateSpokes (R : OrderedLinkage G A B n)
    (cut : ∀ i, Fin (R.length i + 1))
    (hB : ∀ i (p : Fin (R.length i + 1)), p ≤ cut i → (R.vertex i p ∈ B' ↔ p = cut i)) :
    OrderedLinkage G A B' n where
  length i := (cut i).val
  vertex i j := R.vertex i ⟨j.val, j.isLt.trans_le (Nat.succ_le_succ (Fin.le_last (cut i)))⟩
  mem_graph _ _ := R.mem_graph _ _
  mem_source i j := by
    rw [R.mem_source]
    constructor <;> intro e <;> have h := congrArg Fin.val e <;> exact Fin.ext h
  mem_target i j := by
    rw [hB i _ (Nat.le_of_lt_succ j.isLt)]
    constructor <;> intro e <;> have h := congrArg Fin.val e <;> exact Fin.ext h

theorem truncateSpokes_range (R : OrderedLinkage G A B n)
    (cut : ∀ i, Fin (R.length i + 1))
    (hB : ∀ i (p : Fin (R.length i + 1)), p ≤ cut i → (R.vertex i p ∈ B' ↔ p = cut i))
    (i : Fin n) :
    range ((R.truncateSpokes cut hB).vertex i) = {z | ∃ p ≤ cut i, R.vertex i p = z} := by
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, Nat.le_of_lt_succ j.isLt, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p.val, Nat.lt_succ_of_le hp⟩, rfl⟩

theorem truncateSpokes_order (R : OrderedLinkage G A B n)
    (cut : ∀ i, Fin (R.length i + 1))
    (hB : ∀ i (p : Fin (R.length i + 1)), p ≤ cut i → (R.vertex i p ∈ B' ↔ p = cut i))
    (i : Fin n) :
    List.ofFn ((R.truncateSpokes cut hB).vertex i) =
      (List.ofFn (R.vertex i)).take ((cut i).val + 1) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, truncateSpokes]
    exact (min_eq_left (Nat.succ_le_succ (Fin.le_last (cut i)))).symm
  · intro j hj h
    simp only [List.getElem_ofFn, List.getElem_take, truncateSpokes]

theorem truncateSpokes_injective (R : OrderedLinkage G A B n)
    (cut : ∀ i, Fin (R.length i + 1))
    (hB : ∀ i (p : Fin (R.length i + 1)), p ≤ cut i → (R.vertex i p ∈ B' ↔ p = cut i))
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2) :
    Function.Injective (fun p : (i : Fin n) × Fin ((R.truncateSpokes cut hB).length i + 1) =>
      (R.truncateSpokes cut hB).vertex p.1 p.2) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ hpq
  have eq : (⟨i, ⟨p.val, p.isLt.trans_le (Nat.succ_le_succ (Fin.le_last (cut i)))⟩⟩ :
      (i : Fin n) × Fin (R.length i + 1)) =
      ⟨j, ⟨q.val, q.isLt.trans_le (Nat.succ_le_succ (Fin.le_last (cut j)))⟩⟩ := hinj hpq
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp eq
  congr 1
  have hv := congrArg Fin.val (eq_of_heq h)
  exact Fin.ext hv

/-- A nonempty prefix of a chain ends at the arrival of its last
bridge. -/
theorem BridgeChain.take_through {x y : V} {pre tail : List (V × V)} {a : V × V}
    (h : R.BridgeChain x y (pre ++ a :: tail)) :
    R.BridgeChain x a.2 (pre ++ [a]) := by
  refine ⟨?_, by simp, ?_, ?_⟩
  · cases pre <;> simpa using h.first
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h.paths _ (List.mem_append_left _ hp)
    · obtain rfl := List.mem_singleton.mp hp
      exact h.paths _ (List.mem_append_right _ List.mem_cons_self)
  · have he : pre ++ a :: tail = (pre ++ [a]) ++ tail := by simp
    exact (he ▸ h.backwards).left_of_append

theorem transfer_until {T : OrderedLinkage G A B' n} {x y : V} {l : List (V × V)}
    (hl : R.BridgeChain x y l)
    (hpath : ∀ p ∈ l, T.Bridge p.1 p.2)
    (hstep : ∀ a b, R.Back a b → T.Back a b ∨ (a ∈ B' ∧ ∀ i j, T.vertex i j ≠ a))
    (hy : y ∈ B' ∧ ∀ i j, T.vertex i j ≠ y) :
    ∃ (z : V) (m : List (V × V)), z ∈ B' ∧ (∀ i j, T.vertex i j ≠ z) ∧
      T.BridgeChain x z m ∧ m.length ≤ l.length ∧ m <+: l := by
  induction l generalizing x with
  | nil => simpa using hl.first
  | cons a l ih =>
    cases l with
    | nil =>
      exact ⟨y, [a], hy.1, hy.2, ⟨hl.first, hl.last, hpath, .singleton _⟩, le_rfl, ⟨[], rfl⟩⟩
    | cons b l =>
      have hb := List.isChain_cons_cons.mp hl.backwards
      rcases hstep _ _ hb.1 with hs | ⟨ha, hfree⟩
      · obtain ⟨z, m, hz, hf, hm, hlen, hprefix⟩ := ih
          ⟨rfl, hl.last, fun p hp => hl.paths p (List.mem_cons_of_mem _ hp), hb.2⟩
          (fun p hp => hpath p (List.mem_cons_of_mem _ hp))
        cases m with
        | nil => simpa using hm.first
        | cons c m =>
          have he : c.1 = b.1 := by simpa using hm.first
          refine ⟨z, a :: c :: m, hz, hf, ⟨hl.first, hm.last, ?_, .cons_cons (he.symm ▸ hs) hm.backwards⟩,
            ?_, ?_⟩
          · intro p hp
            exact (List.mem_cons.mp hp).elim (fun e => e ▸ hpath a (by simp)) (hm.paths p)
          · simpa only [List.length_cons, Nat.add_le_add_iff_right] using hlen
          · obtain ⟨s, h⟩ := hprefix
            exact ⟨s, congrArg (List.cons a) h⟩
      · refine ⟨a.2, [a], ha, hfree, ⟨hl.first, rfl, ?_, .singleton _⟩, by simp, ⟨b :: l, rfl⟩⟩
        intro p hp
        obtain rfl := List.mem_singleton.mp hp
        exact hpath _ List.mem_cons_self

/-- A chain aimed at a released suffix can stop at its first arrival
outside the retained prefixes. Every path before that arrival is
retained, provided that its interior avoids the replacement frame. -/
theorem chain_after_truncating_spokes
    (cut : ∀ i, Fin (R.length i + 1))
    (hB : ∀ i (p : Fin (R.length i + 1)), p ≤ cut i → (R.vertex i p ∈ B' ↔ p = cut i))
    (hlost : ∀ i (p : Fin (R.length i + 1)), cut i < p → R.vertex i p ∈ B')
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    {x : V} {l : List (V × V)} {i : Fin n} {q : Fin (R.length i + 1)}
    (hq : cut i < q) (hl : R.BridgeChain x (R.vertex i q) l)
    (hpath : ∀ p ∈ l, (R.truncateSpokes cut hB).Bridge p.1 p.2) :
    ∃ (z : V) (m : List (V × V)), z ∈ B' ∧
      (∀ i j, (R.truncateSpokes cut hB).vertex i j ≠ z) ∧
      (R.truncateSpokes cut hB).BridgeChain x z m ∧ m.length ≤ l.length ∧ m <+: l := by
  have unused {i : Fin n} {p : Fin (R.length i + 1)} (hp : cut i < p) :
      R.vertex i p ∈ B' ∧ ∀ j s, (R.truncateSpokes cut hB).vertex j s ≠ R.vertex i p := by
    refine ⟨hlost i p hp, fun j s e => ?_⟩
    let s' : Fin (R.length j + 1) := ⟨s.val, s.isLt.trans_le (Nat.succ_le_succ (Fin.le_last (cut j)))⟩
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨j, s'⟩) (a₂ := ⟨i, p⟩) e)
    exact not_le_of_gt hp (Nat.le_of_lt_succ s.isLt)
  refine transfer_until hl hpath ?_ (unused hq)
  rintro _ _ ⟨j, p, q, hpq, rfl, rfl⟩
  by_cases hq : q ≤ cut j
  · exact Or.inl ⟨j, ⟨p.val, Nat.lt_succ_of_le (hpq.le.trans hq)⟩,
      ⟨q.val, Nat.lt_succ_of_le hq⟩, hpq, rfl, rfl⟩
  · exact Or.inr (unused (lt_of_not_ge hq))

/-- If a forward bridge can be absorbed into the target set while
truncating the spokes, stop the augmentation at a released vertex.
The shortcut condition keeps the earlier bridge interiors away from
the absorbed bridge. -/
theorem shorter_chain_after_truncating
    (cut : ∀ i, Fin (R.length i + 1))
    (hB : ∀ i (p : Fin (R.length i + 1)), p ≤ cut i → (R.vertex i p ∈ B' ↔ p = cut i))
    (hlost : ∀ i (p : Fin (R.length i + 1)), cut i < p → R.vertex i p ∈ B')
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    {x y : V} {pre post : List (V × V)} {u t : V × V} {Q : Graph V E}
    (hQ : IsGraphPathWithEnds G Q t.1 t.2)
    (hQi : ∀ v ∈ V(Q), v ≠ t.1 → v ≠ t.2 → v ∉ R.frame)
    (htargets : B' ⊆ R.frame ∪ V(Q))
    (hl : R.BridgeChain x y (pre ++ u :: t :: post))
    (hskip : ∀ l₁ l₂ l₃ c d, pre ++ u :: t :: post = l₁ ++ (c :: l₂) ++ (d :: l₃) →
      ¬ R.Bridge c.1 d.2)
    (htu : ∃ i, t.1 = R.vertex i (cut i)) :
    ∃ (z : V) (m : List (V × V)), z ∈ B' ∧
      (∀ i j, (R.truncateSpokes cut hB).vertex i j ≠ z) ∧
      (R.truncateSpokes cut hB).BridgeChain x z m ∧
      m.length < (pre ++ u :: t :: post).length ∧ m <+: pre ++ [u] := by
  let T := R.truncateSpokes cut hB
  have hTframe : T.frame ⊆ R.frame ∪ V(Q) := by
    rintro v ((hv | hv) | hv)
    · exact Or.inl (Or.inl (Or.inl hv))
    · exact htargets hv
    · obtain ⟨i, j, rfl⟩ := mem_iUnion.mp hv
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, mem_range_self _⟩))
  have preserve (c : V × V) (hc : c ∈ pre ++ [u]) : T.Bridge c.1 c.2 := by
    obtain ⟨l, r, he⟩ := List.append_of_mem hc
    have hlr : pre ++ u :: t :: post = l ++ (c :: r) ++ (t :: post) := calc
      pre ++ u :: t :: post = (pre ++ [u]) ++ (t :: post) := by simp
      _ = l ++ (c :: r) ++ (t :: post) := by rw [he]
    obtain ⟨P, hP, hPi⟩ := hl.paths c (hlr.symm ▸ (by simp [List.mem_append]))
    have hd := disjoint_off_frame_of_no_shortcut (hlr ▸ hl)
      (hskip l r post c t hlr) hP hQ hPi hQi
    refine ⟨P, hP, fun v hv ha hb hvT => ?_⟩
    have hno := hPi v hv ha hb
    exact Set.disjoint_left.mp hd ⟨hv, hno⟩ ⟨(hTframe hvT).resolve_left hno, hno⟩
  obtain ⟨i, a, b, hab, hbu, hat⟩ := (List.isChain_cons_cons.mp hl.backwards.right_of_append).1
  obtain ⟨j, hj⟩ := htu
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp
    (hinj (a₁ := ⟨i, a⟩) (a₂ := ⟨j, cut j⟩) (hat.symm.trans hj))
  have hpre : R.BridgeChain x (R.vertex i b) (pre ++ [u]) := hbu ▸ hl.take_through
  obtain ⟨z, m, hz, hfree, hm, hlen, hprefix⟩ :=
    chain_after_truncating_spokes cut hB hlost hinj hab hpre preserve
  refine ⟨z, m, hz, hfree, hm, ?_, hprefix⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
  omega

end Paper2.ExtKNTW18Leaps.OrderedLinkage
