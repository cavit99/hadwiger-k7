module

public import Paper2.CylinderHandoff

/-! Moving two adjacent labelled positions through a three-ring cylinder window. -/

@[expose] public section

namespace Paper2.CylinderRotation

open SimpleGraph Set

variable {t n : ℕ}

def nextRail (i : Fin t) : Fin t :=
  ⟨(i.val + 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem nextRail_iterate_val (i : Fin t) (k : ℕ) :
    ((nextRail^[k]) i).val = (i.val + k) % t := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((nextRail^[k]) i).val + 1) % t = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem visits_each_rail (i j : Fin t) : ∃ k < t, (nextRail^[k]) i = j := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val ≤ j.val
  · refine ⟨j.val - i.val, by omega, Fin.ext ?_⟩
    rw [nextRail_iterate_val, Nat.add_sub_of_le h, Nat.mod_eq_of_lt hj]
  · refine ⟨t - i.val + j.val, by omega, Fin.ext ?_⟩
    rw [nextRail_iterate_val, show i.val + (t - i.val + j.val) = t + j.val by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hj]

theorem nextRail_ne {i : Fin t} (ht : 2 ≤ t) : nextRail i ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  change (i.val + 1) % t = i.val at hv
  have hi := i.isLt
  by_cases h : i.val + 1 < t
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · rw [show i.val + 1 = t by omega, Nat.mod_self] at hv
    omega

theorem nextRail_twice_ne {i : Fin t} (ht : 3 ≤ t) : nextRail (nextRail i) ≠ i := by
  intro he
  have hv := congrArg Fin.val he
  change ((nextRail^[2]) i).val = i.val at hv
  rw [nextRail_iterate_val] at hv
  have hi := i.isLt
  by_cases h : i.val + 2 < t
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · have e : i.val + 2 = t + (i.val + 2 - t) := by omega
    rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (show i.val + 2 - t < t by omega)] at hv
    omega

theorem nextRail_adj {i : Fin t} (ht : 2 ≤ t) : (railCycle t).Adj i (nextRail i) := by
  refine ⟨(nextRail_ne ht).symm, Or.inl ?_⟩
  have hi := i.isLt
  by_cases h : i.val + 1 < t
  · exact Or.inl (Nat.mod_eq_of_lt h).symm
  · have e : i.val + 1 = t := by omega
    exact Or.inr ⟨e, by change (i.val + 1) % t = 0; rw [e, Nat.mod_self]⟩

def cell (a : Fin n) (i : Fin t) : CylinderCoordinate n t := toLex (a, i)

private theorem cells_ne_row {a b : Fin n} (h : a ≠ b) (i j : Fin t) :
    cell a i ≠ cell b j := fun he => h (congrArg (fun z => (ofLex z).1) he)

private theorem cells_ne_rail (a b : Fin n) {i j : Fin t} (h : i ≠ j) :
    cell a i ≠ cell b j := fun he => h (congrArg (fun z => (ofLex z).2) he)

private theorem vertical {a b : Fin n} (h : a.val + 1 = b.val) (i : Fin t) :
    (ringGrid n t).Adj (cell a i) (cell b i) := Or.inr ⟨rfl, Or.inl h⟩

private theorem horizontal (a : Fin n) {i : Fin t} (ht : 2 ≤ t) :
    (ringGrid n t).Adj (cell a i) (cell a (nextRail i)) := Or.inl ⟨rfl, nextRail_adj ht⟩

/-- The leading path moves on the first fresh ring and the following
path moves on the second one. The two moves shift both occupied rails
by one position, without meeting each other. -/
theorem rotate_two (ht : 3 ≤ t) (i : Fin t) (a : Fin n) (ha : a.val + 2 < n) :
    let b : Fin n := ⟨a.val + 2, ha⟩
    ∃ (P : (ringGrid n t).Walk (cell a i) (cell b (nextRail i)))
      (Q : (ringGrid n t).Walk (cell a (nextRail i)) (cell b (nextRail (nextRail i)))),
      P.IsPath ∧ Q.IsPath ∧ Disjoint (walkVertices P) (walkVertices Q) ∧
      (walkVertices P ∪ walkVertices Q ⊆ {x | a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ b.val}) ∧
      (∀ x ∈ walkVertices P, (ofLex x).1 = a → x = cell a i) ∧
      (∀ x ∈ walkVertices Q, (ofLex x).1 = a → x = cell a (nextRail i)) := by
  let k : Fin n := ⟨a.val + 1, by omega⟩
  let b : Fin n := ⟨a.val + 2, ha⟩
  let j := nextRail i
  let l := nextRail j
  have hij : i ≠ j := (nextRail_ne (by omega)).symm
  have hjl : j ≠ l := (nextRail_ne (by omega)).symm
  have hil : i ≠ l := (nextRail_twice_ne ht).symm
  have hak : a ≠ k := by
    intro h
    have e := congrArg Fin.val h
    change a.val = a.val + 1 at e
    omega
  have hab : a ≠ b := by
    intro h
    have e := congrArg Fin.val h
    change a.val = a.val + 2 at e
    omega
  have hkb : k ≠ b := by
    intro h
    have e := congrArg Fin.val h
    change a.val + 1 = a.val + 2 at e
    omega
  let P := Walk.cons (vertical (a := a) (b := k) rfl i)
    (.cons (vertical (a := k) (b := b) (by change a.val + 1 + 1 = a.val + 2; omega) i)
      (.cons (horizontal b (i := i) (by omega)) .nil))
  let Q := Walk.cons (vertical (a := a) (b := k) rfl j)
    (.cons (horizontal k (i := j) (by omega))
      (.cons (vertical (a := k) (b := b) (by change a.val + 1 + 1 = a.val + 2; omega) l) .nil))
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def]
    change [cell a i, cell k i, cell b i, cell b j].Nodup
    simp [cells_ne_row hak, cells_ne_row hab, cells_ne_row hkb, cells_ne_rail b b hij]
  · rw [Walk.isPath_def]
    change [cell a j, cell k j, cell k l, cell b l].Nodup
    simp [cells_ne_row hak, cells_ne_row hab, cells_ne_row hkb, cells_ne_rail k k hjl]
  · rw [Set.disjoint_left]
    intro x hx hy
    change x ∈ [cell a i, cell k i, cell b i, cell b j] at hx
    change x ∈ [cell a j, cell k j, cell k l, cell b l] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [cells_ne_row hak, cells_ne_row hab, cells_ne_row hkb,
        cells_ne_row hak.symm, cells_ne_row hab.symm, cells_ne_row hkb.symm,
        cells_ne_rail _ _ hij, cells_ne_rail _ _ hjl, cells_ne_rail _ _ hil] at hy
  · intro x hx
    have whenP : x ∈ P.support → a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ b.val := by
      intro hx
      simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> dsimp [cell, k, b] <;> omega
    have whenQ : x ∈ Q.support → a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ b.val := by
      intro hx
      simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> dsimp [cell, k, b] <;> omega
    exact hx.elim whenP whenQ
  · intro x hx hr
    change x ∈ [cell a i, cell k i, cell b i, cell b j] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · exact (hak hr.symm).elim
    · exact (hab hr.symm).elim
    · exact (hab hr.symm).elim
  · intro x hx hr
    change x ∈ [cell a j, cell k j, cell k l, cell b l] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · exact (hak hr.symm).elim
    · exact (hak hr.symm).elim
    · exact (hab hr.symm).elim

/-- Two ordered longitudinal routes in a specified interval of rings.
Only the starting point of each walk occurs on the first ring. -/
structure TwoRoutes (a b : Fin n) (i j : Fin t) where
  first : (ringGrid n t).Walk (cell a i) (cell b j)
  second : (ringGrid n t).Walk (cell a (nextRail i)) (cell b (nextRail j))
  disjoint : Disjoint (walkVertices first) (walkVertices second)
  inside : walkVertices first ∪ walkVertices second ⊆
    {x | a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ b.val}
  first_start : ∀ x ∈ walkVertices first, (ofLex x).1 = a → x = cell a i
  second_start : ∀ x ∈ walkVertices second, (ofLex x).1 = a → x = cell a (nextRail i)

namespace TwoRoutes

variable {a b c : Fin n} {i j k : Fin t}

/-- Consecutive intervals compose because only the two prescribed
initial vertices of the following interval can meet the preceding walks. -/
def append (P : TwoRoutes a b i j) (Q : TwoRoutes b c j k) : TwoRoutes a c i k where
  first := P.first.append Q.first
  second := P.second.append Q.second
  disjoint := by
    rw [Set.disjoint_left]
    intro x hx hy
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx <;>
      rcases (Walk.mem_support_append_iff _ _).mp hy with hy | hy
    · exact Set.disjoint_left.mp P.disjoint hx hy
    · have hr := (Q.inside (Or.inr hy)).1
      have hl := (P.inside (Or.inl hx)).2
      have he : (ofLex x).1 = b := Fin.ext (Nat.le_antisymm hl hr)
      have he' := Q.second_start x hy he
      exact Set.disjoint_left.mp P.disjoint hx (he'.symm ▸ P.second.end_mem_support)
    · have hr := (Q.inside (Or.inl hx)).1
      have hl := (P.inside (Or.inr hy)).2
      have he : (ofLex x).1 = b := Fin.ext (Nat.le_antisymm hl hr)
      have he' := Q.first_start x hx he
      exact Set.disjoint_left.mp P.disjoint (he'.symm ▸ P.first.end_mem_support) hy
    · exact Set.disjoint_left.mp Q.disjoint hx hy
  inside := by
    intro x hx
    have h₁ := (P.inside (Or.inl P.first.end_mem_support)).1
    have h₂ := (Q.inside (Or.inl Q.first.start_mem_support)).2
    change a.val ≤ b.val at h₁
    change b.val ≤ c.val at h₂
    have left : ∀ x ∈ walkVertices P.first ∪ walkVertices P.second,
        a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ c.val :=
      fun x hx => ⟨(P.inside hx).1, (P.inside hx).2.trans h₂⟩
    have right : ∀ x ∈ walkVertices Q.first ∪ walkVertices Q.second,
        a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ c.val :=
      fun x hx => ⟨h₁.trans (Q.inside hx).1, (Q.inside hx).2⟩
    rcases hx with hx | hx
    · exact ((Walk.mem_support_append_iff _ _).mp hx).elim
        (fun hx => left x (Or.inl hx)) (fun hx => right x (Or.inl hx))
    · exact ((Walk.mem_support_append_iff _ _).mp hx).elim
        (fun hx => left x (Or.inr hx)) (fun hx => right x (Or.inr hx))
  first_start := by
    intro x hx hrow
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
    · exact P.first_start x hx hrow
    · have hb : b.val ≤ a.val := hrow ▸ (Q.inside (Or.inl hx)).1
      have ha := (P.inside (Or.inl P.first.end_mem_support)).1
      have he : a = b := Fin.ext (Nat.le_antisymm ha hb)
      have he' := Q.first_start x hx (hrow.trans he)
      exact P.first_start x (he'.symm ▸ P.first.end_mem_support) hrow
  second_start := by
    intro x hx hrow
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx
    · exact P.second_start x hx hrow
    · have hb : b.val ≤ a.val := hrow ▸ (Q.inside (Or.inr hx)).1
      have ha := (P.inside (Or.inr P.second.end_mem_support)).1
      have he : a = b := Fin.ext (Nat.le_antisymm ha hb)
      have he' := Q.second_start x hx (hrow.trans he)
      exact P.second_start x (he'.symm ▸ P.second.end_mem_support) hrow

end TwoRoutes

/-- Repeated clockwise rotations have actual disjoint walks in the
ring-grid minor. Each shift uses exactly two fresh rings. -/
theorem rotate_two_times (ht : 3 ≤ t) (i : Fin t) (a : Fin n) (k : ℕ) (hk : a.val + 2 * k < n) :
    Nonempty (TwoRoutes a ⟨a.val + 2 * k, hk⟩ i ((nextRail^[k]) i)) := by
  induction k with
  | zero =>
    refine ⟨⟨.nil, .nil, ?_, ?_, ?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro x hx hy
      change x ∈ [cell a i] at hx
      change x ∈ [cell a (nextRail i)] at hy
      obtain rfl := List.mem_singleton.mp hx
      exact cells_ne_rail a a (nextRail_ne (by omega)).symm (List.mem_singleton.mp hy)
    · rintro x (hx | hx)
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨le_rfl, le_rfl⟩
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨le_rfl, le_rfl⟩
    · intro x hx _
      exact List.mem_singleton.mp hx
    · intro x hx _
      exact List.mem_singleton.mp hx
  | succ k ih =>
    obtain ⟨P⟩ := ih (by omega)
    let b : Fin n := ⟨a.val + 2 * k, by omega⟩
    obtain ⟨p, q, _, _, hd, hin, hp, hq⟩ := rotate_two ht ((nextRail^[k]) i) b (by omega)
    have Q : TwoRoutes b ⟨b.val + 2, by omega⟩ ((nextRail^[k]) i) (nextRail ((nextRail^[k]) i)) :=
      ⟨p, q, hd, hin, hp, hq⟩
    have he : (⟨b.val + 2, by omega⟩ : Fin n) = ⟨a.val + 2 * (k + 1), hk⟩ :=
      Fin.ext (by change a.val + 2 * k + 2 = a.val + 2 * (k + 1); omega)
    rw [Function.iterate_succ_apply', ← he]
    exact ⟨P.append Q⟩

private theorem idle_one (ht : 2 ≤ t) (i : Fin t) (a b : Fin n) (hab : a.val + 1 = b.val) :
    Nonempty (TwoRoutes a b i i) := by
  let P := (vertical hab i).toWalk
  let Q := (vertical hab (nextRail i)).toWalk
  have hne := (nextRail_ne (i := i) ht).symm
  have hab' : a.val ≤ b.val := by omega
  have hr : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    omega
  refine ⟨⟨P, Q, ?_, ?_, ?_, ?_⟩⟩
  · rw [Set.disjoint_left]
    intro x hx hy
    change x ∈ [cell a i, cell b i] at hx
    change x ∈ [cell a (nextRail i), cell b (nextRail i)] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> exact hy.elim (cells_ne_rail _ _ hne) (cells_ne_rail _ _ hne)
  · intro x hx
    rcases hx with hx | hx
    · change x ∈ [cell a i, cell b i] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, hab'⟩
      · exact ⟨hab', le_rfl⟩
    · change x ∈ [cell a (nextRail i), cell b (nextRail i)] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, hab'⟩
      · exact ⟨hab', le_rfl⟩
  · intro x hx h
    change x ∈ [cell a i, cell b i] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.resolve_right fun e => hr (h.symm.trans (congrArg (fun z => (ofLex z).1) e))
  · intro x hx h
    change x ∈ [cell a (nextRail i), cell b (nextRail i)] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.resolve_right fun e => hr (h.symm.trans (congrArg (fun z => (ofLex z).1) e))

theorem idle_two (ht : 3 ≤ t) (a b : Fin n) (hab : a ≤ b) (i : Fin t) : Nonempty (TwoRoutes a b i i) := by
  have distance (k : ℕ) (hk : a.val + k < n) :
      Nonempty (TwoRoutes a ⟨a.val + k, hk⟩ i i) := by
    induction k with
    | zero =>
      exact rotate_two_times ht i a 0 (by simpa only [Nat.mul_zero] using hk)
    | succ k ih =>
      let c : Fin n := ⟨a.val + k, by omega⟩
      obtain ⟨P⟩ := ih (by omega)
      obtain ⟨Q⟩ := idle_one (by omega : 2 ≤ t) i c ⟨a.val + (k + 1), hk⟩ rfl
      exact ⟨P.append Q⟩
  have hb := b.isLt
  have hef : (⟨a.val + (b.val - a.val), by have : a.val ≤ b.val := hab; omega⟩ : Fin n) = b :=
    Fin.ext (Nat.add_sub_of_le hab)
  rw [← hef]
  exact distance (b.val - a.val) (by have : a.val ≤ b.val := hab; omega)

/-- Any two adjacent pairs are joined by disjoint labelled walks if the
window has enough fresh rings. Extra rings are traversed without moving
the occupied positions. -/
theorem connect_two (ht : 3 ≤ t) (a b : Fin n) (hab : a.val + 2 * (t - 1) ≤ b.val)
    (i j : Fin t) : Nonempty (TwoRoutes a b i j) := by
  obtain ⟨k, hk, he⟩ := visits_each_rail i j
  have lb : a.val + 2 * k ≤ b.val := by omega
  let c : Fin n := ⟨a.val + 2 * k, lb.trans_lt b.isLt⟩
  obtain ⟨P⟩ := rotate_two_times ht i a k c.isLt
  obtain ⟨Q⟩ := idle_two ht c b lb j
  have P' : TwoRoutes a c i j := he ▸ P
  exact ⟨P'.append Q⟩

theorem nextRail_surjective (ht : 0 < t) : Function.Surjective (nextRail (t := t)) := by
  intro j
  by_cases h : j.val = 0
  · refine ⟨⟨t - 1, by omega⟩, Fin.ext ?_⟩
    change (t - 1 + 1) % t = j.val
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h]
  · have hj := j.isLt
    refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
    change (j.val - 1 + 1) % t = j.val
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj]

/-- The prescribed adjacent placements can be visited at every nominated
ring, with spare rings available between consecutive marks. -/
theorem schedule_two (ht : 3 ≤ t) {m : ℕ}
    (rings : Fin (m + 1) → Fin n) (position : Fin (m + 1) → Fin t)
    (space : ∀ i : Fin m, (rings i.castSucc).val + 2 * (t - 1) ≤ (rings i.succ).val) :
    ∃ P : TwoRoutes (rings 0) (rings (Fin.last m)) (position 0) (position (Fin.last m)),
      ∀ i, cell (rings i) (position i) ∈ walkVertices P.first ∧
        cell (rings i) (nextRail (position i)) ∈ walkVertices P.second := by
  induction m with
  | zero =>
    obtain ⟨P⟩ := idle_two ht (rings 0) (rings (Fin.last 0)) le_rfl (position 0)
    exact ⟨P, fun i => (Fin.eq_zero i).symm ▸ ⟨P.first.start_mem_support, P.second.start_mem_support⟩⟩
  | succ m ih =>
    let rings' (j : Fin (m + 1)) := rings j.castSucc
    let pos' (j : Fin (m + 1)) := position j.castSucc
    have hspace (i : Fin m) :
        (rings' i.castSucc).val + 2 * (t - 1) ≤ (rings' i.succ).val :=
      space i.castSucc
    obtain ⟨P, hP⟩ := ih rings' pos' hspace
    obtain ⟨Q⟩ := connect_two ht (rings (Fin.last m).castSucc) (rings (Fin.last m).succ)
      (space (Fin.last m)) (position (Fin.last m).castSucc) (position (Fin.last m).succ)
    refine ⟨P.append Q, ?_⟩
    intro i
    apply Fin.lastCases (motive := fun i =>
      cell (rings i) (position i) ∈ walkVertices (P.append Q).first ∧
        cell (rings i) (nextRail (position i)) ∈ walkVertices (P.append Q).second) _ _ i
    · exact ⟨(Walk.mem_support_append_iff _ _).mpr (Or.inr Q.first.end_mem_support),
        (Walk.mem_support_append_iff _ _).mpr (Or.inr Q.second.end_mem_support)⟩
    · intro j
      exact ⟨(Walk.mem_support_append_iff _ _).mpr (Or.inl (hP j).1),
        (Walk.mem_support_append_iff _ _).mpr (Or.inl (hP j).2)⟩

end Paper2.CylinderRotation
