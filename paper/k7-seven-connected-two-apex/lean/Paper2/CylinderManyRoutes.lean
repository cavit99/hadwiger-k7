module

public import Paper2.CylinderRotation
public import Paper2.PathRailShifts

/-! Labelled routes on the ring grid for an arbitrary number of positions. -/

@[expose] public section

namespace Paper2.CylinderRotation

open SimpleGraph Set

variable {n p t : ℕ}

/-- A collection of labelled routes in a longitudinal window of the
ring grid. A route meets its first ring only at its prescribed start. -/
structure GridRoutes (a b : Fin n) (source target : Fin p ↪ Fin t) where
  walk : ∀ i, (ringGrid n t).Walk (cell a (source i)) (cell b (target i))
  confined : ∀ i x, x ∈ walkVertices (walk i) → a.val ≤ (ofLex x).1.val ∧ (ofLex x).1.val ≤ b.val
  first : ∀ i x, x ∈ walkVertices (walk i) → (ofLex x).1 = a → x = cell a (source i)
  disjoint : Pairwise fun i j => Disjoint (walkVertices (walk i)) (walkVertices (walk j))

namespace GridRoutes

variable {a b c : Fin n} {s d e : Fin p ↪ Fin t}

/-- The prescribed start points concatenate the two independent intervals
without identifying different moving paths. -/
def append (P : GridRoutes a b s d) (Q : GridRoutes b c d e) : GridRoutes a c s e where
  walk i := (P.walk i).append (Q.walk i)
  confined i x hx := by
    rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
    · have hu := Q.confined i _ (Q.walk i).start_mem_support
      exact ⟨(P.confined i x h).1, (P.confined i x h).2.trans hu.2⟩
    · have hl := P.confined i _ (P.walk i).end_mem_support
      exact ⟨hl.1.trans (Q.confined i x h).1, (Q.confined i x h).2⟩
  first i x hx hrow := by
    rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
    · exact P.first i x h hrow
    · have he : a = b := Fin.ext (Nat.le_antisymm (P.confined i _ (P.walk i).end_mem_support).1
        (hrow ▸ (Q.confined i x h).1))
      have hx := Q.first i x h (hrow.trans he)
      exact P.first i x (hx.symm ▸ (P.walk i).end_mem_support) hrow
  disjoint i j h := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have mixed {i j : Fin p} (h : i ≠ j) (hx : x ∈ walkVertices (P.walk i))
        (hy : x ∈ walkVertices (Q.walk j)) : False := by
      have he : (ofLex x).1 = b := Fin.ext (Nat.le_antisymm (P.confined i x hx).2 (Q.confined j x hy).1)
      have hxj := Q.first j x hy he
      exact Set.disjoint_left.mp (P.disjoint h) hx (hxj.symm ▸ (P.walk j).end_mem_support)
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx <;>
      rcases (Walk.mem_support_append_iff _ _).mp hy with hy | hy
    · exact Set.disjoint_left.mp (P.disjoint h) hx hy
    · exact mixed h hx hy
    · exact mixed h.symm hy hx
    · exact Set.disjoint_left.mp (Q.disjoint h) hx hy

def empty (a : Fin n) (s : Fin p ↪ Fin t) : GridRoutes a a s s where
  walk _ := .nil
  confined i x hx := by
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨le_rfl, le_rfl⟩
  first i x hx _ := List.mem_singleton.mp hx
  disjoint i j h := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have he := (List.mem_singleton.mp hx).symm.trans (List.mem_singleton.mp hy)
    exact h (s.injective (congrArg (fun z => (ofLex z).2) he))

end GridRoutes

/-- A move keeps every position or moves a single label to an adjacent
vacant rail. The second placement's injectivity witnesses the vacancy. -/
def GridMove (s d : Fin p ↪ Fin t) : Prop :=
  s = d ∨ ∃ i, (railCycle t).Adj (s i) (d i) ∧ ∀ j, j ≠ i → d j = s j

/-- A single move is realised on the next fresh ring, with disjoint
walks for all labels. -/
theorem realize_move {a b : Fin n} (hab : a.val + 1 = b.val)
    {s d : Fin p ↪ Fin t} (h : GridMove s d) : Nonempty (GridRoutes a b s d) := by
  classical
  have crosses : ∀ {i j}, i ≠ j → s i ≠ d j := by
    intro i j hne he
    rcases h with rfl | ⟨k, hk, rest⟩
    · exact hne (s.injective he)
    · by_cases hj : j = k
      · have hi : i ≠ k := fun hi => hne (hi.trans hj.symm)
        exact hne (d.injective ((rest i hi).trans he))
      · exact hne (s.injective (he.trans (rest j hj)))
  have move (i : Fin p) : s i = d i ∨ (railCycle t).Adj (s i) (d i) := by
    rcases h with rfl | ⟨k, hk, rest⟩
    · exact Or.inl rfl
    · by_cases hi : i = k
      · exact Or.inr (hi.symm ▸ hk)
      · exact Or.inl (rest i hi).symm
  have exists_move (i : Fin p) :
      ∃ P : (ringGrid n t).Walk (cell a (s i)) (cell b (d i)),
        walkVertices P ⊆ {cell a (s i), cell b (s i), cell b (d i)} := by
    rcases move i with he | he
    · let P := ((show (ringGrid n t).Adj (cell a (s i)) (cell b (s i)) from
        Or.inr ⟨rfl, Or.inl hab⟩).toWalk).copy rfl (congrArg (cell b) he)
      refine ⟨P, ?_⟩
      intro x hx
      change x ∈ P.support at hx
      rw [Walk.support_copy] at hx
      have hh : x ∈ [cell a (s i), cell b (s i)] := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      exact hh.elim Or.inl (fun h => Or.inr (Or.inl h))
    · have vertical : (ringGrid n t).Adj (cell a (s i)) (cell b (s i)) :=
        Or.inr ⟨rfl, Or.inl hab⟩
      have horizontal : (ringGrid n t).Adj (cell b (s i)) (cell b (d i)) :=
        Or.inl ⟨rfl, he⟩
      let P : (ringGrid n t).Walk (cell a (s i)) (cell b (d i)) :=
        .cons vertical (.cons horizontal .nil)
      refine ⟨P, ?_⟩
      intro x hx
      change x ∈ [cell a (s i), cell b (s i), cell b (d i)] at hx
      simpa only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff] using hx
  choose w hw using exists_move
  have hNE : a ≠ b := by
    intro he
    have hv := congrArg Fin.val he
    omega
  have hAB : a.val ≤ b.val := by omega
  refine ⟨⟨w, ?_, ?_, ?_⟩⟩
  · intro i x h
    rcases hw i h with rfl | rfl | rfl
    · exact ⟨le_rfl, hAB⟩
    · exact ⟨hAB, le_rfl⟩
    · exact ⟨hAB, le_rfl⟩
  · intro i x h hr
    rcases hw i h with rfl | rfl | rfl
    · rfl
    · exact (hNE hr.symm).elim
    · exact (hNE hr.symm).elim
  · intro i j hne
    rw [Set.disjoint_left]
    intro x hx hy
    have leftEq : (s i) ≠ s j := s.injective.ne hne
    have rightEq : (d i) ≠ d j := d.injective.ne hne
    rcases hw i hx with rfl | rfl | rfl <;> rcases hw j hy with he | he | he
    · exact leftEq (congrArg (fun z => (ofLex z).2) he)
    · exact hNE (congrArg (fun z => (ofLex z).1) he)
    · exact hNE (congrArg (fun z => (ofLex z).1) he)
    · exact hNE (congrArg (fun z => (ofLex z).1) he).symm
    · exact leftEq (congrArg (fun z => (ofLex z).2) he)
    · exact crosses hne (congrArg (fun z => (ofLex z).2) he)
    · exact hNE (congrArg (fun z => (ofLex z).1) he).symm
    · exact crosses hne.symm (congrArg (fun z => (ofLex z).2) he).symm
    · exact rightEq (congrArg (fun z => (ofLex z).2) he)

theorem realize_schedule {k : ℕ} (a : Fin n) (horizon : a.val + k < n)
    (picks : Fin (k + 1) → (Fin p ↪ Fin t))
    (moves : ∀ i : Fin k, GridMove (picks i.castSucc) (picks i.succ)) :
    ∃ P : GridRoutes a ⟨a.val + k, horizon⟩ (picks 0) (picks (Fin.last k)),
      ∀ (i : Fin (k + 1)) (j : Fin p),
        cell ⟨a.val + i.val, by have := i.isLt; omega⟩ (picks i j) ∈ walkVertices (P.walk j) := by
  induction k with
  | zero =>
    refine ⟨GridRoutes.empty a (picks 0), ?_⟩
    intro i j
    obtain rfl := Fin.eq_zero i
    exact List.mem_singleton.mpr rfl
  | succ k ih =>
    let picks' (i : Fin (k + 1)) := picks i.castSucc
    obtain ⟨P, hP⟩ := ih (by omega) picks' (fun i => moves i.castSucc)
    let b : Fin n := ⟨a.val + k, by omega⟩
    let c : Fin n := ⟨a.val + (k + 1), horizon⟩
    obtain ⟨Q⟩ := realize_move (a := b) (b := c) rfl (moves (Fin.last k))
    refine ⟨P.append Q, ?_⟩
    intro i
    apply Fin.lastCases (motive := fun i => ∀ j,
      cell ⟨a.val + i.val, by have := i.isLt; omega⟩ (picks i j) ∈ walkVertices ((P.append Q).walk j)) _ _ i
    · intro j
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (Q.walk j).end_mem_support)
    · intro j s
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hP j s))

/-- Four occupied rails move successively into the vacancy at the
front of their block. The same construction works across the cyclic
index seam. -/
def rotationPlacement (ht : 5 ≤ t) (start : Fin t) (stage : Fin 5) : Fin 4 ↪ Fin t where
  toFun i := (nextRail^[i.val + if 4 ≤ i.val + stage.val then 1 else 0]) start
  inj' := by
    intro i j h
    let u := i.val + if 4 ≤ i.val + stage.val then 1 else 0
    let v := j.val + if 4 ≤ j.val + stage.val then 1 else 0
    have hu : u < t := by have := i.isLt; dsimp [u]; split <;> omega
    have hv : v < t := by have := j.isLt; dsimp [v]; split <;> omega
    have he : u = v := by
      have he := congrArg Fin.val h
      change ((nextRail^[u]) start).val = ((nextRail^[v]) start).val at he
      rw [nextRail_iterate_val, nextRail_iterate_val] at he
      have eval (k : ℕ) (hk : k < t) :
          (start.val + k) % t =
            if start.val + k < t then start.val + k else start.val + k - t := by
        split
        · exact Nat.mod_eq_of_lt ‹_›
        · conv_lhs => rw [show start.val + k = t + (start.val + k - t) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := start.isLt; omega)]
      rw [eval u hu, eval v hv] at he
      split at he <;> split at he <;> omega
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    dsimp [u, v] at he
    split at he <;> split at he <;> omega

abbrev packed (ht : 5 ≤ t) (start : Fin t) := rotationPlacement ht start 0

theorem packed_apply (ht : 5 ≤ t) (start : Fin t) (i : Fin 4) :
    packed ht start i = (nextRail^[i.val]) start := by
  have hi := i.isLt
  change (nextRail^[i.val + if 4 ≤ i.val + 0 then 1 else 0]) start = _
  rw [Nat.add_zero, ite_eq_right (by omega), Nat.add_zero]

theorem rotation_last (ht : 5 ≤ t) (start : Fin t) :
    rotationPlacement ht start (Fin.last 4) = packed ht (nextRail start) := by
  apply Function.Embedding.ext
  intro i
  rw [packed_apply]
  change (nextRail^[i.val + if 4 ≤ i.val + 4 then 1 else 0]) start = _
  rw [ite_eq_left (by omega), Function.iterate_succ_apply]

theorem rotation_move (ht : 5 ≤ t) (start : Fin t) (s : Fin 4) :
    GridMove (rotationPlacement ht start s.castSucc) (rotationPlacement ht start s.succ) := by
  have hs := s.isLt
  let i : Fin 4 := ⟨3 - s.val, by omega⟩
  refine Or.inr ⟨i, ?_, ?_⟩
  · change (railCycle t).Adj ((nextRail^[i.val + if 4 ≤ i.val + s.val then 1 else 0]) start)
      ((nextRail^[i.val + if 4 ≤ i.val + (s.val + 1) then 1 else 0]) start)
    have hi : i.val + s.val = 3 := by dsimp [i]; omega
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_zero, Function.iterate_succ_apply']
    exact nextRail_adj (by omega)
  · intro j h
    have hne : j.val ≠ 3 - s.val := fun he => h (Fin.ext he)
    change (nextRail^[j.val + if 4 ≤ j.val + (s.val + 1) then 1 else 0]) start =
      (nextRail^[j.val + if 4 ≤ j.val + s.val then 1 else 0]) start
    by_cases hj : 4 ≤ j.val + s.val
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
    · rw [ite_eq_right hj, ite_eq_right (by omega)]

theorem rotate_four (ht : 5 ≤ t) (start : Fin t) (a : Fin n) (h : a.val + 4 < n) :
    Nonempty (GridRoutes a ⟨a.val + 4, h⟩ (packed ht start) (packed ht (nextRail start))) := by
  rw [← rotation_last]
  obtain ⟨P, -⟩ := realize_schedule a h _ (rotation_move ht start)
  exact ⟨P⟩

theorem rotate_four_times (ht : 5 ≤ t) (start : Fin t) (a : Fin n) (k : ℕ)
    (h : a.val + 4 * k < n) :
    Nonempty (GridRoutes a ⟨a.val + 4 * k, h⟩ (packed ht start) (packed ht ((nextRail^[k]) start))) := by
  induction k with
  | zero => exact ⟨GridRoutes.empty a _⟩
  | succ k ih =>
    have hb : a.val + 4 * k < n := by omega
    obtain ⟨P⟩ := ih hb
    obtain ⟨Q⟩ := rotate_four ht ((nextRail^[k]) start) ⟨a.val + 4 * k, hb⟩ (by omega)
    rw [Function.iterate_succ_apply']
    have end_lt : a.val + 4 * k + 4 < n := by omega
    have eq : (⟨a.val + 4 * k + 4, end_lt⟩ : Fin n) = ⟨a.val + 4 * (k + 1), h⟩ :=
      Fin.ext (show a.val + 4 * k + 4 = a.val + 4 * (k + 1) by omega)
    exact ⟨eq ▸ P.append Q⟩

theorem idle_routes (a b : Fin n) (hab : a ≤ b) (s : Fin p ↪ Fin t) :
    Nonempty (GridRoutes a b s s) := by
  have e : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  obtain ⟨P, -⟩ := realize_schedule a (show a.val + (b.val - a.val) < n by rw [e]; exact b.isLt)
    (fun _ => s) (fun _ => Or.inl rfl)
  exact ⟨(Fin.ext e : (⟨a.val + (b.val - a.val), _⟩ : Fin n) = b) ▸ P⟩

theorem connect_four (ht : 5 ≤ t) (a b : Fin n) (hab : a.val + 4 * (t - 1) ≤ b.val) (i j : Fin t) :
    Nonempty (GridRoutes a b (packed ht i) (packed ht j)) := by
  obtain ⟨k, hk, he⟩ := visits_each_rail i j
  have hle : a.val + 4 * k ≤ b.val := by omega
  obtain ⟨P⟩ := rotate_four_times ht i a k (hle.trans_lt b.isLt)
  rw [he] at P
  obtain ⟨Q⟩ := idle_routes ⟨a.val + 4 * k, hle.trans_lt b.isLt⟩ b (show _ ≤ b.val from hle) _
  exact ⟨P.append Q⟩

theorem realize_ordered {k : ℕ} {s d : PathRailShifts.Positions 4 t}
    (route : PathRailShifts.Route k s d) (a : Fin n) (h : a.val + k < n) :
    Nonempty (GridRoutes a ⟨a.val + k, h⟩ s.toEmbedding d.toEmbedding) := by
  induction route generalizing a with
  | nil => exact ⟨GridRoutes.empty a _⟩
  | @step k s d e move route ih =>
    let b : Fin n := ⟨a.val + 1, by omega⟩
    have hm : GridMove s.toEmbedding d.toEmbedding := by
      cases move with
      | stay => exact Or.inl rfl
      | slide i next rest =>
        refine Or.inr ⟨i, ⟨?_, ?_⟩, rest⟩
        · intro eq
          have he := congrArg Fin.val eq
          change (s i).val = (d i).val at he
          omega
        · exact next.elim (fun e => Or.inl (Or.inl e)) (fun e => Or.inr (Or.inl e))
    obtain ⟨P⟩ := realize_move (a := a) (b := b) rfl hm
    have hend : b.val + k < n := by dsimp [b]; omega
    obtain ⟨Q⟩ := ih b hend
    have eq : (⟨b.val + k, hend⟩ : Fin n) = ⟨a.val + (k+1), h⟩ :=
      Fin.ext (by change b.val + k = a.val + (k + 1); dsimp [b]; omega)
    exact ⟨eq ▸ P.append Q⟩

theorem pack_ordered (ht : 5 ≤ t) (s : PathRailShifts.Positions 4 t) (a : Fin n)
    (h : a.val + 2 * t ^ 2 < n) :
    Nonempty (GridRoutes a ⟨a.val + 2 * t ^ 2, h⟩ s.toEmbedding
      (packed ht ⟨0, by omega⟩)) := by
  have hd : (PathRailShifts.bottom (show 4 ≤ t by omega)).toEmbedding =
      packed ht ⟨0, by omega⟩ := by
    apply Function.Embedding.ext
    intro i
    rw [packed_apply]
    apply Fin.ext
    rw [nextRail_iterate_val]
    change i.val = (0 + i.val) % t
    rw [Nat.zero_add, Nat.mod_eq_of_lt (i.isLt.trans_le (by omega))]
  rw [← hd]
  exact realize_ordered (PathRailShifts.route_bound (by omega) s (PathRailShifts.bottom (by omega))) a h

/-- At each prescribed ring, move the requested label to its marked
rail. All earlier visits survive the concatenation. -/
theorem four_route_marks (ht : 5 ≤ t) (a : Fin n) (start : Fin t) {k : ℕ}
    (horizon : a.val + k * (4 * (t - 1)) < n) (label : Fin k → Fin 4) (mark : Fin k → Fin t) :
    ∃ finish : Fin t,
    ∃ P : GridRoutes a ⟨a.val + k * (4 * (t - 1)), horizon⟩ (packed ht start) (packed ht finish),
      ∀ i : Fin k, cell ⟨a.val + (i.val + 1) * (4 * (t - 1)), by
          apply lt_of_le_of_lt _ horizon
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _⟩ (mark i) ∈
        walkVertices (P.walk (label i)) := by
  induction k with
  | zero =>
    have eq : (⟨a.val + 0 * (4 * (t - 1)), horizon⟩ : Fin n) = a :=
      Fin.ext (by simp)
    exact ⟨start, eq.symm ▸ GridRoutes.empty a _, fun i => i.elim0⟩
  | succ k ih =>
    let d := 4 * (t - 1)
    let b : Fin n := ⟨a.val + k * d, (Nat.add_le_add_left
      (Nat.mul_le_mul_right d (Nat.le_succ k)) a.val).trans_lt horizon⟩
    let c : Fin n := ⟨a.val + (k + 1) * d, horizon⟩
    obtain ⟨mid, P, hP⟩ := ih b.isLt (fun i => label i.castSucc) (fun i => mark i.castSucc)
    have surj (l : Fin 4) : Function.Surjective (fun j => packed ht j l) := by
      simpa only [packed_apply] using (nextRail_surjective (t := t) (by omega)).iterate l.val
    obtain ⟨finish, hfinish⟩ := surj (label (Fin.last k)) (mark (Fin.last k))
    have room : b.val + 4 * (t - 1) ≤ c.val := by
      change a.val + k * d + d ≤ a.val + (k + 1) * d
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    obtain ⟨Q⟩ := connect_four ht b c room mid finish
    refine ⟨finish, P.append Q, ?_⟩
    intro i
    cases i using Fin.lastCases with
    | last =>
      apply (Walk.mem_support_append_iff _ _).mpr
      exact Or.inr (hfinish ▸ (Q.walk _).end_mem_support)
    | cast i =>
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hP i))

end Paper2.CylinderRotation
