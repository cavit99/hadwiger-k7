import Section6Pilot.SlotCheck

/-! O(n) single-pass list walker and zero-Finset-overhead hit test on `Raw`,
replacing O(n^2) `List.range` + `raw[i]?` + `Fin 6` indexing in `SlotCheck.rows`. -/
namespace Section6Pilot.SlotCheckFast
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic SlotCheck

def pad6 (w : Raw) : Raw :=
  match w with
  | a :: b :: c :: d :: e :: f :: _ => [a, b, c, d, e, f]
  | [a, b, c, d, e]    => [a, b, c, d, e, 0]
  | [a, b, c, d]       => [a, b, c, d, 0, 0]
  | [a, b, c]          => [a, b, c, 0, 0, 0]
  | [a, b]             => [a, b, 0, 0, 0, 0]
  | [a]                => [a, 0, 0, 0, 0, 0]
  | []                 => [0, 0, 0, 0, 0, 0]

private theorem pad6_getElem? (w : Raw) (i : Fin 6) :
    (pad6 w)[i.val]? = some (slot w i) := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _⟩⟩⟩⟩⟩⟩ <;>
    fin_cases i <;> rfl

def hasDistinct (p1 p2 : Nat → Bool) : List Nat → Bool
  | [] => false
  | u :: us =>
    (p1 u && us.any p2) || (p2 u && us.any p1) || hasDistinct p1 p2 us

private theorem hasDistinct_of_getElem? {p1 p2 : Nat → Bool} {xs : List Nat}
    {i j : Nat} {u v : Nat} (hne : i ≠ j)
    (hi : xs[i]? = some u) (hj : xs[j]? = some v)
    (h1 : p1 u = true) (h2 : p2 v = true) :
    hasDistinct p1 p2 xs = true := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact (hne rfl).elim
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        subst hi
        have hmem : v ∈ as := List.mem_of_getElem? hj
        simp only [hasDistinct, h1, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
        exact .inl (.inl ⟨v, hmem, h2⟩)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ] at hi
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        have hmem : u ∈ as := List.mem_of_getElem? hi
        simp only [hasDistinct, h2, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
        exact .inl (.inr ⟨u, hmem, h1⟩)
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        have hrec := ih (fun h => hne (congrArg Nat.succ h)) hi hj
        simp [hasDistinct, hrec]

def hitFast (a b x y : Nat) (w : Raw) : Bool :=
  hasDistinct (fun u => (u &&& a) == x) (fun u => (u &&& b) == y) (pad6 w)

theorem hitFast_of_hit {a b x y : Nat} {w : Raw}
    (h127 : w.all (fun u => u < 128) = true) (hx : x < 128) (hy : y < 128)
    (h : hit a b x y w = true) : hitFast a b x y w = true := by
  have key_lt (u : Nat) (hu : u < 128) : key u = u := by
    apply Nat.eq_of_testBit_eq
    intro n
    simp only [key, Nat.testBit_and]
    by_cases hn : n < 7
    · have h1 : (127 : Nat).testBit n = true :=
        (by decide : ∀ k : Fin 7, (127 : Nat).testBit k.val = true) ⟨n, hn⟩
      simp [h1]
    · have hu0 : u.testBit n = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ n)))
      simp [hu0]
  have slot_lt (i : Fin 6) : slot w i < 128 := by
    unfold slot
    cases hget : w[i.val]? with
    | none => simp
    | some u =>
      simp only [Option.getD_some]
      exact of_decide_eq_true (List.all_eq_true.mp h127 u (List.mem_of_getElem? hget))
  have and_lt (u c : Nat) (hu : u < 128) : u &&& c < 128 :=
    Nat.lt_of_le_of_lt (Nat.and_le_left) hu
  simp only [hit, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨i, hi, j, hne, hj⟩ := h
  rw [key_lt _ (and_lt _ _ (slot_lt i)), key_lt _ hx] at hi
  rw [key_lt _ (and_lt _ _ (slot_lt j)), key_lt _ hy] at hj
  exact hasDistinct_of_getElem? (fun eq => hne (Fin.ext eq))
    (pad6_getElem? w i) (pad6_getElem? w j) (beq_iff_eq.mpr hi) (beq_iff_eq.mpr hj)

def rowsFastGo (a b x y : Nat) : Nat → List Raw → List Nat
  | _, [] => []
  | idx, w :: ws =>
    if hitFast a b x y w then idx :: rowsFastGo a b x y (idx + 1) ws
    else rowsFastGo a b x y (idx + 1) ws

def rowsFast (raw : List Raw) (off a b x y : Nat) : List Nat :=
  rowsFastGo a b x y (off + 1) raw

private theorem mem_rowsFastGo {a b x y : Nat} (ws : List Raw) (idx k : Nat)
    (hk : k < ws.length) (hh : hitFast a b x y ws[k] = true) :
    idx + k ∈ rowsFastGo a b x y idx ws := by
  induction ws generalizing idx k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hh
      simp [rowsFastGo, hh]
    | succ k' =>
      simp only [List.getElem_cons_succ] at hh
      have hrec := ih (idx + 1) k' (Nat.lt_of_succ_lt_succ hk) hh
      rw [show idx + 1 + k' = idx + (k' + 1) by omega] at hrec
      unfold rowsFastGo
      split
      · exact List.mem_cons_of_mem _ hrec
      · exact hrec

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
theorem forceFast {m d i off a b x y : Nat} {ws : List Word} {raw : List Raw}
    (agree : Realizes G t m) (cert : IndexBasic.valid m ws = true)
    (good : Matched raw (IndexBasic.decode ws))
    (bound : raw.all (fun w => w.all (fun u => u < 128)) = true)
    (v : Nat → Prop)
    (out : ∀ k (h : k < (IndexBasic.decode ws).length), (IndexBasic.decode ws)[k] ∈ family G t B → v (off + k + 1))
    (ea : Joint.decode d ∪ Joint.decode i = Joint.decode a) (eb : univ \ Joint.decode i = Joint.decode b)
    (hp : Joint.decode x ⊆ Joint.decode a) (hq : Joint.decode y ⊆ Joint.decode b)
    (dis : Disjoint (Joint.decode x) (Joint.decode y))
    (sp : stable m (Joint.decode x) = true) (sq : stable m (Joint.decode y) = true)
    (hx : x < 128) (hy : y < 128)
    (r : Selector.realizes t A B d i) :
    positive v (rowsFast raw off a b x y) := by
  obtain ⟨s, h⟩ := r
  have req := s.requests
  rw [h, ea, eb] at req
  have transfer (Z : Labels) (hz : stable m Z = true) : Stable G t Z :=
    fun u hu v hv e => of_decide_eq_true hz u hu v hv ((agree _ _).mpr e)
  obtain ⟨p, hm, sup⟩ := req _ _ hp hq dis (transfer _ sp) (transfer _ sq)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (certified cert agree hm)
  have hk' : k < raw.length := good.1.symm ▸ hk
  have hw127 : raw[k].all (fun u => u < 128) = true :=
    List.all_eq_true.mp bound raw[k] (List.getElem_mem hk')
  have hhit : hitFast a b x y raw[k] = true :=
    hitFast_of_hit hw127 hx hy (hit_of_supports (good.2 k hk' hk) sup)
  have hmem : off + k + 1 ∈ rowsFast raw off a b x y := by
    have := mem_rowsFastGo raw (off + 1) k hk' hhit
    rwa [show off + 1 + k = off + k + 1 by omega] at this
  exact positive_of_mem hmem (out k hk hm)

#print axioms forceFast
end Section6Pilot.SlotCheckFast
