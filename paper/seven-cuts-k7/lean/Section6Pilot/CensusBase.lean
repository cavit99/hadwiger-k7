import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! Section 6 census: semantics and sound leaf constructors. The free edges in
the table are in order 03,13,23,04,14,24,05,15,25,06,16,26,36,46,56.
The natural number used for descent is JUST the first nine bits. -/
namespace Section6Pilot.Census
abbrev V := Fin 7
abbrev Graph := V → V → Bool
def pull (A : Graph) (p : V → V) : Graph := fun i j => A (p i) (p j)

/-- The supplement orders edges by larger endpoint, then smaller endpoint. -/
def bit (m : Nat) (i j : V) : Bool :=
  if i < j then m.testBit (j.val * (j.val - 1) / 2 + i.val)
  else if j < i then m.testBit (i.val * (i.val - 1) / 2 + j.val)
  else false

def masks : List Nat :=
  [35616, 35617, 35618, 35619, 35622, 35628, 35629, 36644, 36646, 36652, 39572, 39573, 39574, 39582, 39584, 39585, 39587, 39588, 39589, 39596, 39597, 39664, 39666, 39856, 39857, 39859, 39864, 40880, 40888, 48020, 48021, 48022, 48030, 102176, 102178, 102182, 102188, 104011, 104012, 104013, 104020, 104021, 104022, 104030, 104096, 104097, 104099, 104100, 104101, 104108, 104109, 104168, 104172, 104176, 104184, 104368, 104376, 104440, 106208, 106210, 106214, 106274, 106278, 106280, 106284, 106296, 106344, 106352, 106360, 106488, 111558, 111564, 111566, 111582, 112459, 112460, 112461, 112462, 112468, 112469, 112470, 112478, 112546, 112550, 112610, 112612, 112614, 114656, 114658, 114662, 237288, 237304, 237560, 241483, 241492, 241493, 241611, 241634, 241638, 245707, 245720, 245752, 507851]

theorem size : masks.length = 103 := rfl
theorem distinct : masks.Nodup := by decide +kernel

def table (a b c d e f g h i j k l m n o : Bool) : Graph :=
  ![![false,false,false,a,d,g,j], ![false,false,false,b,e,h,k],
    ![false,false,false,c,f,i,l], ![a,b,c,false,false,false,m],
    ![d,e,f,false,false,false,n], ![g,h,i,false,false,false,o],
    ![j,k,l,m,n,o,false]]

def fixed (A : Graph) : Bool :=
  !(A 0 1 || A 0 2 || A 1 2 || A 3 4 || A 3 5 || A 4 5)

def four (A : Graph) : Bool :=
  !(A 0 1 || A 0 2 || A 0 3 || A 1 2 || A 1 3 || A 2 3)

def conflict (A : Graph) : Bool :=
  !(A 0 1 || A 0 2 || A 1 2) && A 3 4 && A 3 5 && A 4 5

def score (A : Graph) : Nat :=
  (A 0 3).toNat + 2*(A 1 3).toNat + 4*(A 2 3).toNat +
  8*(A 0 4).toNat + 16*(A 1 4).toNat + 32*(A 2 4).toNat +
  64*(A 0 5).toNat + 128*(A 1 5).toNat + 256*(A 2 5).toNat

def upper (A B : Graph) : Bool :=
  (A 0 1 == B 0 1) &&
  (A 0 2 == B 0 2) && (A 1 2 == B 1 2) &&
  (A 0 3 == B 0 3) && (A 1 3 == B 1 3) && (A 2 3 == B 2 3) &&
  (A 0 4 == B 0 4) && (A 1 4 == B 1 4) && (A 2 4 == B 2 4) && (A 3 4 == B 3 4) &&
  (A 0 5 == B 0 5) && (A 1 5 == B 1 5) && (A 2 5 == B 2 5) && (A 3 5 == B 3 5) && (A 4 5 == B 4 5) &&
  (A 0 6 == B 0 6) && (A 1 6 == B 1 6) && (A 2 6 == B 2 6) && (A 3 6 == B 3 6) && (A 4 6 == B 4 6) && (A 5 6 == B 5 6)

structure Simple (A : Graph) : Prop where
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = false

theorem upper_eq {A B : Graph} (a : Simple A) (b : Simple B)
    (h : upper A B = true) : A = B := by
  have up : ∀ i j, i < j → A i j = B i j := by
    simp only [upper, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨x1,x2⟩,x3⟩,x4⟩,x5⟩,x6⟩,x7⟩,x8⟩,x9⟩,x10⟩,x11⟩,
      x12⟩,x13⟩,x14⟩,x15⟩,x16⟩,x17⟩,x18⟩,x19⟩,x20⟩,x21⟩ := h
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | assumption | exact absurd hij (by decide)
  funext i j
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact up i j lt
  · rw [a.diag, b.diag]
  · rw [a.symm, b.symm, up j i gt]

theorem bit_simple (m : Nat) : Simple (bit m) := by
  constructor
  · intro i j
    unfold bit
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h, not_lt_of_ge h.le]
    · rfl
    · simp [h, not_lt_of_ge h.le]
  · intro i; simp [bit]

theorem as_table {A : Graph} (a : Simple A) (f : fixed A = true) :
    A = table (A 0 3) (A 1 3) (A 2 3) (A 0 4) (A 1 4) (A 2 4) (A 0 5) (A 1 5)
      (A 2 5) (A 0 6) (A 1 6) (A 2 6) (A 3 6) (A 4 6) (A 5 6) := by
  simp [fixed] at f
  obtain ⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩ := f
  funext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | assumption | apply a.diag | exact a.symm _ _ | exact (a.symm _ _).trans (by assumption)

def invTest (p q : V → V) : Bool :=
  (q (p 0) == 0) && (q (p 1) == 1) && (q (p 2) == 2) && (q (p 3) == 3) &&
  (q (p 4) == 4) && (q (p 5) == 5) && (q (p 6) == 6)

noncomputable def perm (p q : V → V) (h : invTest p q = true) : Equiv.Perm V :=
  Equiv.ofBijective p (Finite.injective_iff_bijective.mp (by
    have inv : Function.LeftInverse q p := by
      simp only [invTest, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
      intro i; fin_cases i <;> assumption
    exact inv.injective))

def Pass (A : Graph) : Prop :=
  Simple A → (∀ p : Equiv.Perm V, four (pull A p) = false) →
  (∀ p : Equiv.Perm V, conflict (pull A p) = false) →
  (∀ p : Equiv.Perm V, fixed (pull A p) = true → score A ≤ score (pull A p)) →
  ∃ m ∈ masks, ∃ p : Equiv.Perm V, pull A p = bit m

theorem reject (A : Graph) (p q : V → V) (h : invTest p q = true)
    (e : (four (pull A p) || conflict (pull A p)) = true) : Pass A := by
  intro _ hf hc _
  change (four (pull A (perm p q h)) || conflict (pull A (perm p q h))) = true at e
  rw [hf, hc] at e
  contradiction

theorem reduce (A : Graph) (p q : V → V) (h : invTest p q = true)
    (f : fixed (pull A p) = true) (e : decide (score (pull A p) < score A) = true) :
    Pass A := by
  intro _ _ _ least
  exact False.elim (Nat.not_lt_of_le (least (perm p q h) f) (of_decide_eq_true e))

theorem hit (A : Graph) (p q : V → V) (h : invTest p q = true)
    (m : Nat) (hm : m ∈ masks) (e : upper (pull A p) (bit m) = true) : Pass A := by
  intro ha _ _ _
  exact ⟨m, hm, perm p q h, upper_eq ⟨fun i j => ha.symm _ _, fun i => ha.diag _⟩ (bit_simple m) e⟩

end Section6Pilot.Census
