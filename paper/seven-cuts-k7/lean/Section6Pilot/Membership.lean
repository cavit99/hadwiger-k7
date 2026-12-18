import Section6Pilot.Family

namespace Section6Pilot.Membership
open C21 C21.Graph Finset Section6Pilot.Family

abbrev Partition := Finset (Finset (Fin 7))

/-- The two membership ranges start at 1 and n+1. All higher identifiers
    are the auxiliary propositions for this particular instance. -/
def assign (ps : List Partition) (a b : Set Partition) (aux : Nat → Prop)
    (id : Nat) : Prop :=
  if id = 0 then False
  else if id ≤ ps.length then ∃ p, ps[id-1]? = some p ∧ p ∈ a
  else if id ≤ 2*ps.length then ∃ p, ps[id-1-ps.length]? = some p ∧ p ∈ b
  else aux id

variable {ps : List Partition} {a b : Set Partition} {aux : Nat → Prop}

theorem left (i : Nat) (hi : i < ps.length) :
    assign ps a b aux (i+1) ↔ ps[i] ∈ a := by
  simp [assign, show i+1 ≤ ps.length by omega, List.getElem?_eq_getElem hi]

theorem right (i : Nat) (hi : i < ps.length) :
    assign ps a b aux (ps.length+i+1) ↔ ps[i] ∈ b := by
  have e : ps.length+i+1-1-ps.length = i := by omega
  rw [assign, if_neg (by omega), if_neg (by omega), if_pos (by omega), e,
    List.getElem?_eq_getElem hi]
  simp

theorem selector (i : Nat) (hi : 2*ps.length < i) :
    assign ps a b aux i ↔ aux i := by
  rw [assign, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

variable {G : Graph} {T A B : Finset (Fin G.n)}
/-- The actual negative-negative input clause, in the same continuation
    representation as Fast.clause. No condition on auxiliary variables. -/
theorem forbid (t : Fin 7 ≃ ↥T) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ps : List Partition) (aux : Nat → Prop) (i : Nat) (hi : i < ps.length) :
    let p := assign ps (family G t A) (family G t B) aux
    p (i+1) → p (ps.length+i+1) → False := by
  intro p l r
  exact Set.disjoint_left.mp (family_disjoint t crit sep cut)
    ((left i hi).mp l) ((right i hi).mp r)
#print axioms forbid
end Section6Pilot.Membership
