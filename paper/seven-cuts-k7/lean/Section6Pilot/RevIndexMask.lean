import Section6Pilot.RevIndex
import Section6Pilot.IndexBasic245752

namespace Section6Pilot.RevIndex.Mask245752
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask245752
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def X : Finset V := {0,1,2}
def Y : Finset V := {4,5,6}

variable {G : Graph} {T A B : Finset (Fin G.n)} {e : V ≃ ↥T}

/-- Override just the two reversible selectors. The residual assignment
can implement unrelated rules and the attachment key is independent. -/
def rest (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (fallback : Nat → Prop) (id : Nat) :=
  if id = 389 then witness e A X Y 6
  else if id = 390 then witness e B X Y 6
  else fallback id

theorem rest_other (fallback : Nat → Prop) {id : Nat} (l : id ≠ 389) (r : id ≠ 390) :
    rest e A B fallback id ↔ fallback id := by simp [rest,l,r]

structure Facts (v : Nat → Prop) (o r : Nat) : Prop where
  hand3 : v r → v (o+3)
  hand9 : v r → v (o+9)
  hand16 : v r → v (o+16)
  hand23 : v r → v (o+23)
  split6 : v (o+2) → v r ∨ v (o+6)
  split5 : v (o+2) → v r ∨ v (o+5)
  split3 : v (o+2) → v r ∨ v (o+3)
  forced23 : v (o+2) → v (o+23)
  forced16 : v (o+2) → v (o+16)
  forced9 : v (o+2) → v (o+9)

theorem facts (agree : Realizes G e 245752)
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (v : Nat → Prop) (o r : Nat)
    (get : ∀ i (hi : i < ps.length), v (o+i+1) ↔ ps[i] ∈ family G e A)
    (aux : v r ↔ witness e A X Y 6) : Facts v o r := by
  have atPair (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) :
      v (o+i+1) ↔ both e A U W :=
    (get i hi).trans (lookup (ws := ws) hi w hw U W ok)
  have h2 := atPair 1 (by decide +kernel) [0,0,0,1,2,2,2] rfl X Y
    (by unfold matchesPair; decide +kernel)
  have h3 := atPair 2 (by decide +kernel) [0,0,0,1,2,2,3] rfl X (Y.erase 6)
    (by unfold matchesPair; decide +kernel)
  have h5 := atPair 4 (by decide +kernel) [0,0,0,1,2,3,2] rfl X (Y.erase 5)
    (by unfold matchesPair; decide +kernel)
  have h6 := atPair 5 (by decide +kernel) [0,0,0,1,2,3,3] rfl X (Y.erase 4)
    (by unfold matchesPair; decide +kernel)
  have h9 := atPair 8 (by decide +kernel) [0,0,1,2,3,3,3] rfl (X.erase 2) Y
    (by unfold matchesPair; decide +kernel)
  have h16 := atPair 15 (by decide +kernel) [0,1,0,2,3,3,3] rfl (X.erase 1) Y
    (by unfold matchesPair; decide +kernel)
  have h23 := atPair 22 (by decide +kernel) [0,1,1,2,3,3,3] rfl (X.erase 0) Y
    (by unfold matchesPair; decide +kernel)
  have forward (p : v (o+2)) :
      v r ∨ ∀ t ∈ Y, both e A X (Y.erase t) := by
    rcases RevIndex.split agree crit conn sep cut ha hb alpha X Y 3
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (h2.mp p)
        with all|⟨t,ht,edge,h⟩
    · exact .inr all
    have only : ∀ i ∈ Y, Census.bit 245752 3 i ≠ true → i = 6 := by decide +kernel
    rw [only _ ht edge] at h
    exact .inl (aux.mpr h)
  have reverse (p : v (o+2)) (t : V) (ht : t ∈ X) : both e A (X.erase t) Y := by
    have start : both e A Y X := by
      unfold both
      rw [pair_comm]
      exact h2.mp p
    rcases RevIndex.split agree crit conn sep cut ha hb alpha Y X 3
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) start
        with all|⟨u,hu,edge,_⟩
    · unfold both
      rw [pair_comm]
      exact all _ ht
    · have complete : ∀ i ∈ X, Census.bit 245752 3 i = true := by decide +kernel
      exact False.elim (edge (complete _ hu))
  exact ⟨fun h => h3.mpr (aux.mp h).1,
    fun h => h9.mpr ((aux.mp h).2 2 (by decide +kernel)),
    fun h => h16.mpr ((aux.mp h).2 1 (by decide +kernel)),
    fun h => h23.mpr ((aux.mp h).2 0 (by decide +kernel)),
    fun p => (forward p).imp_right fun s => h6.mpr (s 4 (by decide +kernel)),
    fun p => (forward p).imp_right fun s => h5.mpr (s 5 (by decide +kernel)),
    fun p => (forward p).imp_right fun s => h3.mpr (s 6 (by decide +kernel)),
    fun p => h23.mpr (reverse p 0 (by decide +kernel)),
    fun p => h16.mpr (reverse p 1 (by decide +kernel)),
    fun p => h9.mpr (reverse p 2 (by decide +kernel))⟩

theorem bothFacts (agree : Realizes G e 245752)
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (key : Nat → Option Selector.Spec) (fallback : Nat → Prop)
    (k389 : key 389 = none) (k390 : key 390 = none) :
    let v := Selector.valuation e A B ps key (rest e A B fallback)
    Facts v 0 389 ∧ Facts v 34 390 := by
  intro v
  have rev : G.Separated B A :=
    ⟨sep.1.symm,fun x hx y hy a => sep.2 y hy x hx a.symm⟩
  constructor
  · refine facts agree crit conn sep cut ha hb alpha v 0 389 ?_ ?_
    · intro i hi
      rw [Nat.zero_add]
      exact Membership.left i hi
    · unfold v Selector.valuation
      rw [Membership.selector 389 (by decide +kernel), Selector.aux, k389]
      exact Iff.rfl
  · refine facts agree crit conn rev (fun x => (cut x).trans and_comm) hb ha alpha v 34 390 ?_ ?_
    · intro i hi
      exact Membership.right i hi
    · unfold v Selector.valuation
      rw [Membership.selector 390 (by decide +kernel), Selector.aux, k390]
      exact Iff.rfl

#print axioms bothFacts
end Section6Pilot.RevIndex.Mask245752
