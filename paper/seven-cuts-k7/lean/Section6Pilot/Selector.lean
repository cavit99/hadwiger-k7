import Section6Pilot.JointLink
import Section6Pilot.IndexBasicInit

namespace Section6Pilot.Selector
open C21 C21.Graph Finset Section6Pilot.Route Section6Pilot.Joint Section6Pilot.Hub
open Section6Pilot.Family Section6Pilot.Membership Section6Pilot.IndexBasic
open scoped Classical

structure Spec where
  reverse : Bool
  d : Nat
  i : Nat
  deriving DecidableEq

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
def realizes (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (d i : Nat) : Prop :=
  ∃ s : Selection G t A B (Joint.decode d), s.I = Joint.decode i

def aux (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (key : Nat → Option Spec)
    (rest : Nat → Prop) (id : Nat) : Prop :=
  match key id with
  | none => rest id
  | some s => if s.reverse then realizes t B A s.d s.i else realizes t A B s.d s.i

variable {ps : List Partition} {key : Nat → Option Spec} {rest : Nat → Prop}
def valuation (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (ps : List Partition)
    (key : Nat → Option Spec) (rest : Nat → Prop) :=
  assign ps (family G t A) (family G t B) (aux t A B key rest)

theorem meaning {id d i : Nat} {rev : Bool} (high : 2*ps.length < id)
    (k : key id = some ⟨rev,d,i⟩) :
    valuation t A B ps key rest id ↔
      if rev then realizes t B A d i else realizes t A B d i := by
  rw [valuation, Membership.selector id high, aux, k]

theorem choices {d : Nat} {ids : List Nat}
    (existsModel : Nonempty (Selection G t A B (Joint.decode d)))
    (nonempty : (univ \ Joint.decode d).Nonempty)
    (v : Nat → Prop)
    (cover : ∀ J : Labels, J ⊆ univ \ Joint.decode d →
      (univ \ Joint.decode d).min' nonempty ∈ J →
      ∃ id ∈ ids, ∃ i, J = Joint.decode i ∧ (realizes t A B d i → v id)) :
    positive v ids := by
  obtain ⟨s⟩ := existsModel
  obtain ⟨id,hi,i,hj,ok⟩ := cover s.I s.sub (s.least nonempty)
  exact positive_of_mem hi (ok ⟨s,hj⟩)

def test (a b P Q : Labels) (p : Partition) : Bool :=
  decide (∃ u ∈ insert (∅ : Labels) p, ∃ w ∈ insert (∅ : Labels) p,
    (u = w → u = ∅) ∧
    p.card + (if u = ∅ then 1 else 0) + (if w = ∅ then 1 else 0) ≤ 6 ∧
    u ∩ a = P ∧ w ∩ b = Q)

theorem request {m d i off : Nat} {ws : List Word}
    (agree : Realizes G t m) (ok : IndexBasic.valid m ws = true)
    (v : Nat → Prop)
    (readout : ∀ j (h : j < (IndexBasic.decode ws).length),
      (IndexBasic.decode ws)[j] ∈ family G t B → v (off + j + 1))
    (P Q : Labels) (hp : P ⊆ Joint.decode d ∪ Joint.decode i)
    (hq : Q ⊆ univ \ Joint.decode i) (dis : Disjoint P Q)
    (sp : stable m P = true) (sq : stable m Q = true)
    (r : realizes t A B d i) :
    positive v (row (IndexBasic.decode ws)
      (test (Joint.decode d ∪ Joint.decode i) (univ \ Joint.decode i) P Q) off) := by
  obtain ⟨s,h⟩ := r
  have req := s.requests
  rw [h] at req
  have transfer (Z : Labels) (hz : stable m Z = true) : Stable G t Z :=
    fun x hx y hy e => of_decide_eq_true hz x hx y hy ((agree _ _).mpr e)
  obtain ⟨p,hm,sup⟩ := req P Q hp hq dis (transfer _ sp) (transfer _ sq)
  exact row_of_entry readout (fun _ h => certified ok agree h) ⟨p,hm,decide_eq_true sup⟩

#print axioms meaning
#print axioms choices
#print axioms request
end Section6Pilot.Selector
