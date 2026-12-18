import C21.EightData
import C21.NineCases

namespace C21.EightCases

set_option maxRecDepth 8192

open EightData

private def index (i j : Fin 8) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  a*(15-a)/2+(b-a-1)

def shape (r : Fin 20) : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ (masks[r.val]?.getD 0).testBit (index i j) = false
  symm := by constructor; exact fun i j h => ⟨h.1.symm,by simpa [index,Nat.min_comm,Nat.max_comm] using h.2⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

instance (r : Fin 20) : DecidableRel (shape r).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (masks[r.val]?.getD 0).testBit (index i j) = false))

def weight (r : Fin 20) : Nat := weights[r.val]?.getD 5

private def datum (r : Fin 20) (i j : Fin 8) := transitions[64*r.val+8*i.val+j.val]?.getD 0
private def next (d : Nat) := Fin.ofNat 20 (d % 32)
private def perm (d : Nat) (v : Fin 8) := Fin.ofNat 8 ((d >>> (5+3*v.val)) % 8)
private def apart (a b i j : Fin 8) : Prop := ¬((a=i ∧ b=j) ∨ (a=j ∧ b=i))
private instance (a b i j : Fin 8) : Decidable (apart a b i j) := by unfold apart; infer_instance

private def Valid (r : Fin 20) (i j : Fin 8) (d : Nat) : Prop :=
  weight (next d) ≤ weight r + 1 ∧
  (∀ a b, perm d a = perm d b → a = b) ∧
  ∀ a b, (shape (next d)).Adj (perm d a) (perm d b) ↔ (shape r).Adj a b ∧ apart a b i j

private instance (r : Fin 20) (i j : Fin 8) (d : Nat) : Decidable (Valid r i j d) := by
  unfold Valid; infer_instance

def TransitionsValid : Prop := ∀ (r : Fin 20), weight r < 4 →
  ∀ (i j : Fin 8), Valid r i j (datum r i j)
instance : Decidable TransitionsValid := by unfold TransitionsValid; infer_instance

private def bags (r : Fin 20) (i : Fin 7) : Finset (Fin 8) :=
  Finset.univ.filter (fun j => (((models[r.val]?.getD #[])[i.val]?).getD 0).testBit j.val)

private instance : DecidableRel k7minus.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))))
private instance (r : Fin 20) : Decidable (CliqueBags k7minus (shape r) (bags r)) := by
  unfold CliqueBags; infer_instance

set_option maxRecDepth 8192 in
private theorem verified : ∀ r : Fin 20, r ≠ 14 → r ≠ 19 → CliqueBags k7minus (shape r) (bags r) := by decide

theorem normalModel (r : Fin 20) (h : r ≠ 14) (k : r ≠ 19) : IsMinor k7minus (shape r) :=
  modelOfCliqueBags (verified r h k)

theorem exceptionalWeight : weight 14 = 4 ∧ weight 19 = 4 := by decide

/-- The labelled graph obtained from the complete eight-vertex graph by
removing the pairs in F. Diagonal pairs have no effect. -/
def without (F : Finset (Sym2 (Fin 8))) : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ s(i,j) ∉ F
  symm := by constructor; exact fun i j h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩
  loopless := by constructor; exact fun _ h => h.1 rfl

/-- For every set of at most four missing edges, a checked sequence of vertex
relabelings puts the graph into one of the 20 types of weights zero to four. -/
theorem classify (checked : TransitionsValid) (F : Finset (Sym2 (Fin 8))) (bound : F.card ≤ 4) :
    ∃ r : Fin 20, weight r ≤ F.card ∧ Nonempty (without F ≃g shape r) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨0,by decide,⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩⟩
    change ∀ {i j : Fin 8}, (shape 0).Adj i j ↔ i ≠ j ∧ s(i,j) ∉ (∅ : Finset _)
    decide
  | @insert e F fresh ih =>
    rw [Finset.card_insert_of_notMem fresh] at bound ⊢
    obtain ⟨r,rwgt,⟨f⟩⟩ := ih (by omega)
    induction e using Sym2.ind with
    | h u v =>
      let d := datum r (f u) (f v)
      have result : Valid r (f u) (f v) d := checked r (by omega) (f u) (f v)
      obtain ⟨weightBound,inject,edges⟩ := result
      have wi : Function.Injective (perm d) := fun a b h => inject a b h
      let ep := Equiv.ofBijective (perm d) ((Finite.injective_iff_bijective).mp wi)
      refine ⟨next d,by omega,⟨{ toEquiv := f.toEquiv.trans ep, map_rel_iff' := ?_ }⟩⟩
      intro x y
      change (shape (next d)).Adj (perm d (f x)) (perm d (f y)) ↔ x ≠ y ∧ s(x,y) ∉ insert s(u,v) F
      rw [edges,f.map_rel_iff]
      change (x ≠ y ∧ s(x,y) ∉ F) ∧ apart (f x) (f y) (f u) (f v) ↔ _
      simp only [apart,f.injective.eq_iff,Finset.mem_insert,Sym2.eq_iff]
      constructor
      · rintro ⟨⟨ne,old⟩,keep⟩
        exact ⟨ne,fun h => h.elim keep old⟩
      · rintro ⟨ne,missing⟩
        exact ⟨⟨ne,fun h => missing (Or.inr h)⟩,fun h => missing (Or.inl h)⟩

end C21.EightCases
