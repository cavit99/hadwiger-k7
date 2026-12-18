import Section6Pilot.UniqueFamily
import Section6Pilot.IndexBasic

/-! A unique-neighbour clause uses only three lookups in the shared word list.
No completeness premise or normalization of an entire partition table is needed. -/
namespace Section6Pilot.UniqueIndex
open C21 C21.Graph Finset Family Section6Pilot.Membership IndexBasic

theorem entry {ws : List Word} {i : Nat} (w : Word) {P : Partition}
    (atWord : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    (decode ws)[i]? = some P := by
  simp [decode, atWord, eq]

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : V ≃ ↥T} {m : Nat}

theorem row (agree : Realizes G t m)
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (ws : List Word) (aux : Nat → Prop)
    (off i j k : Nat) (U W : Finset V) (y x a b : V)
    (side : off = 0 ∨ off = ws.length)
    (cu : U.card = 3) (cw : W.card = 3) (hx : x ∈ W)
    (near : ∀ z ∈ W, Census.bit m z y = true ↔ z = x)
    (pair : W.erase x = {a,b})
    (src : (decode ws)[i]? = some {U,W,{y}})
    (fst : (decode ws)[j]? = some {U,{y},{a},W.erase a})
    (snd : (decode ws)[k]? = some {U,{y},{b},W.erase b}) :
    let p := assign (decode ws) (family G t A) (family G t B) aux
    p (off+i+1) → ¬p (off+j+1) → ¬p (off+k+1) → False := by
  let p := assign (decode ws) (family G t A) (family G t B) aux
  have go (X Y : Finset (Fin G.n)) (s : G.Separated X Y)
      (c : ∀ z, z ∈ T ↔ z ∉ X ∧ z ∉ Y) (hX : X.Nonempty) (hY : Y.Nonempty)
      (lookup : ∀ l (hl : l < (decode ws).length),
        p (off+l+1) ↔ (decode ws)[l] ∈ family G t X) :
      p (off+i+1) → ¬p (off+j+1) → ¬p (off+k+1) → False := by
    have useEntry (l : Nat) (P : Partition) (h : (decode ws)[l]? = some P) :
        p (off+l+1) ↔ P ∈ family G t X := by
      obtain ⟨hl,rfl⟩ := List.getElem?_eq_some_iff.mp h
      exact lookup l hl
    intro start noA noB
    obtain ⟨r,hr,out⟩ := UniqueFamily.unique_neighbour t crit conn s c hX hY alpha
      U W y x cu cw hx (fun z hz => (agree z y).symm.trans (near z hz))
      ((useEntry i _ src).mp start)
    rw [pair, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact noA ((useEntry j _ fst).mpr out)
    · exact noB ((useEntry k _ snd).mpr out)
  rcases side with rfl | rfl
  · apply go A B sep cut ha hb
    intro l hl
    rw [Nat.zero_add]
    exact Membership.left l hl
  · apply go B A ⟨sep.1.symm,fun x hx' y hy e => sep.2 y hy x hx' e.symm⟩
      (fun z => (cut z).trans and_comm) hb ha
    intro l hl
    rw [show ws.length = (decode ws).length by simp [decode]]
    exact Membership.right l hl

#print axioms row
end Section6Pilot.UniqueIndex
