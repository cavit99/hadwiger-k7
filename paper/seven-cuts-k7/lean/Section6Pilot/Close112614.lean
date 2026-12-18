import Section6Pilot.Assemble112614
import Section6Pilot.RevIndex
import PaperFour.PaletteCriticalSixBound
namespace Section6Pilot.Assemble112614
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112614 Attach112614
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112614 i j = true) : False := by
  have agree : Realizes G t 112614 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112614 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k => if k = 427 then witness t A {0,1,3} {4,5,6} 6
    else if k = 428 then witness t B {0,1,3} {4,5,6} 6 else False
  let v := val t A B rest
  have l (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (i+1) ↔ both t A U W :=
    (Membership.left i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have r (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (ps.length+i+1) ↔ both t B U W :=
    (Membership.right i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have aux427 : v 427 ↔ witness t A {0,1,3} {4,5,6} 6 := by
    unfold v Attach112614.val Selector.valuation
    rw [Membership.selector 427 (by decide)]
    rfl
  have aux428 : v 428 ↔ witness t B {0,1,3} {4,5,6} 6 := by
    unfold v Attach112614.val Selector.valuation
    rw [Membership.selector 428 (by decide)]
    rfl
  have c8591 : v 427 → ¬ v 3 → False := by
    intro p deny
    exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux427.mp p).1)
  have c8592 : v 427 → ¬ v 28 → False := by
    intro p deny
    exact deny ((l 27 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux427.mp p).2 0 (by decide)))
  have c8599 : v 2 → ¬ v 427 → ¬ v 6 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((l 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112614 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux427.mpr hand)
  have c8601 : v 2 → ¬ v 427 → ¬ v 3 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112614 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux427.mpr hand)
  have c8602 : v 428 → ¬ v 48 → False := by
    intro p deny
    exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux428.mp p).1)
  have c8603 : v 428 → ¬ v 73 → False := by
    intro p deny
    exact deny ((r 27 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux428.mp p).2 0 (by decide)))
  have c8605 : v 428 → ¬ v 66 → False := by
    intro p deny
    exact deny ((r 20 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux428.mp p).2 1 (by decide)))
  have c8607 : v 428 → ¬ v 55 → False := by
    intro p deny
    exact deny ((r 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux428.mp p).2 3 (by decide)))
  have c8610 : v 47 → ¬ v 428 → ¬ v 51 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112614 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux428.mpr hand)
  have c8613 : v 2 → ¬ v 28 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((l 27 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112614 2 j = true) j hj)
  have c8614 : v 2 → ¬ v 21 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((l 20 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112614 2 j = true) j hj)
  have c8615 : v 2 → ¬ v 10 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((l 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112614 2 j = true) j hj)
  have c8616 : v 47 → ¬ v 73 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((r 27 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112614 2 j = true) j hj)
  have c8617 : v 47 → ¬ v 66 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((r 20 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112614 2 j = true) j hj)
  have c8618 : v 47 → ¬ v 55 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((r 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112614 2 j = true) j hj)
  exact R112614.unsat v (inputs lit h ha hb rest ⟨c8591,c8592,c8599,c8601,c8602,c8603,c8605,c8607,c8610,c8613,c8614,c8615,c8616,c8617,c8618⟩)
#print axioms exclude
end Section6Pilot.Assemble112614
