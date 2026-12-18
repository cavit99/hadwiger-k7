import Section6Pilot.Attach106278
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch01
import Section6Pilot.DirectBatch06
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble106278
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask106278 Attach106278
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 106278 i j = true) : False := by
  have agree : Realizes G t 106278 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 106278 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 531 then witness t A {0,1,3} {4,5,6} 6 else
    if k = 532 then witness t B {0,1,3} {4,5,6} 6 else
    if k = 533 then witness t A {0,1,4} {3,5,6} 6 else
    if k = 534 then witness t B {0,1,4} {3,5,6} 6 else
    False
  let v := val t A B rest
  let aux := Selector.aux t A B lookup rest
  have no := Membership.forbid t h.crit h.sep h.cut ps aux
  have l (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (i+1) ↔ both t A U W :=
    (Membership.left i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have r (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (ps.length+i+1) ↔ both t B U W :=
    (Membership.right i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have aux531 : v 531 ↔ witness t A {0,1,3} {4,5,6} 6 := by
    unfold v Attach106278.val Selector.valuation
    rw [Membership.selector 531 (by decide)]
    rfl
  have aux532 : v 532 ↔ witness t B {0,1,3} {4,5,6} 6 := by
    unfold v Attach106278.val Selector.valuation
    rw [Membership.selector 532 (by decide)]
    rfl
  have aux533 : v 533 ↔ witness t A {0,1,4} {3,5,6} 6 := by
    unfold v Attach106278.val Selector.valuation
    rw [Membership.selector 533 (by decide)]
    rfl
  have aux534 : v 534 ↔ witness t B {0,1,4} {3,5,6} 6 := by
    unfold v Attach106278.val Selector.valuation
    rw [Membership.selector 534 (by decide)]
    rfl
  have c15127 : v 531 → ¬ v 3 → False := by
    intro p deny
    exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux531.mp p).1)
  have c15137 : v 2 → ¬ v 531 → ¬ v 3 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106278 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux531.mpr hand)
  have c15138 : v 532 → ¬ v 76 → False := by
    intro p deny
    exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux532.mp p).1)
  have c15139 : v 532 → ¬ v 115 → False := by
    intro p deny
    exact deny ((r 41 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux532.mp p).2 0 (by decide)))
  have c15141 : v 532 → ¬ v 105 → False := by
    intro p deny
    exact deny ((r 31 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux532.mp p).2 1 (by decide)))
  have c15143 : v 532 → ¬ v 94 → False := by
    intro p deny
    exact deny ((r 20 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux532.mp p).2 3 (by decide)))
  have c15147 : v 75 → ¬ v 532 → ¬ v 78 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((r 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106278 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux532.mpr hand)
  have c15148 : v 75 → ¬ v 532 → ¬ v 76 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 106278 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux532.mpr hand)
  have c15149 : v 2 → ¬ v 42 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((l 41 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106278 2 j = true) j hj)
  have c15150 : v 2 → ¬ v 32 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((l 31 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106278 2 j = true) j hj)
  have c15151 : v 2 → ¬ v 21 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((l 20 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106278 2 j = true) j hj)
  have c15154 : v 75 → ¬ v 94 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((r 20 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 106278 2 j = true) j hj)
  have c15155 : v 533 → ¬ v 10 → False := by
    intro p deny
    exact deny ((l 9 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux533.mp p).1)
  have c15156 : v 533 → ¬ v 56 → False := by
    intro p deny
    exact deny ((l 55 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux533.mp p).2 0 (by decide)))
  have c15158 : v 533 → ¬ v 49 → False := by
    intro p deny
    exact deny ((l 48 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux533.mp p).2 1 (by decide)))
  have c15164 : v 9 → ¬ v 533 → ¬ v 12 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
      exact deny ((l 11 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {0,1,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106278 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux533.mpr hand)
  have c15165 : v 9 → ¬ v 533 → ¬ v 10 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
      exact deny ((l 9 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106278 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux533.mpr hand)
  have c15166 : v 534 → ¬ v 83 → False := by
    intro p deny
    exact deny ((r 9 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr (aux534.mp p).1)
  have c15167 : v 534 → ¬ v 129 → False := by
    intro p deny
    exact deny ((r 55 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux534.mp p).2 0 (by decide)))
  have c15169 : v 534 → ¬ v 122 → False := by
    intro p deny
    exact deny ((r 48 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {0,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux534.mp p).2 1 (by decide)))
  have c15171 : v 534 → ¬ v 89 → False := by
    intro p deny
    exact deny ((r 15 (by decide) [0, 0, 1, 2, 3, 2, 2] rfl {0,1} {3,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux534.mp p).2 4 (by decide)))
  have c15175 : v 82 → ¬ v 534 → ¬ v 85 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({3,5,6} : Finset V).erase 5 = {3,6} by decide] at mem
      exact deny ((r 11 (by decide) [0, 0, 1, 2, 0, 3, 2] rfl {0,1,4} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106278 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux534.mpr hand)
  have c15176 : v 82 → ¬ v 534 → ¬ v 83 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,4} {3,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {0,1,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({3,5,6} : Finset V).erase 6 = {3,5} by decide] at mem
      exact deny ((r 9 (by decide) [0, 0, 1, 2, 0, 2, 3] rfl {0,1,4} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 106278 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux534.mpr hand)
  have c15177 : v 9 → ¬ v 56 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
      exact deny ((l 55 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106278 2 j = true) j hj)
  have c15178 : v 9 → ¬ v 49 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
      exact deny ((l 48 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106278 2 j = true) j hj)
  have c15180 : v 82 → ¬ v 129 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
      exact deny ((r 55 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106278 2 j = true) j hj)
  have c15181 : v 82 → ¬ v 122 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 8 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,4} : Finset V).erase 1 = {0,4} by decide] at mem
      exact deny ((r 48 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 106278 2 j = true) j hj)
  exact R106278.unsat v (show R106278.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 4 (by decide), no 8 (by decide)⟩⟩, ⟨⟨no 9 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 15 (by decide)⟩⟩⟩, ⟨⟨⟨no 20 (by decide), no 31 (by decide)⟩, ⟨no 34 (by decide), no 41 (by decide)⟩⟩, ⟨⟨no 44 (by decide), no 48 (by decide)⟩, ⟨no 51 (by decide), no 55 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 58 (by decide), row347 h.agree rest⟩, ⟨row348 h.agree rest, row349 h.agree rest⟩⟩, ⟨⟨row353 h.agree rest, row360 h.agree rest⟩, ⟨row363 h.agree rest, row366 h.agree rest⟩⟩⟩, ⟨⟨⟨row421 h.agree rest, row422 h.agree rest⟩, ⟨row423 h.agree rest, row425 h.agree rest⟩⟩, ⟨⟨row426 h.agree rest, row427 h.agree rest⟩, ⟨row497 h.agree rest, row498 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row499 h.agree rest, row503 h.agree rest⟩, ⟨row510 h.agree rest, row513 h.agree rest⟩⟩, ⟨⟨row522 h.agree rest, row605 h.agree rest⟩, ⟨row606 h.agree rest, row607 h.agree rest⟩⟩⟩, ⟨⟨⟨row609 h.agree rest, row610 h.agree rest⟩, ⟨row611 h.agree rest, row691 h.agree rest⟩⟩, ⟨⟨row692 h.agree rest, row693 h.agree rest⟩, ⟨row694 h.agree rest, row699 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row701 h.agree rest, row703 h.agree rest⟩, ⟨row709 h.agree rest, row710 h.agree rest⟩⟩, ⟨⟨row765 h.agree rest, row766 h.agree rest⟩, ⟨row769 h.agree rest, row770 h.agree rest⟩⟩⟩, ⟨⟨⟨row771 h.agree rest, row851 h.agree rest⟩, ⟨row852 h.agree rest, row853 h.agree rest⟩⟩, ⟨⟨row854 h.agree rest, row859 h.agree rest⟩, ⟨row861 h.agree rest, row863 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row873 h.agree rest, row874 h.agree rest⟩, ⟨row937 h.agree rest, row938 h.agree rest⟩⟩, ⟨⟨row941 h.agree rest, row942 h.agree rest⟩, ⟨row943 h.agree rest, row1013 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1014 h.agree rest lit h.crit h.sep h.cut ha hb, row1028 h.agree rest⟩, ⟨row1094 h.agree rest, row1178 h.agree rest⟩⟩, ⟨⟨row1278 h.agree rest, row1378 h.agree rest⟩, ⟨row1438 h.agree rest, row1542 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1610 h.agree rest, row1682 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row4836 h.agree rest, row4900 h.agree rest⟩⟩, ⟨⟨row4904 h.agree rest, row5002 h.agree rest⟩, ⟨row5062 h.agree rest, row5066 h.agree rest⟩⟩⟩, ⟨⟨⟨row5146 h.agree rest, row5224 h.agree rest⟩, ⟨row5228 h.agree rest, row5308 h.agree rest⟩⟩, ⟨⟨row5432 h.agree rest, row5436 h.agree rest⟩, ⟨row5530 h.agree rest lit h.crit h.sep h.cut ha hb, row6106 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6174 h.agree rest, row6230 h.agree rest⟩, ⟨row6236 h.agree rest, row6322 h.agree rest⟩⟩, ⟨⟨row6324 h.agree rest, row6328 h.agree rest⟩, ⟨row6406 h.agree rest, row6410 h.agree rest⟩⟩⟩, ⟨⟨⟨row6486 h.agree rest, row6490 h.agree rest⟩, ⟨row6596 h.agree rest, row6602 h.agree rest⟩⟩, ⟨⟨row6606 h.agree rest, row6612 h.agree rest⟩, ⟨row6676 h.agree rest, row6682 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row6686 h.agree rest, row6696 h.agree rest⟩, ⟨row6770 h.agree rest lit h.crit h.sep h.cut ha hb, row12142 h.agree rest⟩⟩, ⟨⟨row12143 h.agree rest, row12144 h.agree rest⟩, ⟨row12150 h.agree rest, row12154 h.agree rest⟩⟩⟩, ⟨⟨⟨row12156 h.agree rest, row12164 h.agree rest⟩, ⟨row12221 h.agree rest, row12222 h.agree rest⟩⟩, ⟨⟨row12223 h.agree rest, row12224 h.agree rest⟩, ⟨row12228 h.agree rest, row12230 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row12319 h.agree rest, row12320 h.agree rest⟩, ⟨row12322 h.agree rest, row12324 h.agree rest⟩⟩, ⟨⟨row12328 h.agree rest, row12399 h.agree rest⟩, ⟨row12400 h.agree rest, row12404 h.agree rest⟩⟩⟩, ⟨⟨⟨row12405 h.agree rest, row12505 h.agree rest⟩, ⟨row12506 h.agree rest, row12508 h.agree rest⟩⟩, ⟨⟨row12509 h.agree rest, row12571 h.agree rest⟩, ⟨row12572 h.agree rest, row12574 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row12576 h.agree rest, row12580 h.agree rest⟩, ⟨row12637 h.agree rest, row12638 h.agree rest⟩⟩, ⟨⟨row12639 h.agree rest, row12640 h.agree rest⟩, ⟨row12644 h.agree rest, row12646 h.agree rest⟩⟩⟩, ⟨⟨⟨row12707 h.agree rest, row12708 h.agree rest⟩, ⟨row12714 h.agree rest, row12718 h.agree rest⟩⟩, ⟨⟨row12720 h.agree rest, row12724 h.agree rest⟩, ⟨row12773 h.agree rest lit h.crit h.sep h.cut ha hb, row12774 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13951 h.agree rest, row14015 h.agree rest⟩, ⟨row14023 h.agree rest, row14027 h.agree rest⟩⟩, ⟨⟨row14113 h.agree rest, row14203 h.agree rest⟩, ⟨row14307 h.agree rest, row14365 h.agree rest⟩⟩⟩, ⟨⟨⟨row14431 h.agree rest, row14435 h.agree rest⟩, ⟨row14439 h.agree rest, row14443 h.agree rest⟩⟩, ⟨⟨row14499 h.agree rest, row14505 h.agree rest⟩, ⟨row14507 h.agree rest, row14511 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row14567 h.agree rest lit h.crit h.sep h.cut ha hb, Direct106278.row15119 h aux⟩, ⟨Direct106278.row15121 h aux, Direct106278.row15123 h aux⟩⟩, ⟨⟨c15127, c15137⟩, ⟨c15138, c15139⟩⟩⟩, ⟨⟨⟨c15141, c15143⟩, ⟨c15147, c15148⟩⟩, ⟨⟨c15149, c15150⟩, ⟨c15151, c15154⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c15155, c15156⟩, ⟨c15158, c15164⟩⟩, ⟨⟨c15165, c15166⟩, ⟨c15167, c15169⟩⟩⟩, ⟨⟨⟨c15171, c15175⟩, ⟨c15176, c15177⟩⟩, ⟨⟨c15178, c15180⟩, c15181⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble106278
