import Section6Pilot.Attach39589
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch02
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble39589
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask39589 Attach39589
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 39589 i j = true) : False := by
  have agree : Realizes G t 39589 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 39589 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 846 then witness t B {0,3,5} {2,4,6} 6 else
    if k = 847 then witness t A {2,4,6} {0,3,5} 3 else
    if k = 848 then witness t B {2,4,6} {0,3,5} 3 else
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
  have aux846 : v 846 ↔ witness t B {0,3,5} {2,4,6} 6 := by
    unfold v Attach39589.val Selector.valuation
    rw [Membership.selector 846 (by decide)]
    rfl
  have aux847 : v 847 ↔ witness t A {2,4,6} {0,3,5} 3 := by
    unfold v Attach39589.val Selector.valuation
    rw [Membership.selector 847 (by decide)]
    rfl
  have aux848 : v 848 ↔ witness t B {2,4,6} {0,3,5} 3 := by
    unfold v Attach39589.val Selector.valuation
    rw [Membership.selector 848 (by decide)]
    rfl
  have c30459 : v 12 → ¬ v 97 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
      exact deny ((l 96 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39589 1 j = true) j hj)
  have c30460 : v 12 → ¬ v 84 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
      exact deny ((l 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39589 1 j = true) j hj)
  have c30461 : v 12 → ¬ v 19 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
      exact deny ((l 18 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39589 1 j = true) j hj)
  have c30462 : v 135 → ¬ v 220 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,2,4} : Finset V).erase 0 = {2,4} by decide] at mem
      exact deny ((r 96 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39589 1 j = true) j hj)
  have c30463 : v 135 → ¬ v 207 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({0,2,4} : Finset V).erase 2 = {0,4} by decide] at mem
      exact deny ((r 83 (by decide) [0, 1, 2, 3, 0, 3, 3] rfl {3,5,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39589 1 j = true) j hj)
  have c30464 : v 135 → ¬ v 142 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,2,4} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 11 (by decide) [0, 1, 0, 2, 0, 2, 2] rfl {3,5,6} {0,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,2,4} : Finset V).erase 4 = {0,2} by decide] at mem
      exact deny ((r 18 (by decide) [0, 1, 0, 2, 3, 2, 2] rfl {3,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,4} : Finset V), Census.bit 39589 1 j = true) j hj)
  have c30476 : v 846 → ¬ v 156 → False := by
    intro p deny
    exact deny ((r 32 (by decide) [0, 1, 2, 0, 2, 0, 3] rfl {0,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr (aux846.mp p).1)
  have c30477 : v 846 → ¬ v 219 → False := by
    intro p deny
    exact deny ((r 95 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr ((aux846.mp p).2 0 (by decide)))
  have c30485 : v 155 → ¬ v 846 → ¬ v 162 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,3,5} {2,4,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 31 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {0,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
      exact deny ((r 38 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 39589 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux846.mpr hand)
  have c30487 : v 847 → ¬ v 92 → False := by
    intro p deny
    exact deny ((l 91 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr (aux847.mp p).1)
  have c30488 : v 847 → ¬ v 40 → False := by
    intro p deny
    exact deny ((l 39 (by decide) [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux847.mp p).2 2 (by decide)))
  have c30490 : v 847 → ¬ v 39 → False := by
    intro p deny
    exact deny ((l 38 (by decide) [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr ((aux847.mp p).2 4 (by decide)))
  have c30496 : v 32 → ¬ v 847 → ¬ v 92 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 31 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
      exact deny ((l 91 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39589 1 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux847.mpr hand)
  have c30497 : v 32 → ¬ v 847 → ¬ v 35 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 31 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
      exact deny ((l 34 (by decide) [0, 1, 2, 0, 2, 3, 2] rfl {2,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39589 1 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux847.mpr hand)
  have c30498 : v 848 → ¬ v 215 → False := by
    intro p deny
    exact deny ((r 91 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr (aux848.mp p).1)
  have c30507 : v 155 → ¬ v 848 → ¬ v 215 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {0,3,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 31 (by decide) [0, 1, 2, 0, 2, 0, 2] rfl {2,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
      exact deny ((r 91 (by decide) [0, 1, 2, 3, 2, 0, 2] rfl {2,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 39589 1 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux848.mpr hand)
  exact R39589.unsat v (show R39589.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 11 (by decide)⟩, ⟨no 14 (by decide), no 18 (by decide)⟩⟩, ⟨⟨no 31 (by decide), no 32 (by decide)⟩, ⟨no 34 (by decide), no 38 (by decide)⟩⟩⟩, ⟨⟨⟨no 39 (by decide), no 43 (by decide)⟩, ⟨no 50 (by decide), no 53 (by decide)⟩⟩, ⟨⟨no 77 (by decide), no 83 (by decide)⟩, ⟨no 87 (by decide), no 91 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 95 (by decide), no 96 (by decide)⟩, ⟨row571 h.agree rest, row572 h.agree rest⟩⟩, ⟨⟨row575 h.agree rest, row669 h.agree rest⟩, ⟨row670 h.agree rest, row675 h.agree rest⟩⟩⟩, ⟨⟨⟨row789 h.agree rest, row797 h.agree rest⟩, ⟨row798 h.agree rest, row933 h.agree rest⟩⟩, ⟨⟨row941 h.agree rest, row942 h.agree rest⟩, ⟨row1067 h.agree rest, row1068 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1189 h.agree rest, row1190 h.agree rest⟩, ⟨row1387 h.agree rest, row1388 h.agree rest⟩⟩, ⟨⟨row1513 h.agree rest, row1514 h.agree rest⟩, ⟨row1599 h.agree rest lit h.crit h.sep h.cut ha hb, row1600 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1601 h.agree rest, row1602 h.agree rest⟩, ⟨row1604 h.agree rest, row1606 h.agree rest⟩⟩, ⟨⟨row1612 h.agree rest, row1702 h.agree rest⟩, ⟨row1703 h.agree rest, row1704 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1706 h.agree rest, row1708 h.agree rest⟩, ⟨row1712 h.agree rest, row1720 h.agree rest⟩⟩, ⟨⟨row1885 h.agree rest, row1886 h.agree rest⟩, ⟨row1891 h.agree rest, row1892 h.agree rest⟩⟩⟩, ⟨⟨⟨row1907 h.agree rest, row1908 h.agree rest⟩, ⟨row1992 h.agree rest, row1994 h.agree rest⟩⟩, ⟨⟨row1999 h.agree rest, row2000 h.agree rest⟩, ⟨row2003 h.agree rest, row2004 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2015 h.agree rest, row2016 h.agree rest⟩, ⟨row2121 h.agree rest, row2122 h.agree rest⟩⟩, ⟨⟨row2123 h.agree rest, row2124 h.agree rest⟩, ⟨row2247 h.agree rest, row2248 h.agree rest⟩⟩⟩, ⟨⟨⟨row2249 h.agree rest, row2250 h.agree rest⟩, ⟨row2387 h.agree rest, row2388 h.agree rest⟩⟩, ⟨⟨row2413 h.agree rest, row2414 h.agree rest⟩, ⟨row2521 h.agree rest, row2522 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2547 h.agree rest, row2548 h.agree rest⟩, ⟨row2635 h.agree rest lit h.crit h.sep h.cut ha hb, row2636 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row2637 h.agree rest, row2638 h.agree rest⟩, ⟨row2729 h.agree rest, row2730 h.agree rest⟩⟩⟩, ⟨⟨⟨row2731 h.agree rest, row2835 h.agree rest⟩, ⟨row2836 h.agree rest, row2839 h.agree rest⟩⟩, ⟨⟨row2937 h.agree rest, row2939 h.agree rest⟩, ⟨row2940 h.agree rest, row2941 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2943 h.agree rest, row2947 h.agree rest⟩, ⟨row2955 h.agree rest, row3117 h.agree rest⟩⟩, ⟨⟨row3122 h.agree rest, row3263 h.agree rest⟩, ⟨row3268 h.agree rest, row3401 h.agree rest⟩⟩⟩, ⟨⟨⟨row3402 h.agree rest, row3527 h.agree rest⟩, ⟨row3528 h.agree rest, row3645 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3646 h.agree rest lit h.crit h.sep h.cut ha hb, row5649 h.agree rest⟩, ⟨row5755 h.agree rest, row5897 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row6041 h.agree rest, row6135 h.agree rest⟩, ⟨row6269 h.agree rest, row6383 h.agree rest⟩⟩, ⟨⟨row6495 h.agree rest, row6635 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row12442 h.agree rest, row12544 h.agree rest⟩⟩⟩, ⟨⟨⟨row12672 h.agree rest, row12786 h.agree rest⟩, ⟨row12904 h.agree rest, row13026 h.agree rest⟩⟩, ⟨⟨row13202 h.agree rest, row13336 h.agree rest⟩, ⟨row13472 h.agree rest lit h.crit h.sep h.cut ha hb, Direct39589.row30095 h aux⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Direct39589.row30165 h aux, Direct39589.row30167 h aux⟩, ⟨c30459, c30460⟩⟩, ⟨⟨c30461, c30462⟩, ⟨c30463, c30464⟩⟩⟩, ⟨⟨⟨c30476, c30477⟩, ⟨c30485, c30487⟩⟩, ⟨⟨c30488, c30490⟩, ⟨c30496, c30497⟩⟩⟩⟩, ⟨c30498, c30507⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble39589
