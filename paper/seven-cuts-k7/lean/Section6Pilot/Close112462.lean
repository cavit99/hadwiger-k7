import Section6Pilot.Attach112462
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch07
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112462
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112462 Attach112462
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112462 i j = true) : False := by
  have agree : Realizes G t 112462 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112462 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 483 then witness t A {2,3,6} {1,4,5} 1 else
    if k = 484 then witness t B {2,3,6} {1,4,5} 1 else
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
  have aux483 : v 483 ↔ witness t A {2,3,6} {1,4,5} 1 := by
    unfold v Attach112462.val Selector.valuation
    rw [Membership.selector 483 (by decide)]
    rfl
  have aux484 : v 484 ↔ witness t B {2,3,6} {1,4,5} 1 := by
    unfold v Attach112462.val Selector.valuation
    rw [Membership.selector 484 (by decide)]
    rfl
  have c11557 : v 24 → ¬ v 25 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 24 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112462 0 j = true) j hj)
  have c11558 : v 81 → ¬ v 97 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 39 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112462 0 j = true) j hj)
  have c11559 : v 81 → ¬ v 96 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((r 38 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112462 0 j = true) j hj)
  have c11560 : v 81 → ¬ v 82 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((r 24 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112462 0 j = true) j hj)
  have c11561 : v 483 → ¬ v 32 → False := by
    intro p deny
    exact deny ((l 31 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux483.mp p).1)
  have c11562 : v 483 → ¬ v 40 → False := by
    intro p deny
    exact deny ((l 39 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux483.mp p).2 2 (by decide)))
  have c11564 : v 483 → ¬ v 39 → False := by
    intro p deny
    exact deny ((l 38 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux483.mp p).2 3 (by decide)))
  have c11566 : v 483 → ¬ v 25 → False := by
    intro p deny
    exact deny ((l 24 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {2,3} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux483.mp p).2 6 (by decide)))
  have c11569 : v 24 → ¬ v 483 → ¬ v 32 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((l 31 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112462 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux483.mpr hand)
  have c11570 : v 24 → ¬ v 483 → ¬ v 29 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
      exact deny ((l 28 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112462 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux483.mpr hand)
  have c11571 : v 24 → ¬ v 483 → ¬ v 26 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
      exact deny ((l 25 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112462 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux483.mpr hand)
  have c11572 : v 484 → ¬ v 89 → False := by
    intro p deny
    exact deny ((r 31 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux484.mp p).1)
  have c11573 : v 484 → ¬ v 97 → False := by
    intro p deny
    exact deny ((r 39 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux484.mp p).2 2 (by decide)))
  have c11575 : v 484 → ¬ v 96 → False := by
    intro p deny
    exact deny ((r 38 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux484.mp p).2 3 (by decide)))
  have c11581 : v 81 → ¬ v 484 → ¬ v 86 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
      exact deny ((r 28 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112462 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux484.mpr hand)
  have c11582 : v 81 → ¬ v 484 → ¬ v 83 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 23 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
      exact deny ((r 25 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112462 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux484.mpr hand)
  exact R112462.unsat v (show R112462.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 17 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 23 (by decide)⟩⟩, ⟨⟨no 24 (by decide), no 25 (by decide)⟩, ⟨no 28 (by decide), no 31 (by decide)⟩⟩⟩, ⟨⟨⟨no 38 (by decide), no 39 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩, ⟨⟨no 46 (by decide), row272 h.agree rest⟩, ⟨row274 h.agree rest, row276 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row299 h.agree rest, row300 h.agree rest⟩, ⟨row337 h.agree rest, row338 h.agree rest⟩⟩, ⟨⟨row340 h.agree rest, row342 h.agree rest⟩, ⟨row346 h.agree rest, row400 h.agree rest⟩⟩⟩, ⟨⟨⟨row402 h.agree rest, row404 h.agree rest⟩, ⟨row417 h.agree rest, row418 h.agree rest⟩⟩, ⟨⟨row471 h.agree rest, row472 h.agree rest⟩, ⟨row474 h.agree rest, row478 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row523 h.agree rest, row524 h.agree rest⟩, ⟨row526 h.agree rest, row530 h.agree rest⟩⟩, ⟨⟨row580 h.agree rest, row582 h.agree rest⟩, ⟨row584 h.agree rest, row591 h.agree rest⟩⟩⟩, ⟨⟨⟨row592 h.agree rest, row643 h.agree rest⟩, ⟨row644 h.agree rest, row646 h.agree rest⟩⟩, ⟨⟨row648 h.agree rest, row652 h.agree rest⟩, ⟨row736 h.agree rest, row738 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row740 h.agree rest, row751 h.agree rest⟩, ⟨row752 h.agree rest, row791 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row792 h.agree rest lit h.crit h.sep h.cut ha hb, row1741 h.agree rest⟩, ⟨row1742 h.agree rest, row1743 h.agree rest⟩⟩⟩, ⟨⟨⟨row1744 h.agree rest, row1747 h.agree rest⟩, ⟨row1750 h.agree rest, row1752 h.agree rest⟩⟩, ⟨⟨row1813 h.agree rest, row1814 h.agree rest⟩, ⟨row1815 h.agree rest, row1816 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1817 h.agree rest, row1818 h.agree rest⟩, ⟨row1873 h.agree rest, row1874 h.agree rest⟩⟩, ⟨⟨row1875 h.agree rest, row1876 h.agree rest⟩, ⟨row1879 h.agree rest, row1937 h.agree rest⟩⟩⟩, ⟨⟨⟨row1938 h.agree rest, row1939 h.agree rest⟩, ⟨row1940 h.agree rest, row1943 h.agree rest⟩⟩, ⟨⟨row2001 h.agree rest, row2002 h.agree rest⟩, ⟨row2003 h.agree rest, row2004 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2007 h.agree rest, row2065 h.agree rest⟩, ⟨row2066 h.agree rest, row2067 h.agree rest⟩⟩, ⟨⟨row2068 h.agree rest, row2071 h.agree rest⟩, ⟨row2121 h.agree rest, row2122 h.agree rest⟩⟩⟩, ⟨⟨⟨row2123 h.agree rest, row2125 h.agree rest⟩, ⟨row2203 h.agree rest, row2204 h.agree rest⟩⟩, ⟨⟨row2205 h.agree rest, row2206 h.agree rest⟩, ⟨row2208 h.agree rest, row2209 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2216 h.agree rest, row2218 h.agree rest⟩, ⟨row2263 h.agree rest lit h.crit h.sep h.cut ha hb, row2264 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4771 h.agree rest, row4772 h.agree rest⟩, ⟨row4831 h.agree rest, row4832 h.agree rest⟩⟩⟩, ⟨⟨⟨row4833 h.agree rest, row4889 h.agree rest⟩, ⟨row4890 h.agree rest, row4891 h.agree rest⟩⟩, ⟨⟨row4941 h.agree rest, row4942 h.agree rest⟩, ⟨row5021 h.agree rest, row5022 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row5099 h.agree rest, row5100 h.agree rest⟩, ⟨row5101 h.agree rest, row5149 h.agree rest⟩⟩, ⟨⟨row5150 h.agree rest, row5151 h.agree rest⟩, ⟨row5201 h.agree rest, row5202 h.agree rest⟩⟩⟩, ⟨⟨⟨row5285 h.agree rest lit h.crit h.sep h.cut ha hb, row5286 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row9547 h.agree rest, row9603 h.agree rest⟩⟩, ⟨⟨row9671 h.agree rest, row9739 h.agree rest⟩, ⟨row9801 h.agree rest, row9873 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9939 h.agree rest, row10021 h.agree rest⟩, ⟨row10089 h.agree rest lit h.crit h.sep h.cut ha hb, Direct112462.row11543 h aux⟩⟩, ⟨⟨Direct112462.row11545 h aux, c11557⟩, ⟨c11558, c11559⟩⟩⟩, ⟨⟨⟨c11560, c11561⟩, ⟨c11562, c11564⟩⟩, ⟨⟨c11566, c11569⟩, ⟨c11570, c11571⟩⟩⟩⟩, ⟨⟨⟨c11572, c11573⟩, ⟨c11575, c11581⟩⟩, c11582⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112462
