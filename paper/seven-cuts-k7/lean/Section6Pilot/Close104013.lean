import Section6Pilot.Attach104013
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch04
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104013
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104013 Attach104013
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104013 i j = true) : False := by
  have agree : Realizes G t 104013 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104013 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 619 then witness t A {1,3,5} {2,4,6} 2 else
    if k = 620 then witness t B {1,3,5} {2,4,6} 2 else
    if k = 621 then witness t A {1,4,5} {2,3,6} 2 else
    if k = 622 then witness t B {1,4,5} {2,3,6} 2 else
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
  have aux619 : v 619 ↔ witness t A {1,3,5} {2,4,6} 2 := by
    unfold v Attach104013.val Selector.valuation
    rw [Membership.selector 619 (by decide)]
    rfl
  have aux620 : v 620 ↔ witness t B {1,3,5} {2,4,6} 2 := by
    unfold v Attach104013.val Selector.valuation
    rw [Membership.selector 620 (by decide)]
    rfl
  have aux621 : v 621 ↔ witness t A {1,4,5} {2,3,6} 2 := by
    unfold v Attach104013.val Selector.valuation
    rw [Membership.selector 621 (by decide)]
    rfl
  have aux622 : v 622 ↔ witness t B {1,4,5} {2,3,6} 2 := by
    unfold v Attach104013.val Selector.valuation
    rw [Membership.selector 622 (by decide)]
    rfl
  have c21653 : v 619 → ¬ v 34 → False := by
    intro p deny
    exact deny ((l 33 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr (aux619.mp p).1)
  have c21661 : v 28 → ¬ v 619 → ¬ v 34 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 27 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
      exact deny ((l 33 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104013 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux619.mpr hand)
  have c21664 : v 620 → ¬ v 127 → False := by
    intro p deny
    exact deny ((r 33 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr (aux620.mp p).1)
  have c21665 : v 620 → ¬ v 164 → False := by
    intro p deny
    exact deny ((r 70 (by decide) [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr ((aux620.mp p).2 1 (by decide)))
  have c21667 : v 620 → ¬ v 161 → False := by
    intro p deny
    exact deny ((r 67 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr ((aux620.mp p).2 3 (by decide)))
  have c21672 : v 121 → ¬ v 620 → ¬ v 127 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 27 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
      exact deny ((r 33 (by decide) [0, 1, 2, 1, 3, 1, 3] rfl {1,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104013 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux620.mpr hand)
  have c21681 : v 621 → ¬ v 59 → False := by
    intro p deny
    exact deny ((l 58 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr (aux621.mp p).1)
  have c21682 : v 621 → ¬ v 51 → False := by
    intro p deny
    exact deny ((l 50 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux621.mp p).2 1 (by decide)))
  have c21686 : v 621 → ¬ v 45 → False := by
    intro p deny
    exact deny ((l 44 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {1,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux621.mp p).2 5 (by decide)))
  have c21689 : v 43 → ¬ v 621 → ¬ v 59 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((l 58 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104013 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux621.mpr hand)
  have c21690 : v 43 → ¬ v 621 → ¬ v 58 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((l 57 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104013 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux621.mpr hand)
  have c21692 : v 622 → ¬ v 152 → False := by
    intro p deny
    exact deny ((r 58 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr (aux622.mp p).1)
  have c21693 : v 622 → ¬ v 144 → False := by
    intro p deny
    exact deny ((r 50 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux622.mp p).2 1 (by decide)))
  have c21695 : v 622 → ¬ v 141 → False := by
    intro p deny
    exact deny ((r 47 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux622.mp p).2 4 (by decide)))
  have c21700 : v 136 → ¬ v 622 → ¬ v 152 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 42 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 58 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 104013 0 j ≠ true → j = 2 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux622.mpr hand)
  have c21703 : v 43 → ¬ v 51 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((l 50 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104013 0 j = true) j hj)
  have c21705 : v 43 → ¬ v 45 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 42 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
      exact deny ((l 44 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104013 0 j = true) j hj)
  have c21706 : v 136 → ¬ v 144 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 42 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((r 50 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 104013 0 j = true) j hj)
  exact R104013.unsat v (show R104013.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 7 (by decide), no 21 (by decide)⟩, ⟨no 27 (by decide), no 29 (by decide)⟩⟩, ⟨⟨no 33 (by decide), no 36 (by decide)⟩, ⟨no 42 (by decide), no 44 (by decide)⟩⟩⟩, ⟨⟨⟨no 47 (by decide), no 50 (by decide)⟩, ⟨no 51 (by decide), no 57 (by decide)⟩⟩, ⟨⟨no 58 (by decide), no 67 (by decide)⟩, ⟨no 70 (by decide), no 71 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 87 (by decide), row437 h.agree rest⟩, ⟨row438 h.agree rest, row440 h.agree rest⟩⟩, ⟨⟨row443 h.agree rest, row444 h.agree rest⟩, ⟨row456 h.agree rest, row528 h.agree rest⟩⟩⟩, ⟨⟨⟨row532 h.agree rest, row536 h.agree rest⟩, ⟨row537 h.agree rest, row542 h.agree rest⟩⟩, ⟨⟨row566 h.agree rest, row657 h.agree rest⟩, ⟨row658 h.agree rest, row662 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row666 h.agree rest, row668 h.agree rest⟩, ⟨row677 h.agree rest, row683 h.agree rest⟩⟩, ⟨⟨row761 h.agree rest, row762 h.agree rest⟩, ⟨row766 h.agree rest, row775 h.agree rest⟩⟩⟩, ⟨⟨⟨row776 h.agree rest, row842 h.agree rest⟩, ⟨row845 h.agree rest, row846 h.agree rest⟩⟩, ⟨⟨row850 h.agree rest, row863 h.agree rest⟩, ⟨row864 h.agree rest, row877 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row878 h.agree rest, row947 h.agree rest⟩, ⟨row948 h.agree rest, row952 h.agree rest⟩⟩, ⟨⟨row956 h.agree rest, row958 h.agree rest⟩, ⟨row977 h.agree rest, row983 h.agree rest⟩⟩⟩, ⟨⟨⟨row1102 h.agree rest, row1106 h.agree rest⟩, ⟨row1110 h.agree rest, row1111 h.agree rest⟩⟩, ⟨⟨row1116 h.agree rest, row1134 h.agree rest⟩, ⟨row1205 h.agree rest, row1206 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1208 h.agree rest, row1210 h.agree rest⟩, ⟨row1218 h.agree rest, row1220 h.agree rest⟩⟩, ⟨⟨row1285 h.agree rest lit h.crit h.sep h.cut ha hb, row1286 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row1308 h.agree rest, row1410 h.agree rest⟩⟩⟩, ⟨⟨⟨row1516 h.agree rest, row1616 h.agree rest⟩, ⟨row1700 h.agree rest, row1806 h.agree rest⟩⟩, ⟨⟨row1978 h.agree rest, row2072 h.agree rest⟩, ⟨row2136 h.agree rest lit h.crit h.sep h.cut ha hb, row2859 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2860 h.agree rest, row2940 h.agree rest⟩, ⟨row2943 h.agree rest, row2944 h.agree rest⟩⟩, ⟨⟨row3073 h.agree rest, row3074 h.agree rest⟩, ⟨row3078 h.agree rest, row3093 h.agree rest⟩⟩⟩, ⟨⟨⟨row3113 h.agree rest, row3179 h.agree rest⟩, ⟨row3180 h.agree rest, row3183 h.agree rest⟩⟩, ⟨⟨row3273 h.agree rest, row3274 h.agree rest⟩, ⟨row3278 h.agree rest, row3281 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3401 h.agree rest, row3402 h.agree rest⟩, ⟨row3406 h.agree rest, row3421 h.agree rest⟩⟩, ⟨⟨row3451 h.agree rest, row3556 h.agree rest⟩, ⟨row3559 h.agree rest, row3560 h.agree rest⟩⟩⟩, ⟨⟨⟨row3663 h.agree rest, row3664 h.agree rest⟩, ⟨row3739 h.agree rest lit h.crit h.sep h.cut ha hb, row3740 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3741 h.agree rest, row3742 h.agree rest⟩, ⟨row3745 h.agree rest, row3746 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3751 h.agree rest, row3753 h.agree rest⟩, ⟨row3763 h.agree rest, row3831 h.agree rest⟩⟩, ⟨⟨row3833 h.agree rest, row3834 h.agree rest⟩, ⟨row3837 h.agree rest, row3923 h.agree rest⟩⟩⟩, ⟨⟨⟨row3924 h.agree rest, row3933 h.agree rest⟩, ⟨row3947 h.agree rest, row3951 h.agree rest⟩⟩, ⟨⟨row4021 h.agree rest, row4022 h.agree rest⟩, ⟨row4023 h.agree rest, row4025 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4027 h.agree rest, row4035 h.agree rest⟩, ⟨row4145 h.agree rest, row4146 h.agree rest⟩⟩, ⟨⟨row4147 h.agree rest, row4149 h.agree rest⟩, ⟨row4153 h.agree rest, row4257 h.agree rest⟩⟩⟩, ⟨⟨⟨row4258 h.agree rest, row4267 h.agree rest⟩, ⟨row4285 h.agree rest, row4291 h.agree rest⟩⟩, ⟨⟨row4371 h.agree rest, row4375 h.agree rest⟩, ⟨row4377 h.agree rest, row4378 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4381 h.agree rest, row4411 h.agree rest⟩, ⟨row4483 h.agree rest, row4495 h.agree rest⟩⟩, ⟨⟨row4505 h.agree rest, row4506 h.agree rest⟩, ⟨row4515 h.agree rest, row4555 h.agree rest⟩⟩⟩, ⟨⟨⟨row4556 h.agree rest, row4615 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row4616 h.agree rest lit h.crit h.sep h.cut ha hb, row16838 h.agree rest⟩⟩, ⟨⟨row16968 h.agree rest, Direct104013.row21629 h aux⟩, ⟨Direct104013.row21633 h aux, Direct104013.row21634 h aux⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨Direct104013.row21637 h aux, Direct104013.row21638 h aux⟩, ⟨Direct104013.row21641 h aux, Direct104013.row21643 h aux⟩⟩, ⟨⟨c21653, c21661⟩, ⟨c21664, c21665⟩⟩⟩, ⟨⟨⟨c21667, c21672⟩, ⟨c21681, c21682⟩⟩, ⟨⟨c21686, c21689⟩, ⟨c21690, c21692⟩⟩⟩⟩, ⟨⟨⟨c21693, c21695⟩, ⟨c21700, c21703⟩⟩, ⟨c21705, c21706⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104013
