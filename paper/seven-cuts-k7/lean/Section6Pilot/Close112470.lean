import Section6Pilot.Attach112470
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch01
import Section6Pilot.DirectBatch08
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112470
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112470 Attach112470
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112470 i j = true) : False := by
  have agree : Realizes G t 112470 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112470 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 579 then witness t A {1,4,5} {2,3,6} 3 else
    if k = 580 then witness t B {1,4,5} {2,3,6} 3 else
    if k = 581 then witness t A {2,3,6} {1,4,5} 1 else
    if k = 582 then witness t B {2,3,6} {1,4,5} 1 else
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
  have aux579 : v 579 ↔ witness t A {1,4,5} {2,3,6} 3 := by
    unfold v Attach112470.val Selector.valuation
    rw [Membership.selector 579 (by decide)]
    rfl
  have aux580 : v 580 ↔ witness t B {1,4,5} {2,3,6} 3 := by
    unfold v Attach112470.val Selector.valuation
    rw [Membership.selector 580 (by decide)]
    rfl
  have aux581 : v 581 ↔ witness t A {2,3,6} {1,4,5} 1 := by
    unfold v Attach112470.val Selector.valuation
    rw [Membership.selector 581 (by decide)]
    rfl
  have aux582 : v 582 ↔ witness t B {2,3,6} {1,4,5} 1 := by
    unfold v Attach112470.val Selector.valuation
    rw [Membership.selector 582 (by decide)]
    rfl
  have c16135 : v 579 → ¬ v 47 → False := by
    intro p deny
    exact deny ((l 46 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr (aux579.mp p).1)
  have c16138 : v 579 → ¬ v 37 → False := by
    intro p deny
    exact deny ((l 36 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux579.mp p).2 4 (by decide)))
  have c16140 : v 579 → ¬ v 34 → False := by
    intro p deny
    exact deny ((l 33 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {1,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux579.mp p).2 5 (by decide)))
  have c16144 : v 32 → ¬ v 579 → ¬ v 47 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((l 46 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112470 0 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux579.mpr hand)
  have c16145 : v 32 → ¬ v 579 → ¬ v 33 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 32 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112470 0 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux579.mpr hand)
  have c16146 : v 580 → ¬ v 112 → False := by
    intro p deny
    exact deny ((r 46 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr (aux580.mp p).1)
  have c16147 : v 580 → ¬ v 105 → False := by
    intro p deny
    exact deny ((r 39 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux580.mp p).2 1 (by decide)))
  have c16149 : v 580 → ¬ v 102 → False := by
    intro p deny
    exact deny ((r 36 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {1,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux580.mp p).2 4 (by decide)))
  have c16155 : v 97 → ¬ v 580 → ¬ v 112 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((r 46 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112470 0 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux580.mpr hand)
  have c16156 : v 97 → ¬ v 580 → ¬ v 98 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((r 32 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112470 0 j ≠ true → j = 3 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux580.mpr hand)
  have c16157 : v 581 → ¬ v 40 → False := by
    intro p deny
    exact deny ((l 39 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux581.mp p).1)
  have c16158 : v 581 → ¬ v 48 → False := by
    intro p deny
    exact deny ((l 47 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux581.mp p).2 2 (by decide)))
  have c16165 : v 32 → ¬ v 581 → ¬ v 40 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((l 39 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112470 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux581.mpr hand)
  have c16166 : v 32 → ¬ v 581 → ¬ v 37 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
      exact deny ((l 36 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112470 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux581.mpr hand)
  have c16168 : v 582 → ¬ v 105 → False := by
    intro p deny
    exact deny ((r 39 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux582.mp p).1)
  have c16169 : v 582 → ¬ v 113 → False := by
    intro p deny
    exact deny ((r 47 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux582.mp p).2 2 (by decide)))
  have c16171 : v 582 → ¬ v 112 → False := by
    intro p deny
    exact deny ((r 46 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux582.mp p).2 3 (by decide)))
  have c16176 : v 97 → ¬ v 582 → ¬ v 105 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((r 39 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112470 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux582.mpr hand)
  have c16177 : v 97 → ¬ v 582 → ¬ v 102 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
      exact deny ((r 36 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112470 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux582.mpr hand)
  have c16178 : v 97 → ¬ v 582 → ¬ v 99 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 31 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
      exact deny ((r 33 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112470 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux582.mpr hand)
  exact R112470.unsat v (show R112470.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 32 (by decide), no 33 (by decide)⟩, ⟨no 36 (by decide), no 39 (by decide)⟩⟩, ⟨⟨no 40 (by decide), no 46 (by decide)⟩, ⟨no 47 (by decide), row334 h.agree rest⟩⟩⟩, ⟨⟨⟨row396 h.agree rest, row492 h.agree rest⟩, ⟨row570 h.agree rest, row644 h.agree rest⟩⟩, ⟨⟨row700 h.agree rest, row754 h.agree rest⟩, ⟨row842 h.agree rest, row888 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row891 h.agree rest, row892 h.agree rest⟩, ⟨row955 h.agree rest, row956 h.agree rest⟩⟩, ⟨⟨row1024 h.agree rest, row1026 h.agree rest⟩, ⟨row1029 h.agree rest, row1030 h.agree rest⟩⟩⟩, ⟨⟨⟨row1108 h.agree rest, row1109 h.agree rest⟩, ⟨row1110 h.agree rest, row1174 h.agree rest⟩⟩, ⟨⟨row1179 h.agree rest, row1180 h.agree rest⟩, ⟨row1254 h.agree rest, row1256 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1259 h.agree rest, row1260 h.agree rest⟩, ⟨row1359 h.agree rest, row1360 h.agree rest⟩⟩, ⟨⟨row1419 h.agree rest, row1420 h.agree rest⟩, ⟨row1465 h.agree rest lit h.crit h.sep h.cut ha hb, row1466 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row2039 h.agree rest, row2040 h.agree rest⟩, ⟨row2103 h.agree rest, row2104 h.agree rest⟩⟩, ⟨⟨row2172 h.agree rest, row2175 h.agree rest⟩, ⟨row2255 h.agree rest, row2257 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2258 h.agree rest, row2321 h.agree rest⟩, ⟨row2327 h.agree rest, row2328 h.agree rest⟩⟩, ⟨⟨row2402 h.agree rest, row2405 h.agree rest⟩, ⟨row2507 h.agree rest, row2508 h.agree rest⟩⟩⟩, ⟨⟨⟨row2567 h.agree rest, row2568 h.agree rest⟩, ⟨row2613 h.agree rest lit h.crit h.sep h.cut ha hb, row2614 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3187 h.agree rest, row3189 h.agree rest⟩, ⟨row3192 h.agree rest, row3259 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3261 h.agree rest, row3262 h.agree rest⟩, ⟨row3309 h.agree rest, row3310 h.agree rest⟩⟩, ⟨⟨row3379 h.agree rest, row3380 h.agree rest⟩, ⟨row3449 h.agree rest, row3450 h.agree rest⟩⟩⟩, ⟨⟨⟨row3519 h.agree rest, row3520 h.agree rest⟩, ⟨row3601 h.agree rest, row3607 h.agree rest⟩⟩, ⟨⟨row3608 h.agree rest, row3671 h.agree rest⟩, ⟨row3673 h.agree rest, row3676 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3755 h.agree rest lit h.crit h.sep h.cut ha hb, row3756 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row4363 h.agree rest, row4364 h.agree rest⟩⟩, ⟨⟨row4418 h.agree rest, row4421 h.agree rest⟩, ⟨row4485 h.agree rest, row4486 h.agree rest⟩⟩⟩, ⟨⟨⟨row4569 h.agree rest, row4570 h.agree rest⟩, ⟨row4627 h.agree rest, row4628 h.agree rest⟩⟩, ⟨⟨row4711 h.agree rest, row4712 h.agree rest⟩, ⟨row4772 h.agree rest, row4775 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4887 h.agree rest, row4888 h.agree rest⟩, ⟨row4931 h.agree rest lit h.crit h.sep h.cut ha hb, row4932 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row6075 h.agree rest, row6076 h.agree rest⟩, ⟨row6135 h.agree rest, row6136 h.agree rest⟩⟩⟩, ⟨⟨⟨row6137 h.agree rest, row6156 h.agree rest⟩, ⟨row6199 h.agree rest, row6200 h.agree rest⟩⟩, ⟨⟨row6201 h.agree rest, row6202 h.agree rest⟩, ⟨row6275 h.agree rest, row6276 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row6277 h.agree rest, row6345 h.agree rest⟩, ⟨row6346 h.agree rest, row6347 h.agree rest⟩⟩, ⟨⟨row6425 h.agree rest, row6426 h.agree rest⟩, ⟨row6427 h.agree rest, row6428 h.agree rest⟩⟩⟩, ⟨⟨⟨row6491 h.agree rest, row6492 h.agree rest⟩, ⟨row6493 h.agree rest, row6528 h.agree rest⟩⟩, ⟨⟨row6597 h.agree rest, row6598 h.agree rest⟩, ⟨row6651 h.agree rest lit h.crit h.sep h.cut ha hb, row6652 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row6653 h.agree rest, row6654 h.agree rest⟩, ⟨row6713 h.agree rest, row6714 h.agree rest⟩⟩, ⟨⟨row6777 h.agree rest, row6778 h.agree rest⟩, ⟨row6851 h.agree rest, row6852 h.agree rest⟩⟩⟩, ⟨⟨⟨row6917 h.agree rest, row6918 h.agree rest⟩, ⟨row6993 h.agree rest, row6994 h.agree rest⟩⟩, ⟨⟨row7061 h.agree rest, row7062 h.agree rest⟩, ⟨row7139 h.agree rest, row7140 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row7183 h.agree rest lit h.crit h.sep h.cut ha hb, row7184 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row8285 h.agree rest, row8345 h.agree rest⟩⟩, ⟨⟨row8403 h.agree rest, row8481 h.agree rest⟩, ⟨row8547 h.agree rest, row8625 h.agree rest⟩⟩⟩, ⟨⟨⟨row8701 h.agree rest, row8785 h.agree rest⟩, ⟨row8845 h.agree rest lit h.crit h.sep h.cut ha hb, row9421 h.agree rest⟩⟩, ⟨⟨row9473 h.agree rest, row9475 h.agree rest⟩, ⟨row9547 h.agree rest, row9609 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9671 h.agree rest, row9747 h.agree rest⟩, ⟨row9827 h.agree rest, row9829 h.agree rest⟩⟩, ⟨⟨row9931 h.agree rest, row9977 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row11059 h.agree rest, row11119 h.agree rest⟩⟩⟩, ⟨⟨⟨row11177 h.agree rest, row11253 h.agree rest⟩, ⟨row11319 h.agree rest, row11399 h.agree rest⟩⟩, ⟨⟨row11475 h.agree rest, row11559 h.agree rest⟩, ⟨row11619 h.agree rest lit h.crit h.sep h.cut ha hb, row12195 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row12196 h.agree rest, row12247 h.agree rest⟩, ⟨row12248 h.agree rest, row12317 h.agree rest⟩⟩, ⟨⟨row12318 h.agree rest, row12383 h.agree rest⟩, ⟨row12384 h.agree rest, row12445 h.agree rest⟩⟩⟩, ⟨⟨⟨row12446 h.agree rest, row12517 h.agree rest⟩, ⟨row12518 h.agree rest, row12601 h.agree rest⟩⟩, ⟨⟨row12602 h.agree rest, row12705 h.agree rest⟩, ⟨row12706 h.agree rest, row12751 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12752 h.agree rest lit h.crit h.sep h.cut ha hb, row13834 h.agree rest⟩, ⟨row13894 h.agree rest, row13960 h.agree rest⟩⟩, ⟨⟨row14028 h.agree rest, row14094 h.agree rest⟩, ⟨row14160 h.agree rest, row14238 h.agree rest⟩⟩⟩, ⟨⟨⟨row14332 h.agree rest, row14412 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨Direct112470.row16119 h aux, Direct112470.row16121 h aux⟩⟩, ⟨⟨Direct112470.row16123 h aux, Direct112470.row16127 h aux⟩, ⟨Direct112470.row16131 h aux, Direct112470.row16133 h aux⟩⟩⟩⟩, ⟨⟨⟨⟨c16135, c16138⟩, ⟨c16140, c16144⟩⟩, ⟨⟨c16145, c16146⟩, ⟨c16147, c16149⟩⟩⟩, ⟨⟨⟨c16155, c16156⟩, ⟨c16157, c16158⟩⟩, ⟨⟨c16165, c16166⟩, ⟨c16168, c16169⟩⟩⟩⟩⟩, ⟨⟨c16171, c16176⟩, ⟨c16177, c16178⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112470
