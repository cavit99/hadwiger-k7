import Section6Pilot.Attach112478
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch01
import Section6Pilot.DirectBatch08
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112478
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112478 Attach112478
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112478 i j = true) : False := by
  have agree : Realizes G t 112478 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112478 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 469 then witness t A {2,3,6} {1,4,5} 1 else
    if k = 470 then witness t B {2,3,6} {1,4,5} 1 else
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
  have aux469 : v 469 ↔ witness t A {2,3,6} {1,4,5} 1 := by
    unfold v Attach112478.val Selector.valuation
    rw [Membership.selector 469 (by decide)]
    rfl
  have aux470 : v 470 ↔ witness t B {2,3,6} {1,4,5} 1 := by
    unfold v Attach112478.val Selector.valuation
    rw [Membership.selector 470 (by decide)]
    rfl
  have c10212 : v 17 → ¬ v 33 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((l 32 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112478 0 j = true) j hj)
  have c10213 : v 17 → ¬ v 32 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((l 31 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112478 0 j = true) j hj)
  have c10214 : v 17 → ¬ v 18 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 17 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112478 0 j = true) j hj)
  have c10215 : v 67 → ¬ v 83 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 32 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112478 0 j = true) j hj)
  have c10216 : v 67 → ¬ v 82 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((r 31 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {1,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112478 0 j = true) j hj)
  have c10217 : v 67 → ¬ v 68 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((r 17 (by decide) [0, 1, 2, 2, 1, 1, 3] rfl {1,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112478 0 j = true) j hj)
  have c10218 : v 469 → ¬ v 25 → False := by
    intro p deny
    exact deny ((l 24 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux469.mp p).1)
  have c10226 : v 17 → ¬ v 469 → ¬ v 25 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((l 24 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112478 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux469.mpr hand)
  have c10229 : v 470 → ¬ v 75 → False := by
    intro p deny
    exact deny ((r 24 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux470.mp p).1)
  have c10230 : v 470 → ¬ v 83 → False := by
    intro p deny
    exact deny ((r 32 (by decide) [0, 1, 2, 3, 1, 1, 3] rfl {3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux470.mp p).2 2 (by decide)))
  have c10232 : v 470 → ¬ v 82 → False := by
    intro p deny
    exact deny ((r 31 (by decide) [0, 1, 2, 3, 1, 1, 2] rfl {2,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux470.mp p).2 3 (by decide)))
  have c10237 : v 67 → ¬ v 470 → ¬ v 75 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,4,5} : Finset V).erase 1 = {4,5} by decide] at mem
      exact deny ((r 24 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112478 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux470.mpr hand)
  have c10238 : v 67 → ¬ v 470 → ¬ v 72 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
      exact deny ((r 21 (by decide) [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112478 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux470.mpr hand)
  have c10239 : v 67 → ¬ v 470 → ¬ v 69 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 16 (by decide) [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
      exact deny ((r 18 (by decide) [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112478 0 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux470.mpr hand)
  exact R112478.unsat v (show R112478.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 17 (by decide), no 18 (by decide)⟩, ⟨no 21 (by decide), no 24 (by decide)⟩⟩, ⟨⟨no 25 (by decide), no 31 (by decide)⟩, ⟨no 32 (by decide), no 34 (by decide)⟩⟩⟩, ⟨⟨⟨no 35 (by decide), no 38 (by decide)⟩, ⟨no 39 (by decide), row244 h.agree rest⟩⟩, ⟨⟨row245 h.agree rest, row258 h.agree rest⟩, ⟨row259 h.agree rest, row298 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row302 h.agree rest, row303 h.agree rest⟩, ⟨row306 h.agree rest, row310 h.agree rest⟩⟩, ⟨⟨row317 h.agree rest, row318 h.agree rest⟩, ⟨row360 h.agree rest, row361 h.agree rest⟩⟩⟩, ⟨⟨⟨row362 h.agree rest, row366 h.agree rest⟩, ⟨row414 h.agree rest, row415 h.agree rest⟩⟩, ⟨⟨row416 h.agree rest, row420 h.agree rest⟩, ⟨row421 h.agree rest, row464 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row465 h.agree rest, row466 h.agree rest⟩, ⟨row470 h.agree rest, row471 h.agree rest⟩⟩, ⟨⟨row518 h.agree rest, row519 h.agree rest⟩, ⟨row520 h.agree rest, row524 h.agree rest⟩⟩⟩, ⟨⟨⟨row568 h.agree rest, row572 h.agree rest⟩, ⟨row573 h.agree rest, row576 h.agree rest⟩⟩, ⟨⟨row580 h.agree rest, row599 h.agree rest⟩, ⟨row600 h.agree rest, row654 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row655 h.agree rest, row662 h.agree rest⟩, ⟨row663 h.agree rest, row700 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row701 h.agree rest lit h.crit h.sep h.cut ha hb, row1564 h.agree rest⟩, ⟨row1568 h.agree rest, row1569 h.agree rest⟩⟩⟩, ⟨⟨⟨row1572 h.agree rest, row1593 h.agree rest⟩, ⟨row1628 h.agree rest, row1632 h.agree rest⟩⟩, ⟨⟨row1633 h.agree rest, row1670 h.agree rest⟩, ⟨row1671 h.agree rest, row1673 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1674 h.agree rest, row1675 h.agree rest⟩, ⟨row1728 h.agree rest, row1729 h.agree rest⟩⟩, ⟨⟨row1733 h.agree rest, row1782 h.agree rest⟩, ⟨row1783 h.agree rest, row1787 h.agree rest⟩⟩⟩, ⟨⟨⟨row1840 h.agree rest, row1841 h.agree rest⟩, ⟨row1843 h.agree rest, row1844 h.agree rest⟩⟩, ⟨⟨row1845 h.agree rest, row1900 h.agree rest⟩, ⟨row1906 h.agree rest, row1907 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row1958 h.agree rest, row1962 h.agree rest⟩, ⟨row1963 h.agree rest, row1966 h.agree rest⟩⟩, ⟨⟨row1981 h.agree rest, row2008 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row2009 h.agree rest lit h.crit h.sep h.cut ha hb, row3322 h.agree rest⟩⟩⟩, ⟨⟨⟨row3323 h.agree rest, row3371 h.agree rest⟩, ⟨row3392 h.agree rest, row3393 h.agree rest⟩⟩, ⟨⟨row3418 h.agree rest, row3419 h.agree rest⟩, ⟨row3420 h.agree rest, row3421 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3484 h.agree rest, row3485 h.agree rest⟩, ⟨row3486 h.agree rest, row3487 h.agree rest⟩⟩, ⟨⟨row3538 h.agree rest, row3539 h.agree rest⟩, ⟨row3540 h.agree rest, row3541 h.agree rest⟩⟩⟩, ⟨⟨⟨row3598 h.agree rest, row3599 h.agree rest⟩, ⟨row3600 h.agree rest, row3601 h.agree rest⟩⟩, ⟨⟨row3655 h.agree rest, row3688 h.agree rest⟩, ⟨row3689 h.agree rest, row3730 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3731 h.agree rest, row3772 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row3773 h.agree rest lit h.crit h.sep h.cut ha hb, row3774 h.agree rest⟩⟩, ⟨⟨row3775 h.agree rest, row3822 h.agree rest⟩, ⟨row3829 h.agree rest, row3870 h.agree rest⟩⟩⟩, ⟨⟨⟨row3871 h.agree rest, row3938 h.agree rest⟩, ⟨row3939 h.agree rest, row3992 h.agree rest⟩⟩, ⟨⟨row3993 h.agree rest, row4050 h.agree rest⟩, ⟨row4051 h.agree rest, row4106 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row4113 h.agree rest, row4182 h.agree rest⟩, ⟨row4183 h.agree rest, row4224 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4225 h.agree rest lit h.crit h.sep h.cut ha hb, row4229 h.agree rest⟩, ⟨row4234 h.agree rest, row4282 h.agree rest⟩⟩⟩, ⟨⟨⟨row4283 h.agree rest, row4322 h.agree rest⟩, ⟨row4323 h.agree rest, row4362 h.agree rest⟩⟩, ⟨⟨row4363 h.agree rest, row4438 h.agree rest⟩, ⟨row4439 h.agree rest, row4504 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4505 h.agree rest, row4554 h.agree rest⟩, ⟨row4555 h.agree rest, row4601 h.agree rest⟩⟩, ⟨⟨row4606 h.agree rest, row4676 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row4677 h.agree rest lit h.crit h.sep h.cut ha hb, row8440 h.agree rest⟩⟩⟩, ⟨⟨⟨row8441 h.agree rest, row8494 h.agree rest⟩, ⟨row8495 h.agree rest, row8497 h.agree rest⟩⟩, ⟨⟨row8499 h.agree rest, row8550 h.agree rest⟩, ⟨row8551 h.agree rest, row8553 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8555 h.agree rest, row8609 h.agree rest⟩, ⟨row8610 h.agree rest, row8613 h.agree rest⟩⟩, ⟨⟨row8615 h.agree rest, row8623 h.agree rest⟩, ⟨row8659 h.agree rest, row8660 h.agree rest⟩⟩⟩, ⟨⟨⟨row8663 h.agree rest, row8665 h.agree rest⟩, ⟨row8673 h.agree rest, row8718 h.agree rest⟩⟩, ⟨⟨row8719 h.agree rest, row8721 h.agree rest⟩, ⟨row8723 h.agree rest, row8778 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row8779 h.agree rest, row8781 h.agree rest⟩, ⟨row8783 h.agree rest, row8844 h.agree rest⟩⟩, ⟨⟨row8845 h.agree rest, row8912 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row8913 h.agree rest lit h.crit h.sep h.cut ha hb, Direct112478.row10200 h aux⟩⟩⟩, ⟨⟨⟨Direct112478.row10202 h aux, Direct112478.row10204 h aux⟩, ⟨Direct112478.row10208 h aux, c10212⟩⟩, ⟨⟨c10213, c10214⟩, ⟨c10215, c10216⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c10217, c10218⟩, ⟨c10226, c10229⟩⟩, ⟨⟨c10230, c10232⟩, ⟨c10237, c10238⟩⟩⟩, c10239⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112478
