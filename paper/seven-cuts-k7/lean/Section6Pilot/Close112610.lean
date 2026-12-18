import Section6Pilot.Attach112610
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch08
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112610
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112610 Attach112610
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112610 i j = true) : False := by
  have agree : Realizes G t 112610 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112610 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 483 then witness t A {0,1,3} {4,5,6} 6 else
    if k = 484 then witness t B {0,1,3} {4,5,6} 6 else
    if k = 485 then witness t A {4,5,6} {0,1,3} 1 else
    if k = 486 then witness t B {4,5,6} {0,1,3} 1 else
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
  have aux483 : v 483 ↔ witness t A {0,1,3} {4,5,6} 6 := by
    unfold v Attach112610.val Selector.valuation
    rw [Membership.selector 483 (by decide)]
    rfl
  have aux484 : v 484 ↔ witness t B {0,1,3} {4,5,6} 6 := by
    unfold v Attach112610.val Selector.valuation
    rw [Membership.selector 484 (by decide)]
    rfl
  have aux485 : v 485 ↔ witness t A {4,5,6} {0,1,3} 1 := by
    unfold v Attach112610.val Selector.valuation
    rw [Membership.selector 485 (by decide)]
    rfl
  have aux486 : v 486 ↔ witness t B {4,5,6} {0,1,3} 1 := by
    unfold v Attach112610.val Selector.valuation
    rw [Membership.selector 486 (by decide)]
    rfl
  have c11815 : v 483 → ¬ v 3 → False := by
    intro p deny
    exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux483.mp p).1)
  have c11816 : v 483 → ¬ v 40 → False := by
    intro p deny
    exact deny ((l 39 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux483.mp p).2 0 (by decide)))
  have c11818 : v 483 → ¬ v 33 → False := by
    intro p deny
    exact deny ((l 32 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux483.mp p).2 1 (by decide)))
  have c11820 : v 483 → ¬ v 10 → False := by
    intro p deny
    exact deny ((l 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux483.mp p).2 3 (by decide)))
  have c11823 : v 2 → ¬ v 483 → ¬ v 6 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((l 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112610 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux483.mpr hand)
  have c11824 : v 2 → ¬ v 483 → ¬ v 5 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((l 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112610 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux483.mpr hand)
  have c11825 : v 2 → ¬ v 483 → ¬ v 3 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112610 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux483.mpr hand)
  have c11826 : v 484 → ¬ v 60 → False := by
    intro p deny
    exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux484.mp p).1)
  have c11827 : v 484 → ¬ v 97 → False := by
    intro p deny
    exact deny ((r 39 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux484.mp p).2 0 (by decide)))
  have c11829 : v 484 → ¬ v 90 → False := by
    intro p deny
    exact deny ((r 32 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux484.mp p).2 1 (by decide)))
  have c11831 : v 484 → ¬ v 67 → False := by
    intro p deny
    exact deny ((r 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux484.mp p).2 3 (by decide)))
  have c11834 : v 59 → ¬ v 484 → ¬ v 63 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112610 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux484.mpr hand)
  have c11835 : v 59 → ¬ v 484 → ¬ v 62 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((r 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112610 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux484.mpr hand)
  have c11836 : v 59 → ¬ v 484 → ¬ v 60 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 112610 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux484.mpr hand)
  have c11837 : v 485 → ¬ v 33 → False := by
    intro p deny
    exact deny ((l 32 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr (aux485.mp p).1)
  have c11840 : v 485 → ¬ v 5 → False := by
    intro p deny
    exact deny ((l 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux485.mp p).2 5 (by decide)))
  have c11842 : v 485 → ¬ v 3 → False := by
    intro p deny
    exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {4,5} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux485.mp p).2 6 (by decide)))
  have c11846 : v 2 → ¬ v 485 → ¬ v 33 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((l 32 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112610 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux485.mpr hand)
  have c11848 : v 486 → ¬ v 90 → False := by
    intro p deny
    exact deny ((r 32 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr (aux486.mp p).1)
  have c11849 : v 486 → ¬ v 63 → False := by
    intro p deny
    exact deny ((r 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux486.mp p).2 4 (by decide)))
  have c11851 : v 486 → ¬ v 62 → False := by
    intro p deny
    exact deny ((r 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {4,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mpr ((aux486.mp p).2 5 (by decide)))
  have c11856 : v 59 → ¬ v 486 → ¬ v 97 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((r 39 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112610 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux486.mpr hand)
  have c11857 : v 59 → ¬ v 486 → ¬ v 90 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((r 32 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112610 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux486.mpr hand)
  have c11858 : v 59 → ¬ v 486 → ¬ v 67 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((r 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 112610 2 j ≠ true → j = 1 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux486.mpr hand)
  exact R112610.unsat v (show R112610.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 4 (by decide)⟩⟩, ⟨⟨no 5 (by decide), no 9 (by decide)⟩, ⟨no 32 (by decide), no 39 (by decide)⟩⟩⟩, ⟨⟨⟨no 42 (by decide), no 46 (by decide)⟩, ⟨row279 h.agree rest, row280 h.agree rest⟩⟩, ⟨⟨row282 h.agree rest, row291 h.agree rest⟩, ⟨row292 h.agree rest, row349 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row350 h.agree rest, row359 h.agree rest⟩, ⟨row360 h.agree rest, row403 h.agree rest⟩⟩, ⟨⟨row404 h.agree rest, row406 h.agree rest⟩, ⟨row415 h.agree rest, row416 h.agree rest⟩⟩⟩, ⟨⟨⟨row479 h.agree rest, row480 h.agree rest⟩, ⟨row495 h.agree rest, row496 h.agree rest⟩⟩, ⟨⟨row565 h.agree rest, row566 h.agree rest⟩, ⟨row567 h.agree rest, row568 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row627 h.agree rest, row628 h.agree rest⟩, ⟨row629 h.agree rest, row630 h.agree rest⟩⟩, ⟨⟨row675 h.agree rest, row676 h.agree rest⟩, ⟨row677 h.agree rest, row678 h.agree rest⟩⟩⟩, ⟨⟨⟨row737 h.agree rest, row738 h.agree rest⟩, ⟨row739 h.agree rest, row740 h.agree rest⟩⟩, ⟨⟨row783 h.agree rest lit h.crit h.sep h.cut ha hb, row784 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row2343 h.agree rest, row2344 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2353 h.agree rest, row2354 h.agree rest⟩, ⟨row2405 h.agree rest, row2406 h.agree rest⟩⟩, ⟨⟨row2419 h.agree rest, row2420 h.agree rest⟩, ⟨row2477 h.agree rest, row2478 h.agree rest⟩⟩⟩, ⟨⟨⟨row2479 h.agree rest, row2480 h.agree rest⟩, ⟨row2487 h.agree rest, row2488 h.agree rest⟩⟩, ⟨⟨row2553 h.agree rest, row2554 h.agree rest⟩, ⟨row2557 h.agree rest, row2558 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2567 h.agree rest, row2568 h.agree rest⟩, ⟨row2617 h.agree rest, row2618 h.agree rest⟩⟩, ⟨⟨row2681 h.agree rest, row2682 h.agree rest⟩, ⟨row2729 h.agree rest, row2730 h.agree rest⟩⟩⟩, ⟨⟨⟨row2739 h.agree rest, row2819 h.agree rest⟩, ⟨row2820 h.agree rest, row2829 h.agree rest⟩⟩, ⟨⟨row2879 h.agree rest lit h.crit h.sep h.cut ha hb, row2880 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row3949 h.agree rest, row3950 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4003 h.agree rest, row4004 h.agree rest⟩, ⟨row4067 h.agree rest, row4068 h.agree rest⟩⟩, ⟨⟨row4111 h.agree rest, row4112 h.agree rest⟩, ⟨row4181 h.agree rest, row4182 h.agree rest⟩⟩⟩, ⟨⟨⟨row4200 h.agree rest, row4257 h.agree rest⟩, ⟨row4258 h.agree rest, row4305 h.agree rest⟩⟩, ⟨⟨row4306 h.agree rest, row4324 h.agree rest⟩, ⟨row4387 h.agree rest, row4388 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4461 h.agree rest lit h.crit h.sep h.cut ha hb, row4462 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row4946 h.agree rest, row5012 h.agree rest⟩⟩, ⟨⟨row5072 h.agree rest, row5140 h.agree rest⟩, ⟨row5180 h.agree rest, row5184 h.agree rest⟩⟩⟩, ⟨⟨⟨row5244 h.agree rest, row5248 h.agree rest⟩, ⟨row5336 h.agree rest, row5400 h.agree rest⟩⟩, ⟨⟨row5474 h.agree rest lit h.crit h.sep h.cut ha hb, row10801 h.agree rest⟩, ⟨row10803 h.agree rest, row10804 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row10871 h.agree rest, row10872 h.agree rest⟩, ⟨row10925 h.agree rest, row10926 h.agree rest⟩⟩, ⟨⟨row10935 h.agree rest, row10936 h.agree rest⟩, ⟨row10995 h.agree rest, row10996 h.agree rest⟩⟩⟩, ⟨⟨⟨row11077 h.agree rest, row11078 h.agree rest⟩, ⟨row11125 h.agree rest, row11126 h.agree rest⟩⟩, ⟨⟨row11133 h.agree rest, row11134 h.agree rest⟩, ⟨row11179 h.agree rest, row11180 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row11227 h.agree rest, row11229 h.agree rest⟩, ⟨row11231 h.agree rest, row11232 h.agree rest⟩⟩, ⟨⟨row11239 h.agree rest, row11303 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row11304 h.agree rest lit h.crit h.sep h.cut ha hb, Direct112610.row11807 h aux⟩⟩⟩, ⟨⟨⟨Direct112610.row11809 h aux, Direct112610.row11811 h aux⟩, ⟨Direct112610.row11813 h aux, c11815⟩⟩, ⟨⟨c11816, c11818⟩, ⟨c11820, c11823⟩⟩⟩⟩, ⟨⟨⟨⟨c11824, c11825⟩, ⟨c11826, c11827⟩⟩, ⟨⟨c11829, c11831⟩, ⟨c11834, c11835⟩⟩⟩, ⟨⟨⟨c11836, c11837⟩, ⟨c11840, c11842⟩⟩, ⟨⟨c11846, c11848⟩, ⟨c11849, c11851⟩⟩⟩⟩⟩, ⟨⟨c11856, c11857⟩, c11858⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112610
