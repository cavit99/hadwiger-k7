import Section6Pilot.Attach48022
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble48022
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask48022 Attach48022
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 48022 i j = true) : False := by
  have agree : Realizes G t 48022 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 48022 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 509 then witness t A {2,3,6} {0,4,5} 0 else
    if k = 510 then witness t B {2,3,6} {0,4,5} 0 else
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
  have aux509 : v 509 ↔ witness t A {2,3,6} {0,4,5} 0 := by
    unfold v Attach48022.val Selector.valuation
    rw [Membership.selector 509 (by decide)]
    rfl
  have aux510 : v 510 ↔ witness t B {2,3,6} {0,4,5} 0 := by
    unfold v Attach48022.val Selector.valuation
    rw [Membership.selector 510 (by decide)]
    rfl
  have c13703 : v 509 → ¬ v 38 → False := by
    intro p deny
    exact deny ((l 37 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux509.mp p).1)
  have c13704 : v 509 → ¬ v 48 → False := by
    intro p deny
    exact deny ((l 47 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux509.mp p).2 2 (by decide)))
  have c13706 : v 509 → ¬ v 47 → False := by
    intro p deny
    exact deny ((l 46 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux509.mp p).2 3 (by decide)))
  have c13711 : v 27 → ¬ v 509 → ¬ v 38 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((l 37 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48022 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux509.mpr hand)
  have c13712 : v 27 → ¬ v 509 → ¬ v 34 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((l 33 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48022 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux509.mpr hand)
  have c13713 : v 27 → ¬ v 509 → ¬ v 30 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((l 29 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {2,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48022 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux509.mpr hand)
  have c13714 : v 510 → ¬ v 107 → False := by
    intro p deny
    exact deny ((r 37 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux510.mp p).1)
  have c13715 : v 510 → ¬ v 117 → False := by
    intro p deny
    exact deny ((r 47 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux510.mp p).2 2 (by decide)))
  have c13717 : v 510 → ¬ v 116 → False := by
    intro p deny
    exact deny ((r 46 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux510.mp p).2 3 (by decide)))
  have c13722 : v 96 → ¬ v 510 → ¬ v 107 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((r 37 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48022 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux510.mpr hand)
  have c13723 : v 96 → ¬ v 510 → ¬ v 103 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((r 33 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48022 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux510.mpr hand)
  have c13724 : v 96 → ¬ v 510 → ¬ v 99 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((r 29 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {2,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48022 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux510.mpr hand)
  exact R48022.unsat v (show R48022.Inputs v from ⟨⟨⟨⟨⟨⟨⟨no 18 (by decide), no 22 (by decide)⟩, ⟨no 23 (by decide), no 26 (by decide)⟩⟩, ⟨⟨no 29 (by decide), no 33 (by decide)⟩, ⟨no 37 (by decide), no 46 (by decide)⟩⟩⟩, ⟨⟨⟨no 47 (by decide), no 51 (by decide)⟩, ⟨no 56 (by decide), row333 h.agree rest⟩⟩, ⟨⟨row334 h.agree rest, row336 h.agree rest⟩, ⟨row338 h.agree rest, row361 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row362 h.agree rest, row405 h.agree rest⟩, ⟨row406 h.agree rest, row408 h.agree rest⟩⟩, ⟨⟨row410 h.agree rest, row429 h.agree rest⟩, ⟨row430 h.agree rest, row485 h.agree rest⟩⟩⟩, ⟨⟨⟨row486 h.agree rest, row488 h.agree rest⟩, ⟨row490 h.agree rest, row499 h.agree rest⟩⟩, ⟨⟨row500 h.agree rest, row567 h.agree rest⟩, ⟨row568 h.agree rest, row570 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row572 h.agree rest, row581 h.agree rest⟩, ⟨row582 h.agree rest, row643 h.agree rest⟩⟩, ⟨⟨row644 h.agree rest, row646 h.agree rest⟩, ⟨row650 h.agree rest, row707 h.agree rest⟩⟩⟩, ⟨⟨⟨row708 h.agree rest, row712 h.agree rest⟩, ⟨row718 h.agree rest, row755 h.agree rest⟩⟩, ⟨⟨row756 h.agree rest, row763 h.agree rest⟩, ⟨row764 h.agree rest, row863 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row864 h.agree rest, row871 h.agree rest⟩, ⟨row872 h.agree rest, row939 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row940 h.agree rest lit h.crit h.sep h.cut ha hb, row2149 h.agree rest⟩, ⟨row2150 h.agree rest, row2229 h.agree rest⟩⟩⟩, ⟨⟨⟨row2230 h.agree rest, row2323 h.agree rest⟩, ⟨row2324 h.agree rest, row2325 h.agree rest⟩⟩, ⟨⟨row2326 h.agree rest, row2329 h.agree rest⟩, ⟨row2399 h.agree rest, row2400 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2401 h.agree rest, row2402 h.agree rest⟩, ⟨row2405 h.agree rest, row2469 h.agree rest⟩⟩, ⟨⟨row2470 h.agree rest, row2471 h.agree rest⟩, ⟨row2472 h.agree rest, row2475 h.agree rest⟩⟩⟩, ⟨⟨⟨row2545 h.agree rest, row2546 h.agree rest⟩, ⟨row2547 h.agree rest, row2548 h.agree rest⟩⟩, ⟨⟨row2551 h.agree rest, row2607 h.agree rest⟩, ⟨row2608 h.agree rest, row2609 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2611 h.agree rest, row2635 h.agree rest⟩, ⟨row2636 h.agree rest, row2701 h.agree rest⟩⟩, ⟨⟨row2702 h.agree rest, row2703 h.agree rest⟩, ⟨row2705 h.agree rest, row2719 h.agree rest⟩⟩⟩, ⟨⟨⟨row2720 h.agree rest, row2761 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row2762 h.agree rest lit h.crit h.sep h.cut ha hb, Direct48022.row13665 h aux⟩⟩, ⟨⟨Direct48022.row13667 h aux, c13703⟩, ⟨c13704, c13706⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c13711, c13712⟩, ⟨c13713, c13714⟩⟩, ⟨⟨c13715, c13717⟩, ⟨c13722, c13723⟩⟩⟩, c13724⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble48022
