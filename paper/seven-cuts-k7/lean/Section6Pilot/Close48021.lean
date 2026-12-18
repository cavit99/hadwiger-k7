import Section6Pilot.Attach48021
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch00
import Section6Pilot.DirectBatch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble48021
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask48021 Attach48021
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 48021 i j = true) : False := by
  have agree : Realizes G t 48021 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 48021 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 507 then witness t A {0,2,3} {4,5,6} 6 else
    if k = 508 then witness t B {0,2,3} {4,5,6} 6 else
    if k = 509 then witness t A {0,4,5} {2,3,6} 6 else
    if k = 510 then witness t B {0,4,5} {2,3,6} 6 else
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
  have aux507 : v 507 ↔ witness t A {0,2,3} {4,5,6} 6 := by
    unfold v Attach48021.val Selector.valuation
    rw [Membership.selector 507 (by decide)]
    rfl
  have aux508 : v 508 ↔ witness t B {0,2,3} {4,5,6} 6 := by
    unfold v Attach48021.val Selector.valuation
    rw [Membership.selector 508 (by decide)]
    rfl
  have aux509 : v 509 ↔ witness t A {0,4,5} {2,3,6} 6 := by
    unfold v Attach48021.val Selector.valuation
    rw [Membership.selector 509 (by decide)]
    rfl
  have aux510 : v 510 ↔ witness t B {0,4,5} {2,3,6} 6 := by
    unfold v Attach48021.val Selector.valuation
    rw [Membership.selector 510 (by decide)]
    rfl
  have c13147 : v 507 → ¬ v 3 → False := by
    intro p deny
    exact deny ((l 2 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux507.mp p).1)
  have c13148 : v 507 → ¬ v 39 → False := by
    intro p deny
    exact deny ((l 38 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux507.mp p).2 0 (by decide)))
  have c13150 : v 507 → ¬ v 19 → False := by
    intro p deny
    exact deny ((l 18 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux507.mp p).2 2 (by decide)))
  have c13152 : v 507 → ¬ v 10 → False := by
    intro p deny
    exact deny ((l 9 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux507.mp p).2 3 (by decide)))
  have c13155 : v 2 → ¬ v 507 → ¬ v 6 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((l 5 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48021 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux507.mpr hand)
  have c13157 : v 2 → ¬ v 507 → ¬ v 3 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 2 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48021 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux507.mpr hand)
  have c13158 : v 508 → ¬ v 72 → False := by
    intro p deny
    exact deny ((r 2 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux508.mp p).1)
  have c13159 : v 508 → ¬ v 108 → False := by
    intro p deny
    exact deny ((r 38 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux508.mp p).2 0 (by decide)))
  have c13161 : v 508 → ¬ v 88 → False := by
    intro p deny
    exact deny ((r 18 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux508.mp p).2 2 (by decide)))
  have c13163 : v 508 → ¬ v 79 → False := by
    intro p deny
    exact deny ((r 9 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {0,2} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux508.mp p).2 3 (by decide)))
  have c13166 : v 71 → ¬ v 508 → ¬ v 75 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 5 (by decide) [0, 1, 0, 0, 2, 3, 3] rfl {0,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48021 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux508.mpr hand)
  have c13167 : v 71 → ¬ v 508 → ¬ v 74 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((r 4 (by decide) [0, 1, 0, 0, 2, 3, 2] rfl {0,2,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48021 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux508.mpr hand)
  have c13168 : v 71 → ¬ v 508 → ¬ v 72 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,2,3} {4,5,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {0,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((r 2 (by decide) [0, 1, 0, 0, 2, 2, 3] rfl {0,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 48021 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux508.mpr hand)
  have c13169 : v 2 → ¬ v 39 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,2,3} : Finset V).erase 0 = {2,3} by decide] at mem
      exact deny ((l 38 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 48021 1 j = true) j hj)
  have c13170 : v 2 → ¬ v 19 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({0,2,3} : Finset V).erase 2 = {0,3} by decide] at mem
      exact deny ((l 18 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 48021 1 j = true) j hj)
  have c13174 : v 71 → ¬ v 79 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,2,3} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 1, 0, 0, 2, 2, 2] rfl {4,5,6} {0,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,2,3} : Finset V).erase 3 = {0,2} by decide] at mem
      exact deny ((r 9 (by decide) [0, 1, 0, 2, 3, 3, 3] rfl {4,5,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,2,3} : Finset V), Census.bit 48021 1 j = true) j hj)
  have c13175 : v 509 → ¬ v 28 → False := by
    intro p deny
    exact deny ((l 27 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux509.mp p).1)
  have c13185 : v 27 → ¬ v 509 → ¬ v 28 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 27 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48021 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux509.mpr hand)
  have c13186 : v 510 → ¬ v 97 → False := by
    intro p deny
    exact deny ((r 27 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux510.mp p).1)
  have c13187 : v 510 → ¬ v 107 → False := by
    intro p deny
    exact deny ((r 37 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux510.mp p).2 0 (by decide)))
  have c13189 : v 510 → ¬ v 103 → False := by
    intro p deny
    exact deny ((r 33 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {0,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux510.mp p).2 4 (by decide)))
  have c13191 : v 510 → ¬ v 99 → False := by
    intro p deny
    exact deny ((r 29 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {0,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux510.mp p).2 5 (by decide)))
  have c13194 : v 96 → ¬ v 510 → ¬ v 117 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 47 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48021 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux510.mpr hand)
  have c13195 : v 96 → ¬ v 510 → ¬ v 116 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((r 46 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48021 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux510.mpr hand)
  have c13197 : v 27 → ¬ v 38 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((l 37 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48021 1 j = true) j hj)
  have c13198 : v 27 → ¬ v 34 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((l 33 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48021 1 j = true) j hj)
  have c13199 : v 27 → ¬ v 30 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 26 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((l 29 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {2,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48021 1 j = true) j hj)
  exact R48021.unsat v (show R48021.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 2 (by decide), no 4 (by decide)⟩, ⟨no 5 (by decide), no 9 (by decide)⟩⟩, ⟨⟨no 13 (by decide), no 18 (by decide)⟩, ⟨no 23 (by decide), no 26 (by decide)⟩⟩⟩, ⟨⟨⟨no 27 (by decide), no 29 (by decide)⟩, ⟨no 33 (by decide), no 37 (by decide)⟩⟩, ⟨⟨no 38 (by decide), no 46 (by decide)⟩, ⟨no 47 (by decide), no 51 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 55 (by decide), row322 h.agree rest⟩, ⟨row323 h.agree rest, row324 h.agree rest⟩⟩, ⟨⟨row325 h.agree rest, row326 h.agree rest⟩, ⟨row327 h.agree rest, row339 h.agree rest⟩⟩⟩, ⟨⟨⟨row340 h.agree rest, row343 h.agree rest⟩, ⟨row394 h.agree rest, row395 h.agree rest⟩⟩, ⟨⟨row396 h.agree rest, row397 h.agree rest⟩, ⟨row398 h.agree rest, row399 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row411 h.agree rest, row412 h.agree rest⟩, ⟨row423 h.agree rest, row491 h.agree rest⟩⟩, ⟨⟨row492 h.agree rest, row497 h.agree rest⟩, ⟨row499 h.agree rest, row500 h.agree rest⟩⟩⟩, ⟨⟨⟨row505 h.agree rest, row563 h.agree rest⟩, ⟨row564 h.agree rest, row569 h.agree rest⟩⟩, ⟨⟨row573 h.agree rest, row574 h.agree rest⟩, ⟨row583 h.agree rest, row635 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row636 h.agree rest, row639 h.agree rest⟩, ⟨row643 h.agree rest, row644 h.agree rest⟩⟩, ⟨⟨row645 h.agree rest, row707 h.agree rest⟩, ⟨row708 h.agree rest, row711 h.agree rest⟩⟩⟩, ⟨⟨⟨row717 h.agree rest, row718 h.agree rest⟩, ⟨row721 h.agree rest, row780 h.agree rest⟩⟩, ⟨⟨row787 h.agree rest, row788 h.agree rest⟩, ⟨row789 h.agree rest, row793 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row801 h.agree rest, row802 h.agree rest⟩, ⟨row856 h.agree rest, row863 h.agree rest⟩⟩, ⟨⟨row864 h.agree rest, row865 h.agree rest⟩, ⟨row869 h.agree rest, row877 h.agree rest⟩⟩⟩, ⟨⟨⟨row878 h.agree rest, row933 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row934 h.agree rest lit h.crit h.sep h.cut ha hb, row2087 h.agree rest⟩⟩, ⟨⟨row2088 h.agree rest, row2094 h.agree rest⟩, ⟨row2095 h.agree rest, row2097 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2159 h.agree rest, row2160 h.agree rest⟩, ⟨row2166 h.agree rest, row2167 h.agree rest⟩⟩, ⟨⟨row2169 h.agree rest, row2257 h.agree rest⟩, ⟨row2258 h.agree rest, row2262 h.agree rest⟩⟩⟩, ⟨⟨⟨row2267 h.agree rest, row2268 h.agree rest⟩, ⟨row2331 h.agree rest, row2332 h.agree rest⟩⟩, ⟨⟨row2338 h.agree rest, row2345 h.agree rest⟩, ⟨row2346 h.agree rest, row2401 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2402 h.agree rest, row2410 h.agree rest⟩, ⟨row2411 h.agree rest, row2412 h.agree rest⟩⟩, ⟨⟨row2416 h.agree rest, row2475 h.agree rest⟩, ⟨row2476 h.agree rest, row2488 h.agree rest⟩⟩⟩, ⟨⟨⟨row2489 h.agree rest, row2490 h.agree rest⟩, ⟨row2494 h.agree rest, row2547 h.agree rest⟩⟩, ⟨⟨row2548 h.agree rest, row2550 h.agree rest⟩, ⟨row2564 h.agree rest, row2566 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2571 h.agree rest, row2572 h.agree rest⟩, ⟨row2623 h.agree rest, row2624 h.agree rest⟩⟩, ⟨⟨row2626 h.agree rest, row2640 h.agree rest⟩, ⟨row2642 h.agree rest, row2659 h.agree rest⟩⟩⟩, ⟨⟨⟨row2660 h.agree rest, row2699 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row2700 h.agree rest lit h.crit h.sep h.cut ha hb, row6753 h.agree rest⟩⟩, ⟨⟨row6819 h.agree rest, row6885 h.agree rest⟩, ⟨row6963 h.agree rest, row7053 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7127 h.agree rest, row7203 h.agree rest⟩, ⟨row7275 h.agree rest, row7355 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row11488 h.agree rest, row11490 h.agree rest⟩, ⟨row11564 h.agree rest, row11576 h.agree rest⟩⟩⟩, ⟨⟨⟨row11640 h.agree rest, row11654 h.agree rest⟩, ⟨row11656 h.agree rest, row11722 h.agree rest⟩⟩, ⟨⟨row11818 h.agree rest, row11878 h.agree rest⟩, ⟨row11888 h.agree rest, row11890 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row11944 h.agree rest, row11952 h.agree rest⟩, ⟨row12012 h.agree rest, row12014 h.agree rest⟩⟩, ⟨⟨row12078 h.agree rest lit h.crit h.sep h.cut ha hb, Direct48021.row13139 h aux⟩, ⟨Direct48021.row13141 h aux, c13147⟩⟩⟩, ⟨⟨⟨c13148, c13150⟩, ⟨c13152, c13155⟩⟩, ⟨⟨c13157, c13158⟩, ⟨c13159, c13161⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c13163, c13166⟩, ⟨c13167, c13168⟩⟩, ⟨⟨c13169, c13170⟩, ⟨c13174, c13175⟩⟩⟩, ⟨⟨⟨c13185, c13186⟩, ⟨c13187, c13189⟩⟩, ⟨⟨c13191, c13194⟩, ⟨c13195, c13197⟩⟩⟩⟩, ⟨c13198, c13199⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble48021
