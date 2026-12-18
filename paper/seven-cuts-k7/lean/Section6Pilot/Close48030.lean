import Section6Pilot.Attach48030
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch01
import Section6Pilot.DirectBatch03
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble48030
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask48030 Attach48030
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 48030 i j = true) : False := by
  have agree : Realizes G t 48030 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 48030 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 489 then witness t A {0,4,5} {2,3,6} 6 else
    if k = 490 then witness t B {0,4,5} {2,3,6} 6 else
    if k = 491 then witness t A {2,3,6} {0,4,5} 0 else
    if k = 492 then witness t B {2,3,6} {0,4,5} 0 else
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
  have aux489 : v 489 ↔ witness t A {0,4,5} {2,3,6} 6 := by
    unfold v Attach48030.val Selector.valuation
    rw [Membership.selector 489 (by decide)]
    rfl
  have aux490 : v 490 ↔ witness t B {0,4,5} {2,3,6} 6 := by
    unfold v Attach48030.val Selector.valuation
    rw [Membership.selector 490 (by decide)]
    rfl
  have aux491 : v 491 ↔ witness t A {2,3,6} {0,4,5} 0 := by
    unfold v Attach48030.val Selector.valuation
    rw [Membership.selector 491 (by decide)]
    rfl
  have aux492 : v 492 ↔ witness t B {2,3,6} {0,4,5} 0 := by
    unfold v Attach48030.val Selector.valuation
    rw [Membership.selector 492 (by decide)]
    rfl
  have c12004 : v 489 → ¬ v 19 → False := by
    intro p deny
    exact deny ((l 18 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux489.mp p).1)
  have c12007 : v 489 → ¬ v 25 → False := by
    intro p deny
    exact deny ((l 24 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {0,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux489.mp p).2 4 (by decide)))
  have c12009 : v 489 → ¬ v 21 → False := by
    intro p deny
    exact deny ((l 20 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {0,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux489.mp p).2 5 (by decide)))
  have c12012 : v 18 → ¬ v 489 → ¬ v 39 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((l 38 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48030 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux489.mpr hand)
  have c12013 : v 18 → ¬ v 489 → ¬ v 38 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((l 37 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48030 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux489.mpr hand)
  have c12014 : v 18 → ¬ v 489 → ¬ v 19 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({2,3,6} : Finset V).erase 6 = {2,3} by decide] at mem
      exact deny ((l 18 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48030 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux489.mpr hand)
  have c12015 : v 490 → ¬ v 79 → False := by
    intro p deny
    exact deny ((r 18 (by decide) [0, 1, 2, 2, 0, 0, 3] rfl {0,4,5} {2,3} (by unfold matchesPair; decide +kernel)).mpr (aux490.mp p).1)
  have c12016 : v 490 → ¬ v 89 → False := by
    intro p deny
    exact deny ((r 28 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux490.mp p).2 0 (by decide)))
  have c12018 : v 490 → ¬ v 85 → False := by
    intro p deny
    exact deny ((r 24 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {0,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux490.mp p).2 4 (by decide)))
  have c12020 : v 490 → ¬ v 81 → False := by
    intro p deny
    exact deny ((r 20 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {0,4} {2,3,6} (by unfold matchesPair; decide +kernel)).mpr ((aux490.mp p).2 5 (by decide)))
  have c12023 : v 78 → ¬ v 490 → ¬ v 99 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
      exact deny ((r 38 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48030 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux490.mpr hand)
  have c12024 : v 78 → ¬ v 490 → ¬ v 98 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,4,5} {2,3,6} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {0,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({2,3,6} : Finset V).erase 3 = {2,6} by decide] at mem
      exact deny ((r 37 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 48030 1 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux490.mpr hand)
  have c12026 : v 491 → ¬ v 29 → False := by
    intro p deny
    exact deny ((l 28 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux491.mp p).1)
  have c12027 : v 491 → ¬ v 39 → False := by
    intro p deny
    exact deny ((l 38 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux491.mp p).2 2 (by decide)))
  have c12029 : v 491 → ¬ v 38 → False := by
    intro p deny
    exact deny ((l 37 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux491.mp p).2 3 (by decide)))
  have c12034 : v 18 → ¬ v 491 → ¬ v 29 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((l 28 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48030 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux491.mpr hand)
  have c12035 : v 18 → ¬ v 491 → ¬ v 25 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((l 24 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48030 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux491.mpr hand)
  have c12037 : v 492 → ¬ v 89 → False := by
    intro p deny
    exact deny ((r 28 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux492.mp p).1)
  have c12038 : v 492 → ¬ v 99 → False := by
    intro p deny
    exact deny ((r 38 (by decide) [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux492.mp p).2 2 (by decide)))
  have c12040 : v 492 → ¬ v 98 → False := by
    intro p deny
    exact deny ((r 37 (by decide) [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr ((aux492.mp p).2 3 (by decide)))
  have c12045 : v 78 → ¬ v 492 → ¬ v 89 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
      exact deny ((r 28 (by decide) [0, 1, 2, 2, 3, 3, 2] rfl {2,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48030 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux492.mpr hand)
  have c12046 : v 78 → ¬ v 492 → ¬ v 85 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
      exact deny ((r 24 (by decide) [0, 1, 2, 2, 3, 0, 2] rfl {2,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48030 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux492.mpr hand)
  have c12047 : v 78 → ¬ v 492 → ¬ v 81 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,3,6} {0,4,5} 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 17 (by decide) [0, 1, 2, 2, 0, 0, 2] rfl {2,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
      exact deny ((r 20 (by decide) [0, 1, 2, 2, 0, 3, 2] rfl {2,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 48030 1 j ≠ true → j = 0 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux492.mpr hand)
  exact R48030.unsat v (show R48030.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 9 (by decide), no 18 (by decide)⟩, ⟨no 20 (by decide), no 24 (by decide)⟩⟩, ⟨⟨no 28 (by decide), no 29 (by decide)⟩, ⟨no 37 (by decide), no 38 (by decide)⟩⟩⟩, ⟨⟨⟨no 41 (by decide), no 42 (by decide)⟩, ⟨no 46 (by decide), no 47 (by decide)⟩⟩, ⟨⟨no 53 (by decide), row294 h.agree rest⟩, ⟨row295 h.agree rest, row308 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row309 h.agree rest, row350 h.agree rest⟩, ⟨row351 h.agree rest, row366 h.agree rest⟩⟩, ⟨⟨row367 h.agree rest, row408 h.agree rest⟩, ⟨row414 h.agree rest, row415 h.agree rest⟩⟩⟩, ⟨⟨⟨row416 h.agree rest, row424 h.agree rest⟩, ⟨row476 h.agree rest, row477 h.agree rest⟩⟩, ⟨⟨row480 h.agree rest, row522 h.agree rest⟩, ⟨row523 h.agree rest, row528 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row529 h.agree rest, row530 h.agree rest⟩, ⟨row534 h.agree rest, row538 h.agree rest⟩⟩, ⟨⟨row539 h.agree rest, row590 h.agree rest⟩, ⟨row591 h.agree rest, row594 h.agree rest⟩⟩⟩, ⟨⟨⟨row595 h.agree rest, row600 h.agree rest⟩, ⟨row601 h.agree rest, row637 h.agree rest⟩⟩, ⟨⟨row639 h.agree rest, row642 h.agree rest⟩, ⟨row644 h.agree rest, row645 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row668 h.agree rest, row669 h.agree rest⟩, ⟨row670 h.agree rest, row743 h.agree rest⟩⟩, ⟨⟨row745 h.agree rest, row748 h.agree rest⟩, ⟨row750 h.agree rest, row751 h.agree rest⟩⟩⟩, ⟨⟨⟨row762 h.agree rest, row763 h.agree rest⟩, ⟨row764 h.agree rest, row816 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row817 h.agree rest lit h.crit h.sep h.cut ha hb, row1904 h.agree rest⟩, ⟨row1905 h.agree rest, row1906 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1907 h.agree rest, row1911 h.agree rest⟩, ⟨row1928 h.agree rest, row1929 h.agree rest⟩⟩, ⟨⟨row1978 h.agree rest, row1979 h.agree rest⟩, ⟨row1980 h.agree rest, row1981 h.agree rest⟩⟩⟩, ⟨⟨⟨row1985 h.agree rest, row1996 h.agree rest⟩, ⟨row1997 h.agree rest, row2056 h.agree rest⟩⟩, ⟨⟨row2057 h.agree rest, row2059 h.agree rest⟩, ⟨row2060 h.agree rest, row2061 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row2122 h.agree rest, row2123 h.agree rest⟩, ⟨row2125 h.agree rest, row2126 h.agree rest⟩⟩, ⟨⟨row2127 h.agree rest, row2182 h.agree rest⟩, ⟨row2183 h.agree rest, row2185 h.agree rest⟩⟩⟩, ⟨⟨⟨row2186 h.agree rest, row2187 h.agree rest⟩, ⟨row2248 h.agree rest, row2249 h.agree rest⟩⟩, ⟨⟨row2251 h.agree rest, row2252 h.agree rest⟩, ⟨row2253 h.agree rest, row2315 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2320 h.agree rest, row2321 h.agree rest⟩, ⟨row2381 h.agree rest, row2384 h.agree rest⟩⟩, ⟨⟨row2385 h.agree rest, row2422 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row2423 h.agree rest lit h.crit h.sep h.cut ha hb, row4056 h.agree rest⟩⟩⟩, ⟨⟨⟨row4057 h.agree rest, row4110 h.agree rest⟩, ⟨row4111 h.agree rest, row4154 h.agree rest⟩⟩, ⟨⟨row4155 h.agree rest, row4157 h.agree rest⟩, ⟨row4236 h.agree rest, row4237 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row4239 h.agree rest, row4298 h.agree rest⟩, ⟨row4299 h.agree rest, row4311 h.agree rest⟩⟩, ⟨⟨row4360 h.agree rest, row4361 h.agree rest⟩, ⟨row4381 h.agree rest, row4452 h.agree rest⟩⟩⟩, ⟨⟨⟨row4453 h.agree rest, row4520 h.agree rest⟩, ⟨row4521 h.agree rest, row4560 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row4561 h.agree rest lit h.crit h.sep h.cut ha hb, row5564 h.agree rest⟩, ⟨row5565 h.agree rest, row5624 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row5625 h.agree rest, row5673 h.agree rest⟩, ⟨row5676 h.agree rest, row5682 h.agree rest⟩⟩, ⟨⟨row5718 h.agree rest, row5719 h.agree rest⟩, ⟨row5814 h.agree rest, row5815 h.agree rest⟩⟩⟩, ⟨⟨⟨row5876 h.agree rest, row5883 h.agree rest⟩, ⟨row5892 h.agree rest, row5928 h.agree rest⟩⟩, ⟨⟨row5935 h.agree rest, row5944 h.agree rest⟩, ⟨row5989 h.agree rest, row6000 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row6024 h.agree rest, row6060 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row6061 h.agree rest lit h.crit h.sep h.cut ha hb, row8012 h.agree rest⟩⟩, ⟨⟨row8074 h.agree rest, row8122 h.agree rest⟩, ⟨row8196 h.agree rest, row8254 h.agree rest⟩⟩⟩, ⟨⟨⟨row8272 h.agree rest, row8328 h.agree rest⟩, ⟨row8340 h.agree rest, row8390 h.agree rest⟩⟩, ⟨⟨row8472 h.agree rest, row8520 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨row10436 h.agree rest, row10437 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10498 h.agree rest, row10499 h.agree rest⟩, ⟨row10564 h.agree rest, row10565 h.agree rest⟩⟩, ⟨⟨row10634 h.agree rest, row10635 h.agree rest⟩, ⟨row10704 h.agree rest, row10705 h.agree rest⟩⟩⟩, ⟨⟨⟨row10764 h.agree rest, row10765 h.agree rest⟩, ⟨row10826 h.agree rest, row10827 h.agree rest⟩⟩, ⟨⟨row10894 h.agree rest, row10895 h.agree rest⟩, ⟨row10962 h.agree rest lit h.crit h.sep h.cut ha hb, row10963 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨Direct48030.row11988 h aux, Direct48030.row11990 h aux⟩, ⟨Direct48030.row11992 h aux, Direct48030.row11996 h aux⟩⟩, ⟨⟨Direct48030.row11999 h aux, c12004⟩, ⟨c12007, c12009⟩⟩⟩, ⟨⟨⟨c12012, c12013⟩, ⟨c12014, c12015⟩⟩, ⟨⟨c12016, c12018⟩, ⟨c12020, c12023⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨c12024, c12026⟩, ⟨c12027, c12029⟩⟩, ⟨⟨c12034, c12035⟩, ⟨c12037, c12038⟩⟩⟩, ⟨⟨c12040, c12045⟩, ⟨c12046, c12047⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble48030
