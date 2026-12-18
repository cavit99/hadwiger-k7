import Section6Pilot.Attach114662
import Section6Pilot.TradeIndex
import Section6Pilot.RevIndex
import Section6Pilot.Batch01
import Section6Pilot.DirectBatch08
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble114662
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask114662 Attach114662
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 114662 i j = true) : False := by
  have agree : Realizes G t 114662 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 114662 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun k =>
    if k = 397 then witness t A {0,1,3} {4,5,6} 6 else
    if k = 398 then witness t B {0,1,3} {4,5,6} 6 else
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
  have aux397 : v 397 ↔ witness t A {0,1,3} {4,5,6} 6 := by
    unfold v Attach114662.val Selector.valuation
    rw [Membership.selector 397 (by decide)]
    rfl
  have aux398 : v 398 ↔ witness t B {0,1,3} {4,5,6} 6 := by
    unfold v Attach114662.val Selector.valuation
    rw [Membership.selector 398 (by decide)]
    rfl
  have c6722 : v 397 → ¬ v 3 → False := by
    intro p deny
    exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux397.mp p).1)
  have c6725 : v 397 → ¬ v 18 → False := by
    intro p deny
    exact deny ((l 17 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux397.mp p).2 1 (by decide)))
  have c6727 : v 397 → ¬ v 10 → False := by
    intro p deny
    exact deny ((l 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux397.mp p).2 3 (by decide)))
  have c6730 : v 2 → ¬ v 397 → ¬ v 6 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((l 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114662 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux397.mpr hand)
  have c6731 : v 2 → ¬ v 397 → ¬ v 5 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((l 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114662 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux397.mpr hand)
  have c6732 : v 2 → ¬ v 397 → ¬ v 3 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114662 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux397.mpr hand)
  have c6733 : v 398 → ¬ v 41 → False := by
    intro p deny
    exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr (aux398.mp p).1)
  have c6734 : v 398 → ¬ v 63 → False := by
    intro p deny
    exact deny ((r 24 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux398.mp p).2 0 (by decide)))
  have c6736 : v 398 → ¬ v 56 → False := by
    intro p deny
    exact deny ((r 17 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {0,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux398.mp p).2 1 (by decide)))
  have c6738 : v 398 → ¬ v 48 → False := by
    intro p deny
    exact deny ((r 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {0,1} {4,5,6} (by unfold matchesPair; decide +kernel)).mpr ((aux398.mp p).2 3 (by decide)))
  have c6741 : v 40 → ¬ v 398 → ¬ v 44 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 5 (by decide) [0, 0, 1, 0, 2, 3, 3] rfl {0,1,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114662 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux398.mpr hand)
  have c6742 : v 40 → ¬ v 398 → ¬ v 43 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((r 4 (by decide) [0, 0, 1, 0, 2, 3, 2] rfl {0,1,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114662 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux398.mpr hand)
  have c6743 : v 40 → ¬ v 398 → ¬ v 41 → False := by
    intro p na deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {0,1,3} {4,5,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {0,1,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((r 2 (by decide) [0, 0, 1, 0, 2, 2, 3] rfl {0,1,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · have only : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 114662 2 j ≠ true → j = 6 := by decide +kernel
      rw [only j hj edge] at hand
      exact na (aux398.mpr hand)
  have c6744 : v 2 → ¬ v 25 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((l 24 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 114662 2 j = true) j hj)
  have c6745 : v 2 → ¬ v 18 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((l 17 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 114662 2 j = true) j hj)
  have c6746 : v 2 → ¬ v 10 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((l 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 114662 2 j = true) j hj)
  have c6747 : v 40 → ¬ v 63 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((r 24 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 114662 2 j = true) j hj)
  have c6748 : v 40 → ¬ v 56 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({0,1,3} : Finset V).erase 1 = {0,3} by decide] at mem
      exact deny ((r 17 (by decide) [0, 1, 2, 0, 3, 3, 3] rfl {4,5,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 114662 2 j = true) j hj)
  have c6749 : v 40 → ¬ v 48 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 1 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({0,1,3} : Finset V).erase 3 = {0,1} by decide] at mem
      exact deny ((r 9 (by decide) [0, 0, 1, 2, 3, 3, 3] rfl {4,5,6} {0,1} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 114662 2 j = true) j hj)
  exact R114662.unsat v (show R114662.Inputs v from ⟨⟨⟨⟨⟨⟨⟨⟨no 0 (by decide), no 1 (by decide)⟩, ⟨no 2 (by decide), no 4 (by decide)⟩⟩, ⟨⟨no 5 (by decide), no 9 (by decide)⟩, ⟨no 13 (by decide), no 14 (by decide)⟩⟩⟩, ⟨⟨⟨no 17 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 24 (by decide)⟩⟩, ⟨⟨no 27 (by decide), no 28 (by decide)⟩, ⟨row181 h.agree rest, row182 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row183 h.agree rest, row186 h.agree rest⟩, ⟨row187 h.agree rest, row188 h.agree rest⟩⟩, ⟨⟨row190 h.agree rest, row191 h.agree rest⟩, ⟨row192 h.agree rest, row193 h.agree rest⟩⟩⟩, ⟨⟨⟨row194 h.agree rest, row195 h.agree rest⟩, ⟨row196 h.agree rest, row198 h.agree rest⟩⟩, ⟨⟨row199 h.agree rest, row201 h.agree rest⟩, ⟨row202 h.agree rest, row203 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row226 h.agree rest, row227 h.agree rest⟩, ⟨row228 h.agree rest, row229 h.agree rest⟩⟩, ⟨⟨row230 h.agree rest, row231 h.agree rest⟩, ⟨row261 h.agree rest, row262 h.agree rest⟩⟩⟩, ⟨⟨⟨row263 h.agree rest, row266 h.agree rest⟩, ⟨row267 h.agree rest, row268 h.agree rest⟩⟩, ⟨⟨row270 h.agree rest, row271 h.agree rest⟩, ⟨row272 h.agree rest, row273 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row274 h.agree rest, row275 h.agree rest⟩, ⟨row276 h.agree rest, row278 h.agree rest⟩⟩, ⟨⟨row279 h.agree rest, row281 h.agree rest⟩, ⟨row282 h.agree rest, row283 h.agree rest⟩⟩⟩, ⟨⟨⟨row320 h.agree rest, row321 h.agree rest⟩, ⟨row322 h.agree rest, row323 h.agree rest⟩⟩, ⟨⟨row324 h.agree rest, row325 h.agree rest⟩, ⟨row358 h.agree rest, row359 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row362 h.agree rest, row363 h.agree rest⟩, ⟨row364 h.agree rest, row365 h.agree rest⟩⟩, ⟨⟨row398 h.agree rest, row399 h.agree rest⟩, ⟨row400 h.agree rest, row401 h.agree rest⟩⟩⟩, ⟨⟨⟨row402 h.agree rest, row403 h.agree rest⟩, ⟨row436 h.agree rest, row437 h.agree rest⟩⟩, ⟨⟨row440 h.agree rest, row441 h.agree rest⟩, ⟨row442 h.agree rest, row443 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row482 h.agree rest, row483 h.agree rest⟩, ⟨row484 h.agree rest, row485 h.agree rest⟩⟩, ⟨⟨row486 h.agree rest, row487 h.agree rest⟩, ⟨row516 h.agree rest lit h.crit h.sep h.cut ha hb, row517 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row2284 h.agree rest, row2285 h.agree rest⟩, ⟨row2318 h.agree rest, row2319 h.agree rest⟩⟩, ⟨⟨row2372 h.agree rest, row2373 h.agree rest⟩, ⟨row2404 h.agree rest, row2405 h.agree rest⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2449 h.agree rest, row2456 h.agree rest⟩, ⟨row2457 h.agree rest, row2463 h.agree rest⟩⟩, ⟨⟨row2469 h.agree rest, row2490 h.agree rest⟩, ⟨row2491 h.agree rest, row2535 h.agree rest⟩⟩⟩, ⟨⟨⟨row2542 h.agree rest, row2543 h.agree rest⟩, ⟨row2549 h.agree rest, row2555 h.agree rest⟩⟩, ⟨⟨row2594 h.agree rest, row2595 h.agree rest⟩, ⟨row2644 h.agree rest lit h.crit h.sep h.cut ha hb, row2645 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row2964 h.agree rest, row2965 h.agree rest⟩, ⟨row3002 h.agree rest, row3003 h.agree rest⟩⟩, ⟨⟨row3034 h.agree rest, row3035 h.agree rest⟩, ⟨row3080 h.agree rest, row3081 h.agree rest⟩⟩⟩, ⟨⟨⟨row3134 h.agree rest, row3135 h.agree rest⟩, ⟨row3140 h.agree rest, row3172 h.agree rest⟩⟩, ⟨⟨row3173 h.agree rest, row3178 h.agree rest⟩, ⟨row3212 h.agree rest, row3213 h.agree rest⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row3260 h.agree rest, row3261 h.agree rest⟩, ⟨row3314 h.agree rest lit h.crit h.sep h.cut ha hb, row3315 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3320 h.agree rest, row3321 h.agree rest⟩, ⟨row3358 h.agree rest, row3359 h.agree rest⟩⟩⟩, ⟨⟨⟨row3390 h.agree rest, row3391 h.agree rest⟩, ⟨row3436 h.agree rest, row3437 h.agree rest⟩⟩, ⟨⟨row3475 h.agree rest, row3478 h.agree rest⟩, ⟨row3479 h.agree rest, row3483 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row3485 h.agree rest, row3496 h.agree rest⟩, ⟨row3513 h.agree rest, row3516 h.agree rest⟩⟩, ⟨⟨row3517 h.agree rest, row3521 h.agree rest⟩, ⟨row3523 h.agree rest, row3534 h.agree rest⟩⟩⟩, ⟨⟨⟨row3568 h.agree rest, row3569 h.agree rest⟩, ⟨row3575 h.agree rest, row3616 h.agree rest⟩⟩, ⟨⟨row3617 h.agree rest, row3623 h.agree rest⟩, ⟨row3670 h.agree rest lit h.crit h.sep h.cut ha hb, row3671 h.agree rest lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6082 h.agree rest, row6083 h.agree rest⟩, ⟨row6084 h.agree rest, row6085 h.agree rest⟩⟩, ⟨⟨row6086 h.agree rest, row6087 h.agree rest⟩, ⟨row6090 h.agree rest, row6092 h.agree rest⟩⟩⟩, ⟨⟨⟨row6093 h.agree rest, row6094 h.agree rest⟩, ⟨row6096 h.agree rest, row6099 h.agree rest⟩⟩, ⟨⟨row6104 h.agree rest, row6105 h.agree rest⟩, ⟨row6136 h.agree rest, row6137 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row6142 h.agree rest, row6143 h.agree rest⟩, ⟨row6146 h.agree rest, row6147 h.agree rest⟩⟩, ⟨⟨row6150 h.agree rest, row6151 h.agree rest⟩, ⟨row6172 h.agree rest, row6173 h.agree rest⟩⟩⟩, ⟨⟨⟨row6178 h.agree rest, row6179 h.agree rest⟩, ⟨row6182 h.agree rest, row6183 h.agree rest⟩⟩, ⟨⟨row6186 h.agree rest, row6187 h.agree rest⟩, ⟨row6222 h.agree rest, row6223 h.agree rest⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row6270 h.agree rest, row6271 h.agree rest⟩, ⟨row6302 h.agree rest, row6303 h.agree rest⟩⟩, ⟨⟨row6306 h.agree rest, row6307 h.agree rest⟩, ⟨row6308 h.agree rest, row6309 h.agree rest⟩⟩⟩, ⟨⟨⟨row6310 h.agree rest, row6311 h.agree rest⟩, ⟨row6332 h.agree rest, row6333 h.agree rest⟩⟩, ⟨⟨row6336 h.agree rest, row6337 h.agree rest⟩, ⟨row6338 h.agree rest, row6339 h.agree rest⟩⟩⟩⟩, ⟨⟨⟨⟨row6340 h.agree rest, row6341 h.agree rest⟩, ⟨row6362 h.agree rest, row6365 h.agree rest⟩⟩, ⟨⟨row6367 h.agree rest, row6368 h.agree rest⟩, ⟨row6369 h.agree rest, row6374 h.agree rest⟩⟩⟩, ⟨⟨⟨row6375 h.agree rest, row6380 h.agree rest⟩, ⟨row6381 h.agree rest, row6387 h.agree rest⟩⟩, ⟨⟨row6404 h.agree rest lit h.crit h.sep h.cut ha hb, row6405 h.agree rest lit h.crit h.sep h.cut ha hb⟩, ⟨Direct114662.row6718 h aux, Direct114662.row6720 h aux⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c6722, c6725⟩, ⟨c6727, c6730⟩⟩, ⟨⟨c6731, c6732⟩, ⟨c6733, c6734⟩⟩⟩, ⟨⟨⟨c6736, c6738⟩, ⟨c6741, c6742⟩⟩, ⟨⟨c6743, c6744⟩, ⟨c6745, c6746⟩⟩⟩⟩, ⟨⟨c6747, c6748⟩, c6749⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble114662
