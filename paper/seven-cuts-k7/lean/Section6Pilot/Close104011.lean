import Section6Pilot.Assemble104011
import Section6Pilot.RevIndex
import PaperFour.PaletteCriticalSixBound
namespace Section6Pilot.Assemble104011
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104011 Attach104011
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104011 i j = true) : False := by
  have agree : Realizes G t 104011 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104011 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun _ => False
  let v := val t A B rest
  have l (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (i+1) ↔ both t A U W :=
    (Membership.left i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have r (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (ps.length+i+1) ↔ both t B U W :=
    (Membership.right i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have c17307 : v 87 → ¬ v 101 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,2,3} : Finset V).erase 3 = {1,2} by decide] at mem
      exact deny ((r 14 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 104011 0 j = true) j hj)
  have c17308 : v 6 → ¬ v 9 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,4} {3,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 5 (by decide) [0, 1, 1, 2, 1, 2, 2] rfl {1,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
      exact deny ((l 8 (by decide) [0, 1, 1, 2, 1, 3, 3] rfl {1,2,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104011 0 j = true) j hj)
  have c17311 : v 92 → ¬ v 95 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,2,4} {3,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 5 (by decide) [0, 1, 1, 2, 1, 2, 2] rfl {1,2,4} {3,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({3,5,6} : Finset V).erase 3 = {5,6} by decide] at mem
      exact deny ((r 8 (by decide) [0, 1, 1, 2, 1, 3, 3] rfl {1,2,4} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({3,5,6} : Finset V), Census.bit 104011 0 j = true) j hj)
  have c17314 : v 6 → ¬ v 65 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {1,2,4} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 5 (by decide) [0, 1, 1, 2, 1, 2, 2] rfl {3,5,6} {1,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,2,4} : Finset V).erase 1 = {2,4} by decide] at mem
      exact deny ((l 64 (by decide) [0, 1, 2, 3, 2, 3, 3] rfl {3,5,6} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,4} : Finset V), Census.bit 104011 0 j = true) j hj)
  have c17315 : v 6 → ¬ v 55 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {1,2,4} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 5 (by decide) [0, 1, 1, 2, 1, 2, 2] rfl {3,5,6} {1,2,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({1,2,4} : Finset V).erase 2 = {1,4} by decide] at mem
      exact deny ((l 54 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,4} : Finset V), Census.bit 104011 0 j = true) j hj)
  have c17327 : v 21 → ¬ v 61 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 20 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
      exact deny ((l 60 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104011 0 j = true) j hj)
  have c17330 : v 107 → ¬ v 147 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 20 (by decide) [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
      exact deny ((r 60 (by decide) [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104011 0 j = true) j hj)
  exact R104011.unsat v (inputs lit h ha hb rest ⟨c17307,c17308,c17311,c17314,c17315,c17327,c17330⟩)
#print axioms exclude
end Section6Pilot.Assemble104011
