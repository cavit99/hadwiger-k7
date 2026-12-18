import Section6Pilot.Assemble507851
import Section6Pilot.RevIndex
import PaperFour.PaletteCriticalSixBound
namespace Section6Pilot.Assemble507851
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask507851 Attach507851
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 507851 i j = true) : False := by
  have agree : Realizes G t 507851 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 507851 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun _ => False
  let v := val t A B rest
  have l (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (i+1) ↔ both t A U W :=
    (Membership.left i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have r (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (ps.length+i+1) ↔ both t B U W :=
    (Membership.right i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have c3520 : v 1 → ¬ v 4 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((l 3 (by decide) [0, 1, 1, 1, 2, 3, 3] rfl {1,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3522 : v 1 → ¬ v 2 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 1 (by decide) [0, 1, 1, 1, 2, 2, 3] rfl {1,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3523 : v 25 → ¬ v 28 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 3 (by decide) [0, 1, 1, 1, 2, 3, 3] rfl {1,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3525 : v 25 → ¬ v 26 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((r 1 (by decide) [0, 1, 1, 1, 2, 2, 3] rfl {1,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3526 : v 1 → ¬ v 16 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,2,3} : Finset V).erase 1 = {2,3} by decide] at mem
      exact deny ((l 15 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3527 : v 1 → ¬ v 11 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({1,2,3} : Finset V).erase 2 = {1,3} by decide] at mem
      exact deny ((l 10 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3528 : v 1 → ¬ v 6 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,2,3} : Finset V).erase 3 = {1,2} by decide] at mem
      exact deny ((l 5 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3529 : v 25 → ¬ v 40 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,2,3} : Finset V).erase 1 = {2,3} by decide] at mem
      exact deny ((r 15 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3530 : v 25 → ¬ v 35 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({1,2,3} : Finset V).erase 2 = {1,3} by decide] at mem
      exact deny ((r 10 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 507851 0 j = true) j hj)
  have c3531 : v 25 → ¬ v 30 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,2,3} : Finset V).erase 3 = {1,2} by decide] at mem
      exact deny ((r 5 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 507851 0 j = true) j hj)
  exact R507851.unsat v (inputs lit h ha hb rest ⟨c3520,c3522,c3523,c3525,c3526,c3527,c3528,c3529,c3530,c3531⟩)
#print axioms exclude
end Section6Pilot.Assemble507851
