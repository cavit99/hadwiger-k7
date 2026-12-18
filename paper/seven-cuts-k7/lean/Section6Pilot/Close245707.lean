import Section6Pilot.Assemble245707
import Section6Pilot.RevIndex
import PaperFour.PaletteCriticalSixBound
namespace Section6Pilot.Assemble245707
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask245707 Attach245707
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 245707 i j = true) : False := by
  have agree : Realizes G t 245707 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 245707 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun _ => False
  let v := val t A B rest
  have l (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (i+1) ↔ both t A U W :=
    (Membership.left i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have r (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (ps.length+i+1) ↔ both t B U W :=
    (Membership.right i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have c4312 : v 1 → ¬ v 4 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((l 3 (by decide) [0, 1, 1, 1, 2, 3, 3] rfl {1,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4313 : v 1 → ¬ v 3 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((l 2 (by decide) [0, 1, 1, 1, 2, 3, 2] rfl {1,2,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4314 : v 1 → ¬ v 2 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((l 1 (by decide) [0, 1, 1, 1, 2, 2, 3] rfl {1,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4315 : v 29 → ¬ v 32 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 4 (by decide)
      rw [show ({4,5,6} : Finset V).erase 4 = {5,6} by decide] at mem
      exact deny ((r 3 (by decide) [0, 1, 1, 1, 2, 3, 3] rfl {1,2,3} {5,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4316 : v 29 → ¬ v 31 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 5 (by decide)
      rw [show ({4,5,6} : Finset V).erase 5 = {4,6} by decide] at mem
      exact deny ((r 2 (by decide) [0, 1, 1, 1, 2, 3, 2] rfl {1,2,3} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4317 : v 29 → ¬ v 30 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {1,2,3} {4,5,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {1,2,3} {4,5,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 6 (by decide)
      rw [show ({4,5,6} : Finset V).erase 6 = {4,5} by decide] at mem
      exact deny ((r 1 (by decide) [0, 1, 1, 1, 2, 2, 3] rfl {1,2,3} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({4,5,6} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4318 : v 1 → ¬ v 18 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,2,3} : Finset V).erase 1 = {2,3} by decide] at mem
      exact deny ((l 17 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4319 : v 1 → ¬ v 13 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({1,2,3} : Finset V).erase 2 = {1,3} by decide] at mem
      exact deny ((l 12 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4320 : v 1 → ¬ v 7 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,2,3} : Finset V).erase 3 = {1,2} by decide] at mem
      exact deny ((l 6 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4321 : v 29 → ¬ v 46 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 1 (by decide)
      rw [show ({1,2,3} : Finset V).erase 1 = {2,3} by decide] at mem
      exact deny ((r 17 (by decide) [0, 1, 2, 2, 3, 3, 3] rfl {4,5,6} {2,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4322 : v 29 → ¬ v 41 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 2 (by decide)
      rw [show ({1,2,3} : Finset V).erase 2 = {1,3} by decide] at mem
      exact deny ((r 12 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 245707 0 j = true) j hj)
  have c4323 : v 29 → ¬ v 35 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {1,2,3} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 0 (by decide) [0, 1, 1, 1, 2, 2, 2] rfl {4,5,6} {1,2,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 3 (by decide)
      rw [show ({1,2,3} : Finset V).erase 3 = {1,2} by decide] at mem
      exact deny ((r 6 (by decide) [0, 1, 1, 2, 3, 3, 3] rfl {4,5,6} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({1,2,3} : Finset V), Census.bit 245707 0 j = true) j hj)
  exact R245707.unsat v (inputs lit h ha hb rest ⟨c4312,c4313,c4314,c4315,c4316,c4317,c4318,c4319,c4320,c4321,c4322,c4323⟩)
#print axioms exclude
end Section6Pilot.Assemble245707
