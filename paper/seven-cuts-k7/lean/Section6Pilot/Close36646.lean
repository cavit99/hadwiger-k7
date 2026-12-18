import Section6Pilot.Assemble36646
import Section6Pilot.RevIndex
import PaperFour.PaletteCriticalSixBound
namespace Section6Pilot.Assemble36646
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask36646 Attach36646
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 36646 i j = true) : False := by
  have agree : Realizes G t 36646 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 36646 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let rest : Nat → Prop := fun _ => False
  let v := val t A B rest
  have l (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (i+1) ↔ both t A U W :=
    (Membership.left i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have r (i : Nat) (hi : i < ps.length) (w : Word) (hw : ws[i]? = some w)
      (U W : Finset V) (ok : matchesPair w U W) : v (ps.length+i+1) ↔ both t B U W :=
    (Membership.right i hi).trans (RevIndex.lookup (ws := ws) hi w hw U W ok)
  have c31023 : v 5 → ¬ v 71 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((l 70 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36646 2 j = true) j hj)
  have c31026 : v 128 → ¬ v 194 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {4,5,6} {0,1,3} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 4 (by decide) [0, 0, 1, 0, 2, 2, 2] rfl {4,5,6} {0,1,3} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,3} : Finset V).erase 0 = {1,3} by decide] at mem
      exact deny ((r 70 (by decide) [0, 1, 2, 1, 3, 3, 3] rfl {4,5,6} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,3} : Finset V), Census.bit 36646 2 j = true) j hj)
  have c31311 : v 15 → ¬ v 97 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.sep h.cut h.ha h.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((l 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
      exact deny ((l 96 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36646 2 j = true) j hj)
  have c31314 : v 138 → ¬ v 220 → False := by
    intro p deny
    rcases RevIndex.split agree crit conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb alpha
      {3,5,6} {0,1,4} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) ((r 14 (by decide) [0, 0, 1, 2, 0, 2, 2] rfl {3,5,6} {0,1,4} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,edge,hand⟩
    · have mem := all 0 (by decide)
      rw [show ({0,1,4} : Finset V).erase 0 = {1,4} by decide] at mem
      exact deny ((r 96 (by decide) [0, 1, 2, 3, 1, 3, 3] rfl {3,5,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
    · exact edge ((by decide +kernel : ∀ j ∈ ({0,1,4} : Finset V), Census.bit 36646 2 j = true) j hj)
  exact R36646.unsat v (inputs lit h ha hb rest ⟨c31023,c31026,c31311,c31314⟩)
#print axioms exclude
end Section6Pilot.Assemble36646
