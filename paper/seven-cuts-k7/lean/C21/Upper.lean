import C21.EdgeContraction
import C21.SmallOrder

namespace C21
namespace Graph

def Triangles (G : Graph) : Prop := ∀ v w, G.graph.Adj v w → 4 ≤ G.trianglesOn v w

def Bad (d : ℕ) (G : Graph) : Prop :=
  3 ≤ G.n ∧ G.Bilight ∧ 4*G.n ≤ G.edges+d ∧ ¬IsMinor k7minus G.graph

/-- Minimum order first, then minimum edge count at that order, as in the paper. -/
def MinBad (d : ℕ) (G : Graph) : Prop := Bad d G ∧ ∀ H : Graph, H.Smaller G → ¬Bad d H

theorem minBad_triangles {d : ℕ} {G : Graph} (minimal : MinBad d G) (six : KConnected 6 G) :
    G.Triangles := by
  intro x y edge
  by_contra low
  obtain ⟨H,order,minor,five,count⟩ := contractEdge edge six
  obtain ⟨_,_,dense,absent⟩ := minimal.1
  have hs := five.1
  exact minimal.2 H (.inl (by omega)) ⟨by omega,bilight_of_connected five (by decide),
    by omega,fun model => absent (model.trans minor)⟩

/-- At fixed order, deleting any one edge of a six-connected minimum
counterexample forces its density down past the threshold. -/
theorem minBad_exact {d : ℕ} {G : Graph} (minimal : MinBad d G) (six : KConnected 6 G) :
    4 * G.n = G.edges + d := by
  classical
  let v : Fin G.n := ⟨0,by have := six.1; omega⟩
  have lower : 6 ≤ G.graph.degree v := degree_of_connected six v
  obtain ⟨w,edge⟩ := (G.graph.degree_pos_iff_exists_adj v).mp (by omega)
  obtain ⟨H,order,count,minor,bilight⟩ := deleteEdgeBilight edge six
  obtain ⟨hn,_,dense,absent⟩ := minimal.1
  by_contra neq
  apply minimal.2 H (.inr ⟨order,by omega⟩)
  exact ⟨by omega,bilight,by omega,fun model => absent (model.trans minor)⟩

/-- The outstanding global separation deduction in the manuscript. All
subsequent steps, including the upper density bound, use the actual graph. -/
def StructureAt (d : ℕ) : Prop := ∀ G, MinBad d G → KConnected 6 G

/-- Manuscript Lemma 7.1, the six-connected degree-six bound. -/
def DegreeSixBound : Prop := ∀ G : Graph, 9 ≤ G.n → KConnected 6 G →
  ¬IsMinor k7minus G.graph → G.Triangles → (∃ v, G.deg v = 6) → G.edges+9 ≤ 4*G.n

/-- The final degree-seven branch in a six-connected graph. -/
def DegreeSevenBranch : Prop := ∀ G : Graph, 9 ≤ G.n → KConnected 6 G →
  G.Triangles → (∃ v, G.deg v = 7) → IsMinor k7minus G.graph

theorem degreeSixOrSeven (G : Graph) (minDegree : ∀ v, 6 ≤ G.deg v)
    (sparse : G.edges < 4*G.n) : (∃ v, G.deg v = 6) ∨ ∃ v, G.deg v = 7 := by
  classical
  by_contra no
  have low (v : Fin G.n) : 8 ≤ G.deg v := by
    have h := minDegree v
    have a : G.deg v ≠ 6 := fun e => no (.inl ⟨v,e⟩)
    have b : G.deg v ≠ 7 := fun e => no (.inr ⟨v,e⟩)
    omega
  have bound : (∑ _v : Fin G.n, 8) ≤ ∑ v : Fin G.n, G.deg v := Finset.sum_le_sum (fun v _ => low v)
  have hand : (∑ v : Fin G.n, G.deg v) = 2*G.edges := G.graph.sum_degrees_eq_twice_card_edges
  rw [hand] at bound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
  omega

/-- The minimum-counterexample argument works at every positive deficit at most eight
if the indicated structural and local degree statements hold there. -/
theorem extremal_of_structure {d : ℕ} (positive : 0 < d) (hd : d ≤ 8)
    (base : ∀ G, Bad d G → 9 ≤ G.n) (structural : StructureAt d)
    (six : DegreeSixBound) (seven : DegreeSevenBranch) : Extremal d := by
  classical
  intro G hn hb he
  by_contra absent
  let P (n : ℕ) := ∃ H : Graph, H.n = n ∧ Bad d H
  have witness : ∃ n, P n := ⟨G.n,G,rfl,hn,hb,he,absent⟩
  let Q (e : ℕ) := ∃ H : Graph, H.n = Nat.find witness ∧ H.edges = e ∧ Bad d H
  have edgeWitness : ∃ e, Q e := by
    obtain ⟨J,order,hbad⟩ := Nat.find_spec witness
    exact ⟨J.edges,J,order,rfl,hbad⟩
  obtain ⟨H,horder,hedges,hbad⟩ := Nat.find_spec edgeWitness
  have hmin : MinBad d H := ⟨hbad, by
    rintro J (smaller | ⟨order,less⟩) hj
    · have lower := Nat.find_min' witness (show P J.n from ⟨J,rfl,hj⟩)
      omega
    · have lower := Nat.find_min' edgeWitness (show Q J.edges from ⟨J,order.trans horder,rfl,hj⟩)
      omega⟩
  have order := base H hbad
  have conn := structural H hmin
  have exactCount := minBad_exact hmin conn
  have sparse : H.edges < 4 * H.n := by omega
  have mind := fun v => degree_of_connected conn v
  have tri := minBad_triangles hmin conn
  obtain ⟨_,_,dense,free⟩ := hbad
  rcases degreeSixOrSeven H mind sparse with hasSix | hasSeven
  · have upper := six H order conn free tri hasSix
    omega
  · exact free (seven H order conn tri hasSeven)

theorem sharp_and_colour_of_structure (dnr : DNR16) (structural : StructureAt 7)
    (six : DegreeSixBound) (seven : DegreeSevenBranch) : Extremal 7 ∧ ColourConclusion := by
  have base (G : Graph) (bad : Bad 7 G) : 9 ≤ G.n := by
    by_contra h
    exact bad.2.2.2 (SmallOrder.denseSmall G bad.1 (by omega) bad.2.2.1)
  have upper := extremal_of_structure (by decide : 0 < 7) (by decide : 7 ≤ 8)
    base structural six seven
  exact ⟨upper, colour_of_extremal (by decide : 2 ≤ 7) dnr upper⟩

end Graph
end C21
