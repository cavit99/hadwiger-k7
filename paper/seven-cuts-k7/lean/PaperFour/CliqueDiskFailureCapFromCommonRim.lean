import PaperFour.FourCliqueCommonNeighbourCap
import PaperFour.CliqueDiskThreeTerminalEulerTransfer
import PaperFour.OuterIncidences
import PaperFour.ManyFailures
import PaperFour.EulerFailure
import PaperFour.SideDegrees

namespace PaperFour.CliqueDiskFailureCapFromCommonRim
open C21 C21.Graph Finset
open scoped Classical
private theorem disk_mem_neighbours (G : Graph) (u v : Fin G.n) :
    v ∈ G.neighbours u ↔ G.graph.Adj u v := by
  classical
  first
  | simpa [C21.Graph.neighbours, SimpleGraph.adj_comm]
  | simpa [C21.Graph.neighbours, C21.Graph.graph, SimpleGraph.adj_comm]
  | exact?

private theorem disk_deg_eq_card (G : Graph) (v : Fin G.n) :
    G.deg v = (G.neighbours v).card := by
  classical
  first
  | rfl
  | simpa [C21.Graph.deg, C21.Graph.neighbours, SimpleGraph.degree]
  | exact?

private theorem disk_mem_boundary (G : Graph) (E : Finset (Fin G.n)) (v : Fin G.n) :
    v ∈ G.boundary E ↔ v ∉ E ∧ ∃ u ∈ E, G.graph.Adj u v := by
  classical
  first
  | simpa [C21.Graph.boundary, disk_mem_neighbours, SimpleGraph.adj_comm,
      Finset.Nonempty, and_comm, and_left_comm, and_assoc]
  | exact?
  | (simp [C21.Graph.boundary, Finset.mem_biUnion, Finset.Nonempty,
        Finset.disjoint_left, disk_mem_neighbours, SimpleGraph.adj_comm] <;>
      try push_neg <;> aesop)
  | (simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        Finset.Nonempty, Finset.disjoint_left] <;>
      try push_neg <;> aesop)

private theorem disk_degree_loss (G : Graph) (E W C : Finset (Fin G.n))
    (hboundary : G.boundary E = W ∪ C) (v : Fin G.n) (hv : v ∈ E) :
    G.deg v ≤ ((E ∪ C) ∩ G.neighbours v).card + (W ∩ G.neighbours v).card := by
  classical
  have hsub : G.neighbours v ⊆
      ((E ∪ C) ∩ G.neighbours v) ∪ (W ∩ G.neighbours v) := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hxE), hx⟩))
    · have hxB : x ∈ G.boundary E :=
        (disk_mem_boundary G E x).mpr ⟨hxE, v, hv, (disk_mem_neighbours G v x).mp hx⟩
      rw [hboundary] at hxB
      rcases Finset.mem_union.mp hxB with hxW | hxC
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxW, hx⟩))
      · exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hxC), hx⟩))
  rw [disk_deg_eq_card G v]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem clique_disk_failure_cap_from_common_rim : ∀ (G : Graph) (E W F L : Finset (Fin G.n)) (a b c : Fin G.n) (P : SimpleGraph (Fin G.n)) (f : ℕ), KConnected 7 G → ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph → [a,b,c].Nodup → let C : Finset (Fin G.n) := {a,b,c}; G.boundary E = W ∪ C → W.card = 4 → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) → F ⊆ W → L ⊆ E → (∀ t ∈ C, 2 ≤ (E ∩ G.neighbours t).card) → (∀ v ∈ E, ∀ x ∈ F, G.graph.Adj v x → v ∈ L) → (∀ x y, P.Adj x y → x ∈ E ∪ C ∧ y ∈ E ∪ C) → (∀ x ∈ E, ∀ y ∈ E ∪ C, P.Adj x y ↔ G.graph.Adj x y) → ¬ P.Adj a b → P.Adj a c → P.Adj b c → P.edgeFinset.card + 2 = E.card + 3 + f → 3 * f + L.card ≤ 2 * P.edgeFinset.card → F.card ≤ 2 := by
  classical
  intro G E W F L a b c P f hK hminor hnodup C hboundary hW hclique hFW hLE
    houter hcoverage hsupport hagree hnab hac hbc heuler hface
  let I := E \ L
  let p (v : Fin G.n) := ((E ∪ C) ∩ G.neighbours v).card
  let k := C.sum (fun t => (E ∩ G.neighbours t).card)
  have hC : C.card = 3 := by
    have hab' : a ≠ b := by
      intro h
      simpa [h] using hnodup
    have hac' : a ≠ c := by
      intro h
      simpa [h] using hnodup
    have hbc' : b ≠ c := by
      intro h
      simpa [h] using hnodup
    have ha : a ∉ ({b, c} : Finset (Fin G.n)) := by simp [hab', hac']
    have hb : b ∉ ({c} : Finset (Fin G.n)) := by simp [hbc']
    change (insert a (insert b ({c} : Finset (Fin G.n)))).card = 3
    simp only [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_singleton]
  have hEC : Disjoint E C := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvE hvC
    have hvB : v ∈ G.boundary E := by
      rw [hboundary]
      exact Finset.mem_union.mpr (Or.inr hvC)
    exact ((disk_mem_boundary G E v).mp hvB).1 hvE
  have hloss (v : Fin G.n) (hv : v ∈ E) :
      G.deg v ≤ p v + (W ∩ G.neighbours v).card :=
    disk_degree_loss G E W C hboundary v hv
  have hk : 6 ≤ k :=
    PaperFour.OuterIncidences.outer_incidences G E C hC houter
  have htransfer : 6 + I.sum p + L.sum p + k ≤ 6 * I.card + 4 * L.card + 8 :=
    PaperFour.CliqueDiskThreeTerminalEulerTransfer.clique_disk_three_terminal_euler_transfer
      G P E L a b c f hnodup hEC hLE hsupport hagree hnab hac hbc heuler hface
  have hpL : ∀ v ∈ L, 3 ≤ p v := by
    intro v hv
    have hdeg := PaperFour.SideDegrees.deg_ge_seven G hK v
    have hl := hloss v (hLE hv)
    have hwv : (W ∩ G.neighbours v).card ≤ W.card :=
      Finset.card_le_card (fun _ hx => (Finset.mem_inter.mp hx).1)
    omega
  have hcap : (L.filter (fun v => p v = 3)).card ≤ 2 := by
    refine
      PaperFour.FourCliqueCommonNeighbourCap.four_clique_common_neighbour_cap
        G W (L.filter (fun v => p v = 3)) hK hminor hW hclique ?_
    intro v hv w hw
    obtain ⟨hvL, hpv⟩ := Finset.mem_filter.mp hv
    have hdeg := PaperFour.SideDegrees.deg_ge_seven G hK v
    have hl := hloss v (hLE hvL)
    have hcard : W.card ≤ (W ∩ G.neighbours v).card := by omega
    have heq : W ∩ G.neighbours v = W :=
      Finset.eq_of_subset_of_card_le (fun _ hx => (Finset.mem_inter.mp hx).1) hcard
    have hmem : w ∈ W ∩ G.neighbours v := by simpa only [heq] using hw
    exact (disk_mem_neighbours G v w).mp (Finset.mem_inter.mp hmem).2
  by_contra hF
  have hFbig : 3 ≤ F.card := by omega
  have hpI : ∀ v ∈ I, 6 ≤ p v := by
    refine PaperFour.ManyFailures.many_failures G W I F p hW hFW hFbig ?_ ?_ ?_
    · intro v _
      exact PaperFour.SideDegrees.deg_ge_seven G hK v
    · intro v hv
      exact hloss v (Finset.mem_sdiff.mp hv).1
    · intro v hv x hx hadj
      have hv' : v ∈ E ∧ v ∉ L := Finset.mem_sdiff.mp hv
      exact hv'.2 (hcoverage v hv'.1 x hx hadj)
  exact PaperFour.EulerFailure.euler_failure G.n I L p k hk htransfer hpL hcap hpI

end PaperFour.CliqueDiskFailureCapFromCommonRim

#print axioms PaperFour.CliqueDiskFailureCapFromCommonRim.clique_disk_failure_cap_from_common_rim
