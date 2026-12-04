module

public import GraphMinor.GM11.CircuitRegions
public import GraphMinor.Surface.SphereDisc
import GraphMinor.GM11.Section6
import GraphMinor.Surface.Disc
import GraphMinor.Surface.DiscGrow

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface Set Topology

variable {S : Type} [TopologicalSpace S] [T2Space S]

/-- Connected structures attached in alternating order to a circle in a
sphere lie on opposite sides. Use the exterior structure to pick the disc
that contains the interior structure. -/
theorem enclosing_disc_of_alternating_paths (hS : IsClosedSurface S) (hSphere : IsSphere S)
    {F I O P Q : Set S} (hF : IsOArc F) (hI : IsPreconnected I) (hO : IsPreconnected O)
    (hIF : Disjoint I F) (hOF : Disjoint O F)
    (hP : IsCompact P) (hQ : IsCompact Q) (hPc : IsConnected P) (hQc : IsConnected Q)
    (hPI : P \ F ⊆ I) (hQO : Q \ F ⊆ O) (hPQ : Disjoint P Q)
    {a c b d : S} (ha : a ∈ P) (hc : c ∈ P) (hb : b ∈ Q) (hd : d ∈ Q)
    (hCross : PairsCrossOn F a c b d) :
    ∃ Δ : Set S, IsClosedDisc Δ ∧ frontier Δ = F ∧ I ⊆ interior Δ ∧ Disjoint Δ O := by
  obtain ⟨A, B, _, hA, hB, hAbd, hBbd, hUnion, hInter, _, _⟩ := sphere_disc S hSphere F hF
  have make (D E : Set S) (hD : IsClosedDisc D) (hE : IsClosedDisc E)
      (hDbd : discBd D = F) (hEbd : discBd E = F) (hUn : D ∪ E = univ)
      (hInt : D ∩ E = F) (hOE : O ⊆ E) :
      ∃ Δ : Set S, IsClosedDisc Δ ∧ frontier Δ = F ∧ I ⊆ interior Δ ∧ Disjoint Δ O := by
    have hDF : frontier D = F := (GM11.IsClosedDisc.frontier_eq_discBd hS hD).trans hDbd
    have hID : I ⊆ D := by
      rcases GM11.subset_or_disjoint_of_frontier hD.isClosed hI (hDF.symm ▸ hIF) with h | h
      · exact h
      · have hIE : I ⊆ E := by
          intro x hx
          exact (show x ∈ D ∪ E from hUn.symm ▸ mem_univ x).resolve_left
            (Set.disjoint_left.1 h hx)
        have hFE : F ⊆ E := hEbd ▸ Surface.discBd_subset E
        have hpE : P ⊆ E := by
          intro x hx
          by_cases hf : x ∈ F
          · exact hFE hf
          · exact hIE (hPI ⟨hx, hf⟩)
        have hqE : Q ⊆ E := by
          intro x hx
          by_cases hf : x ∈ F
          · exact hFE hf
          · exact hOE (hQO ⟨hx, hf⟩)
        exact ((Set.disjoint_iff_inter_eq_empty.1 hPQ ▸
          disc_crossing _ _ _ _ _ _ _ hE hpE hqE hP hQ hPc hQc ha hc hb hd
            (hEbd.symm ▸ hCross)).ne_empty rfl).elim
    refine ⟨D, hD, hDF, fun x hx => ?_, Set.disjoint_left.2 fun x hx hxo => ?_⟩
    · by_contra hn
      have hf : x ∈ F := hDF ▸ ⟨subset_closure (hID hx), hn⟩
      exact Set.disjoint_left.1 hIF hx hf
    · exact Set.disjoint_left.1 hOF hxo (hInt ▸ ⟨hx, hOE hxo⟩)
  have hAf : frontier A = F := (GM11.IsClosedDisc.frontier_eq_discBd hS hA).trans hAbd
  rcases GM11.subset_or_disjoint_of_frontier hA.isClosed hO (hAf.symm ▸ hOF) with h | h
  · exact make B A hB hA hBbd hAbd ((union_comm _ _).trans hUnion) ((inter_comm _ _).trans hInter) h
  · exact make A B hA hB hAbd hBbd hUnion hInter fun x hx =>
      (show x ∈ A ∪ B from hUnion.symm ▸ mem_univ x).resolve_left (Set.disjoint_left.1 h hx)

/-- The discs chosen on the sides opposite the common exterior structure
are pairwise disjoint when each boundary lies on every other exterior side. -/
theorem disjoint_discs_of_distinct_exteriors {ι : Type} (Δ F O : ι → Set S)
    (hΔ : ∀ i, IsClosedDisc (Δ i)) (hF : ∀ i, frontier (Δ i) = F i)
    (hne : ∀ i, (F i).Nonempty) (hO : ∀ i, Disjoint (Δ i) (O i))
    (hout : ∀ ⦃i j⦄, i ≠ j → F j ⊆ O i) : Pairwise fun i j => Disjoint (Δ i) (Δ j) := by
  intro i j hij
  have hf : Disjoint (Δ i) (frontier (Δ j)) := by
    rw [hF j]
    exact (hO i).mono_right (hout hij)
  rcases GM11.subset_or_disjoint_of_frontier (hΔ j).isClosed
    (hΔ i).isPathConnected.isConnected.isPreconnected hf with h | h
  · obtain ⟨x, hx⟩ := hne i
    have hxΔ : x ∈ Δ i := by
      rw [← hF i] at hx
      exact (hΔ i).isClosed.closure_eq ▸ hx.1
    exact (Set.disjoint_left.1 (hO j) (h hxΔ) (hout hij.symm hx)).elim
  · exact h

end Paper2.HighTangle
