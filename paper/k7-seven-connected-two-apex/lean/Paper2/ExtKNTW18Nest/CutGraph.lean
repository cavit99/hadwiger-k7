module

public import Paper2.ExtKNTW18Nest.EarExpansion
import GraphMinor.GM09.Lawns

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {G : Graph V E}

/-- Restrict a drawing's graph to points of a closed disc, including
whole edges that run along its boundary. -/
def graphInDisc (Γ : GraphDrawing G EuclideanPlane) (D : Set EuclideanPlane) : Graph V E :=
  (G.induce {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ D}).restrict
    {e | graphDrawingEdgeSet Γ e ⊆ D}

theorem graphInDisc_le (Γ : GraphDrawing G EuclideanPlane) (D : Set EuclideanPlane) :
    graphInDisc Γ D ≤ G := restrict_le.trans (induce_le fun _ h => h.1)

theorem vertexSet_graphInDisc (Γ : GraphDrawing G EuclideanPlane) (D : Set EuclideanPlane) :
    V(graphInDisc Γ D) = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ D} := rfl

theorem edgeSet_graphInDisc (Γ : GraphDrawing G EuclideanPlane) {D : Set EuclideanPlane}
    (hD : IsClosed D) : E(graphInDisc Γ D) = {e ∈ E(G) | graphDrawingEdgeSet Γ e ⊆ D} := by
  apply subset_antisymm (fun e he => ⟨(graphInDisc_le Γ D).edgeSet_mono he, he.2⟩)
  rintro e ⟨he, heD⟩
  obtain ⟨u, v, hl⟩ := G.exists_isLink_of_mem_edgeSet he
  have hcl := closure_minimal heD hD
  exact (show (graphInDisc Γ D).IsLink e u v from ⟨heD, hl,
    ⟨hl.left_mem, (graphDrawingVertexSet_subset_closure_edge Γ hl).trans hcl⟩,
    ⟨hl.right_mem, (graphDrawingVertexSet_subset_closure_edge Γ hl.symm).trans hcl⟩⟩).edge_mem

private theorem edge_inside_or_off (Γ : GraphDrawing G EuclideanPlane) {D : Set EuclideanPlane}
    (hD : IsClosedDisc D) (hn : IsNormal Γ D) {e : E} (he : e ∈ E(G)) :
    graphDrawingEdgeSet Γ e ⊆ D ∨ graphDrawingEdgeSet Γ e ⊆ Dᶜ := by
  by_cases hmeet : (graphDrawingEdgeSet Γ e ∩ frontier D).Nonempty
  · exact Or.inl ((hn e he hmeet).trans (frontier_subset_iff_isClosed.mpr hD.isCompact.isClosed))
  · have hdis : Disjoint (graphDrawingEdgeSet Γ e) (discBd D) := by
      rw [← frontier_eq_discBd_plane hD, Set.disjoint_iff_inter_eq_empty]
      exact not_nonempty_iff_eq_empty.mp hmeet
    exact (subset_interior_or_compl hD (graphDrawingEdgeSet_mem Γ he).2.2.1.isConnected.isPreconnected
      hdis).imp (fun h => h.trans interior_subset) id

/-- The subdrawing of the graph assigned to a closed disc stays inside it. -/
theorem graphInDisc_drawing (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosed D) : graphDrawingSubgraphU Γ (graphInDisc Γ D) ⊆ D := by
  rintro p (h | h)
  · obtain ⟨v, hv, hp⟩ := mem_iUnion₂.mp h
    exact ((vertexSet_graphInDisc Γ D ▸ hv).2 hp)
  · obtain ⟨e, he, hp⟩ := mem_iUnion₂.mp h
    exact closure_minimal ((edgeSet_graphInDisc Γ hD ▸ he).2) hD hp

/-- With a normal frontier, vertex avoidance of the graph inside the
disc ensures avoidance of the whole disc by the subdrawing. -/
theorem disjoint_drawing_of_disjoint_inside_vertices (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (hn : IsNormal Γ D)
    {Q : Graph V E} (hQ : Q ≤ G) (havoid : Disjoint V(Q) V(graphInDisc Γ D)) :
    Disjoint D (graphDrawingSubgraphU Γ Q) := by
  have hV {v : V} (hv : v ∈ V(Q)) : vertexPt Γ v ∉ D := by
    intro h
    have hvG := hQ.vertexSet_mono hv
    exact Set.disjoint_left.mp havoid hv
      ⟨hvG, fun _ hz => (mem_vertexSet_iff Γ hvG).mp hz ▸ h⟩
  refine Set.disjoint_left.mpr fun z hzD hzQ => ?_
  rcases mem_subgraphU_cases Γ hQ hzQ with ⟨v, hv, rfl⟩ | ⟨e, he, hez, _⟩
  · exact hV hv hzD
  · rcases edge_inside_or_off Γ hD hn (hQ.edgeSet_mono he) with hin | hout
    · obtain ⟨u, v, huv⟩ := Q.exists_isLink_of_mem_edgeSet he
      have hmem := graphDrawingVertexSet_subset_closure_edge Γ (huv.mono hQ)
        ((mem_vertexSet_iff Γ (hQ.vertexSet_mono huv.left_mem)).mpr rfl)
      exact hV huv.left_mem (closure_minimal hin hD.isCompact.isClosed hmem)
    · exact hout hez hzD

/-- A normal boundary prevents a graph edge from being split between
the two parts of a pasted disc. -/
theorem graphInDisc_union (Γ : GraphDrawing G EuclideanPlane) {D L : Set EuclideanPlane}
    (hD : IsClosedDisc D) (hn : IsNormal Γ D) (hL : IsClosed L) :
    graphInDisc Γ (D ∪ L) = subgraphUnion G (graphInDisc Γ D) (graphInDisc Γ L) := by
  apply (Compatible.of_le_le (graphInDisc_le Γ _) (subgraphUnion_le (graphInDisc_le Γ _)
    (graphInDisc_le Γ _))).ext
  · rw [vertexSet_subgraphUnion, vertexSet_graphInDisc, vertexSet_graphInDisc, vertexSet_graphInDisc]
    refine Subset.antisymm ?_ (union_subset (fun _ h => ⟨h.1, h.2.trans subset_union_left⟩)
      (fun _ h => ⟨h.1, h.2.trans subset_union_right⟩))
    rintro v ⟨hv, h⟩
    rw [graphDrawingVertexSet_eq_singleton Γ hv, singleton_subset_iff] at h
    exact h.elim (fun hz => Or.inl ⟨hv, by simpa [graphDrawingVertexSet_eq_singleton Γ hv] using hz⟩)
      (fun hz => Or.inr ⟨hv, by simpa [graphDrawingVertexSet_eq_singleton Γ hv] using hz⟩)
  · have hcl := hD.isCompact.isClosed
    rw [edgeSet_subgraphUnion (graphInDisc_le Γ _) (graphInDisc_le Γ _),
      edgeSet_graphInDisc Γ (hcl.union hL), edgeSet_graphInDisc Γ hcl, edgeSet_graphInDisc Γ hL]
    refine Subset.antisymm ?_ (union_subset (fun _ h => ⟨h.1, h.2.trans subset_union_left⟩)
      (fun _ h => ⟨h.1, h.2.trans subset_union_right⟩))
    rintro e ⟨he, h⟩
    exact (edge_inside_or_off Γ hD hn he).elim (fun h' => Or.inl ⟨he, h'⟩)
      (fun h' => Or.inr ⟨he, fun z hz => (h hz).resolve_left (h' hz)⟩)

variable {S U : Society V E} {N : Neighborhood V E}

/-- The undrawn core and the drawn graph assigned to the inside of a cut. -/
def coreInDisc (S U : Society V E) (P : Presentation N) (D : Set EuclideanPlane) : Graph V E :=
  subgraphUnion S.G U.G (graphInDisc P.Γ D)

theorem coreInDisc_le (hcomp : S.IsComposition U N) (P : Presentation N) (D : Set EuclideanPlane) :
    coreInDisc S U P D ≤ S.G := subgraphUnion_le hcomp.1.1.1
    ((graphInDisc_le P.Γ D).trans hcomp.1.1.2.1)

/-- Shrinking the cut only removes vertices and edges from its core. -/
theorem coreInDisc_mono (hcomp : S.IsComposition U N) (P : Presentation N)
    {K D : Set EuclideanPlane} (hK : IsClosed K) (hD : IsClosed D) (hKD : K ⊆ D) :
    coreInDisc S U P K ≤ coreInDisc S U P D := by
  have hKN := graphInDisc_le P.Γ K
  have hDN := graphInDisc_le P.Γ D
  have hle : graphInDisc P.Γ K ≤ graphInDisc P.Γ D := by
    refine (Compatible.of_le_le hKN hDN).le_iff.mpr ⟨fun _ hv => ⟨hv.1, hv.2.trans hKD⟩, ?_⟩
    rw [edgeSet_graphInDisc P.Γ hK, edgeSet_graphInDisc P.Γ hD]
    exact fun _ he => ⟨he.1, he.2.trans hKD⟩
  have hU := hcomp.1.1.1
  have hKS := hKN.trans hcomp.1.1.2.1
  have hDS := hDN.trans hcomp.1.1.2.1
  exact (subgraphUnion_le_iff hU hKS (coreInDisc_le hcomp P D)).mpr
    ⟨le_subgraphUnion_left hU hDS, hle.trans (le_subgraphUnion_right hU hDS)⟩

theorem coreInDisc_union (hcomp : S.IsComposition U N) (P : Presentation N)
    {D L : Set EuclideanPlane} (hD : IsClosedDisc D) (hn : IsNormal P.Γ D) (hL : IsClosed L) :
    coreInDisc S U P (D ∪ L) = subgraphUnion S.G (coreInDisc S U P D) (graphInDisc P.Γ L) := by
  have hU := hcomp.1.1.1
  have hD₁ := graphInDisc_le P.Γ D
  have hL₁ := graphInDisc_le P.Γ L
  have hDN := hD₁.trans hcomp.1.1.2.1
  have hLN := hL₁.trans hcomp.1.1.2.1
  apply (Compatible.of_le_le (coreInDisc_le hcomp P _) (subgraphUnion_le (coreInDisc_le hcomp P _) hLN)).ext
  · simp only [coreInDisc, graphInDisc_union P.Γ hD hn hL, vertexSet_subgraphUnion, union_assoc]
  · rw [coreInDisc, graphInDisc_union P.Γ hD hn hL,
      edgeSet_subgraphUnion hU ((subgraphUnion_le hD₁ hL₁).trans hcomp.1.1.2.1),
      edgeSet_subgraphUnion hD₁ hL₁, edgeSet_subgraphUnion (coreInDisc_le hcomp P D) hLN,
      coreInDisc, edgeSet_subgraphUnion hU hDN, union_assoc]

/-- A vertex common to the core and an added band is drawn in their
intersection, even when it belongs to the undrawn core. -/
theorem vertex_of_band_intersection (hcomp : S.IsComposition U N) (P : Presentation N)
    (hinner : IsClosedDisc P.Δ₀) {D L : Set EuclideanPlane} (h₀ : P.Δ₀ ⊆ D) :
    V(coreInDisc S U P D) ∩ V(graphInDisc P.Γ L) ⊆
      {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ D ∩ L} := by
  rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc, vertexSet_graphInDisc]
  rintro v ⟨hvU | hvD, hvL, hL⟩
  · have hbar : v ∈ N.Ω₀.bar := hcomp.2.2.1.symm ▸ hcomp.2.2.2.symm ▸ ⟨hvU, hvL⟩
    have hd := (P.mem_bd_Δ₀_iff v hvL).mpr hbar |>.trans
      ((subBd_subset_of_isClosed hinner.isCompact.isClosed).trans h₀)
    exact ⟨hvL, subset_inter hd hL⟩
  · exact ⟨hvL, subset_inter hvD.2 hL⟩

/-- A splice on a single exterior ear updates the decomposition of the
actual graph inside the new normal disc. Gaps in the new bank cost at
most two vertices, while all other gaps inherit their previous budget. -/
theorem splice_at_exterior_ear (hcomp : S.IsComposition U N) (P : Presentation N)
    (hinner : IsClosedDisc P.Δ₀) {D L A : Set EuclideanPlane} (h₀ : P.Δ₀ ⊆ D)
    (hD : IsClosedDisc D) (hL : IsClosedDisc L) (hnD : IsNormal P.Γ D) (hnL : IsNormal P.Γ L)
    {x y : EuclideanPlane} (hA : IsLineWithEnds A x y) (hne : x ≠ y) (hDL : D ∩ L = A)
    (hAD : A ⊆ frontier D) (hAL : A ⊆ frontier L) (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    {p q : ℕ} (hp : 0 < p) (tail : ℕ) (t : Fin (p + tail + 1) → V) (w : Fin (q + tail + 1) → V)
    (hold : range (t ∘ bankIndex tail) = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ A})
    (ht : range t ⊆ V(coreInDisc S U P D))
    (hw : ∀ i : Fin (q + 1), w (bankIndex tail i) ∈ V(graphInDisc P.Γ L))
    (hout : ∀ (i : Fin (p + tail + 1)) (j : Fin (q + tail + 1)),
      p ≤ i.val → j.val = q + (i.val - p) → t i = w j)
    (a : BoundaryArcs V (p + tail)) (ha : a.CoversEdges (coreInDisc S U P D))
    (hat : ∀ i, i ∈ a.slots (t i)) (b : Fin (q + 1) → Fin (p + 1))
    (hb : Monotone b) (hbLast : b (Fin.last q) = Fin.last p)
    (c : BoundaryArcs V q) (hc : c.CoversEdges (graphInDisc P.Γ L))
    (hcr : ∀ i : Fin (q + 1), i ∈ c.slots (w (bankIndex tail i)))
    (hcs : ∀ (j : Fin (p + 1)) (i : Fin (q + 1)), j ≤ b i →
      (∀ k < i, b k ≤ j) → i ∈ c.slots (t (bankIndex tail j)))
    (hload : ∀ i, (c.traversers V(graphInDisc P.Γ L) i).ncard ≤ 2)
    (hzero : c.traversers V(graphInDisc P.Γ L) (Fin.last q) = ∅) :
    IsClosedDisc (D ∪ L) ∧ IsNormal P.Γ (D ∪ L) ∧
      ∃ (g : Fin (q + tail + 1) → Fin (p + tail + 1)) (d : BoundaryArcs V (q + tail)),
      d.CoversEdges (coreInDisc S U P (D ∪ L)) ∧ (∀ i, i ∈ d.slots (w i)) ∧
      (∀ i, i.val < q → (g i).val < p ∧
        (d.traversers V(coreInDisc S U P (D ∪ L)) i).ncard ≤
          (a.traversers V(coreInDisc S U P D) (g i)).ncard + 2) ∧
      ∀ i, q ≤ i.val → (g i).val = p + (i.val - q) ∧
        (d.traversers V(coreInDisc S U P (D ∪ L)) i).ncard ≤
          (a.traversers V(coreInDisc S U P D) (g i)).ncard := by
  obtain ⟨hUL, _, hnUL⟩ := union_normal_discs_along_bank P.Γ hD hL hA hne hDL hAD hAL hfeet hnD hnL
  have hD₀ := coreInDisc_le hcomp P D
  have hL₀ := (graphInDisc_le P.Γ L).trans hcomp.1.1.2.1
  have hW := coreInDisc_le hcomp P (D ∪ L)
  have hG := coreInDisc_union hcomp P hD hnD hL.isCompact.isClosed
  have hdW := hG.symm ▸ le_subgraphUnion_left hD₀ hL₀
  have hlW := hG.symm ▸ le_subgraphUnion_right hD₀ hL₀
  have hWW : subgraphUnion (coreInDisc S U P (D ∪ L)) (coreInDisc S U P D) (graphInDisc P.Γ L) =
      coreInDisc S U P (D ∪ L) := by
    apply (Compatible.of_le_le ((subgraphUnion_le hdW hlW).trans hW) hW).ext
    · rw [vertexSet_subgraphUnion, hG, vertexSet_subgraphUnion]
    · rw [edgeSet_subgraphUnion hdW hlW, hG, edgeSet_subgraphUnion hD₀ hL₀]
  have hinterface := vertex_of_band_intersection hcomp P hinner (L := L) h₀
  rw [hDL, ← hold] at hinterface
  exact ⟨hUL, hnUL, splice_ordered_band hp tail hdW hlW hWW t w hout
    ht hw hinterface a ha hat b hb hbLast c hc hcr hcs hload hzero
    (S.finite_V.subset (coreInDisc_le hcomp P _).vertexSet_mono)⟩

/-- Read a completed gap assignment in the fixed drawing as a bounded
nested planar truncation, assigning all boundary edges to the inside. -/
theorem restore_from_gap_assignment (hcomp : S.IsComposition U N) (P : Presentation N)
    (hinner : IsClosedDisc P.Δ₀) {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    (h₀ : P.Δ₀ ⊆ D) (houter : D ⊆ P.Δ) (hn : IsNormal P.Γ D)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd D} (hφ : IsClockwiseDiscHomeo D φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd D) φ)
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest P C)
    (hCD : ∀ j, graphDrawingSubgraphU P.Γ (C j) ⊆ D)
    {n d : ℕ} {t : Fin (n + 1) → V} (ht : Function.Injective t) (hrange : range t = Ω.bar)
    (hclock : Ω.IsClockwiseSeq (List.ofFn t)) (a : BoundaryArcs V n)
    (ha : a.CoversEdges (coreInDisc S U P D)) (hroot : ∀ i, i ∈ a.slots (t i))
    (hgap : ∀ i, (a.traversers V(coreInDisc S U P D) i).ncard ≤ d) :
    ∃ W O, IsPlanarTruncation S W O ∧ IsNestedSociety W s ∧
      W.HasLinearDecompositionOfDepthLE (2 * d) := by
  have hU := hcomp.1.1.1
  have hN := (graphInDisc_le P.Γ D).trans hcomp.1.1.2.1
  obtain ⟨W, O, htr, hnest, _, _, hdepth⟩ := bounded_nested_truncation_of_normal_disc
    hcomp P hinner hD h₀ houter hn hφ hΩ hag hC hCD (coreInDisc_le hcomp P D)
    (by rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc])
    (by rw [coreInDisc, edgeSet_subgraphUnion hU hN, edgeSet_graphInDisc P.Γ hD.isCompact.isClosed])
    ht hrange hclock a ha hroot hgap
  exact ⟨W, O, htr, hnest, hdepth⟩

end Paper2.ExtKNTW18Nest
