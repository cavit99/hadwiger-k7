module

public import Paper2.HighTangle.PlaneSphereDrawing
public import Paper2.Parameters
public import GraphMinor.GM14.WhitneyFaces
import GraphMinor.GM14.SubDataSep
import GraphMinor.GM09.Section11a

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.HP25 GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM14
  GraphMinor.GM14.Whitney Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem simple_three_connected_of_simpleGraph [Finite V] (hc : IsKConnected 3 G) :
    IsSimpleThreeConnectedGraph (Graph.ofSimpleGraph G) := by
  let H := Graph.ofSimpleGraph G
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro e _ a h
    change e = s(a, a) ∧ e ∈ G.edgeSet at h
    exact G.irrefl (G.mem_edgeSet.1 (show s(a, a) ∈ G.edgeSet from h.1 ▸ h.2))
  · intro e _ f _ a b he hf
    exact he.1.trans hf.1.symm
  · change 4 ≤ (univ : Set V).ncard
    rw [ncard_univ]
    exact Nat.succ_le_of_lt hc.1
  · intro H₁ H₂ hs hlt
    obtain ⟨hl, hr, hu, he, _⟩ := hs
    by_contra! hn
    let A := H₁.vertexSet \ H₂.vertexSet
    let B := H₂.vertexSet \ H₁.vertexSet
    have surj (x : V) : x ∈ H₁.vertexSet ∪ H₂.vertexSet := hu.symm ▸ mem_univ _
    have hA : A.Nonempty := by
      obtain ⟨x, _, hx⟩ := Set.not_subset.1 (fun h => hn.2 ((hr.vertexSet_mono).antisymm h))
      exact ⟨x, (surj x).resolve_right hx, hx⟩
    have hB : B.Nonempty := by
      obtain ⟨x, _, hx⟩ := Set.not_subset.1 (fun h => hn.1 ((hl.vertexSet_mono).antisymm h))
      exact ⟨x, (surj x).resolve_left hx, hx⟩
    have hd : Disjoint A B := Set.disjoint_left.2 fun _ ha hb => ha.2 hb.1
    have hc' : (A ∪ B)ᶜ = H₁.vertexSet ∩ H₂.vertexSet := by
      ext x
      rcases surj x with hx | hx
      · by_cases hy : x ∈ H₂.vertexSet <;> simp [A, B, hx, hy]
      · by_cases hy : x ∈ H₁.vertexSet <;> simp [A, B, hx, hy]
    have noEdge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb e
      have hEdge : s(a, b) ∈ H₁.edgeSet ∪ H₂.edgeSet := he.symm ▸ G.mem_edgeSet.2 e
      rcases hEdge with h | h
      · have hlink : H₁.IsLink s(a, b) a b := hl.isLink_iff'.2 ⟨⟨rfl, e⟩, h⟩
        exact hb.2 hlink.right_mem
      · have hlink : H₂.IsLink s(a, b) a b := hr.isLink_iff'.2 ⟨⟨rfl, e⟩, h⟩
        exact ha.2 hlink.left_mem
    exact (not_le_of_gt hlt) (hc' ▸ hc.2 A B hA hB hd noEdge)

private theorem subdivision_of_self_of_three_connected [Finite V] (hc : IsKConnected 3 G) :
    IsSubdivisionOfSimpleThreeConnected (Graph.ofSimpleGraph G) := by
  let H := Graph.ofSimpleGraph G
  let P (e : Sym2 V) := singleEdgeSubgraph H e
  refine ⟨H, simple_three_connected_of_simpleGraph hc, subset_rfl, P, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨u, v, h⟩ := H.exists_isLink_of_mem_edgeSet he
    have hAdj : G.Adj u v := G.mem_edgeSet.1 (h.1 ▸ h.2)
    obtain ⟨_, w, hw, hwV, hwE⟩ := isGraphPathWithEnds_singleEdgeSubgraph hAdj.ne h
    refine ⟨u, v, h, ⟨singleEdgeSubgraph_le H e, w, hw, hwV, hwE⟩, ?_, ?_⟩
    · exact ⟨e, by rw [show (P e).edgeSet = {e} from edgeSet_singleEdgeSubgraph he]; exact mem_singleton _⟩
    · rw [inter_eq_left.2 (singleEdgeSubgraph_le H e).vertexSet_mono]
      exact vertexSet_singleEdgeSubgraph_eq_pair h
  · intro e he f hf hne
    refine ⟨?_, inter_subset_left.trans (singleEdgeSubgraph_le H e).vertexSet_mono⟩
    rw [show (P e).edgeSet = {e} from edgeSet_singleEdgeSubgraph he,
      show (P f).edgeSet = {f} from edgeSet_singleEdgeSubgraph hf]
    exact disjoint_singleton.2 hne
  · refine (subset_union_left).antisymm (union_subset subset_rfl ?_)
    rintro x hx
    obtain ⟨e, _, hx⟩ := mem_iUnion₂.1 hx
    exact (singleEdgeSubgraph_le H e).vertexSet_mono hx
  · ext e
    constructor
    · intro he
      exact mem_iUnion₂.2 ⟨e, he, by rw [show (P e).edgeSet = {e} from edgeSet_singleEdgeSubgraph he]; exact mem_singleton _⟩
    · intro he
      obtain ⟨a, _, he⟩ := mem_iUnion₂.1 he
      exact (singleEdgeSubgraph_le H a).edgeSet_mono he

/-- A plane drawing of a three-connected simple graph has a finite spherical
face system with circuit frontiers, in the compactification of that very
drawing. The original coordinates remain available at every vertex and edge. -/
theorem spherical_face_system_of_plane_embedding [Finite V] (d : PlaneEmbedding G univ)
    (hc : IsKConnected 3 G) :
    ∃ Γ : GraphDrawing (Graph.ofSimpleGraph G) (OnePoint EuclideanPlane),
      (∀ v : V, (SurfaceGraphDrawing.ofGraphDrawing Γ).vertexPoint v = sph (d.pt v)) ∧
      (∀ u v (e : G.Adj u v), closure ((SurfaceGraphDrawing.ofGraphDrawing Γ).edge
        ⟨s(u, v), e⟩).val = sph '' d.line u v) ∧
      ∃ P, IsFaceSys Γ.drawing Γ.drawing P := by
  obtain ⟨Γ, hv, he⟩ := sphere_drawing_of_plane_embedding d
  have hsub := isSubdivision_of_iso_het (subdivision_of_self_of_three_connected hc) Γ.iso
  obtain ⟨H, P, hdata⟩ := exists_subData hsub
  have hSphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  exact ⟨Γ, hv, he, exists_faces hSphere hdata⟩

end Paper2.HighTangle
