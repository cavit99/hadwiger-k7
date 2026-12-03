module

public import Paper2.ExtNT2016.BridgeRegions
public import Paper2.ExtNT2016.FaceBoundaries
public import Paper2.ExtNT2016.FaceSociety
public import GraphMinor.GM14.Defs

/-! Face allocations give a segregation into the ladder frame and
one patch per face. The face societies use the actual face order. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 OrdinaryPinwheel

variable {V : Type} [Finite V] {G : SimpleGraph V}

private instance : Finite LadderFace := by
  let f : LadderFace → Fin 2 ⊕ Fin 104
    | .rim s => .inl s
    | .cell i => .inr i
  apply Finite.of_injective f
  rintro (s | i) (t | j) h
  all_goals simp [f] at h
  all_goals exact congrArg _ h

omit [Finite V] in
private theorem graphOfSubgraph_link (T : G.Subgraph) (e : Sym2 V) (u v : V) :
    ((Graph.ofSimpleGraph T.spanningCoe).induce T.verts).IsLink e u v ↔
      e = s(u, v) ∧ T.Adj u v := by
  rw [Graph.induce_isLink, Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨⟨rfl, h⟩, _, _⟩
    exact ⟨rfl, T.spanningCoe.mem_edgeSet.mp h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨rfl, T.spanningCoe.mem_edgeSet.mpr h⟩, T.edge_vert h, T.edge_vert h.symm⟩

omit [Finite V] in
private theorem graphOfSubgraph_le (T : G.Subgraph) :
    (Graph.ofSimpleGraph T.spanningCoe).induce T.verts ≤ Graph.ofSimpleGraph G := by
  refine ⟨Set.subset_univ _, ?_⟩
  intro e u v h
  obtain ⟨rfl, ha⟩ := (graphOfSubgraph_link T e u v).mp h
  rw [Graph.ofSimpleGraph_isLink]
  exact ⟨rfl, G.mem_edgeSet.mpr (T.adj_sub ha)⟩

omit [Finite V] in
private theorem graphOfSubgraph_edges (T : G.Subgraph) :
    E((Graph.ofSimpleGraph T.spanningCoe).induce T.verts) = T.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · intro h
      obtain ⟨x, y, he⟩ := Graph.exists_isLink_of_mem_edgeSet h
      obtain ⟨he', ha⟩ := (graphOfSubgraph_link T _ x y).mp he
      exact he'.symm ▸ T.mem_edgeSet.mpr ha
    · intro h
      exact ((graphOfSubgraph_link T _ u v).mpr ⟨rfl, T.mem_edgeSet.mp h⟩).edge_mem

namespace FaceAllocation

variable {S : LadderSubdivision G} (A : FaceAllocation S) (F : LadderFace)

omit [Finite V] in
theorem boundaryList_ne_nil : F.boundaryList S ≠ [] := by
  have h := F.boundaryList_length S
  intro he
  simp [he] at h

end FaceAllocation

noncomputable def LadderFace.order (F : LadderFace) (S : LadderSubdivision G) : GM09.CyclicPerm V :=
  GM09.CyclicPerm.ofNodupList (F.boundaryList S) (F.boundaryList_nodup S)
    (FaceAllocation.boundaryList_ne_nil F)

namespace FaceAllocation

variable {S : LadderSubdivision G} (A : FaceAllocation S) (F : LadderFace)

noncomputable def patchSociety : GM09.Society V (Sym2 V) :=
  faceSociety (A.patch F).spanningCoe (A.patchVerts F) (F.boundaryList S)
    (F.boundaryList_nodup S) (boundaryList_ne_nil F)
    (fun x hx => A.boundary_subset_patch F ((F.mem_boundaryList S x).mp hx))

theorem patchSociety_order : (A.patchSociety F).Ω = F.order S := rfl

theorem patchSociety_bar : (A.patchSociety F).Ω.bar = F.boundary S := by
  ext x
  exact F.mem_boundaryList S x

theorem patchSociety_verts : V((A.patchSociety F).G) = A.patchVerts F := rfl

theorem patchSociety_edges : E((A.patchSociety F).G) = (A.patch F).edgeSet :=
  graphOfSubgraph_edges (A.patch F)

theorem patchSociety_le : (A.patchSociety F).G ≤ Graph.ofSimpleGraph G :=
  graphOfSubgraph_le (A.patch F)

/-- Every allocated patch of a four-connected host is rural or has a
cross, even when some edges on the carrier belong to other pieces. -/
theorem patchSociety_rural_or_cross (hG : IsKConnected 4 G) :
    (A.patchSociety F).IsRuralSociety ∨
      ∃ Q₁ Q₂ : Graph V (Sym2 V), (A.patchSociety F).IsCross Q₁ Q₂ := by
  apply faceSociety_rural_or_cross_of_preserved hG (F.boundaryList_nodup S)
    (boundaryList_ne_nil F) (F.boundaryList_length S)
    (fun x hx => A.boundary_subset_patch F ((F.mem_boundaryList S x).mp hx))
  intro u hu hnu v huv
  have h := A.patch_keeps_interior_edges F hu
    (fun h => hnu ((F.mem_boundaryList S u).mpr h)) huv
  exact ⟨(A.patch F).edge_vert h.symm, h⟩

end FaceAllocation

private noncomputable def frameList (S : LadderSubdivision G) : List V := by
  let : Fintype ↥S.carrier.verts := Fintype.ofFinite _
  exact S.carrier.verts.toFinset.toList

private theorem mem_frameList (S : LadderSubdivision G) (x : V) :
    x ∈ frameList S ↔ x ∈ S.carrier.verts := by
  simp [frameList]

/-- The frame is a separate society with all its vertices exposed.
The arbitrary order used here imposes no constraints on its drawing. -/
@[no_expose] noncomputable def ladderFrameSociety (S : LadderSubdivision G) : GM09.Society V (Sym2 V) :=
  faceSociety S.carrier.spanningCoe S.carrier.verts (frameList S)
    (by unfold frameList; exact Finset.nodup_toList _)
    (by
      intro h
      have hx := (mem_frameList S (S.vertex (0, 0))).mpr (branch_mem_carrier S (0, 0))
      rw [h] at hx
      exact List.not_mem_nil hx)
    (fun x => (mem_frameList S x).mp)

theorem ladderFrameSociety_bar (S : LadderSubdivision G) :
    (ladderFrameSociety S).Ω.bar = S.carrier.verts := by
  ext x
  exact mem_frameList S x

theorem ladderFrameSociety_verts (S : LadderSubdivision G) :
    V((ladderFrameSociety S).G) = S.carrier.verts := by
  unfold ladderFrameSociety faceSociety
  rfl

theorem ladderFrameSociety_edges (S : LadderSubdivision G) :
    E((ladderFrameSociety S).G) = S.carrier.edgeSet :=
  graphOfSubgraph_edges S.carrier

theorem ladderFrameSociety_le (S : LadderSubdivision G) :
    (ladderFrameSociety S).G ≤ Graph.ofSimpleGraph G :=
  graphOfSubgraph_le S.carrier

namespace FaceAllocation

variable {S : LadderSubdivision G} (A : FaceAllocation S)

@[no_expose] noncomputable def societies : Set (GM09.Society V (Sym2 V)) :=
  insert (ladderFrameSociety S) (range A.patchSociety)

theorem mem_societies_iff (Q : GM09.Society V (Sym2 V)) :
    Q ∈ A.societies ↔ Q = ladderFrameSociety S ∨ ∃ F, A.patchSociety F = Q := by
  simp only [societies, Set.mem_insert_iff, Set.mem_range]

theorem frame_mem_societies : ladderFrameSociety S ∈ A.societies :=
  Or.inl rfl

theorem patch_mem_societies (F : LadderFace) : A.patchSociety F ∈ A.societies :=
  Or.inr (mem_range_self F)

theorem societies_form_segregation : GM14.IsGraphSegregation (Graph.ofSimpleGraph G) A.societies := by
  have leG : ∀ Q ∈ A.societies, Q.G ≤ Graph.ofSimpleGraph G := by
    rintro Q (rfl | ⟨F, rfl⟩)
    · exact graphOfSubgraph_le S.carrier
    · exact A.patchSociety_le F
  refine ⟨(finite_range A.patchSociety).insert _, leG, ?_, ?_, ?_⟩
  · let K := Graph.ofSimpleGraph G
    have hle : ∀ J ∈ (fun Q : GM09.Society V (Sym2 V) => Q.G) '' A.societies, J ≤ K := by
      rintro _ ⟨Q, hQ, rfl⟩
      exact leG Q hQ
    have hUnion := subgraphSUnion_le hle
    apply (Compatible.of_le_le hUnion le_rfl).ext
    · refine subset_antisymm hUnion.vertexSet_mono (fun x _ => ?_)
      rw [vertexSet_subgraphSUnion, mem_iUnion₂]
      by_cases hx : x ∈ S.carrier.verts
      · exact ⟨(ladderFrameSociety S).G, ⟨ladderFrameSociety S, A.frame_mem_societies, rfl⟩, hx⟩
      · obtain ⟨F, hF⟩ := A.patch_verts_cover hx
        exact ⟨(A.patchSociety F).G, ⟨_, A.patch_mem_societies F, rfl⟩, hF⟩
    · refine subset_antisymm hUnion.edgeSet_mono (fun e he => ?_)
      rw [edgeSet_subgraphSUnion hle, mem_iUnion₂]
      obtain ⟨u, v, h⟩ := K.exists_isLink_of_mem_edgeSet he
      change (Graph.ofSimpleGraph G).IsLink e u v at h
      rw [Graph.ofSimpleGraph_isLink] at h
      obtain ⟨rfl, he'⟩ := h
      have huv := G.mem_edgeSet.mp he'
      by_cases hS : S.carrier.Adj u v
      · refine ⟨(ladderFrameSociety S).G, ⟨_, A.frame_mem_societies, rfl⟩, ?_⟩
        rw [ladderFrameSociety_edges]
        exact S.carrier.mem_edgeSet.mpr hS
      · obtain ⟨F, hF⟩ := A.patch_edges_cover huv hS
        refine ⟨(A.patchSociety F).G, ⟨_, A.patch_mem_societies F, rfl⟩, ?_⟩
        rw [A.patchSociety_edges]
        exact (A.patch F).mem_edgeSet.mpr hF
  · rintro _ (rfl | ⟨F, rfl⟩) _ (rfl | ⟨J, rfl⟩) hne
    · exact (hne rfl).elim
    · rw [ladderFrameSociety_bar, A.patchSociety_bar, ladderFrameSociety_verts,
        A.patchSociety_verts, inter_comm S.carrier.verts, A.patch_carrier_inter]
      exact subset_inter (J.boundary_subset S) (Subset.rfl)
    · rw [ladderFrameSociety_bar, A.patchSociety_bar, ladderFrameSociety_verts,
        A.patchSociety_verts, A.patch_carrier_inter]
      exact subset_inter (Subset.rfl) (F.boundary_subset S)
    · rw [A.patchSociety_verts, A.patchSociety_verts, A.patchSociety_bar, A.patchSociety_bar]
      exact A.patch_inter_subset (fun h => hne (congrArg A.patchSociety h))
  · rintro _ (rfl | ⟨F, rfl⟩) _ (rfl | ⟨J, rfl⟩) hne
    · exact (hne rfl).elim
    · rw [ladderFrameSociety_edges, A.patchSociety_edges]
      exact A.carrier_patch_edges_disjoint J
    · rw [ladderFrameSociety_edges, A.patchSociety_edges]
      exact (A.carrier_patch_edges_disjoint F).symm
    · rw [A.patchSociety_edges, A.patchSociety_edges]
      exact A.patch_edges_disjoint (fun h => hne (congrArg A.patchSociety h))

end FaceAllocation

end Paper2.ExtNT2016
