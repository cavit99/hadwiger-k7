module

public import Paper2.ExtNT2016.RungBags
public import Paper2.ExtNT2016.FaceBoundaries

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

private def inducedBranches (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) : LadderVertex ↪ U :=
  ⟨fun v => ⟨S.vertex v, h (branch_mem_carrier S v)⟩,
    fun _ _ he => S.vertex.injective (congrArg Subtype.val he)⟩

private def inducedSegment (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (e : LadderEdge) :
    (G.induce U).Walk (inducedBranches S h e.start) (inducedBranches S h e.finish) :=
  (S.path e).induce U (fun _ hx => h (segment_subset S e hx))

private theorem map_inducedSegment (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (e : LadderEdge) :
    (inducedSegment S h e).map (Embedding.induce U).toHom = S.path e :=
  Walk.map_induce _ _

private theorem inducedSegment_support (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (e : LadderEdge) :
    (inducedSegment S h e).support.map Subtype.val = (S.path e).support := by
  have he := congrArg Walk.support (map_inducedSegment S h e)
  rw [Walk.support_map] at he
  exact he

/-- Restrict a ladder and its specified replacement paths to an
induced subgraph containing the whole ladder. -/
@[no_expose] def restrictLadder (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) : LadderSubdivision (G.induce U) where
  vertex := inducedBranches S h
  path := inducedSegment S h
  isPath e := Walk.IsPath.of_map (map_inducedSegment S h e ▸ S.isPath e)
  avoidsBranches := by
    intro e x hx hs ht
    rintro ⟨v, rfl⟩
    have hx' : S.vertex v ∈ (S.path e).support :=
      inducedSegment_support S h e ▸ List.mem_map.mpr ⟨_, hx, rfl⟩
    exact S.avoidsBranches e _ hx' (fun he => hs (Subtype.ext he))
      (fun he => ht (Subtype.ext he)) (mem_range_self v)
  privateInteriors := by
    intro e f hef x hx he₀ he₁ hy hf₀ hf₁
    have hx' : x.val ∈ (S.path e).support :=
      inducedSegment_support S h e ▸ List.mem_map.mpr ⟨_, hx, rfl⟩
    have hy' : x.val ∈ (S.path f).support :=
      inducedSegment_support S h f ▸ List.mem_map.mpr ⟨_, hy, rfl⟩
    exact S.privateInteriors hef _ hx' (fun h => he₀ (Subtype.ext h)) (fun h => he₁ (Subtype.ext h))
      hy' (fun h => hf₀ (Subtype.ext h)) (fun h => hf₁ (Subtype.ext h))

theorem restrictLadder_vertex (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (v : LadderVertex) :
    ((restrictLadder S h).vertex v).val = S.vertex v := by
  change (inducedBranches S h v).val = S.vertex v
  rfl

theorem restrictLadder_mem_support (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (e : LadderEdge) (x : U) :
    x ∈ ((restrictLadder S h).path e).support ↔ x.val ∈ (S.path e).support := by
  change x ∈ (inducedSegment S h e).support ↔ x.val ∈ (S.path e).support
  rw [← inducedSegment_support S h e, List.mem_map]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, he⟩ => (Subtype.ext he : y = x) ▸ hy⟩

theorem restrictLadder_directedPath_data (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (d : DirectedSegment) :
    (directedPath (restrictLadder S h) d).length = (directedPath S d).length ∧
    ∀ j, ((directedPath (restrictLadder S h) d).getVert j).val = (directedPath S d).getVert j := by
  obtain ⟨e, r⟩ := d
  have hl := congrArg Walk.length (map_inducedSegment S h e)
  rw [Walk.length_map] at hl
  have hv (j : ℕ) : ((inducedSegment S h e).getVert j).val = (S.path e).getVert j := by
    have h' := congrArg (fun P : G.Walk (S.vertex e.start) (S.vertex e.finish) => P.getVert j)
      (map_inducedSegment S h e)
    exact ((inducedSegment S h e).getVert_map (Embedding.induce U).toHom j).symm.trans h'
  cases r
  · exact ⟨hl, hv⟩
  · refine ⟨?_, fun j => ?_⟩
    · change (inducedSegment S h e).reverse.length = (S.path e).reverse.length
      exact (inducedSegment S h e).length_reverse.trans (hl.trans (S.path e).length_reverse.symm)
    · change ((inducedSegment S h e).reverse.getVert j).val = (S.path e).reverse.getVert j
      rw [Walk.getVert_reverse, Walk.getVert_reverse, hl]
      exact hv _

theorem restrictLadder_mem_carrier (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (x : U) :
    x ∈ (restrictLadder S h).carrier.verts ↔ x.val ∈ S.carrier.verts := by
  simp only [LadderSubdivision.carrier, Subgraph.verts_iSup, Set.mem_iUnion,
    Walk.mem_verts_toSubgraph, restrictLadder_mem_support]

theorem restrictLadder_adj_carrier (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (x y : U) :
    (restrictLadder S h).carrier.Adj x y ↔ S.carrier.Adj x.val y.val := by
  simp only [LadderSubdivision.carrier, Subgraph.iSup_adj]
  apply exists_congr
  intro e
  change (inducedSegment S h e).toSubgraph.Adj x y ↔ _
  have hmap : (inducedSegment S h e).toSubgraph.map (Embedding.induce U).toHom =
      (S.path e).toSubgraph := by
    calc
      _ = ((inducedSegment S h e).map (Embedding.induce U).toHom).toSubgraph :=
        (Walk.toSubgraph_map _ _).symm
      _ = _ := congrArg Walk.toSubgraph (map_inducedSegment S h e)
  rw [← hmap]
  exact ⟨fun ha => ⟨x, y, ha, rfl, rfl⟩, fun ⟨a, b, ha, hax, hby⟩ =>
    (Subtype.ext hax : a = x) ▸ (Subtype.ext hby : b = y) ▸ ha⟩

theorem restrictLadder_boundaryList (S : LadderSubdivision G) {U : Set V}
    (h : S.carrier.verts ⊆ U) (F : LadderFace) :
    ((F.boundaryList (restrictLadder S h)).map Subtype.val) = F.boundaryList S := by
  rw [F.boundaryList_eq, F.boundaryList_eq, List.map_flatMap]
  apply congrArg (fun f => F.steps.flatMap f)
  funext d
  simp only [stepPrefix, Walk.support_dropLast (directedPath_nonnil _ d),
    List.map_dropLast]
  apply congrArg List.dropLast
  obtain ⟨e, b⟩ := d
  cases b
  · change (inducedSegment S h e).support.map Subtype.val = (S.path e).support
    exact inducedSegment_support S h e
  · change (inducedSegment S h e).reverse.support.map Subtype.val = (S.path e).reverse.support
    rw [Walk.support_reverse, Walk.support_reverse, List.map_reverse, inducedSegment_support]

/-- A full cast keeps its underlying ladder in the graph with both hubs
deleted. -/
@[no_expose] def ladderOffHubs (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (M : FeasibleMould S hubs) : LadderSubdivision (delete G (range hubs)) :=
  restrictLadder S (fun _ hx hy => Set.disjoint_left.1 M.outside hy hx)

theorem ladderOffHubs_eq_restrict (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (M : FeasibleMould S hubs) (h : S.carrier.verts ⊆ (range hubs)ᶜ) :
    ladderOffHubs S hubs M = restrictLadder S h := by
  unfold ladderOffHubs
  rfl

end Paper2.ExtNT2016
