module

public import Paper2.ExtNT2016.LadderFaces
public import Paper2.ExtNT2016.FullCast

/-! Component bridges and chords of a fixed ladder. A face allocation
assigns edges as well as vertices, so an edge on a shared boundary
cannot appear in two patches. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

abbrev LadderComponent (S : LadderSubdivision G) := ExteriorComponent G S.carrier.verts

def componentAttachments (S : LadderSubdivision G) (C : LadderComponent S) : Set V :=
  {x | x ∈ S.carrier.verts ∧ ∃ y ∈ componentVerts C, G.Adj x y}

def LadderChord (S : LadderSubdivision G) (u v : V) : Prop :=
  u ∈ S.carrier.verts ∧ v ∈ S.carrier.verts ∧ G.Adj u v ∧ ¬ S.carrier.Adj u v

theorem LadderChord.symm {S : LadderSubdivision G} {u v : V} (h : LadderChord S u v) :
    LadderChord S v u :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun ha => h.2.2.2 ha.symm⟩

/-- A jump is specified by its two noncofacial feet and the bridge
that joins them. A component bridge supplies a path through its core. -/
def LadderJump (S : LadderSubdivision G) : Prop :=
  ∃ u v, ¬ Cofacial S u v ∧
    (LadderChord S u v ∨ ∃ C : LadderComponent S,
      u ∈ componentAttachments S C ∧ v ∈ componentAttachments S C)

/-- An off-ladder path meets the carrier only at its two ends. A
one-edge path is a chord of the carrier. -/
structure OffLadderPath (S : LadderSubdivision G) (u v : V) where
  walk : G.Walk u v
  isPath : walk.IsPath
  start_mem : u ∈ S.carrier.verts
  end_mem : v ∈ S.carrier.verts
  nontrivial : ¬ walk.Nil
  internal_off : ∀ x ∈ walk.support, x ≠ u → x ≠ v → x ∉ S.carrier.verts
  chord_if_short : walk.length = 1 → ¬ S.carrier.Adj u v

theorem path_of_component_attachments (S : LadderSubdivision G) {C : LadderComponent S}
    {u v : V} (hu : u ∈ componentAttachments S C) (hv : v ∈ componentAttachments S C)
    (hne : u ≠ v) : Nonempty (OffLadderPath S u v) := by
  classical
  obtain ⟨huS, a, ha, hua⟩ := hu
  obtain ⟨hvS, b, hb, hvb⟩ := hv
  obtain ⟨q⟩ := (componentVerts_connected C).preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let f : G.induce (componentVerts C) →g G := (Embedding.induce _).toHom
  let r : G.Walk a b := q.toPath.val.map f
  have hr : r.IsPath := q.toPath.property.map Subtype.val_injective
  have r_off {x : V} (hx : x ∈ r.support) : x ∉ S.carrier.verts := by
    change x ∈ (q.toPath.val.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact componentVerts_outside C y.property
  let p := (r.cons hua).concat hvb.symm
  have hup : u ∉ r.support := fun hx => r_off hx huS
  have hvp : v ∉ (r.cons hua).support := by
    simp only [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hne.symm, fun hx => r_off hx hvS⟩
  have hlen : 1 < p.length := by
    dsimp [p]
    rw [Walk.length_concat]
    omega
  refine ⟨⟨p, (hr.cons hup).concat hvp _, huS, hvS,
    fun hnil => by have := hnil.length_eq_zero; omega, ?_, fun he => by omega⟩⟩
  intro x hx hxu hxv
  change x ∈ ((r.cons hua).concat hvb.symm).support at hx
  rw [Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_singleton, List.mem_cons] at hx
  exact r_off ((hx.resolve_right hxv).resolve_left hxu)

theorem exists_path_of_jump (S : LadderSubdivision G) (h : LadderJump S) :
    ∃ u v, ¬ Cofacial S u v ∧ Nonempty (OffLadderPath S u v) := by
  obtain ⟨u, v, hco, hc | ⟨C, hu, hv⟩⟩ := h
  · refine ⟨u, v, hco, ⟨⟨hc.2.2.1.toWalk, Walk.IsPath.of_adj _, hc.1, hc.2.1,
      ?_, ?_, fun _ => hc.2.2.2⟩⟩⟩
    · exact Walk.not_nil_cons
    · intro x hx hxu hxv
      change x ∈ [u, v] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact (hx.elim hxu hxv).elim
  · have hn : u ≠ v := by
      rintro rfl
      obtain ⟨F, hF⟩ := carrier_has_face S hu.1
      exact hco ⟨F, hF, hF⟩
    exact ⟨u, v, hco, path_of_component_attachments S hu hv hn⟩

structure FaceAllocation (S : LadderSubdivision G) where
  componentFace : LadderComponent S → LadderFace
  component_feet : ∀ C, componentAttachments S C ⊆ (componentFace C).boundary S
  chordFace : Sym2 V → LadderFace
  chord_feet : ∀ u v, LadderChord S u v →
    u ∈ (chordFace s(u, v)).boundary S ∧ v ∈ (chordFace s(u, v)).boundary S

/-- The bridge-attachment part of the fixed-ladder analysis. The
local-triad outcome is kept explicitly for rerouting. -/
theorem jump_or_triad_or_faceAllocation [Finite V] (S : LadderSubdivision G) :
    LadderJump S ∨ (∃ C : LadderComponent S, LocalTriadFeet S (componentAttachments S C)) ∨
      Nonempty (FaceAllocation S) := by
  classical
  by_cases hj : LadderJump S
  · exact Or.inl hj
  · right
    by_cases ht : ∃ C : LadderComponent S, LocalTriadFeet S (componentAttachments S C)
    · exact Or.inl ht
    · right
      have comp (C : LadderComponent S) : ∃ F : LadderFace,
          componentAttachments S C ⊆ F.boundary S := by
        apply (face_or_local_triad S (componentAttachments S C) (fun _ hx => hx.1) ?_).resolve_right
          (fun h => ht ⟨C, h⟩)
        intro x hx y hy
        by_contra hh
        exact hj ⟨x, y, hh, Or.inr ⟨C, hx, hy⟩⟩
      have chord (e : Sym2 V) : ∃ F : LadderFace, ∀ u v, e = s(u, v) →
          LadderChord S u v → u ∈ F.boundary S ∧ v ∈ F.boundary S := by
        induction e using Sym2.ind with
        | _ x y =>
          by_cases hxy : LadderChord S x y
          · have hc : Cofacial S x y := by
              by_contra h
              exact hj ⟨x, y, h, Or.inl hxy⟩
            obtain ⟨F, hx, hy⟩ := hc
            refine ⟨F, fun u v h _ => ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hx, hy⟩
            · exact ⟨hy, hx⟩
          · refine ⟨.rim 0, fun u v h hd => ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hxy hd).elim
            · exact (hxy hd.symm).elim
      choose f hf using comp
      choose g hg using chord
      exact ⟨⟨f, hf, g, fun u v h => hg s(u, v) u v rfl h⟩⟩

/-- Every vertex exterior to the carrier lies in its own component
of the graph induced by the exterior. -/
theorem exterior_vertex_in_component (S : LadderSubdivision G) {x : V}
    (hx : x ∉ S.carrier.verts) : ∃ C : LadderComponent S, x ∈ componentVerts C :=
  ⟨(delete G S.carrier.verts).connectedComponentMk ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩

theorem exterior_neighbor_in_component (S : LadderSubdivision G) {C : LadderComponent S}
    {x y : V} (hx : x ∈ componentVerts C) (hy : y ∉ S.carrier.verts) (h : G.Adj x y) :
    y ∈ componentVerts C := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact ⟨⟨y, hy⟩, C.mem_supp_of_adj_mem_supp hx h, rfl⟩

namespace FaceAllocation

variable {S : LadderSubdivision G} (A : FaceAllocation S)

def patchVerts (F : LadderFace) : Set V :=
  F.boundary S ∪ {x | ∃ C : LadderComponent S, A.componentFace C = F ∧ x ∈ componentVerts C}

theorem boundary_subset_patch (F : LadderFace) : F.boundary S ⊆ A.patchVerts F :=
  subset_union_left

theorem patch_carrier_inter (F : LadderFace) :
    A.patchVerts F ∩ S.carrier.verts = F.boundary S := by
  ext x
  constructor
  · rintro ⟨hx | ⟨C, _, hx⟩, he⟩
    · exact hx
    · exact (componentVerts_outside C hx he).elim
  · exact fun hx => ⟨Or.inl hx, F.boundary_subset S hx⟩

def patch (F : LadderFace) : G.Subgraph where
  verts := A.patchVerts F
  Adj u v := G.Adj u v ∧ ¬ S.carrier.Adj u v ∧ u ∈ A.patchVerts F ∧ v ∈ A.patchVerts F ∧
    (u ∈ S.carrier.verts → v ∈ S.carrier.verts → A.chordFace s(u, v) = F)
  adj_sub h := h.1
  edge_vert h := h.2.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun he => h.2.1 he.symm, h.2.2.2.1, h.2.2.1,
    fun hv hu => Sym2.eq_swap ▸ h.2.2.2.2 hu hv⟩⟩

theorem patch_adj_of_component {C : LadderComponent S} {F : LadderFace}
    (hF : A.componentFace C = F) {u v : V} (hu : u ∈ componentVerts C) (hadj : G.Adj u v) :
    (A.patch F).Adj u v := by
  have hu' := componentVerts_outside C hu
  refine ⟨hadj, fun he => hu' (S.carrier.edge_vert he), Or.inr ⟨C, hF, hu⟩, ?_,
    fun h _ => (hu' h).elim⟩
  by_cases hv : v ∈ S.carrier.verts
  · exact Or.inl (hF ▸ A.component_feet C ⟨hv, u, hu, hadj.symm⟩)
  · exact Or.inr ⟨C, hF, exterior_neighbor_in_component S hu hv hadj⟩

theorem patch_keeps_interior_edges (F : LadderFace) {u v : V} (hu : u ∈ A.patchVerts F)
    (hboundary : u ∉ F.boundary S) (h : G.Adj u v) : (A.patch F).Adj u v := by
  obtain ⟨C, hF, huC⟩ := hu.resolve_left hboundary
  exact A.patch_adj_of_component hF huC h

theorem patch_verts_cover {x : V} (hx : x ∉ S.carrier.verts) :
    ∃ F, x ∈ A.patchVerts F := by
  obtain ⟨C, hC⟩ := exterior_vertex_in_component S hx
  exact ⟨A.componentFace C, Or.inr ⟨C, rfl, hC⟩⟩

theorem patch_edges_cover {u v : V} (h : G.Adj u v) (hc : ¬ S.carrier.Adj u v) :
    ∃ F, (A.patch F).Adj u v := by
  by_cases hu : u ∈ S.carrier.verts
  · by_cases hv : v ∈ S.carrier.verts
    · obtain ⟨huF, hvF⟩ := A.chord_feet u v ⟨hu, hv, h, hc⟩
      exact ⟨A.chordFace s(u, v), h, hc, Or.inl huF, Or.inl hvF, fun _ _ => rfl⟩
    · obtain ⟨C, hC⟩ := exterior_vertex_in_component S hv
      exact ⟨A.componentFace C, (A.patch_adj_of_component rfl hC h.symm).symm⟩
  · obtain ⟨C, hC⟩ := exterior_vertex_in_component S hu
    exact ⟨A.componentFace C, A.patch_adj_of_component rfl hC h⟩

private theorem patch_inter_mem_carrier {F J : LadderFace} (hne : F ≠ J)
    {x : V} (hx : x ∈ A.patchVerts F) (hy : x ∈ A.patchVerts J) :
    x ∈ S.carrier.verts := by
  rcases hx with hx | ⟨C, hC, hx⟩
  · exact F.boundary_subset S hx
  rcases hy with hy | ⟨D, hD, hy⟩
  · exact J.boundary_subset S hy
  obtain rfl := component_eq_of_mem hx hy
  exact (hne (hC.symm.trans hD)).elim

theorem patch_inter_subset {F J : LadderFace} (hne : F ≠ J) :
    A.patchVerts F ∩ A.patchVerts J ⊆ F.boundary S ∩ J.boundary S := by
  rintro x ⟨hx, hy⟩
  have hs := A.patch_inter_mem_carrier hne hx hy
  exact ⟨A.patch_carrier_inter F ▸ ⟨hx, hs⟩, A.patch_carrier_inter J ▸ ⟨hy, hs⟩⟩

theorem carrier_patch_edges_disjoint (F : LadderFace) :
    Disjoint S.carrier.edgeSet (A.patch F).edgeSet := by
  apply Set.disjoint_left.2
  intro e he he'
  induction e using Sym2.ind with
  | _ u v =>
    exact ((A.patch F).mem_edgeSet.mp he').2.1 (S.carrier.mem_edgeSet.mp he)

theorem patch_edges_disjoint {F J : LadderFace} (hne : F ≠ J) :
    Disjoint (A.patch F).edgeSet (A.patch J).edgeSet := by
  apply Set.disjoint_left.2
  intro e he he'
  induction e using Sym2.ind with
  | _ u v =>
    have hd := (A.patch F).mem_edgeSet.mp he
    have hd' := (A.patch J).mem_edgeSet.mp he'
    have hu := A.patch_inter_mem_carrier hne (A.patch F |>.edge_vert hd) (A.patch J |>.edge_vert hd')
    have hv := A.patch_inter_mem_carrier hne (A.patch F |>.edge_vert hd.symm) (A.patch J |>.edge_vert hd'.symm)
    exact hne ((hd.2.2.2.2 hu hv).symm.trans (hd'.2.2.2.2 hu hv))

end FaceAllocation

end Paper2.ExtNT2016
