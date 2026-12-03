module

public import Paper2.Surfaces.TWRendition
public import Paper2.Surfaces.GeneralVortexCut
import Paper2.HandoffLifting
import GraphMinor.GM07.MatchDiscs
import GraphMinor.Surface.Gluing
import GraphMinor.Surface.SurfaceGraph

/-! Convert a vortex-free strict shore to the cell cover used in surgery. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Function Set
open GraphMinor.GM09

namespace TWDecomposition

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
  (D : TWDecomposition S G)

/-- The cell subgraph uses precisely the edges drawn in the cell. -/
def cellSubgraph (Δ : Set S) : G.Subgraph where
  verts := D.cellVertices Δ
  Adj x y := ∃ e ∈ D.cellEdges Δ, e.val = s(x,y)
  adj_sub := by
    intro x y h
    obtain ⟨e,_,h⟩ := h
    exact G.mem_edgeSet.mp (h ▸ e.property)
  edge_vert := by
    intro x y h
    obtain ⟨e,hIn,h⟩ := h
    exact hIn ((D.drawing.ends e h).left_mem)
  symm := ⟨by
    intro x y h
    obtain ⟨e,hIn,h⟩ := h
    exact ⟨e,hIn,h.trans (Sym2.eq_swap)⟩⟩

theorem exists_cell_edge {x y : V} (hxy : G.Adj x y) :
    ∃ Δ ∈ D.cells, (D.cellSubgraph Δ).Adj x y := by
  let e : G.edgeSet := ⟨s(x,y),G.mem_edgeSet.mpr hxy⟩
  obtain ⟨Δ,hΔ,hIn⟩ := D.edges_in_cells e
  have hEnds : D.drawing.line e ∩ range D.drawing.point =
      {D.drawing.point x,D.drawing.point y} := by
    ext p
    constructor
    · rintro ⟨hp,z,rfl⟩
      rcases Sym2.mem_iff.mp ((D.drawing.line_vertices e z).mp hp) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨(D.drawing.ends e rfl).left_mem,mem_range_self _⟩
      · exact ⟨(D.drawing.ends e rfl).right_mem,mem_range_self _⟩
  refine ⟨Δ,hΔ,e,?_,rfl⟩
  apply GM07.line_subset_of_inner (D.drawing.ends e rfl) (D.closedDisc Δ hΔ).isClosed
  intro p hp
  refine (discInt_subset Δ) (hIn ⟨hp.1,?_⟩)
  intro h
  exact hp.2 (hEnds ▸ ⟨hp.1,h⟩)

omit [T2Space S] in
private theorem not_discInt_of_mem_other (hS : IsClosedSurface S)
    {Δ Γ : Set S} (hΔ : Δ ∈ D.cells) (hΓ : Γ ∈ D.cells) (hne : Δ ≠ Γ)
    {p : S} (hp : p ∈ Γ) : p ∉ discInt Δ := by
  intro hInt
  have hOpen := (D.closedDisc Δ hΔ).isOpen_discInt (fun x => (hS.2.2 x).isManifoldPoint)
  have hCl := (D.closedDisc Γ hΓ).subset_closure_discInt hp
  obtain ⟨q,hqΔ,hqΓ⟩ := mem_closure_iff.mp hCl (discInt Δ) hOpen hInt
  exact Set.disjoint_left.mp (D.disjoint_interiors hΔ hΓ hne) hqΔ hqΓ

omit [T2Space S] in
theorem shared_cell_vertices (hS : IsClosedSurface S)
    {Δ Γ : Set S} (hΔ : Δ ∈ D.cells) (hΓ : Γ ∈ D.cells) (hne : Δ ≠ Γ) :
    (D.cellSubgraph Δ).verts ∩ (D.cellSubgraph Γ).verts ⊆ D.nodes := by
  rintro x ⟨hxΔ,hxΓ⟩ C hC
  by_cases h : C = Δ
  · subst C
    exact D.not_discInt_of_mem_other hS hΔ hΓ hne hxΓ
  · exact D.not_discInt_of_mem_other hS hC hΔ h hxΔ

omit [T2Space S] in
theorem cell_nodes_eq_boundary (hS : IsClosedSurface S) {Δ : Set S} (hΔ : Δ ∈ D.cells) :
    D.nodes ∩ (D.cellSubgraph Δ).verts = D.boundary Δ := by
  ext x
  constructor
  · rintro ⟨hxNode,hxCell⟩
    by_contra h
    exact hxNode Δ hΔ ⟨hxCell,h⟩
  · intro hx
    have hxCell := discBd_subset Δ hx
    refine ⟨?_,hxCell⟩
    intro C hC
    by_cases h : C = Δ
    · subst C
      exact fun hn => hn.2 hx
    · exact D.not_discInt_of_mem_other hS hC hΔ h hxCell

end TWDecomposition

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}

/-- Transfer the cells of any vortex-free retained shore to its host
labels. The same construction applies when the separator is empty. -/
def TWDecomposition.smallCellCover (hS : IsClosedSurface S)
    {U : Type} {H : SimpleGraph U} (D : TWDecomposition S H)
    (hSmall : ∀ Δ ∈ D.cells, ¬ D.IsVortex Δ) (C : LocalVortexCut G)
    (labels : H →g G) (hLabels : Injective labels)
    (hKept : C.keep \ C.drop = range labels) (hNodes : C.nodes = labels '' D.nodes)
    (hInside : ∀ a b, C.inside.Adj (labels a) (labels b) → H.Adj a b) :
    VortexEdgePartition.SmallCellCover C where
  Index := D.cells
  cell j := (D.cellSubgraph j.val).map labels
  edges := by
    intro x y hx hy hxy
    rw [hKept] at hx hy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨Δ,hΔ,he⟩ := D.exists_cell_edge (hInside a b hxy)
    exact ⟨⟨Δ,hΔ⟩,⟨a,b,he,rfl,rfl⟩⟩
  shared := by
    intro j l hn x h
    obtain ⟨⟨a,ha,rfl⟩,b,hb,hab⟩ := h
    have he : b = a := hLabels hab
    subst b
    rw [hNodes]
    exact ⟨a,D.shared_cell_vertices hS j.property l.property
      (fun h => hn (Subtype.ext h)) ⟨ha,hb⟩,rfl⟩
  node_bound := by
    intro j
    change (C.nodes ∩ (labels '' (D.cellSubgraph j.val).verts)).ncard ≤ 3
    rw [hNodes,← Set.image_inter hLabels,ncard_image_of_injective _ hLabels,
      D.cell_nodes_eq_boundary hS j.property]
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge (hSmall j.val j.property))

/-- Labelled version of the retained shore of TW Lemma 31. The actual
cell discs and the induced order on the remaining rim are preserved. -/
theorem TWVortexFreeSide.local_cut (hS : IsClosedSurface S) (F : G.Subgraph)
    {Ω : CyclicPerm F.verts} {k : ℕ} (h : TWVortexFreeSide S F.coe Ω k) :
    ∃ (A B : Set F.verts) (Ω' : CyclicPerm F.verts) (Ω₀ : CyclicPerm ↥(A \ B))
      (D : TWDiscRendition S (F.coe.induce (A \ B)) Ω₀) (C : LocalVortexCut G),
      Ω.IsRestriction (A \ B) Ω' ∧ Ω₀.bar = Subtype.val ⁻¹' Ω'.bar ∧
      (∀ x ∈ Ω₀.bar, (Ω₀ x).val = Ω' x.val) ∧
      (∀ Δ ∈ D.dec.cells, ¬ D.dec.IsVortex Δ) ∧
      C.inside = F ∧ C.rim = Subtype.val '' Ω.bar ∧
      C.keep = Subtype.val '' A ∧ C.drop = Subtype.val '' B ∧
      C.nodes = (fun x : (A \ B : Set F.verts) => x.val.val) '' D.dec.nodes ∧
      (C.keep ∩ C.drop).ncard ≤ k ∧
      Nonempty (VortexEdgePartition.SmallCellCover C) := by
  obtain ⟨A,B,hAB,hk,hSep,hBoundary,Ω',Ω₀,D,hOrd,hBar,hFun,hSmall⟩ := h
  let label : (A \ B : Set F.verts) → V := fun x => x.val.val
  have hLabel : Injective label := Subtype.val_injective.comp Subtype.val_injective
  have hValDiff : Subtype.val '' A \ Subtype.val '' B = label '' univ := by
    ext x
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hn⟩
      exact ⟨⟨a,ha,fun hb => hn ⟨a,hb,rfl⟩⟩,mem_univ _,rfl⟩
    · rintro ⟨a,_,rfl⟩
      refine ⟨⟨a.val,a.property.1,rfl⟩,?_⟩
      rintro ⟨b,hb,he⟩
      exact a.property.2 (Subtype.val_injective he ▸ hb)
  have hRim : Ω.bar ⊆ A := by
    intro a ha
    rcases show a ∈ A ∪ B from hAB.symm ▸ mem_univ a with ha' | hb
    · exact ha'
    · exact (hBoundary ⟨ha,hb⟩).1
  let C : LocalVortexCut G := {
    inside := F
    rim := Subtype.val '' Ω.bar
    keep := Subtype.val '' A
    drop := Subtype.val '' B
    shores := by rw [← image_union,hAB,image_univ,Subtype.range_val]
    rim_keep := image_mono hRim
    separated := by
      rintro x y ⟨⟨a,ha,rfl⟩,hna⟩ ⟨⟨b,hb,rfl⟩,hnb⟩ h
      exact hSep ⟨ha,fun hc => hna ⟨a,hc,rfl⟩⟩ ⟨hb,fun hc => hnb ⟨b,hc,rfl⟩⟩ h
    nodes := label '' D.dec.nodes
    nodes_keep := by
      rw [hValDiff]
      exact image_mono (subset_univ _)
    rim_nodes := by
      rintro x ⟨⟨a,ha,rfl⟩,hn⟩
      have haB : a ∉ B := fun h => hn ⟨a,h,rfl⟩
      let b : (A \ B : Set F.verts) := ⟨a,hRim ha,haB⟩
      refine ⟨b,D.rim_nodes ?_,rfl⟩
      rw [hBar,hOrd.1]
      exact ⟨ha,b.property⟩ }
  refine ⟨A,B,Ω',Ω₀,D,C,hOrd,hBar,hFun,hSmall,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change ((Subtype.val '' A) ∩ (Subtype.val '' B)).ncard ≤ k
    rw [← Set.image_inter Subtype.val_injective,ncard_image_of_injective _ Subtype.val_injective]
    exact hk
  let hom : F.coe.induce (A \ B) →g G :=
    ⟨label,fun h => F.adj_sub h⟩
  refine ⟨D.dec.smallCellCover hS hSmall C hom hLabel ?_ rfl (fun _ _ h => h)⟩
  exact hValDiff.trans image_univ

/-- In a subgraph of a K₇-minor-free host the shallow-grid outcome of
TW Lemma 31 at order 18 is impossible. -/
theorem TWLemma31.exists_vortexFreeSide (h31 : TWLemma31) (ext : SurfaceExternalInputs) :
    ∃ c : ℕ, 0 < c ∧ ∀ {X U : Type} [TopologicalSpace X] [Finite U] {H : SimpleGraph U}
      (F : H.Subgraph) {Ω : CyclicPerm F.verts} {θ n : ℕ}
      (R : TWCylindricalRendition (S := X) F.coe Ω) (C : R.Nest n),
      ¬ HasK7Minor H → 18 ≤ θ → 12 * 18 ^ 2 + c ≤ n → C.IsRendition → R.IsTight θ →
      R.rendition.dec.VortexDepthAtMost R.vortex θ →
      TWVortexFreeSide X F.coe Ω (12 * θ * 17) := by
  obtain ⟨c,hc,h⟩ := h31
  refine ⟨c,hc,?_⟩
  intro X U _ _ H F Ω θ n R C hFree hθ hn hC hTight hDepth
  rcases h R C (show 0 < 18 by decide) hθ hn hC hTight hDepth with hCut | hGrid
  · exact hCut
  · let e : F.coe →g H := ⟨Subtype.val,fun h => F.adj_sub h⟩
    exact (hFree ((ext.TW2022_K7.trans hGrid).trans
      ⟨MinorModel.ofHom e Subtype.val_injective⟩)).elim

end Paper2.Surfaces
