module

public import Paper2.Surfaces.TWVortexFreeSide
import GraphMinor.GM14.WhitneyFaces
import GraphMinor.Surface.Gluing
import GraphMinor.Surface.SurfaceGraph

/-! Restriction of a rendition along a curve missing all cell interiors. -/

@[expose] public section

namespace Paper2.Surfaces.TWDecomposition

open GraphMinor Surface SimpleGraph Function Set
open GraphMinor.GM09

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
  (D : TWDecomposition S G)

/-- Restrict by drawn edges, so a chord on the exterior side of a crop
is excluded even if both of its ends survive. -/
def cropGraph (Γ : Set S) : G.Subgraph := D.cellSubgraph Γ

def cropEdge (Γ : Set S) (e : (D.cropGraph Γ).coe.edgeSet) : G.edgeSet :=
  ⟨Sym2.map Subtype.val e.val,by
    obtain ⟨⟨x,y⟩,he⟩ := e
    exact (D.cropGraph Γ).adj_sub he⟩

omit [T2Space S] in
theorem cropEdge_injective (Γ : Set S) : Injective (D.cropEdge Γ) := by
  intro e f hef
  exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hef))

omit [T2Space S] in
theorem cropEdge_line_subset (Γ : Set S) (e : (D.cropGraph Γ).coe.edgeSet) :
    D.drawing.line (D.cropEdge Γ e) ⊆ Γ := by
  obtain ⟨⟨x,y⟩,he⟩ := e
  let e : (D.cropGraph Γ).coe.edgeSet := ⟨s(x,y),he⟩
  obtain ⟨f,hf,heq⟩ := he
  exact (show f = D.cropEdge Γ e from Subtype.ext heq) ▸ hf

/-- The cropped discs are exactly the original discs contained in the
crop. Their interiors and all the retained edge arcs are the same. -/
def cropDrawing (Γ : Set S) : TWCrossingDrawing S (D.cropGraph Γ).coe where
  point := ⟨D.drawing.point ∘ Subtype.val,D.drawing.point.injective.comp Subtype.val_injective⟩
  line := D.drawing.line ∘ D.cropEdge Γ
  ends := by
    intro e x y he
    apply D.drawing.ends
    exact congrArg (Sym2.map Subtype.val) he
  line_vertices := by
    intro e x
    change D.drawing.point x.val ∈ D.drawing.line (D.cropEdge Γ e) ↔ x ∈ e.val
    rw [D.drawing.line_vertices]
    obtain ⟨⟨a,b⟩,_⟩ := e
    simp only [cropEdge,Sym2.map_mk,Sym2.mem_iff,Subtype.ext_iff]
  finite_crossings := by
    intro e f hne
    have hRange : range D.drawing.point ∩ Γ =
        range (D.drawing.point ∘ (Subtype.val : (D.cropGraph Γ).verts → V)) := by
      ext p
      constructor
      · rintro ⟨⟨x,rfl⟩,hx⟩
        exact ⟨⟨x,hx⟩,rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨mem_range_self _,x.property⟩
    apply (D.drawing.finite_crossings ((D.cropEdge_injective Γ).ne hne)).subset
    rintro p ⟨⟨he,hpe⟩,⟨hf,hpf⟩⟩
    have hΓ := D.cropEdge_line_subset Γ e he
    have hp : p ∉ range D.drawing.point := fun h => hpe (hRange ▸ ⟨h,hΓ⟩)
    exact ⟨⟨he,hp⟩,⟨hf,hp⟩⟩

theorem cell_in_crop_or_int_disjoint (hS : IsClosedSurface S) {Γ C : Set S}
    (hΓ : IsClosedDisc Γ) (hC : C ∈ D.cells)
    (hNoose : Disjoint (discInt C) (discBd Γ)) :
    C ⊆ Γ ∨ Disjoint (discInt C) Γ := by
  rcases hΓ.side (fun p => (hS.2.2 p).isManifoldPoint)
    (D.closedDisc C hC).isPreconnected_discInt hNoose with hin | hout
  · exact Or.inl ((D.closedDisc C hC).subset_closure_discInt.trans
      (closure_minimal (hin.trans (discInt_subset Γ)) hΓ.isClosed))
  · exact Or.inr hout

omit [T2Space S] in
private theorem crop_range (Γ : Set S) :
    range (D.cropDrawing Γ).point = range D.drawing.point ∩ Γ := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨mem_range_self _,x.property⟩
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨⟨x,hx⟩,rfl⟩

omit [T2Space S] in
theorem cropDrawing_support (Γ : Set S) : (D.cropDrawing Γ).support ⊆ Γ := by
  rw [TWCrossingDrawing.support,D.crop_range]
  rintro p (hp | hp)
  · exact hp.2
  · obtain ⟨e,he⟩ := mem_iUnion.mp hp
    exact D.cropEdge_line_subset Γ e he

omit [T2Space S] in
theorem cropDrawing_support_le (Γ : Set S) :
    (D.cropDrawing Γ).support ⊆ D.drawing.support := by
  rintro p (hp | hp)
  · exact Or.inl ((D.crop_range Γ ▸ hp).1)
  · obtain ⟨e,he⟩ := mem_iUnion.mp hp
    exact Or.inr (mem_iUnion.mpr ⟨D.cropEdge Γ e,he⟩)

def crop (hS : IsClosedSurface S) {Γ : Set S} (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Γ)) :
    TWDecomposition S (D.cropGraph Γ).coe where
  drawing := D.cropDrawing Γ
  cells := {C ∈ D.cells | C ⊆ Γ}
  closedDisc := fun C hC => D.closedDisc C hC.1
  disjoint_interiors := fun {_} hC {_} hE hne => D.disjoint_interiors hC.1 hE.1 hne
  boundary_vertices := by
    rintro C hC p ⟨hpBd,hpSup⟩
    rw [D.crop_range]
    exact ⟨D.boundary_vertices C hC.1 ⟨hpBd,D.cropDrawing_support_le Γ hpSup⟩,
      hC.2 (discBd_subset C hpBd)⟩
  meet_vertices := by
    rintro C hC E hE hne p hp
    rw [D.crop_range]
    exact ⟨D.meet_vertices hC.1 hE.1 hne hp,hC.2 hp.1⟩
  edges_in_cells := by
    intro e
    obtain ⟨C,hC,hE⟩ := D.edges_in_cells (D.cropEdge Γ e)
    have hRetained : D.drawing.line (D.cropEdge Γ e) \ range (D.cropDrawing Γ).point ⊆
        discInt C := by
      rintro p ⟨hp,hNot⟩
      apply hE
      refine ⟨hp,fun h => hNot ((D.crop_range Γ).symm ▸ ⟨h,?_⟩)⟩
      exact D.cropEdge_line_subset Γ e hp
    have hIn : C ⊆ Γ := by
      rcases D.cell_in_crop_or_int_disjoint hS hΓ hC (hNoose C hC) with hIn | hOut
      · exact hIn
      · exfalso
        obtain ⟨⟨x,y⟩,he⟩ := e
        let e : (D.cropGraph Γ).coe.edgeSet := ⟨s(x,y),he⟩
        obtain ⟨p,hp,hNot⟩ := GM14.Whitney.line_interior_nonempty
          ((D.cropDrawing Γ).ends e rfl)
        have hp' : p ∉ range (D.cropDrawing Γ).point := by
          rintro ⟨z,rfl⟩
          rcases Sym2.mem_iff.mp ((D.cropDrawing Γ).line_vertices e z |>.mp hp) with rfl | rfl
          · exact hNot (Or.inl rfl)
          · exact hNot (Or.inr rfl)
        exact Set.disjoint_left.mp hOut (hRetained ⟨hp,hp'⟩) (D.cropEdge_line_subset Γ e hp)
    exact ⟨C,⟨hC,hIn⟩,hRetained⟩

theorem crop_nodes (hS : IsClosedSurface S) {Γ : Set S} (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Γ)) :
    (D.crop hS hΓ hNoose).nodes = Subtype.val ⁻¹' D.nodes := by
  ext x
  constructor
  · intro hx C hC hp
    rcases D.cell_in_crop_or_int_disjoint hS hΓ hC (hNoose C hC) with hIn | hOut
    · exact hx C ⟨hC,hIn⟩ hp
    · exact Set.disjoint_left.mp hOut hp x.property
  · intro hx C hC
    exact hx C hC.1

/-- Cropping preserves the exact count of nodes in every smaller
disc. This is the cardinal comparison in the descent argument. -/
theorem crop_node_count (hS : IsClosedSurface S) {Γ Δ : Set S} (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Γ)) (hΔ : Δ ⊆ Γ) :
    ((D.crop hS hΓ hNoose).nodes ∩ (D.crop hS hΓ hNoose).discVertices Δ).ncard =
      (D.nodes ∩ D.discVertices Δ).ncard := by
  have hSub : D.nodes ∩ D.discVertices Δ ⊆
      range (Subtype.val : (D.cropGraph Γ).verts → V) := by
    rintro x ⟨_,hx⟩
    exact ⟨⟨x,hΔ hx⟩,rfl⟩
  rw [D.crop_nodes]
  change (Subtype.val ⁻¹' (D.nodes ∩ D.discVertices Δ)).ncard = _
  exact ncard_preimage_of_injective_subset_range Subtype.val_injective hSub

/-- A crop along a grounded boundary is a disk rendition with the
boundary order supplied by that disk. -/
def cropRendition (hS : IsClosedSurface S) {Γ : Set S} (hΓ : IsClosedDisc Γ)
    (hNoose : ∀ C ∈ D.cells, Disjoint (discInt C) (discBd Γ))
    (Ω : CyclicPerm (D.cropGraph Γ).verts)
    (hBar : Ω.bar = (D.crop hS hΓ hNoose).boundary Γ)
    (hOrder : GM14.IsNaturalOrderFrom (D.cropDrawing Γ).point Ω (discBd Γ)) :
    TWDiscRendition S (D.cropGraph Γ).coe Ω where
  dec := D.crop hS hΓ hNoose
  disk := Γ
  isDisc := hΓ
  drawing_le := D.cropDrawing_support Γ
  cells_le := fun _ hC => hC.2
  rim := hBar
  order := hOrder
  rim_nodes := by
    intro x hx C hC hxc
    have hxb : x ∈ (D.crop hS hΓ hNoose).boundary Γ := hBar ▸ hx
    exact Set.disjoint_left.mp (hNoose C hC.1) hxc hxb
  rim_drawing := by
    rintro p ⟨hp,hd⟩
    let r := D.crop hS hΓ hNoose
    have hNode : p ∈ range r.drawing.point := by
      rcases hd with h | h
      · exact h
      · obtain ⟨e,he⟩ := mem_iUnion.mp h
        by_contra hn
        obtain ⟨C,hC,hIn⟩ := r.edges_in_cells e
        exact Set.disjoint_left.mp (hNoose C hC.1) (hIn ⟨he,hn⟩) hp
    obtain ⟨x,rfl⟩ := hNode
    have hxb : x ∈ (D.crop hS hΓ hNoose).boundary Γ := hp
    exact ⟨x,hBar.symm ▸ hxb,rfl⟩

end Paper2.Surfaces.TWDecomposition
