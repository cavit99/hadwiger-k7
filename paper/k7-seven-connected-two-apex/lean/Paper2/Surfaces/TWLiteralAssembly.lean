module

public import Paper2.Surfaces.TWGlobalCut

/-! An edge on a literal crop rim belongs to that patch. An exterior
chord keeps its original open arc, even when both ends lie on the rim. -/

@[expose] public section

namespace Paper2.Surfaces.TWCrossingDrawing

open GraphMinor Surface Set SimpleGraph Function

variable {S V I : Type} [TopologicalSpace S] {G : SimpleGraph V}
  (D : TWCrossingDrawing S G)

/-- Restrict a crossing drawing by keeping a subgraph's original closed arcs. -/
def restrict (H : G.Subgraph) : TWCrossingDrawing S H.coe where
  point := ⟨D.point ∘ Subtype.val,D.point.injective.comp Subtype.val_injective⟩
  line e := D.line (H.hom.mapEdgeSet e)
  ends := by
    intro e x y h
    exact D.ends _ (congrArg (Sym2.map Subtype.val) h)
  line_vertices := by
    intro e x
    change D.point x.val ∈ D.line (H.hom.mapEdgeSet e) ↔ x ∈ e.val
    rw [D.line_vertices]
    change x.val ∈ Sym2.map Subtype.val e.val ↔ x ∈ e.val
    rw [Sym2.mem_map]
    exact ⟨fun ⟨y,hy,he⟩ => Subtype.ext he ▸ hy,fun h => ⟨x,h,rfl⟩⟩
  finite_crossings := by
    intro e f hne
    have hInject : Injective H.hom := Subtype.val_injective
    apply (D.finite_crossings ((Hom.mapEdgeSet.injective H.hom hInject).ne hne)).subset
    rintro p ⟨⟨hp,hpe⟩,⟨hp',_⟩⟩
    have hAvoid : p ∉ range D.point := by
      rintro ⟨x,rfl⟩
      obtain ⟨y,_,he⟩ := Sym2.mem_map.mp ((D.line_vertices (H.hom.mapEdgeSet e) x).mp hp)
      exact hpe ⟨y,congrArg D.point he⟩
    exact ⟨⟨hp,hAvoid⟩,⟨hp',hAvoid⟩⟩

theorem restrict_open_edges (H : G.Subgraph) (e : H.coe.edgeSet) :
    (D.restrict H).line e \ range (D.restrict H).point =
      D.line (H.hom.mapEdgeSet e) \ range D.point := by
  ext p
  refine ⟨fun hp => ⟨hp.1,?_⟩,fun hp => ⟨hp.1,?_⟩⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,_,he⟩ := Sym2.mem_map.mp ((D.line_vertices (H.hom.mapEdgeSet e) x).mp hp.1)
    exact hp.2 ⟨y,congrArg D.point he⟩
  · rintro ⟨x,rfl⟩
    exact hp.2 ⟨x.val,rfl⟩

/-- Take exactly the vertices in a region and its fully contained arcs. -/
def regionGraph (Γ : Set S) : G.Subgraph where
  verts := D.point ⁻¹' Γ
  Adj x y := ∃ e : G.edgeSet, D.line e ⊆ Γ ∧ e.val = s(x,y)
  adj_sub := by
    rintro x y ⟨e,_,he⟩
    exact G.mem_edgeSet.mp (he ▸ e.property)
  edge_vert := by
    rintro x y ⟨e,hIn,he⟩
    exact hIn (D.ends e he).left_mem
  symm := ⟨by
    rintro x y ⟨e,hIn,he⟩
    exact ⟨e,hIn,he.trans Sym2.eq_swap⟩⟩

theorem regionGraph_edge_iff (Γ : Set S) (e : G.edgeSet) :
    e.val ∈ (D.regionGraph Γ).edgeSet ↔ D.line e ⊆ Γ := by
  obtain ⟨⟨x,y⟩,h⟩ := e
  rw [Subgraph.mem_edgeSet]
  constructor
  · rintro ⟨e,hIn,he⟩
    have he' : e = (⟨s(x,y),h⟩ : G.edgeSet) := Subtype.ext he
    exact he' ▸ hIn
  · exact fun hIn => ⟨⟨s(x,y),h⟩,hIn,rfl⟩

/-- The literal exterior contains every vertex off the open crops. Its
edges lie there and are not owned by a crop. -/
def literalExterior (disk : I → Set S) : G.Subgraph where
  verts := (D.regionGraph (⋃ i, discInt (disk i))ᶜ).verts
  Adj x y := (D.regionGraph (⋃ i, discInt (disk i))ᶜ).Adj x y ∧
    ∀ i, ¬ (D.regionGraph (disk i)).Adj x y
  adj_sub h := (D.regionGraph _).adj_sub h.1
  edge_vert h := (D.regionGraph _).edge_vert h.1
  symm := ⟨fun _ _ h => ⟨(D.regionGraph _).symm.symm _ _ h.1,
    fun i hi => h.2 i ((D.regionGraph _).symm.symm _ _ hi)⟩⟩

/-- Literal crops partition the crossing drawing by full arc ownership.
An arc on a rim goes to the patch, since the replacement redraws it on
the inside. -/
def literalPartition (disk : I → Set S)
    (hDisj : Pairwise fun i j => Disjoint (disk i) (disk j))
    (hSides : ∀ i e, D.line e ⊆ disk i ∨ Disjoint (D.line e) (discInt (disk i)))
    (cuts : I → LocalVortexCut G)
    (hInside : ∀ i, (cuts i).inside = D.regionGraph (disk i))
    (hRim : ∀ i, (cuts i).rim = D.point ⁻¹' discBd (disk i)) : VortexEdgePartition G I where
  exterior := D.literalExterior disk
  cuts := cuts
  shared := by
    intro i x hx
    rw [hRim i]
    have hi : x ∈ (D.regionGraph (disk i)).verts := hInside i ▸ hx.1
    by_contra h
    exact hx.2 (mem_iUnion.mpr ⟨i,hi,h⟩)
  disjoint := by
    intro i j hne
    rw [hInside i,hInside j]
    exact (hDisj hne).preimage D.point
  edges := by
    intro x y hxy
    let e : G.edgeSet := ⟨s(x,y),hxy⟩
    by_cases h : ∃ i, D.line e ⊆ disk i
    · obtain ⟨i,hi⟩ := h
      exact Or.inr ⟨i,(hInside i).symm ▸ ⟨e,hi,rfl⟩⟩
    · left
      refine ⟨⟨e,?_,rfl⟩,?_⟩
      · intro p hp hIn
        obtain ⟨i,hi⟩ := mem_iUnion.mp hIn
        exact Set.disjoint_left.mp ((hSides i e).resolve_left (fun h' => h ⟨i,h'⟩)) hp hi
      · rintro i ⟨f,hf,hEq⟩
        have hfe : f = e := Subtype.ext hEq
        exact h ⟨i,hfe ▸ hf⟩
  exclusive := fun i _ _ h hOut => hOut.2 i (hInside i ▸ h)

/-- The exterior keeps the original open arcs of all its edges. -/
theorem exists_literalExteriorDrawing {s : SurfaceKind} [T2Space s.Space] [Finite V]
    (F : TWCrossingDrawing s.Space G) (disk : I → Set s.Space)
    (hSimple : Pairwise fun e f : (F.literalExterior disk).coe.edgeSet =>
      Disjoint (F.line ((F.literalExterior disk).hom.mapEdgeSet e) \ range F.point)
        (F.line ((F.literalExterior disk).hom.mapEdgeSet f) \ range F.point)) :
    ∃ Q : SimpleDrawing s (F.literalExterior disk).coe,
      (∀ x, (Q.vertex x).val = F.point x.val) ∧
      ∀ e, (Q.edge e).val = F.line ((F.literalExterior disk).hom.mapEdgeSet e) \ range F.point := by
  obtain ⟨Q,hV,hE⟩ := (F.restrict _).exists_simpleDrawing
    (by intro e f h; rw [F.restrict_open_edges,F.restrict_open_edges]; exact hSimple h)
  exact ⟨Q,hV,fun e => (hE e).trans (F.restrict_open_edges _ e)⟩

end Paper2.Surfaces.TWCrossingDrawing
