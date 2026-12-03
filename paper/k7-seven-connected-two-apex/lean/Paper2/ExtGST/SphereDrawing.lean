module

public import Paper2.ExtGST.Drawing
public import Paper2.ExtGST.Linkage
public import GraphMinor.GM16.EmbeddedLineGraphDrawing
public import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.ExtGST

open Set Graph SimpleGraph GraphMinor Surface HighTangle

variable {V : Type} [Finite V] {G : SimpleGraph V} {p q : ℕ}

/-- The drawn part of a subgraph gives a spherical drawing with the
original vertices, edge closures and pictured support. -/
theorem exists_sphericalCompass_with_edges (A : RailedAnnulus G p q) (B : G.Subgraph) :
    ∃ Γ : GraphDrawing (subgraphGraph (B ⊓ A.compass)) (OnePoint EuclideanPlane),
      Γ.drawing.U = sph '' A.image B ∧
      (∀ x : V(subgraphGraph (B ⊓ A.compass)),
        (Γ.iso.vertexEquiv x).val = sph (A.drawing.pt x.val)) ∧
      ∀ (u v : V) (h : (subgraphGraph (B ⊓ A.compass)).IsLink s(u, v) u v),
        closure (Γ.iso.edgeEquiv ⟨s(u, v), h.edge_mem⟩).val = sph '' A.drawing.line u v := by
  let H := B ⊓ A.compass
  let eArc : Sym2 V → Set ℂ := Sym2.lift ⟨A.drawing.line, A.drawing.line_comm⟩
  have earc (u v : V) : eArc s(u, v) = A.drawing.line u v := rfl
  change ∃ Γ : GraphDrawing (subgraphGraph H) (OnePoint EuclideanPlane),
    Γ.drawing.U = sph '' A.image B ∧
    (∀ x : V(subgraphGraph H), (Γ.iso.vertexEquiv x).val = sph (A.drawing.pt x.val)) ∧ _
  have hvertex : V(subgraphGraph H) = B.verts ∩ A.compass.verts := rfl
  have hinj : InjOn A.drawing.pt V(subgraphGraph H) :=
    A.drawing.injOn.mono (hvertex ▸ inter_subset_right)
  have hNoLoop (e : Sym2 V) (x : V) : ¬ (subgraphGraph H).IsLoopAt e x := by
    intro he
    exact (H.adj_sub (subgraphGraph_isLink.1 he).2).ne rfl
  have hline (e : Sym2 V) (_ : e ∈ E(subgraphGraph H)) (u v : V)
      (h : (subgraphGraph H).IsLink e u v) :
      IsLineWithEnds (eArc e) (A.drawing.pt u) (A.drawing.pt v) := by
    obtain ⟨rfl, hu⟩ := subgraphGraph_isLink.1 h
    rw [earc]
    exact A.drawing.isLine u (A.compass.edge_vert hu.2) v
      (A.compass.edge_vert hu.2.symm) hu.2
  have hpoint (e : Sym2 V) (he : e ∈ E(subgraphGraph H)) (x : V)
      (hx : x ∈ V(subgraphGraph H)) (hxE : A.drawing.pt x ∈ eArc e) :
      (subgraphGraph H).Inc e x := by
    obtain ⟨u, v, hl⟩ := (subgraphGraph H).exists_isLink_of_mem_edgeSet he
    obtain ⟨rfl, hu⟩ := subgraphGraph_isLink.1 hl
    rw [earc] at hxE
    rw [hvertex] at hx
    rcases A.drawing.avoid u (A.compass.edge_vert hu.2) v (A.compass.edge_vert hu.2.symm)
      hu.2 x hx.2 hxE with rfl | rfl
    · exact hl.inc_left
    · exact hl.inc_right
  have hmeet (e : Sym2 V) (he : e ∈ E(subgraphGraph H)) (d : Sym2 V)
      (hd : d ∈ E(subgraphGraph H)) (hne : e ≠ d) :
      eArc e ∩ eArc d ⊆ A.drawing.pt '' V(subgraphGraph H) := by
    obtain ⟨u, v, hlu⟩ := (subgraphGraph H).exists_isLink_of_mem_edgeSet he
    obtain ⟨u', v', hlv⟩ := (subgraphGraph H).exists_isLink_of_mem_edgeSet hd
    obtain ⟨rfl, hu⟩ := subgraphGraph_isLink.1 hlu
    obtain ⟨rfl, hv⟩ := subgraphGraph_isLink.1 hlv
    rw [earc, earc]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := A.drawing.inter u (A.compass.edge_vert hu.2) v
      (A.compass.edge_vert hu.2.symm) u' (A.compass.edge_vert hv.2)
      v' (A.compass.edge_vert hv.2.symm) hu.2 hv.2 hne hz
    rcases hw.1 with rfl | hw
    · exact mem_image_of_mem _ hlu.left_mem
    · obtain rfl := mem_singleton_iff.1 hw
      exact mem_image_of_mem _ hlu.right_mem
  obtain ⟨Γ, hV, hv, he⟩ := GM16.exists_graphDrawing_of_embedded_lines (subgraphGraph H)
    (toFinite _) (toFinite _) A.drawing.pt hinj eArc hNoLoop hline hpoint hmeet
    sph isOpenEmbedding_sph.isEmbedding
  refine ⟨Γ, ?_, hv, fun u v h => he ⟨s(u, v), h.edge_mem⟩⟩
  rw [Γ.drawing.U_eq, hV, hvertex, image_eq_gr, gr, image_union, image_image]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨e, heE, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨d, hd⟩ := Γ.iso.edgeEquiv.surjective ⟨e, heE⟩
    obtain ⟨u, v, h⟩ := (subgraphGraph H).exists_isLink_of_mem_edgeSet d.property
    obtain ⟨hed, h⟩ := subgraphGraph_isLink.1 h
    rw [← show (Γ.iso.edgeEquiv d).val = e from congrArg Subtype.val hd, he d, hed, earc] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact mem_image_of_mem _ ⟨_, ⟨u, v, h.1, h.2, rfl⟩, hy⟩
  · rintro ⟨y, ⟨_, ⟨u, v, hB, hA, rfl⟩, hy⟩, rfl⟩
    have h : (subgraphGraph H).IsLink s(u, v) u v :=
      subgraphGraph_isLink.2 ⟨rfl, hB, hA⟩
    let d : E(subgraphGraph H) := ⟨s(u, v), h.edge_mem⟩
    refine mem_iUnion₂.2 ⟨(Γ.iso.edgeEquiv d).val, (Γ.iso.edgeEquiv d).property, ?_⟩
    rw [he d]
    exact mem_image_of_mem _ ((earc u v).symm ▸ hy)

/-- The drawn part of an arbitrary subgraph gives a labelled spherical
drawing with precisely the original pictured support. -/
theorem exists_sphericalCompass (A : RailedAnnulus G p q) (B : G.Subgraph) :
    ∃ Γ : GraphDrawing (subgraphGraph (B ⊓ A.compass)) (OnePoint EuclideanPlane),
      Γ.drawing.U = sph '' A.image B ∧
      ∀ x : V(subgraphGraph (B ⊓ A.compass)),
        (Γ.iso.vertexEquiv x).val = sph (A.drawing.pt x.val) := by
  obtain ⟨Γ, hU, hV, _⟩ := exists_sphericalCompass_with_edges A B
  exact ⟨Γ, hU, hV⟩

end Paper2.ExtGST
