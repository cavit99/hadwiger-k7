module

public import Paper2.Surfaces.ArrangementDiscs
public import GraphMinor.GM11.Walks

/-! A subdrawing outside the localised discs uses literal host labels. -/

@[expose] public section

namespace Paper2.Surfaces.ApexSegregation.Placed

open GraphMinor SimpleGraph Set Surface Topology GM11

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
  (P : S.Placed ordinary s)

/-- The host labels of a geometric subdrawing of the linked skeleton. -/
def subdrawingVertices (Γ : Drawing s.Space) : Set V :=
  {x | ∃ hx : x ∈ P.vertices, (P.drawing.vertex ⟨x,hx⟩).val ∈ Γ.V}

/-- The original host labels of the vertices also label the subdrawing. -/
noncomputable def subdrawingVertex (Γ : Drawing s.Space)
    (hΓ : Γ.IsSubdrawing P.drawing.drawing) : P.subdrawingVertices Γ ≃ Γ.V := by
  let point (x : P.subdrawingVertices Γ) : Γ.V :=
    ⟨(P.drawing.vertex ⟨x.val,x.property.choose⟩).val,x.property.choose_spec⟩
  refine Equiv.ofBijective point ⟨?_,?_⟩
  · intro x y h
    have hPos : (P.drawing.vertex ⟨x.val,x.property.choose⟩).val =
        (P.drawing.vertex ⟨y.val,y.property.choose⟩).val := congrArg (fun z : Γ.V => z.val) h
    exact Subtype.ext (congrArg (fun z : P.vertices => z.val)
      (P.drawing.vertex.injective (Subtype.ext hPos)))
  · intro x
    let v := P.drawing.vertex.symm ⟨x.val,hΓ.1 x.property⟩
    have hv : (P.drawing.vertex v).val = x.val := congrArg Subtype.val
      (P.drawing.vertex.apply_symm_apply ⟨x.val,hΓ.1 x.property⟩)
    have hV : (P.drawing.vertex v).val ∈ Γ.V := hv.symm ▸ x.property
    exact ⟨⟨v.val,v.property,hV⟩,Subtype.ext hv⟩

variable [Finite V] {J : Type} {major : Set V}

/-- Every surviving edge of a subdrawing disjoint from the localised
societies lies in a cell with empty interior and uses a literal host edge. -/
theorem surviving_edge_owner_adj (hConn : IsSevenConnected G)
    (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order)
    (Λ : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ Λ j) {Γ : Drawing s.Space} (hDis : Disjoint Γ.U (⋃ j, Λ j))
    (e : P.Edge) (he : (P.drawing.edge e).val ∈ Γ.E) :
    (S.society (P.owner e)).Adj (P.graph.left e).val (P.graph.right e).val := by
  have hOutside (j : J) : ¬ P.disc (P.owner e) ⊆ Λ j := by
    intro h
    obtain ⟨x,hx⟩ := he.2.2.1.nonempty
    exact Set.disjoint_left.mp hDis (Γ.closure_subset_U he (subset_closure hx))
      (mem_iUnion.mpr ⟨j,h (P.edge_inside e (subset_closure hx))⟩)
  have hVerts := P.ordinary_verts_eq_boundary_of_uncovered hConn hMajor hMajorA
    τ hOrder Λ hFit (P.ordinary_owner e) hOutside
  obtain ⟨M,hRoot⟩ := P.linked (P.owner e) (P.ordinary_owner e)
  exact linked_cell_adj_of_verts_eq_boundary hVerts M hRoot (P.ends e).1 (P.ends e).2
    (fun h => P.graph.loopless e (Subtype.ext h))

omit [Finite V] in
/-- Two drawn edges with the same unordered host endpoints have the same
label when both of their owners supply the actual edge. -/
theorem eq_of_surviving_endpoints {e f : P.Edge}
    (he : (S.society (P.owner e)).Adj (P.graph.left e).val (P.graph.right e).val)
    (hf : (S.society (P.owner f)).Adj (P.graph.left f).val (P.graph.right f).val)
    (hEnds : s((P.graph.left e).val,(P.graph.right e).val) =
      s((P.graph.left f).val,(P.graph.right f).val)) : e = f := by
  have hPair : s(P.graph.left e,P.graph.right e) = s(P.graph.left f,P.graph.right f) :=
    Sym2.map.injective Subtype.val_injective hEnds
  have hOwner : P.owner e = P.owner f := by
    rcases Sym2.eq_iff.mp hEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact S.unique (by simpa only [hl,hr] using he) hf
    · exact S.unique (by simpa only [hl,hr] using he)
        ((S.society (P.owner f)).symm.symm _ _ hf)
  obtain ⟨k,_,hUnique⟩ := P.each_pair (P.graph.left f) (P.graph.right f)
    (P.ordinary_owner f) (P.ends f).1 (P.ends f).2 (P.graph.loopless f)
  exact (hUnique e ⟨hOwner,hPair⟩).trans (hUnique f ⟨rfl,rfl⟩).symm

/-- Realise any subdrawing outside the localised society discs as a simple
subgraph of the host with precisely the same geometric drawing. -/
noncomputable def literalOutside (hConn : IsSevenConnected G)
    (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order)
    (Λ : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ Λ j) (Γ : Drawing s.Space)
    (hΓ : Γ.IsSubdrawing P.drawing.drawing) (hDis : Disjoint Γ.U (⋃ j, Λ j)) :
    LiteralDrawing G s := by
  let E := {e : P.Edge // (P.drawing.edge e).val ∈ Γ.E}
  let W := P.subdrawingVertices Γ
  let vpos := P.subdrawingVertex Γ hΓ
  have hEnd (e : E) (x : P.vertices) (hx : x = P.graph.left e.val ∨ x = P.graph.right e.val) :
      x.val ∈ W := by
    have hInc := (P.drawing.incident x e.val).mpr hx
    exact ⟨x.property,((Surface.Drawing.IsSubdrawing.closure_inter_V hΓ e.property).symm.subset
      ⟨hInc,(P.drawing.vertex x).property⟩).2⟩
  let C : LooplessMultigraph W E := {
    left := fun e => ⟨(P.graph.left e.val).val,hEnd e _ (Or.inl rfl)⟩
    right := fun e => ⟨(P.graph.right e.val).val,hEnd e _ (Or.inr rfl)⟩
    loopless := fun e h => P.graph.loopless e.val (Subtype.ext (congrArg (fun z : W => z.val) h)) }
  have hOwner (e : E) : (S.society (P.owner e.val)).Adj (C.left e).val (C.right e).val :=
    P.surviving_edge_owner_adj hConn hMajor hMajorA τ hOrder Λ hFit hDis e.val e.property
  let edge (e : E) : C.underlying.edgeSet := ⟨s(C.left e,C.right e),C.endpoint_adj e⟩
  let edges : E ≃ C.underlying.edgeSet := Equiv.ofBijective edge ⟨by
    intro e f he
    apply Subtype.ext
    exact P.eq_of_surviving_endpoints (hOwner e) (hOwner f)
      (congrArg (Sym2.map Subtype.val) (congrArg Subtype.val he)), by
    rintro ⟨⟨x,y⟩,hxy⟩
    rcases hxy.2 with ⟨e,hx,hy⟩ | ⟨e,hx,hy⟩
    · exact ⟨e,Subtype.ext (congrArg₂ (fun a b => s(a,b)) hx hy)⟩
    · exact ⟨e,Subtype.ext ((congrArg₂ (fun a b => s(a,b)) hx hy).trans Sym2.eq_swap)⟩⟩
  let pos (e : E) : Γ.E := ⟨(P.drawing.edge e.val).val,e.property⟩
  let epos : E ≃ Γ.E := Equiv.ofBijective pos ⟨by
    intro e f h
    exact Subtype.ext (P.drawing.edge.injective (Subtype.ext (congrArg (fun z : Γ.E => z.val) h))), by
    intro e
    let f := P.drawing.edge.symm ⟨e.val,hΓ.2 e.property⟩
    have hF : (P.drawing.edge f).val = e.val := congrArg Subtype.val
      (P.drawing.edge.apply_symm_apply ⟨e.val,hΓ.2 e.property⟩)
    exact ⟨⟨f,hF.symm ▸ e.property⟩,Subtype.ext hF⟩⟩
  refine { vertices := W
           graph := C.underlying
           literal := ?_
           drawing := { drawing := Γ, vertex := vpos, edge := edges.symm.trans epos, incident := ?_ } }
  · intro x y hxy
    rcases hxy.2 with ⟨e,he,hf⟩ | ⟨e,he,hf⟩
    · rw [← he,← hf]
      exact (S.society (P.owner e.val)).adj_sub (hOwner e)
    · rw [← he,← hf]
      exact ((S.society (P.owner e.val)).adj_sub (hOwner e)).symm
  · intro x f
    let e := edges.symm f
    have hF : s(C.left e,C.right e) = f.val := congrArg Subtype.val (edges.apply_symm_apply f)
    change (P.drawing.vertex ⟨x.val,x.property.choose⟩).val ∈ closure (P.drawing.edge e.val).val ↔
      x ∈ f.val
    rw [← hF,P.drawing.incident,Sym2.mem_iff]
    exact or_congr
      ⟨fun h => Subtype.ext (congrArg (fun z : P.vertices => z.val) h),
        fun h => Subtype.ext (congrArg (fun z : W => z.val) h)⟩
      ⟨fun h => Subtype.ext (congrArg (fun z : P.vertices => z.val) h),
        fun h => Subtype.ext (congrArg (fun z : W => z.val) h)⟩

end Paper2.Surfaces.ApexSegregation.Placed
