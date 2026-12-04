module

public import Paper2.Surfaces.TWFittedCut
public import Paper2.Surfaces.TWCropExteriorDrawing
public import Paper2.Surfaces.VortexPatchAssembly

/-! Assemble the local cuts of disjoint crops with their common exterior. -/

public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Surface Function

private theorem restrict_labelled_drawing {s : SurfaceKind} [T2Space s.Space]
    {V E X Y : Type} [Finite X] [Finite Y] {inc : V → E → Prop} {inc' : X → Y → Prop}
    (D : LabelledDrawing s inc) (v : X ↪ V) (e : Y ↪ E)
    (hInc : ∀ x f, inc' x f ↔ inc (v x) (e f))
    (hEnds : ∀ f z, inc z (e f) → z ∈ range v)
    (hLoopless : ∀ f, ∃ x y, x ≠ y ∧ inc' x f ∧ inc' y f) :
    ∃ F : LabelledDrawing s inc', (∀ x, (F.vertex x).val = (D.vertex (v x)).val) ∧
      ∀ f, (F.edge f).val = (D.edge (e f)).val := by
  have sourceLoopless (f : Y) : ∃ x y, x ≠ y ∧ inc x (e f) ∧ inc y (e f) := by
    obtain ⟨x,y,hne,hx,hy⟩ := hLoopless f
    exact ⟨v x,v y,v.injective.ne hne,(hInc x f).mp hx,(hInc y f).mp hy⟩
  choose a b arc hc hi h₀ h₁ hArc hInc' using
    fun f => D.exists_edge_parametrisation (e f) (sourceLoopless f)
  choose first hFirst using fun f => hEnds f (a f) ((hInc' f _).mpr (Or.inl rfl))
  choose last hLast using fun f => hEnds f (b f) ((hInc' f _).mpr (Or.inr rfl))
  let point := v.trans (D.vertex.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩)
  let A : ArcLayout s inc' := {
    point := point
    first := first
    last := last
    incident := by
      intro x f
      rw [hInc,hInc',← hFirst,← hLast]
      exact or_congr v.injective.eq_iff v.injective.eq_iff
    arc := arc
    continuous := hc
    injective := hi
    at_first := fun f => (h₀ f).trans (congrArg (fun x => (D.vertex x).val) (hFirst f).symm)
    at_last := fun f => (h₁ f).trans (congrArg (fun x => (D.vertex x).val) (hLast f).symm)
    avoids_vertices := by
      intro f
      rw [hArc f]
      exact Set.disjoint_left.mpr (by
        rintro _ hp ⟨x,rfl⟩
        exact ((D.edge (e f)).property.2.1 hp).2 (D.vertex (v x)).property)
    disjoint := by
      intro f g hne
      rw [hArc f,hArc g]
      exact Set.disjoint_left.mpr (fun _ hf hg =>
        hne (e.injective (D.edge.injective (Subtype.ext
          (D.drawing.edge_eq_of_mem (D.edge (e f)).property (D.edge (e g)).property hf hg))))) }
  exact ⟨A.toLabelledDrawing,fun _ => rfl,hArc⟩

/-- Restrict a simple drawing along an injective graph homomorphism,
keeping the actual vertex positions and open edge arcs. -/
theorem SimpleDrawing.exists_restriction {s : SurfaceKind} [T2Space s.Space]
    {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (D : SimpleDrawing s H) (f : G →g H) (hf : Injective f) :
    ∃ F : SimpleDrawing s G, (∀ x, (F.vertex x).val = (D.vertex (f x)).val) ∧
      ∀ e, (F.edge e).val = (D.edge (f.mapEdgeSet e)).val := by
  let v : V ↪ W := ⟨f,hf⟩
  let e : G.edgeSet ↪ H.edgeSet := ⟨f.mapEdgeSet,Hom.mapEdgeSet.injective f hf⟩
  refine restrict_labelled_drawing D v e ?_ ?_ ?_
  · intro x a
    change x ∈ a.val ↔ f x ∈ Sym2.map f a.val
    rw [Sym2.mem_map]
    exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,hy,he⟩ => hf he ▸ hy⟩
  · intro a w h
    change w ∈ Sym2.map f a.val at h
    obtain ⟨x,_,hx⟩ := Sym2.mem_map.mp h
    exact ⟨x,hx⟩
  · rintro ⟨⟨x,y⟩,h⟩
    exact ⟨x,y,(show G.Adj x y from h).ne,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩

namespace VortexEdgePartition

variable {V I : Type} {G : SimpleGraph V} (P : VortexEdgePartition G I)

/-- The exterior, and the subgraph of each crop induced on its kept nodes. -/
@[expose] def retainedPiece : Option I → G.Subgraph
  | none => P.exterior
  | some i => (P.cuts i).inside.induce (P.cuts i).nodes

/-- The retained patch vertex with its original host label. -/
@[expose] def vertexInRetainedPiece (i : Option I) : P.patchVertices i ↪ (P.retainedPiece i).verts where
  toFun x := ⟨x.val.val,by cases i <;> exact x.property⟩
  inj' := fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun z : (P.retainedPiece i).verts => z.val) he))

private theorem exists_edgeInRetainedPiece (i : Option I)
    (e : {e : (G.induce P.retained).edgeSet // P.owner e = i}) :
    ∃ f : (P.retainedPiece i).coe.edgeSet,
      Sym2.map Subtype.val f.val = Sym2.map Subtype.val e.val.val := by
  obtain ⟨e,he⟩ := e
  have hmem := (P.owner_eq_iff e i).mp he
  obtain ⟨⟨x,y⟩,hxy⟩ := e
  let e : (G.induce P.retained).edgeSet := ⟨s(x,y),hxy⟩
  let v : P.patchVertices i := ⟨x,he ▸ P.incident_in_patch x e (Sym2.mem_mk_left _ _)⟩
  let w : P.patchVertices i := ⟨y,he ▸ P.incident_in_patch y e (Sym2.mem_mk_right _ _)⟩
  have hadj : (P.retainedPiece i).Adj x.val y.val := by
    have h : (P.piece i).Adj x.val y.val := Subgraph.mem_edgeSet.mp hmem
    cases i with
    | none => exact h
    | some i => exact ⟨v.property,w.property,h⟩
  exact ⟨⟨s(P.vertexInRetainedPiece i v,P.vertexInRetainedPiece i w),hadj⟩,rfl⟩

/-- The owned edge in the retained piece, with the same pair of host labels. -/
noncomputable def edgeInRetainedPiece (i : Option I) :
    {e : (G.induce P.retained).edgeSet // P.owner e = i} ↪ (P.retainedPiece i).coe.edgeSet where
  toFun e := (P.exists_edgeInRetainedPiece i e).choose
  inj' := by
    intro e f he
    apply Subtype.ext
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    calc
      _ = Sym2.map Subtype.val ((P.exists_edgeInRetainedPiece i e).choose).val :=
        (P.exists_edgeInRetainedPiece i e).choose_spec.symm
      _ = Sym2.map Subtype.val ((P.exists_edgeInRetainedPiece i f).choose).val :=
        congrArg (fun f : (P.retainedPiece i).coe.edgeSet => Sym2.map Subtype.val f.val) he
      _ = _ := (P.exists_edgeInRetainedPiece i f).choose_spec

/-- Projecting an owned edge to its host pair forgets only the piece subtype. -/
theorem edgeInRetainedPiece_eq (i : Option I)
    (e : {e : (G.induce P.retained).edgeSet // P.owner e = i}) :
    Sym2.map Subtype.val (P.edgeInRetainedPiece i e).val = Sym2.map Subtype.val e.val.val :=
  (P.exists_edgeInRetainedPiece i e).choose_spec

/-- Restrict each drawing to its retained host labels and its owned edges,
including any exterior chords of a crop. -/
theorem exists_owned_drawings [Finite V] {s : SurfaceKind} [T2Space s.Space]
    (draw : ∀ i, SimpleDrawing s (P.retainedPiece i).coe) :
    ∃ D : ∀ i, LabelledDrawing s
      (fun (x : P.patchVertices i)
        (e : {e : (G.induce P.retained).edgeSet // P.owner e = i}) => x.val ∈ e.val.val),
      (∀ i x, ((D i).vertex x).val = ((draw i).vertex (P.vertexInRetainedPiece i x)).val) ∧
      ∀ i e, ((D i).edge e).val = ((draw i).edge (P.edgeInRetainedPiece i e)).val := by
  have hOne (i : Option I) :
      ∃ D : LabelledDrawing s
          (fun (x : P.patchVertices i)
            (e : {e : (G.induce P.retained).edgeSet // P.owner e = i}) => x.val ∈ e.val.val),
        (∀ x, (D.vertex x).val = ((draw i).vertex (P.vertexInRetainedPiece i x)).val) ∧
        ∀ e, (D.edge e).val = ((draw i).edge (P.edgeInRetainedPiece i e)).val := by
    have memLabel (x : P.patchVertices i) (e : {e : (G.induce P.retained).edgeSet // P.owner e = i}) :
        x.val ∈ e.val.val ↔ P.vertexInRetainedPiece i x ∈ (P.edgeInRetainedPiece i e).val := by
      have hv (y : (P.retainedPiece i).verts) :
          y.val ∈ Sym2.map Subtype.val (P.edgeInRetainedPiece i e).val ↔ y ∈ (P.edgeInRetainedPiece i e).val := by
        rw [Sym2.mem_map]
        exact ⟨fun ⟨z,hz,hzy⟩ => Subtype.ext hzy ▸ hz,fun h => ⟨y,h,rfl⟩⟩
      rw [← hv,P.edgeInRetainedPiece_eq,Sym2.mem_map]
      exact ⟨fun h => ⟨x.val,h,rfl⟩,fun ⟨y,hy,he⟩ => Subtype.ext he ▸ hy⟩
    apply restrict_labelled_drawing (draw i) (P.vertexInRetainedPiece i) (P.edgeInRetainedPiece i) memLabel
    · intro e z hz
      have hz' : z.val ∈ Sym2.map Subtype.val e.val.val := by
        rw [← P.edgeInRetainedPiece_eq]
        exact Sym2.mem_map.mpr ⟨z,hz,rfl⟩
      obtain ⟨x,hx,hxz⟩ := Sym2.mem_map.mp hz'
      let y : P.patchVertices i := ⟨x,e.property ▸ P.incident_in_patch x e.val hx⟩
      exact ⟨y,Subtype.ext hxz⟩
    · rintro ⟨⟨⟨x,y⟩,hxy⟩,he⟩
      let e : (G.induce P.retained).edgeSet := ⟨s(x,y),hxy⟩
      exact ⟨⟨x,he ▸ P.incident_in_patch x e (Sym2.mem_mk_left _ _)⟩,
        ⟨y,he ▸ P.incident_in_patch y e (Sym2.mem_mk_right _ _)⟩,
        fun h => (show (G.induce P.retained).Adj x y from hxy).ne (congrArg Subtype.val h),
        Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
  choose D hV hE using hOne
  exact ⟨D,hV,hE⟩

/-- Glue independently fitted patches with a common exterior. Each
retained edge keeps the open arc assigned by its owner. -/
theorem exists_glued_fitted_drawings [Finite V] {s : SurfaceKind} [T2Space s.Space]
    (point : V ↪ s.Space) (disk : I → Set s.Space)
    (hDisj : Pairwise fun i j => Disjoint (disk i) (disk j))
    (hInside : ∀ i, (P.cuts i).inside.verts = point ⁻¹' disk i)
    (hRim : ∀ i, (P.cuts i).rim = point ⁻¹' discBd (disk i))
    (hExterior : P.exterior.verts = point ⁻¹' (⋃ i, discInt (disk i))ᶜ)
    (outside : SimpleDrawing s P.exterior.coe)
    (inside : ∀ i, SimpleDrawing s ((P.cuts i).inside.induce (P.cuts i).nodes).coe)
    (hOutsideV : ∀ x, (outside.vertex x).val = point x.val)
    (hOutsideE : ∀ e, (outside.edge e).val ⊆ (⋃ i, discInt (disk i))ᶜ)
    (hInsideV : ∀ i x, ((inside i).vertex x).val ∈ disk i)
    (hInsideBd : ∀ i x, ((inside i).vertex x).val ∈ discBd (disk i) ↔ x.val ∈ (P.cuts i).rim)
    (hInsideRim : ∀ i x, x.val ∈ (P.cuts i).rim → ((inside i).vertex x).val = point x.val)
    (hInsideE : ∀ i e, ((inside i).edge e).val ⊆ discInt (disk i)) :
    ∃ D : SimpleDrawing s (G.induce P.retained),
      (∀ x : P.patchVertices none, (D.vertex x.val).val = point x.val.val) ∧
      (∀ x : P.retained, (D.vertex x).val = point x.val ∨
        ∃ i, (D.vertex x).val ∈ disk i) ∧
      ∀ e (he : P.owner e = none),
        (D.edge e).val = (outside.edge (P.edgeInRetainedPiece none ⟨e,he⟩)).val := by
  let patch (i : I) : (P.cuts i).nodes ↪ s.Space :=
    (inside i).vertex.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨pos,hPosOut,hPosIn,hPosOut',hPosIn'⟩ :=
    P.exists_position_of_fitted_patches point disk hDisj hInside hRim hExterior patch
      hInsideV hInsideBd hInsideRim
  let draw : ∀ i, SimpleDrawing s (P.retainedPiece i).coe
    | none => outside
    | some i => inside i
  obtain ⟨F,hFV,hFE⟩ := P.exists_owned_drawings draw
  let region : Option I → Set s.Space
    | none => (⋃ i, discInt (disk i))ᶜ
    | some i => discInt (disk i)
  have hRegions : Pairwise fun i j => Disjoint (region i) (region j) := by
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ hp hq => hp (mem_iUnion.mpr ⟨j,hq⟩)
    · exact Set.disjoint_left.mpr fun _ hp hq => hq (mem_iUnion.mpr ⟨i,hp⟩)
    · exact (hDisj (fun h => hij (congrArg some h))).mono (discInt_subset _) (discInt_subset _)
  have hPosition : ∀ i x, ((F i).vertex x).val = pos x.val := by
    rintro (_ | i) x
    · exact (hFV none x).trans ((hOutsideV (P.vertexInRetainedPiece none x)).trans (hPosOut x).symm)
    · exact (hFV (some i) x).trans (hPosIn i x).symm
  have hEdges : ∀ i e, ((F i).edge e).val ⊆ region i := by
    rintro (_ | i) e
    · exact (hFE none e).symm ▸ hOutsideE (P.edgeInRetainedPiece none e)
    · exact (hFE (some i) e).symm ▸ hInsideE i (P.edgeInRetainedPiece (some i) e)
  have hVertices : ∀ i x, pos x ∈ region i → x ∈ P.patchVertices i := by
    rintro (_ | i) x hx
    · exact hPosOut' x hx
    · exact hPosIn' i x hx
  obtain ⟨D,hV,hE⟩ := P.glue_retained pos region hRegions F hPosition hEdges hVertices
  refine ⟨D,fun x => (hV x.val).trans (hPosOut x),?_,
    fun e he => (hE e none he).trans (hFE none ⟨e,he⟩)⟩
  intro x
  rw [hV x]
  by_cases hx : pos x ∈ ⋃ i, discInt (disk i)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨i,discInt_subset _ hi⟩
  · exact Or.inl (hPosOut ⟨x,hPosOut' x hx⟩)

end VortexEdgePartition

/-- The drawing and separation of a single fitted patch, still on its
original host vertex labels. -/
structure FittedVortexCrop {s : SurfaceKind} {V : Type} {G : SimpleGraph V}
    (D : TWDecomposition s.Space G) (disk : Set s.Space) (k : ℕ) where
  cut : LocalVortexCut G
  inside_eq : cut.inside = D.cropGraph disk
  rim_eq : cut.rim = D.boundary disk
  order_bound : (cut.keep ∩ cut.drop).ncard ≤ k
  cells : VortexEdgePartition.SmallCellCover cut
  drawing : SimpleDrawing s (cut.inside.induce cut.nodes).coe
  in_disk : ∀ x, (drawing.vertex x).val ∈ disk
  on_rim : ∀ x, (drawing.vertex x).val ∈ discBd disk ↔ x.val ∈ cut.rim
  rim_position : ∀ x, x.val ∈ cut.rim → (drawing.vertex x).val = D.drawing.point x.val
  edges_inside : ∀ e, (drawing.edge e).val ⊆ discInt disk

/-- The published local vortex-removal result produces a fitted patch
whose inside graph is exactly the edge-owned crop. -/
theorem TWLemma31.exists_fitted_patch (h31 : TWLemma31) (ext : SurfaceExternalInputs) :
    ∃ c > 0, ∀ {V : Type} [Finite V] {G : SimpleGraph V} {s : SurfaceKind}
      [T2Space s.Space] {hS : IsClosedSurface s.Space} {D : TWDecomposition s.Space G}
      {n θ : ℕ} (L : TWCroppedNest hS D n),
      ¬ HasK7Minor G → 18 ≤ θ → 12 * 18 ^ 2 + c ≤ n → L.cylindrical.IsTight θ →
      L.cylindrical.rendition.dec.VortexDepthAtMost L.cylindrical.vortex θ →
      Nonempty (FittedVortexCrop D L.disk (12 * θ * 17)) := by
  obtain ⟨c,hc,hCut⟩ := h31.exists_fitted_crop_cut ext
  refine ⟨c,hc,?_⟩
  intro V _ G s _ hS D n θ L hFree hθ hn hTight hDepth
  obtain ⟨C,P,hF,hB,hSize,⟨cells⟩,hDisk,hBd,hRim,hEdge⟩ :=
    hCut L hFree hθ hn hTight hDepth
  have transport (F : G.Subgraph) (hf : F = D.cropGraph L.disk) :
      ∃ R : SimpleDrawing s (F.induce C.nodes).coe,
        (∀ v, (R.vertex v).val ∈ L.disk) ∧
        (∀ v, (R.vertex v).val ∈ discBd L.disk ↔ v.val ∈ C.rim) ∧
        (∀ v, v.val ∈ C.rim → (R.vertex v).val = D.drawing.point v.val) ∧
        ∀ e, (R.edge e).val ⊆ discInt L.disk := by
    subst F
    exact ⟨P,hDisk,hBd,hRim,hEdge⟩
  obtain ⟨R,hR,hRB,hRR,hRE⟩ := transport C.inside hF
  exact ⟨⟨C,hF,hB,hSize,cells,R,hR,hRB,hRR,hRE⟩⟩

/-- An ambient decomposition preserves a literal core if its vertex
positions and its full core-edge arcs agree with the original drawing. -/
structure TWDecomposition.PreservesCore {s : SurfaceKind} {V : Type} {G : SimpleGraph V}
    {A₀ : Set V} (D : TWDecomposition s.Space (delete G A₀))
    (Q : LiteralDrawing G s) where
  avoid_apices : Disjoint Q.vertices A₀
  vertex_position : ∀ x : Q.vertices,
    D.drawing.point ⟨x.val,fun h => Set.disjoint_left.mp avoid_apices x.property h⟩ =
      (Q.drawing.vertex x).val
  edge_line : ∀ (x y : Q.vertices) (hxy : Q.graph.Adj x y),
    let a : ↥(A₀ᶜ) := ⟨x.val,fun h => Set.disjoint_left.mp avoid_apices x.property h⟩
    let b : ↥(A₀ᶜ) := ⟨y.val,fun h => Set.disjoint_left.mp avoid_apices y.property h⟩
    D.drawing.line ⟨s(a,b),Q.literal hxy⟩ = closure (Q.drawing.edge ⟨s(x,y),hxy⟩).val

/-- Assemble all fitted crops at once, preserving the literal core and its
orientation. The vertex and edge ownership also covers the empty crop family. -/
theorem TWDecomposition.cutResult_of_fitted_crops {V I : Type} [Finite V] [Fintype I]
    {s : SurfaceKind} [T2Space s.Space] {G : SimpleGraph V} {A₀ : Set V}
    {T : HostTangle G} (D : TWDecomposition s.Space (delete G A₀))
    (hS : IsClosedSurface s.Space) (disk : I → Set s.Space)
    (hDisk : ∀ i, IsClosedDisc (disk i)) (hDisj : Pairwise fun i j => Disjoint (disk i) (disk j))
    (hNoose : ∀ i C, C ∈ D.cells → Disjoint (discInt C) (discBd (disk i)))
    (hOne : ∀ C ∈ D.cells, (∀ i, ¬ C ⊆ disk i) → (D.cellEdges C).Subsingleton)
    {k b h : ℕ} (fit : ∀ i, FittedVortexCrop D (disk i) k)
    (hSeven : IsSevenConnected G) (hFree : ¬ HasK7Minor G) (hHeight : 4 ≤ h)
    (Q : LiteralDrawing G s) (hCore : D.PreservesCore Q)
    (hAvoid : ∀ i, Disjoint Q.drawing.drawing.U (disk i))
    (hConn : Q.graph.Connected) (hCellular : Q.drawing.drawing.IsTwoCell)
    (τ : RespectfulTangle Q.drawing.drawing) (hOrder : h ≤ τ.order)
    (hConformal : Q.Conformal T A₀ τ)
    (major : Set V) (hMajor : major ⊆ A₀) (hMajorCard : major.ncard ≤ if s = .sphere then 2 else 0)
    (designated : Set (Set s.Space)) (hFaces : designated ⊆ Q.drawing.drawing.R)
    (hFacesCard : designated.ncard ≤ b) (hOutside : Q.IncidenceOutsideFaces major designated) :
    Nonempty (VortexCutResult T s A₀ (A₀.ncard + Fintype.card I * k)
      (291 * 2 ^ (A₀.ncard + Fintype.card I * k)) b h) := by
  let P := D.edgePartition_of_crops disk hS hDisk hDisj hNoose (fun i => (fit i).cut)
    (fun i => (fit i).inside_eq) (fun i => (fit i).rim_eq)
  let Γ : Set s.Space := (⋃ i, discInt (disk i))ᶜ
  obtain ⟨outside,hOutsideV,hOutsideE⟩ := D.exists_cropExteriorDrawing hS disk hOne
  let patch (i : I) : (P.cuts i).nodes ↪ s.Space :=
    (fit i).drawing.vertex.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hInside (i) : (P.cuts i).inside.verts = D.drawing.point ⁻¹' disk i :=
    congrArg SimpleGraph.Subgraph.verts (fit i).inside_eq
  obtain ⟨pos,hPosOut,hPosIn,hPosOut',hPosIn'⟩ :=
    P.exists_position_of_fitted_patches D.drawing.point disk hDisj hInside
      (fun i => (fit i).rim_eq) rfl patch
      (fun i => (fit i).in_disk) (fun i => (fit i).on_rim) (fun i => (fit i).rim_position)
  let draw : ∀ i, SimpleDrawing s (P.retainedPiece i).coe
    | none => outside
    | some i => (fit i).drawing
  obtain ⟨F,hFV,hFE⟩ := P.exists_owned_drawings draw
  let region : Option I → Set s.Space
    | none => Γ
    | some i => discInt (disk i)
  have hRegions : Pairwise fun i j => Disjoint (region i) (region j) := by
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ hp hq => hp (mem_iUnion.mpr ⟨j,hq⟩)
    · exact Set.disjoint_left.mpr fun _ hp hq => hq (mem_iUnion.mpr ⟨i,hp⟩)
    · exact (hDisj (fun h => hij (congrArg some h))).mono (discInt_subset _) (discInt_subset _)
  have hPosition : ∀ i x, ((F i).vertex x).val = pos x.val := by
    rintro (_ | i) x
    · exact (hFV none x).trans ((hOutsideV (P.vertexInRetainedPiece none x)).trans (hPosOut x).symm)
    · exact (hFV (some i) x).trans (hPosIn i x).symm
  have hEdges : ∀ i e, ((F i).edge e).val ⊆ region i := by
    rintro (_ | i) e
    · rw [hFE none e]
      let f : (D.cropExterior disk).coe.edgeSet := P.edgeInRetainedPiece none e
      change (outside.edge f).val ⊆ Γ
      exact (hOutsideE f).symm ▸ sdiff_subset.trans (D.cropEdge_line_subset Γ f)
    · rw [hFE (some i) e]
      exact (fit i).edges_inside _
  have hVertices : ∀ i x, pos x ∈ region i → x ∈ P.patchVertices i := by
    rintro (_ | i) x hx
    · exact hPosOut' x hx
    · exact hPosIn' i x hx
  let lab (x : Q.vertices) : ↥(A₀ᶜ) :=
    ⟨x.val,fun h => Set.disjoint_left.mp hCore.avoid_apices x.property h⟩
  have hCoreV (x : Q.vertices) : D.drawing.point (lab x) = (Q.drawing.vertex x).val :=
    hCore.vertex_position x
  have hOutV (x : Q.vertices) : lab x ∈ P.exterior.verts := by
    change D.drawing.point (lab x) ∈ Γ
    rw [hCoreV]
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hAvoid i)
      (Q.drawing.drawing.V_subset_U (Q.drawing.vertex x).property) hi.1
  have hCoreKeep (x : Q.vertices) : lab x ∈ P.retained := by
    left
    refine ⟨hOutV x,?_⟩
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hxI : lab x ∈ (P.cuts i).inside.verts := by
      rw [← (P.cuts i).shores]
      exact Or.inl hi.1
    have hp : D.drawing.point (lab x) ∈ disk i := by
      rw [hInside] at hxI
      exact hxI
    exact Set.disjoint_left.mp (hAvoid i)
      (Q.drawing.drawing.V_subset_U (Q.drawing.vertex x).property) (hCoreV x ▸ hp)
  let incl : Q.graph →g (delete G A₀).induce P.retained :=
    ⟨fun x => ⟨lab x,hCoreKeep x⟩,fun h => Q.literal h⟩
  have hCoreOut (x y : Q.vertices) (hxy : Q.graph.Adj x y) :
      P.exterior.Adj (incl x).val (incl y).val := by
    let e : (delete G A₀).edgeSet := ⟨s(lab x,lab y),Q.literal hxy⟩
    refine ⟨e,?_,rfl⟩
    change D.drawing.line e ⊆ Γ
    rw [hCore.edge_line x y hxy]
    intro p hp hIn
    obtain ⟨i,hi⟩ := mem_iUnion.mp hIn
    have hU := closure_minimal
      (fun _ hq => ((Q.drawing.edge ⟨s(x,y),hxy⟩).property.2.1 hq).1)
      Q.drawing.drawing.isClosed_U hp
    exact Set.disjoint_left.mp (hAvoid i) hU hi.1
  refine P.cutResult_of_glued_patches (fun i => (fit i).order_bound) (fun i => (fit i).cells)
    hSeven hFree hHeight pos region hRegions F hPosition hEdges hVertices Q incl (fun _ => rfl)
    (fun x => (hPosOut ⟨incl x,hOutV x⟩).trans (hCoreV x)) hCoreOut ?_
    hConn hCellular τ hOrder hConformal major hMajor hMajorCard designated hFaces hFacesCard hOutside
  intro x y hxy ho
  let e : ((delete G A₀).induce P.retained).edgeSet := ⟨s(incl x,incl y),incl.map_adj hxy⟩
  let f : (delete G A₀).edgeSet := ⟨s(lab x,lab y),Q.literal hxy⟩
  have hEq : D.cropEdge Γ (P.edgeInRetainedPiece none ⟨e,ho⟩) = f :=
    Subtype.ext (P.edgeInRetainedPiece_eq none ⟨e,ho⟩)
  rw [hFE none ⟨e,ho⟩]
  let g : (D.cropExterior disk).coe.edgeSet := P.edgeInRetainedPiece none ⟨e,ho⟩
  change (outside.edge g).val = _
  refine (hOutsideE g).trans ?_
  change D.drawing.line (D.cropEdge Γ g) \ range D.drawing.point = _
  rw [hEq]
  have hLine : D.drawing.line f = closure (Q.drawing.edge ⟨s(x,y),hxy⟩).val :=
    hCore.edge_line x y hxy
  rw [← Q.drawing.drawing.closure_diff_V (Q.drawing.edge ⟨s(x,y),hxy⟩).property,hLine]
  ext p
  refine ⟨fun hp => ⟨hp.1,?_⟩,fun hp => ⟨hp.1,?_⟩⟩
  · intro hV
    obtain ⟨z,hz⟩ := Q.drawing.vertex.surjective ⟨p,hV⟩
    exact hp.2 ⟨lab z,(hCoreV z).trans (congrArg Subtype.val hz)⟩
  · rintro ⟨z,rfl⟩
    have hz : z ∈ f.val := (D.drawing.line_vertices f z).mp (hLine.symm ▸ hp.1)
    rcases Sym2.mem_iff.mp hz with hz | hz
    · exact hp.2 ((congrArg D.drawing.point hz).trans (hCoreV x) ▸ (Q.drawing.vertex x).property)
    · exact hp.2 ((congrArg D.drawing.point hz).trans (hCoreV y) ▸ (Q.drawing.vertex y).property)

/-- Apply vortex removal separately to finitely many tight crops and
glue their retained shores in the common apex-deleted drawing. -/
theorem TWLemma31.cutResult_of_tight_crops (h31 : TWLemma31) (ext : SurfaceExternalInputs) :
    ∃ c > 0, ∀ {V I : Type} [Finite V] [Fintype I]
      {s : SurfaceKind} [T2Space s.Space] {G : SimpleGraph V} {A₀ : Set V}
      {T : HostTangle G} (D : TWDecomposition s.Space (delete G A₀))
      (hS : IsClosedSurface s.Space) {n θ b h : ℕ}
      (L : I → TWCroppedNest hS D n),
      18 ≤ θ → 12 * 18 ^ 2 + c ≤ n →
      (∀ i, (L i).cylindrical.IsTight θ) →
      (∀ i, (L i).cylindrical.rendition.dec.VortexDepthAtMost (L i).cylindrical.vortex θ) →
      (Pairwise fun i j => Disjoint (L i).disk (L j).disk) →
      (∀ C ∈ D.cells, (∀ i, ¬ C ⊆ (L i).disk) → (D.cellEdges C).Subsingleton) →
      IsSevenConnected G → ¬ HasK7Minor G → 4 ≤ h →
      ∀ (Q : LiteralDrawing G s), D.PreservesCore Q →
        (∀ i, Disjoint Q.drawing.drawing.U (L i).disk) →
        Q.graph.Connected → Q.drawing.drawing.IsTwoCell →
        ∀ τ : RespectfulTangle Q.drawing.drawing, h ≤ τ.order → Q.Conformal T A₀ τ →
          ∀ major ⊆ A₀, major.ncard ≤ (if s = .sphere then 2 else 0) →
            ∀ designated ⊆ Q.drawing.drawing.R, designated.ncard ≤ b →
              Q.IncidenceOutsideFaces major designated →
                Nonempty (VortexCutResult T s A₀
                  (A₀.ncard + Fintype.card I * (12 * θ * 17))
                  (291 * 2 ^ (A₀.ncard + Fintype.card I * (12 * θ * 17))) b h) := by
  obtain ⟨c,hc,hFit⟩ := h31.exists_fitted_patch ext
  refine ⟨c,hc,?_⟩
  intro V I _ _ s _ G A₀ T D hS n θ b h L hθ hn hTight hDepth hDisj hOne
    hSeven hFree hHeight Q hCore hAvoid hConn hCellular τ hOrder hConformal
    major hMajor hMajorCard designated hFaces hFacesCard hOutside
  have hFree' : ¬ HasK7Minor (delete G A₀) := by
    let incl : delete G A₀ →g G := ⟨Subtype.val,fun h => h⟩
    exact fun h => hFree (h.trans ⟨MinorModel.ofHom incl Subtype.val_injective⟩)
  let patch (i : I) := (hFit (L i) hFree' hθ hn (hTight i) (hDepth i)).some
  exact D.cutResult_of_fitted_crops hS (fun i => (L i).disk) (fun i => (L i).closed)
    hDisj (fun i => (L i).noose) hOne patch hSeven hFree hHeight Q hCore hAvoid
    hConn hCellular τ hOrder hConformal major hMajor hMajorCard designated hFaces hFacesCard hOutside


end Paper2.Surfaces
