module

public import Paper2.Surfaces.ArrangementTorsoCut
public import Paper2.Surfaces.TWPatchTransport

/-! Combine separately refitted collars using literal edge ownership in
the fixed torso drawing. -/

public section

namespace Paper2.Surfaces.ApexSegregation

open GraphMinor Surface Set SimpleGraph

variable {V I J : Type} [Finite V] [Fintype J] {G : SimpleGraph V} {A : Set V}
  {T : HostTangle G} {s : SurfaceKind} [T2Space s.Space]
  (S : ApexSegregation G A I) (ordinary : Set I)
  (D : TWCrossingDrawing s.Space (S.torso ordinary))

/-- Assemble independently fitted torso patches, preserve the literal
core and lift the resulting drawing to the original host. -/
theorem cutResult_of_literal_patches {k b h : ℕ}
    (disk : J → Set s.Space)
    (hDisj : Pairwise fun i j => Disjoint (disk i) (disk j))
    (hSides : ∀ i e, D.line e ⊆ disk i ∨ Disjoint (D.line e) (discInt (disk i)))
    (hSimple : Pairwise fun e f : (D.literalExterior disk).coe.edgeSet =>
      Disjoint (D.line ((D.literalExterior disk).hom.mapEdgeSet e) \ range D.point)
        (D.line ((D.literalExterior disk).hom.mapEdgeSet f) \ range D.point))
    (fit : ∀ i, LiteralFittedCrop D (disk i) k)
    (hCover : ∀ x ∉ A, ∃ i, x ∈ (S.society i).verts)
    (hSmall : ∀ i ∈ ordinary, (S.boundary i).ncard ≤ 3)
    (hSeven : IsSevenConnected G) (hFree : ¬ HasK7Minor G) (hHeight : 4 ≤ h)
    (Q : LiteralDrawing G s) (f : Q.graph →g S.torso ordinary)
    (hLabel : ∀ x, (f x).val = x.val)
    (hVertex : ∀ x, D.point (f x) = (Q.drawing.vertex x).val)
    (hLine : ∀ e : Q.graph.edgeSet, D.line (f.mapEdgeSet e) = closure (Q.drawing.edge e).val)
    (hAvoid : ∀ i, Disjoint Q.drawing.drawing.U (disk i))
    (hConn : Q.graph.Connected) (hCellular : Q.drawing.drawing.IsTwoCell)
    (τ : RespectfulTangle Q.drawing.drawing) (hOrder : h ≤ τ.order)
    (hConformal : Q.Conformal T A τ)
    (major : Set V) (hMajor : major ⊆ A) (hMajorCard : major.ncard ≤ if s = .sphere then 2 else 0)
    (designated : Set (Set s.Space)) (hFaces : designated ⊆ Q.drawing.drawing.R)
    (hFacesCard : designated.ncard ≤ b) (hOutside : Q.IncidenceOutsideFaces major designated)
    (hPosition : ∀ x : S.torsoVertices ordinary, x.val ∈ Q.vertices ∨
      ∃ r ∈ designated, D.point x ∈ r)
    (hDiskFaces : ∀ i, ∃ r ∈ designated, disk i ⊆ r) :
    ∃ C : VortexCutResult T s A (A.ncard + Fintype.card J * k)
      (291 * 2 ^ (A.ncard + Fintype.card J * k)) b h, C.VerticesInCoreOrFaces := by
  let P := D.literalPartition disk hDisj hSides (fun i => (fit i).cut)
    (fun i => (fit i).inside_eq) (fun i => (fit i).rim_eq)
  let Γ := (⋃ i, discInt (disk i))ᶜ
  obtain ⟨outside,hOutV,hOutE⟩ := D.exists_literalExteriorDrawing disk hSimple
  have hOutsideE (e : (D.literalExterior disk).coe.edgeSet) : (outside.edge e).val ⊆ Γ := by
    rw [hOutE]
    refine sdiff_subset.trans ((D.regionGraph_edge_iff Γ _).mp ?_)
    obtain ⟨⟨x,y⟩,hxy⟩ := e
    exact Subgraph.mem_edgeSet.mpr hxy.1
  have hInside (i : J) : (P.cuts i).inside.verts = D.point ⁻¹' disk i :=
    congrArg SimpleGraph.Subgraph.verts (fit i).inside_eq
  obtain ⟨F,hFV,hPos,hFE⟩ := P.exists_glued_fitted_drawings D.point disk hDisj hInside
    (fun i => (fit i).rim_eq) rfl outside (fun i => (fit i).drawing) hOutV hOutsideE
      (fun i => (fit i).in_disk) (fun i => (fit i).on_rim)
      (fun i => (fit i).rim_position) (fun i => (fit i).edges_inside)
  have hV (x : Q.vertices) (i : J) : D.point (f x) ∉ disk i :=
    fun h => Set.disjoint_left.mp (hAvoid i)
      (Q.drawing.drawing.V_subset_U (Q.drawing.vertex x).property) (hVertex x ▸ h)
  have hExt (x : Q.vertices) : f x ∈ P.exterior.verts := by
    change D.point (f x) ∉ ⋃ i, discInt (disk i)
    rintro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hV x i hi.1
  have hRetained (x : Q.vertices) : f x ∈ P.retained := by
    left
    refine ⟨hExt x,?_⟩
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply hV x i
    show f x ∈ D.point ⁻¹' disk i
    rw [← hInside i,← (P.cuts i).shores]
    exact Or.inl hi.1
  let incl : Q.graph →g (S.torso ordinary).induce P.retained :=
    ⟨fun x => ⟨f x,hRetained x⟩,fun h => f.map_adj h⟩
  have hOpen (e : Q.graph.edgeSet) :
      D.line (f.mapEdgeSet e) \ range D.point = (Q.drawing.edge e).val := by
    refine Eq.trans ?_ (Q.drawing.drawing.closure_diff_V (Q.drawing.edge e).property)
    rw [hLine]
    ext p
    refine ⟨fun hp => ⟨hp.1,?_⟩,fun hp => ⟨hp.1,?_⟩⟩
    · intro hP
      obtain ⟨x,hx⟩ := Q.drawing.vertex.surjective ⟨p,hP⟩
      exact hp.2 ⟨f x,(hVertex x).trans (congrArg Subtype.val hx)⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy,hxy⟩ := Sym2.mem_map.mp
        ((D.line_vertices (f.mapEdgeSet e) x).mp (hLine e ▸ hp.1))
      exact hp.2 (by rw [← hxy,hVertex]; exact (Q.drawing.vertex y).property)
  refine S.cutResult_of_retained_torso ordinary P hCover hSmall (fun i => (fit i).order_bound)
    (fun i => (fit i).cells) hSeven hFree hHeight F Q incl hLabel
    (fun x => (hFV ⟨incl x,hExt x⟩).trans (hVertex x)) ?_ hConn hCellular τ hOrder hConformal
    major hMajor hMajorCard designated hFaces hFacesCard hOutside ?_
  · intro x y hxy
    let e : Q.graph.edgeSet := ⟨s(x,y),hxy⟩
    let e' : ((S.torso ordinary).induce P.retained).edgeSet := ⟨s(incl x,incl y),incl.map_adj hxy⟩
    have hAvoidLine (i : J) : Disjoint (D.line (f.mapEdgeSet e)) (disk i) := by
      rw [hLine]
      exact (hAvoid i).mono_left (Q.drawing.drawing.closure_subset_U (Q.drawing.edge e).property)
    have hOwn : P.owner e' = none := by
      apply (P.owner_eq_iff e' none).mpr
      refine ⟨⟨f.mapEdgeSet e,?_,rfl⟩,?_⟩
      · intro p hp hDisk
        obtain ⟨i,hi⟩ := mem_iUnion.mp hDisk
        exact Set.disjoint_left.mp (hAvoidLine i) hp hi.1
      · rintro i ⟨g,hg,hgEq⟩
        have hEq : g = f.mapEdgeSet e := Subtype.ext hgEq
        subst g
        exact hV x i (hg (D.ends (f.mapEdgeSet e) rfl).left_mem)
    have hEq : (D.literalExterior disk).hom.mapEdgeSet (P.edgeInRetainedPiece none ⟨e',hOwn⟩)
        = f.mapEdgeSet e := Subtype.ext (P.edgeInRetainedPiece_eq none ⟨e',hOwn⟩)
    exact (hFE e' hOwn).trans ((hOutE _).trans (by rw [hEq]; exact hOpen e))
  · intro x
    rcases hPos x with hx | ⟨i,hi⟩
    · rw [hx]
      exact hPosition x.val
    · obtain ⟨r,hr,hsub⟩ := hDiskFaces i
      exact Or.inr ⟨r,hr,hsub hi⟩

end Paper2.Surfaces.ApexSegregation
