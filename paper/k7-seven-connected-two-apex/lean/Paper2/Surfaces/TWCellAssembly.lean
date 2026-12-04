module

public import Paper2.Surfaces.TWVortexFreeSide
import GraphMinor.GM14.WhitneyFaces

/-! Assemble the crossing drawing from the drawings of its cells, keeping
the host edge of each arc and the graph of each cell. -/

public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Surface Set Function GM09

/-- Draw the union of edge-disjoint subgraphs from their drawings in
closed cells. The resulting decomposition realises exactly the given
subgraph in each cell. -/
theorem TWDecomposition.exists_of_cell_drawings {S V I : Type} [TopologicalSpace S]
    [T2Space S] {G : SimpleGraph V}
    (F : I → G.Subgraph) (disk : I → Set S) (hDisc : ∀ i, IsClosedDisc (disk i))
    (point : V ↪ S)
    (hContact : Pairwise fun i j => disk i ∩ disk j ⊆ discBd (disk i) ∩ range point)
    (hVerts : ∀ i, point ⁻¹' disk i = (F i).verts)
    (hOwner : ∀ e : G.edgeSet, ∃! i, e.val ∈ (F i).edgeSet)
    (P : ∀ i, TWCrossingDrawing S (F i).coe)
    (hPoint : ∀ i (x : (F i).verts), (P i).point x = point x.val)
    (hLine : ∀ i e, (P i).line e ⊆ disk i)
    (hOpen : ∀ i e, (P i).line e \ range (P i).point ⊆ discInt (disk i)) :
    ∃ D : TWDecomposition S G, D.cells = range disk ∧ D.drawing.point = point ∧
      (∀ i, D.cellSubgraph (disk i) = F i) ∧
      ∀ i (e : (F i).coe.edgeSet), D.drawing.line ((F i).hom.mapEdgeSet e) = (P i).line e := by
  classical
  let owner (e : G.edgeSet) := (hOwner e).exists.choose
  have hOwn (e : G.edgeSet) (i : I) : e.val ∈ (F i).edgeSet ↔ owner e = i := by
    have hMem := (hOwner e).exists.choose_spec
    obtain ⟨j,_,h⟩ := hOwner e
    exact ⟨fun hi => (h _ hMem).trans (h _ hi).symm,fun he => he ▸ hMem⟩
  have hLift (e : G.edgeSet) : ∃ f : (F (owner e)).coe.edgeSet,
      Sym2.map Subtype.val f.val = e.val := by
    have he := (hOwn e _).mpr rfl
    rw [← Subgraph.image_coe_edgeSet_coe] at he
    obtain ⟨f,hf,hEq⟩ := he
    exact ⟨⟨f,hf⟩,hEq⟩
  choose lift hLiftEq using hLift
  have castLabel (i j : I) (h : i = j) (e : (F i).coe.edgeSet) :
      Sym2.map Subtype.val (h ▸ e : (F j).coe.edgeSet).val = Sym2.map Subtype.val e.val := by
    subst j
    rfl
  have castLine (i j : I) (h : i = j) (e : (F i).coe.edgeSet) :
      (P j).line (h ▸ e) = (P i).line e := by
    subst j
    rfl
  let line (e : G.edgeSet) := (P (owner e)).line (lift e)
  have lineVerts (e : G.edgeSet) (x : V) : point x ∈ line e ↔ x ∈ e.val := by
    have hMem (z : (F (owner e)).verts) : z ∈ (lift e).val ↔ z.val ∈ e.val := by
      rw [← hLiftEq e,Sym2.mem_map]
      exact ⟨fun h => ⟨z,h,rfl⟩,fun ⟨y,hy,he⟩ => Subtype.val_injective he ▸ hy⟩
    constructor
    · intro hx
      have hV : x ∈ (F (owner e)).verts := hVerts (owner e) ▸ hLine _ _ hx
      let z : (F (owner e)).verts := ⟨x,hV⟩
      exact (hMem z).mp (((P _).line_vertices _ _).mp ((hPoint _ z).symm ▸ hx))
    · intro hx
      have hV : x ∈ (F (owner e)).verts :=
        (F _).mem_verts_of_mem_edge ((hOwn e _).mpr rfl) hx
      let z : (F (owner e)).verts := ⟨x,hV⟩
      exact hPoint _ z ▸ ((P _).line_vertices _ _).mpr ((hMem z).mpr hx)
  have lineEnds (e : G.edgeSet) {x y : V} (he : e.val = s(x,y)) :
      IsLineWithEnds (line e) (point x) (point y) := by
    have hE := (F (owner e)).mem_edgeSet.mp (he ▸ (hOwn e _).mpr rfl)
    let a : (F (owner e)).verts := ⟨x,(F _).edge_vert hE⟩
    let b : (F (owner e)).verts := ⟨y,(F _).edge_vert ((F _).symm.symm _ _ hE)⟩
    have hPair : (lift e).val = s(a,b) :=
      Sym2.map.injective Subtype.val_injective ((hLiftEq e).trans he)
    exact hPoint _ a ▸ hPoint _ b ▸ (P _).ends _ hPair
  have lineOpen (e : G.edgeSet) : line e \ range point ⊆ discInt (disk (owner e)) :=
    fun x hx => hOpen _ _ ⟨hx.1,fun ⟨y,hy⟩ => hx.2 ⟨y.val,(hPoint _ y).symm.trans hy⟩⟩
  have lineInt (e : G.edgeSet) : (line e \ range point).Nonempty := by
    obtain ⟨⟨x,y⟩,h⟩ := e
    let e : G.edgeSet := ⟨s(x,y),h⟩
    obtain ⟨p,hp⟩ := GM14.Whitney.line_interior_nonempty (lineEnds e rfl)
    refine ⟨p,hp.1,?_⟩
    rintro ⟨z,rfl⟩
    exact hp.2 (Sym2.mem_iff.mp ((lineVerts e z).mp hp.1) |>.imp
      (congrArg point) (congrArg point))
  let draw : TWCrossingDrawing S G := {
    point := point
    line := line
    ends := lineEnds
    line_vertices := lineVerts
    finite_crossings := by
      intro e f hne
      by_cases he : owner e = owner f
      · let E : (F (owner f)).coe.edgeSet := he ▸ lift e
        have hE : Sym2.map Subtype.val E.val = e.val :=
          (castLabel _ _ he (lift e)).trans (hLiftEq e)
        have hn : E ≠ lift f := fun h => hne (Subtype.ext (hE.symm.trans
          ((congrArg (fun d : (F (owner f)).coe.edgeSet => Sym2.map Subtype.val d.val) h).trans (hLiftEq f))))
        have hLineE : (P (owner f)).line E = line e := castLine _ _ he (lift e)
        apply ((P (owner f)).finite_crossings hn).subset
        rintro p ⟨hp,hq⟩
        have hRange : range (P (owner f)).point ⊆ range point := by
          rintro _ ⟨x,rfl⟩
          exact ⟨x.val,(hPoint _ x).symm⟩
        exact ⟨⟨hLineE.symm ▸ hp.1,fun h => hp.2 (hRange h)⟩,hq.1,fun h => hq.2 (hRange h)⟩
      · apply finite_empty.subset
        rintro p ⟨hp,hq⟩
        exact hp.2 ((hContact he ⟨hLine _ _ hp.1,hLine _ _ hq.1⟩).2) }
  let D : TWDecomposition S G := {
    drawing := draw
    cells := range disk
    closedDisc := by rintro _ ⟨i,rfl⟩; exact hDisc i
    disjoint_interiors := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
      exact Set.disjoint_left.mpr fun x hi hj =>
        hi.2 (hContact (fun h => hn (congrArg disk h)) ⟨hi.1,hj.1⟩).1
    boundary_vertices := by
      rintro _ ⟨i,rfl⟩ x ⟨hx,hV | hE⟩
      · exact hV
      · obtain ⟨e,he⟩ := mem_iUnion.mp hE
        by_contra h
        by_cases ho : i = owner e
        · exact (lineOpen e ⟨he,h⟩).2 (ho ▸ hx)
        · exact h ((hContact ho ⟨discBd_subset _ hx,hLine _ _ he⟩).2)
    meet_vertices := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
      exact fun _ hx => (hContact (fun h => hn (congrArg disk h)) hx).2
    edges_in_cells := fun e => ⟨disk (owner e),mem_range_self _,lineOpen e⟩ }
  refine ⟨D,rfl,rfl,?_,?_⟩
  · intro i
    apply Subgraph.ext (hVerts i)
    ext x y
    constructor
    · rintro ⟨e,he,hxy⟩
      have hEq : owner e = i := by
        by_contra h
        obtain ⟨p,hp⟩ := lineInt e
        exact (lineOpen e hp).2 ((hContact h ⟨hLine _ _ hp.1,he hp.1⟩).1)
      exact (F i).mem_edgeSet.mp (hxy ▸ (hOwn e i).mpr hEq)
    · intro h
      let e : G.edgeSet := ⟨s(x,y),(F i).adj_sub h⟩
      exact ⟨e,((hOwn e i).mp ((F i).mem_edgeSet.mpr h)) ▸ hLine _ (lift e),rfl⟩
  · intro i e
    let f := (F i).hom.mapEdgeSet e
    have hMem : f.val ∈ (F i).edgeSet := by
      change e.val ∈ Sym2.map Subtype.val ⁻¹' (F i).edgeSet
      rw [← Subgraph.edgeSet_coe]
      exact e.property
    have h : owner f = i := (hOwn f i).mp hMem
    change (P (owner f)).line (lift f) = (P i).line e
    have hE : (h ▸ lift f : (F i).coe.edgeSet) = e := by
      apply Subtype.ext
      apply Sym2.map.injective Subtype.val_injective
      exact (castLabel _ _ h (lift f)).trans (hLiftEq f)
    exact (castLine _ _ h (lift f)).symm.trans (congrArg (P i).line hE)

end Paper2.Surfaces
