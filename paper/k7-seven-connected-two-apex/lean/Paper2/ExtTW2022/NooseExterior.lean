module

public import Paper2.ExtTW2022.BoundaryOrderTransfer
public import GraphMinor.GM14.AnnulusRural
import GraphMinor.GM16.FiniteLineGraphDrawing
import GraphMinor.GM07.MatchDiscs

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- Split the retained vertices and edges of a clean rendition at a
disc boundary avoiding open edge arcs. Edges joining two boundary
vertices are assigned by their arcs. The exterior keeps its drawing. -/
theorem exists_noose_separation_with_drawing {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hV : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ range R.point) (W : Set V) :
    ∃ (A B : Graph V (Sym2 V)) (Y : GraphDrawing B S),
      GM06.IsGraphSeparation ((Graph.ofSimpleGraph G).induce W) A B ∧
      A.vertexSet = W ∩ R.rendition.dec.discVertices Δ ∧
      B.vertexSet = W \ R.rendition.dec.discVertices (discInt Δ) ∧
      (∀ e ∈ A.edgeSet, ∃ f : G.edgeSet, f.val = e ∧
        ((R.rendition.dec.drawing.line f \ range R.point) ∩ Δ).Nonempty) ∧
      Y.drawing.U ⊆ R.rendition.disk \ discInt Δ ∧
      (∀ v : B.vertexSet, (Y.iso.vertexEquiv v).val = R.point v.val) ∧
      (W = univ → R.support \ discInt Δ ⊆ Y.drawing.U) ∧ Y.drawing.U ⊆ R.support ∧
      ∀ (e : B.edgeSet) (f : G.edgeSet), f.val = e.val →
        closure (Y.iso.edgeEquiv e).val = R.rendition.dec.drawing.line f := by
  classical
  let D := R.rendition.dec.drawing
  let H := Graph.ofSimpleGraph G
  let I : Set (Sym2 V) := {e | ∃ f : G.edgeSet, f.val = e ∧
    ((D.line f \ range D.point) ∩ Δ).Nonempty}
  let P := W ∩ R.rendition.dec.discVertices Δ
  let Q := W \ R.rendition.dec.discVertices (discInt Δ)
  let A := (H.induce P).restrict I
  let B := (H.induce Q).deleteEdges I
  have hP : P ⊆ W := inter_subset_left
  have hQ : Q ⊆ W := sdiff_subset
  have hLink {e : Sym2 V} {x y : V} (h : H.IsLink e x y) :
      e = s(x,y) ∧ G.Adj x y := by
    obtain ⟨rfl, he⟩ := (Graph.ofSimpleGraph_isLink G e x y).mp h
    exact ⟨rfl, G.mem_edgeSet.mp he⟩
  have hNoInside (f : G.edgeSet) (hf : f.val ∉ I) : D.line f ⊆ (discInt Δ)ᶜ := by
    obtain ⟨⟨x,y⟩,hxy⟩ := f
    apply GM07.line_subset_of_inner (D.ends (x := x) (y := y) ⟨_,hxy⟩ rfl)
      (hΔ.isOpen_discInt (fun z => (hS.2.2 z).isManifoldPoint)).isClosed_compl
    rintro z ⟨hz, hn⟩ hInt
    apply hf
    refine ⟨⟨_,hxy⟩,rfl,z,⟨hz,?_⟩,hInt.1⟩
    rintro ⟨v,rfl⟩
    exact hn ((Sym2.mem_iff.mp ((D.line_vertices _ _).mp hz)).imp
      (congrArg D.point) (congrArg D.point))
  have hEndsP {e : Sym2 V} {x y : V} (h : H.IsLink e x y) (he : e ∈ I)
      (hx : x ∈ W) (hy : y ∈ W) : x ∈ P ∧ y ∈ P := by
    obtain ⟨f,hf,hM⟩ := he
    have hLine := D.ends f (hf.trans (hLink h).1)
    have hSub := edge_ends_in_disc_of_open_arc_meets hS D hΔ hBd f hM
    exact ⟨⟨hx,hSub hLine.left_mem⟩,⟨hy,hSub hLine.right_mem⟩⟩
  have hEndsQ {e : Sym2 V} {x y : V} (h : H.IsLink e x y) (he : e ∉ I)
      (hx : x ∈ W) (hy : y ∈ W) : x ∈ Q ∧ y ∈ Q := by
    let f : G.edgeSet := ⟨e,(hLink h).1.symm ▸ G.mem_edgeSet.mpr (hLink h).2⟩
    have hLine := D.ends f (hLink h).1
    exact ⟨⟨hx,hNoInside f he hLine.left_mem⟩,⟨hy,hNoInside f he hLine.right_mem⟩⟩
  have hA : A ≤ H.induce W :=
    Graph.restrict_le.trans ⟨hP, fun _ _ _ h => ⟨h.1,hP h.2.1,hP h.2.2⟩⟩
  have hB : B ≤ H.induce W :=
    Graph.deleteEdges_le.trans ⟨hQ, fun _ _ _ h => ⟨h.1,hQ h.2.1,hQ h.2.2⟩⟩
  have hSep : GM06.IsGraphSeparation (H.induce W) A B := by
    refine ⟨hA,hB,?_,?_,?_⟩
    · change P ∪ Q = W
      ext v
      change (v ∈ W ∧ D.point v ∈ Δ) ∨ (v ∈ W ∧ D.point v ∉ discInt Δ) ↔ v ∈ W
      refine ⟨fun h => h.elim And.left And.left, fun hv => ?_⟩
      by_cases h : D.point v ∈ Δ
      · exact Or.inl ⟨hv,h⟩
      · exact Or.inr ⟨hv,fun hi => h hi.1⟩
    · refine subset_antisymm (union_subset hA.edgeSet_mono hB.edgeSet_mono) ?_
      intro e he
      obtain ⟨x,y,h,hx,hy⟩ := he
      by_cases hI : e ∈ I
      · exact Or.inl ⟨⟨x,y,h,hEndsP h hI hx hy⟩,hI⟩
      · exact Or.inr ⟨⟨x,y,h,hEndsQ h hI hx hy⟩,hI⟩
    · exact Set.disjoint_left.mpr fun _ hA hB => hB.2 hA.2
  have hGe {e : Sym2 V} (he : e ∈ B.edgeSet) : e ∈ G.edgeSet := by
    obtain ⟨x,y,h⟩ := B.exists_isLink_of_mem_edgeSet he
    have h' := hLink (hB.isLink_mono h).1
    exact h'.1.symm ▸ G.mem_edgeSet.mpr h'.2
  let line (e : Sym2 V) : Set S := if he : e ∈ G.edgeSet then D.line ⟨e,he⟩ else ∅
  have heLine {e : Sym2 V} (he : e ∈ G.edgeSet) : line e = D.line ⟨e,he⟩ :=
    dite_eq_left he
  have hEndsB {e : Sym2 V} (he : e ∈ B.edgeSet) {v : V} (h : v ∈ e) : v ∈ B.vertexSet := by
    obtain ⟨x,y,hxy⟩ := B.exists_isLink_of_mem_edgeSet he
    rcases Sym2.mem_iff.mp ((hLink (hB.isLink_mono hxy).1).1 ▸ h) with rfl | rfl
    · exact hxy.left_mem
    · exact hxy.right_mem
  have hCurve {e : Sym2 V} (he : e ∈ B.edgeSet) : line e ⊆ R.rendition.disk \ discInt Δ := by
    rw [heLine (hGe he)]
    exact subset_inter
      (fun _ hz => R.rendition.drawing_le (Or.inr (mem_iUnion.mpr ⟨_,hz⟩)))
      (hNoInside ⟨e,hGe he⟩ he.2)
  have hNoLoop (e : Sym2 V) (v : V) : ¬ B.IsLoopAt e v :=
    fun h => G.loopless.irrefl v (hLink (hB.isLink_mono h).1).2
  have hLine (e : Sym2 V) (he : e ∈ B.edgeSet) (a b : V) (hab : B.IsLink e a b) :
      IsLineWithEnds (line e) (D.point a) (D.point b) := by
    rw [heLine (hGe he)]
    exact D.ends _ ((hLink (hB.isLink_mono hab).1).1)
  have hInc (e : Sym2 V) (he : e ∈ B.edgeSet) (v : V) (_ : v ∈ B.vertexSet)
      (hpt : D.point v ∈ line e) : B.Inc e v := by
    rw [heLine (hGe he)] at hpt
    obtain ⟨x,y,hxy⟩ := B.exists_isLink_of_mem_edgeSet he
    have hv' := (D.line_vertices _ v).mp hpt
    change v ∈ e at hv'
    rw [(hLink (hB.isLink_mono hxy).1).1] at hv'
    rcases Sym2.mem_iff.mp hv' with rfl | rfl
    · exact hxy.inc_left
    · exact hxy.inc_right
  have hMeet (e : Sym2 V) (he : e ∈ B.edgeSet) (f : Sym2 V) (hf : f ∈ B.edgeSet)
      (hne : e ≠ f) : line e ∩ line f ⊆ D.point '' B.vertexSet := by
    intro z hz
    rw [heLine (hGe he),heLine (hGe hf)] at hz
    by_cases hPt : z ∈ range D.point
    · obtain ⟨v,rfl⟩ := hPt
      exact mem_image_of_mem D.point (hEndsB he ((D.line_vertices _ _).mp hz.1))
    · have hCross := crossing_edges_mem_vortex hClean
        (fun h => hne (congrArg Subtype.val h)) hz.1 hz.2 hPt
      exact (he.2 ⟨⟨e,hGe he⟩,rfl,z,⟨hz.1,hPt⟩,hV (hCross.1 hz.1)⟩).elim
  obtain ⟨Y, hYV, hVtx, hYEdge⟩ := GM16.exists_graphDrawing_of_finite_lines B (Set.toFinite _)
    (Set.toFinite _) D.point D.point.injective.injOn line hNoLoop hLine hInc hMeet
  refine ⟨A,B,Y,hSep,rfl,rfl,fun _ he => he.2,?_,hVtx,?_,?_,?_⟩
  · rw [Y.drawing.U_eq, hYV]
    apply union_subset
    · rintro z ⟨v,hv,rfl⟩
      exact ⟨R.rendition.drawing_le (Or.inl (mem_range_self _)),hv.2⟩
    · refine iUnion₂_subset fun e he => ?_
      obtain ⟨a,ha⟩ := Y.iso.edgeEquiv.surjective ⟨e,he⟩
      have heq : (Y.iso.edgeEquiv a).val = e := congrArg Subtype.val ha
      exact heq ▸ ((hYEdge a).symm ▸ hCurve a.property)
  · intro hW z ⟨hz,hzOut⟩
    have hDrawV {v : V} (hv : D.point v ∉ discInt Δ) : D.point v ∈ Y.drawing.U :=
      Y.drawing.V_subset_U (hYV ▸ mem_image_of_mem D.point (show v ∈ B.vertexSet from
        ⟨hW.symm ▸ mem_univ v,hv⟩))
    by_cases hZ : z ∈ range D.point
    · obtain ⟨v,rfl⟩ := hZ
      exact hDrawV hzOut
    have hzE : z ∈ ⋃ e, D.line e := hz.resolve_left hZ
    obtain ⟨f,hf⟩ := mem_iUnion.mp hzE
    have hfI : f.val ∉ I := by
      rintro ⟨g,hg,hgM⟩
      have hg' : g = f := Subtype.ext hg
      have hD := edge_ends_in_disc_of_open_arc_meets hS D hΔ hBd f (hg' ▸ hgM) hf
      exact hZ (hBd ⟨by by_contra h; exact hzOut ⟨hD,h⟩,hz⟩)
    have hfB : f.val ∈ B.edgeSet := by
      obtain ⟨⟨a,b⟩,hab⟩ := f
      have hLink : H.IsLink s(a,b) a b := (Graph.ofSimpleGraph_isLink G _ _ _).mpr ⟨rfl,hab⟩
      exact ⟨⟨a,b,hLink,hEndsQ hLink hfI (hW.symm ▸ mem_univ a)
        (hW.symm ▸ mem_univ b)⟩,hfI⟩
    refine Y.drawing.closure_subset_U (Y.iso.edgeEquiv ⟨_,hfB⟩).property ?_
    rw [hYEdge ⟨_,hfB⟩, heLine (hGe hfB)]
    exact hf

  · rw [Y.drawing.U_eq,hYV]
    refine union_subset (fun z hz => Or.inl (image_subset_range _ _ hz)) ?_
    refine iUnion₂_subset fun e he => ?_
    obtain ⟨a,ha⟩ := Y.iso.edgeEquiv.surjective ⟨e,he⟩
    have heq : (Y.iso.edgeEquiv a).val = e := congrArg Subtype.val ha
    rw [← heq,hYEdge a,heLine (hGe a.property)]
    exact fun z hz => Or.inr (mem_iUnion.mpr ⟨_,hz⟩)
  · intro e f h
    rw [hYEdge e, heLine (hGe e.property), show (⟨e.val, hGe e.property⟩ : G.edgeSet) = f from
      Subtype.ext h.symm]

end Paper2.ExtTW2022
