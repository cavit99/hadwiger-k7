module

public import Paper2.Surfaces.TWCropOwnership
public import Paper2.Surfaces.ArcDrawing
import GraphMinor.GM11.RadialChord
import GraphMinor.Surface.DiscMerge

/-! Recover the unchanged open edge arcs of the exterior after cropping. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Function

/-- A crossing drawing whose open edges are disjoint supplies a labelled
simple drawing with the same vertex positions and open arcs. -/
theorem TWCrossingDrawing.exists_simpleDrawing {s : SurfaceKind} [T2Space s.Space]
    {V : Type} [Finite V] {G : SimpleGraph V} (D : TWCrossingDrawing s.Space G)
    (hDisj : Pairwise fun e f => Disjoint (D.line e \ range D.point) (D.line f \ range D.point)) :
    ∃ Q : SimpleDrawing s G, (∀ x, (Q.vertex x).val = D.point x) ∧
      ∀ e, (Q.edge e).val = D.line e \ range D.point := by
  have hEnds (e : G.edgeSet) : ∃ x y, e.val = s(x,y) := by
    obtain ⟨⟨x,y⟩,_⟩ := e
    exact ⟨x,y,rfl⟩
  choose u v huv using hEnds
  choose a ha hRange hu hv using fun e => (D.ends e (huv e)).exists_arc
  have hOpen (e : G.edgeSet) : a e '' arcInterior = D.line e \ range D.point := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨hRange e ▸ mem_range_self _,?_⟩
      rintro ⟨w,hw⟩
      have hw' : w = u e ∨ w = v e := by
        apply Sym2.mem_iff.mp
        rw [← huv e,← D.line_vertices]
        exact hw.symm ▸ (hRange e ▸ mem_range_self t)
      rcases hw' with rfl | rfl
      · have h := (ha e).2 (hw.symm.trans (hu e).symm)
        exact (ne_of_gt ht.1) (congrArg Subtype.val h)
      · have h := (ha e).2 (hw.symm.trans (hv e).symm)
        exact (ne_of_lt ht.2) (congrArg Subtype.val h)
    · rintro ⟨hx,hOff⟩
      obtain ⟨t,rfl⟩ := (hRange e).symm ▸ hx
      rcases ArcLayout.endpoint_or_interior t with rfl | rfl | ht
      · exact (hOff ⟨u e,(hu e).symm⟩).elim
      · exact (hOff ⟨v e,(hv e).symm⟩).elim
      · exact ⟨t,ht,rfl⟩
  let A : ArcLayout s (fun (x : V) (e : G.edgeSet) => x ∈ e.val) := {
    point := D.point
    first := u
    last := v
    incident := fun x e => (huv e).symm ▸ Sym2.mem_iff
    arc := a
    continuous := fun e => (ha e).1
    injective := fun e => (ha e).2
    at_first := hu
    at_last := hv
    avoids_vertices := fun e => hOpen e ▸ disjoint_sdiff_left
    disjoint := fun _ _ h => (hDisj h).mono (hOpen _).subset (hOpen _).subset }
  exact ⟨A.toLabelledDrawing,fun _ => rfl,hOpen⟩

/-- If every cell carrying an exterior edge owns at most one edge,
the exterior has a simple drawing with the original positions. -/
theorem TWDecomposition.exists_cropExteriorDrawing {s : SurfaceKind} [T2Space s.Space]
    {V I : Type} [Finite V] {G : SimpleGraph V} (D : TWDecomposition s.Space G)
    (hS : IsClosedSurface s.Space) (disk : I → Set s.Space)
    (hOne : ∀ C ∈ D.cells, (∀ i, ¬ C ⊆ disk i) → (D.cellEdges C).Subsingleton) :
    ∃ Q : SimpleDrawing s (D.cropExterior disk).coe,
      (∀ x, (Q.vertex x).val = D.drawing.point x.val) ∧
      ∀ e, (Q.edge e).val =
        D.drawing.line (D.cropEdge ((⋃ i, discInt (disk i))ᶜ) e) \ range D.drawing.point := by
  let Γ : Set s.Space := (⋃ i, discInt (disk i))ᶜ
  let E := D.cropDrawing Γ
  have hOpen (e : (D.cropGraph Γ).coe.edgeSet) :
      E.line e \ range E.point = D.drawing.line (D.cropEdge Γ e) \ range D.drawing.point := by
    ext p
    refine ⟨fun hp => ⟨hp.1,?_⟩,fun hp => ⟨hp.1,?_⟩⟩
    · rintro ⟨x,rfl⟩
      exact hp.2 ⟨⟨x,D.cropEdge_line_subset Γ e hp.1⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact hp.2 ⟨x.val,rfl⟩
  have hDisj : Pairwise fun e f => Disjoint (E.line e \ range E.point) (E.line f \ range E.point) := by
    intro e f hne
    rw [hOpen,hOpen]
    refine Set.disjoint_left.mpr ?_
    intro p he hf
    obtain ⟨C,hC,hCE⟩ := D.edges_in_cells (D.cropEdge Γ e)
    obtain ⟨B,hB,hBF⟩ := D.edges_in_cells (D.cropEdge Γ f)
    have hCB : C = B := by
      by_contra h
      exact Set.disjoint_left.mp (D.disjoint_interiors hC hB h) (hCE he) (hBF hf)
    subst B
    have hNot (i : I) : ¬ C ⊆ disk i := by
      intro hSub
      have hMem := discInt_mono (fun x => (hS.2.2 x).isManifoldPoint)
        (D.closedDisc C hC) hSub (hCE he)
      exact D.cropEdge_line_subset Γ e he.1 (mem_iUnion.mpr ⟨i,hMem⟩)
    have hContains (g : G.edgeSet)
        (h : D.drawing.line g \ range D.drawing.point ⊆ discInt C) :
        g ∈ D.cellEdges C := by
      obtain ⟨⟨x,y⟩,hadj⟩ := g
      let g : G.edgeSet := ⟨s(x,y),hadj⟩
      apply GM07.line_subset_of_inner (D.drawing.ends g rfl) (D.closedDisc C hC).isClosed
      rintro q ⟨hq,hEnds⟩
      apply discInt_subset C
      refine h ⟨hq,?_⟩
      rintro ⟨z,rfl⟩
      exact hEnds ((Sym2.mem_iff.mp ((D.drawing.line_vertices g z).mp hq)).imp
        (congrArg D.drawing.point) (congrArg D.drawing.point))
    exact hne (D.cropEdge_injective Γ (hOne C hC hNot (hContains _ hCE) (hContains _ hBF)))
  obtain ⟨Q,hV,hE⟩ := E.exists_simpleDrawing hDisj
  exact ⟨Q,hV,fun e => (hE e).trans (hOpen e)⟩

end Paper2.Surfaces
