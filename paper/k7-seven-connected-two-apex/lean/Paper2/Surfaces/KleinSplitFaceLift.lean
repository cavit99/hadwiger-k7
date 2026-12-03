module

public import Paper2.Surfaces.KleinSplitFaces
public import Paper2.Surfaces.KleinCircuitBoundary
public import Paper2.Surfaces.KleinSplitSupport
import GraphMinor.GM11.PaintingCells

/-! Recover a closed facial drawing from the exact lifted frontiers. -/

public section

namespace Paper2.Surfaces.HegdeThomas.Split

open GraphMinor Surface Set Topology SimpleGraph

/-- Exact lifted frontiers suffice to realise the whole facial system.
The two-face incidence condition supplies the other side at each
frontier point, including along the new split edge. -/
theorem exists_facialDrawing_of_exact_frontiers {s : SurfaceKind} [T2Space s.Space]
    [ConnectedSpace s.Space] (hSurface : IsClosedSurface s.Space)
    {V : Type} [Finite V] {G : SimpleGraph V} {D : Disks G} {v : V}
    (S : Split G v) (hS : S.Conforming D) (A : FacialDrawing s G D)
    (B : SimpleDrawing s S.graph)
    {K : Set s.Space} {f : s.Space → s.Space} (hf : Continuous f)
    (hFibre : f ⁻¹' {(A.drawing.vertex v).val} = K)
    (e : ↥(Kᶜ) ≃ₜ ↥(({(A.drawing.vertex v).val} : Set s.Space)ᶜ))
    (he : ∀ x : ↥(Kᶜ), (e x).val = f x.val)
    (hSupport : B.drawing.U = f ⁻¹' A.drawing.drawing.U)
    (hCircuit : ∀ C ∈ D, IsCircuit (S.lift C))
    (hFrontier : ∀ C : D, frontier (f ⁻¹' A.face C) =
      ⋃ e' : S.graph.edgeSet, ⋃ (_ : e'.val ∈ (S.lift C.val).edgeSet), closure (B.edge e').val) :
    Nonempty (FacialDrawing s S.graph (S.disks D)) := by
  classical
  have hExists (C : S.disks D) : ∃ Q : D, S.lift Q.val = C.val := by
    obtain ⟨Q,hQ,heq⟩ := C.property
    exact ⟨⟨Q,hQ⟩,heq⟩
  choose before hBefore using hExists
  have hBeforeInj : Function.Injective before := by
    intro C P h
    exact Subtype.ext ((hBefore C).symm.trans
      ((congrArg (fun Q : D => S.lift Q.val) h).trans (hBefore P)))
  have hBeforeSurj : Function.Surjective before := by
    intro Q
    let C : S.disks D := ⟨S.lift Q.val,⟨Q.val,Q.property,rfl⟩⟩
    refine ⟨C,Subtype.ext ?_⟩
    exact S.lift_injOn_circuits (A.circuit _ (before C).property)
      (A.circuit _ Q.property) (hBefore C)
  let region (C : S.disks D) : Set s.Space := f ⁻¹' A.face (before C)
  have hRegionOpen (C : S.disks D) : IsOpenDisc (region C) := by
    have hOldOpen : IsOpenDisc (A.face (before C)) := by
      rw [← A.disc_interior]
      exact GM11.isOpenDisc_interior hSurface (A.closed_disc (before C))
    have hVertex : (A.drawing.vertex v).val ∉ A.face (before C) :=
      Set.disjoint_left.mp (A.off_support (before C))
        (A.drawing.drawing.V_subset_U (A.drawing.vertex v).property)
    exact isOpenDisc_preimage_of_collapse hf hFibre hVertex hOldOpen e he
  have hRegionDisjoint : Pairwise fun C P => Disjoint (region C) (region P) := by
    intro C P h
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (A.disjoint_faces (hBeforeInj.ne h)) hx hy
  have hRegionFrontier (C : S.disks D) : frontier (region C) =
      ⋃ e : S.graph.edgeSet, ⋃ (_ : e.val ∈ C.val.edgeSet), closure (B.edge e).val := by
    change frontier (f ⁻¹' A.face (before C)) = _
    rw [hFrontier,hBefore]
  have hRegionCircuit (C : S.disks D) : IsCircuit C.val := (hBefore C) ▸
    hCircuit (before C).val (before C).property
  have hOther (C : S.disks D) {x : s.Space} (hx : x ∈ frontier (region C)) :
      ∃ U : Set s.Space, IsOpen U ∧ x ∈ closure U ∧ Disjoint (region C) U := by
    rw [hRegionFrontier] at hx
    obtain ⟨e',he',hx'⟩ := mem_iUnion₂.mp hx
    let faces := {F ∈ S.disks D | e'.val ∈ F.edgeSet}
    have hCount : faces.ncard = 2 := Split.two_lifted_faces hS A.circuit A.two_faces e'
    have hC : C.val ∈ faces := ⟨C.property,he'⟩
    have hSecond : ∃ P ∈ faces, P ≠ C.val := by
      by_contra! hOnly
      have hEq : faces = {C.val} :=
        Set.Subset.antisymm (fun P hP => hOnly P hP) (singleton_subset_iff.mpr hC)
      simp [hEq] at hCount
    obtain ⟨P,⟨hP,hPe⟩,hNe⟩ := hSecond
    let P' : S.disks D := ⟨P,hP⟩
    have hxP : x ∈ frontier (region P') := by
      rw [hRegionFrontier]
      exact mem_iUnion₂.mpr ⟨e',hPe,hx'⟩
    exact ⟨region P',(hRegionOpen P').1,frontier_subset_closure hxP,
      hRegionDisjoint (fun h => hNe (congrArg Subtype.val h.symm))⟩
  have hClosed (C : S.disks D) : IsClosedDisc (closure (region C)) ∧
      discBd (closure (region C)) = frontier (region C) := by
    apply closedDisc_of_facial_frontier hSurface (hRegionOpen C) _ (fun _ => hOther C)
    rw [hRegionFrontier]
    exact B.isOArc_circuit_boundary (hRegionCircuit C)
  refine ⟨{
    drawing := B
    face := region
    isOpen := fun C => (hRegionOpen C).1
    disjoint_faces := hRegionDisjoint
    off_support := ?_
    covers := ?_
    closed_disc := fun C => (hClosed C).1
    disc_interior := ?_
    boundary := fun C => (hClosed C).2.trans (hRegionFrontier C)
    circuit := fun F hF => hRegionCircuit ⟨F,hF⟩
    two_faces := Split.two_lifted_faces hS A.circuit A.two_faces }⟩
  · intro C
    rw [hSupport]
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (A.off_support (before C)) hx hy
  · rw [hSupport]
    ext x
    change f x ∈ A.drawing.drawing.Uᶜ ↔ _
    rw [A.covers]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨Q,hQ⟩
      obtain ⟨C,rfl⟩ := hBeforeSurj Q
      exact ⟨C,hQ⟩
    · rintro ⟨C,hC⟩
      exact ⟨before C,hC⟩
  · intro C
    rw [(hClosed C).2,frontier,(hRegionOpen C).1.interior_eq]
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.not_not.mp (fun hx => h.2 ⟨h.1,hx⟩),
      fun h => ⟨subset_closure h,fun he => he.2 h⟩⟩

/-- Away from the inserted edge, the labelled collapse identifies the
facial frontiers automatically. Thus only their intersections with the
inserted edge need to be established in the local chart. -/
theorem exists_facialDrawing_of_segment_frontiers {s : SurfaceKind} [T2Space s.Space]
    [ConnectedSpace s.Space] (hSurface : IsClosedSurface s.Space)
    {V : Type} [Finite V] {G : SimpleGraph V} {D : Disks G} {v : V}
    (S : Split G v) (hS : S.Conforming D) (A : FacialDrawing s G D)
    (B : SimpleDrawing s S.graph) {K : Set s.Space} (hK : IsClosed K)
    {f : s.Space → s.Space} (hf : Continuous f)
    (hFibre : f ⁻¹' {(A.drawing.vertex v).val} = K)
    (e : ↥(Kᶜ) ≃ₜ ↥(({(A.drawing.vertex v).val} : Set s.Space)ᶜ))
    (he : ∀ x : ↥(Kᶜ), (e x).val = f x.val)
    (hSupport : B.drawing.U = f ⁻¹' A.drawing.drawing.U)
    (hCircuit : ∀ C ∈ D, IsCircuit (S.lift C))
    (hOld : ∀ e : G.edgeSet, f '' closure (B.edge (S.labelledEdge (some e))).val =
      closure (A.drawing.edge e).val)
    (hNew : closure (B.edge (S.labelledEdge none)).val ⊆ K)
    (hOn : ∀ C : D, frontier (f ⁻¹' A.face C) ∩ K =
      (⋃ e' : S.graph.edgeSet, ⋃ (_ : e'.val ∈ (S.lift C.val).edgeSet),
        closure (B.edge e').val) ∩ K) :
    Nonempty (FacialDrawing s S.graph (S.disks D)) := by
  apply S.exists_facialDrawing_of_exact_frontiers hSurface hS A B hf hFibre e he hSupport hCircuit
  intro C
  let Δ := closure (A.face C)
  have hBd : discBd Δ ⊆ Δ := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hOldFrontier : frontier (A.face C) =
      ⋃ e' : G.edgeSet, ⋃ (_ : e'.val ∈ C.val.edgeSet), closure (A.drawing.edge e').val := calc
    _ = Δ \ A.face C := by rw [frontier,(A.isOpen C).interior_eq]
    _ = Δ \ (Δ \ discBd Δ) := congrArg (fun X : Set s.Space => Δ \ X) (A.disc_interior C).symm
    _ = discBd Δ := sdiff_sdiff_cancel_left hBd
    _ = _ := A.boundary C
  have hInj : InjOn f Kᶜ := by
    intro x hx y hy h
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((he ⟨x,hx⟩).trans (h.trans (he ⟨y,hy⟩).symm))))
  have hF (x : s.Space) : f x = (A.drawing.vertex v).val ↔ x ∈ K := by
    change x ∈ f ⁻¹' {(A.drawing.vertex v).val} ↔ _
    rw [hFibre]
  have hAway : frontier (f ⁻¹' A.face C) \ K =
      (⋃ e' : S.graph.edgeSet, ⋃ (_ : e'.val ∈ (S.lift C.val).edgeSet),
        closure (B.edge e').val) \ K := calc
    _ = f ⁻¹' frontier (A.face C) \ K := frontier_preimage_off_segment hK e he
    _ = _ := by
      rw [hOldFrontier]
      exact S.lifted_rim_off_fibre B f hF hInj (fun e' => closure (A.drawing.edge e').val)
        hOld hNew C.val
  ext x
  by_cases hx : x ∈ K
  · exact ⟨fun h => ((hOn C).subset ⟨h,hx⟩).1, fun h => ((hOn C).symm.subset ⟨h,hx⟩).1⟩
  · exact ⟨fun h => (hAway.subset ⟨h,hx⟩).1, fun h => (hAway.symm.subset ⟨h,hx⟩).1⟩

end Paper2.Surfaces.HegdeThomas.Split
