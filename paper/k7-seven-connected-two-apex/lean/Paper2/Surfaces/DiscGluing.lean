module

public import Paper2.Surfaces.ArcDrawing

/-! Gluing finite drawings by owning each open edge in exactly one piece.
Vertices may belong to several pieces, as on a surgery rim. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Topology

/-- Patch drawings with common vertex positions combine into one drawing.
The exterior and the open replacement discs can be used as the disjoint
regions. Rim edges remaining outside a disc are owned by the exterior. -/
theorem glue_owned_drawings {s : SurfaceKind} [T2Space s.Space]
    {V E I : Type} [Finite V] [Finite E] {inc : V → E → Prop}
    (point : V ↪ s.Space) (owner : E → I) (vertices : I → Set V)
    (region : I → Set s.Space) (hdisj : Pairwise (fun i j => Disjoint (region i) (region j)))
    (P : ∀ i, LabelledDrawing s
      (fun (v : vertices i) (e : {e // owner e = i}) => inc v.val e.val))
    (hpoint : ∀ i (v : vertices i), ((P i).vertex v).val = point v.val)
    (hinc : ∀ v e, inc v e → v ∈ vertices (owner e))
    (hloopless : ∀ e, ∃ u v, u ≠ v ∧ inc u e ∧ inc v e)
    (hedge : ∀ i (e : {e // owner e = i}), ((P i).edge e).val ⊆ region i)
    (hvertex : ∀ i v, point v ∈ region i → v ∈ vertices i) :
    ∃ D : LabelledDrawing s inc, (∀ v, (D.vertex v).val = point v) ∧
      ∀ e, (D.edge e).val = ((P (owner e)).edge ⟨e, rfl⟩).val := by
  classical
  have localLoopless (i : I) (e : {e // owner e = i}) :
      ∃ u v : vertices i, u ≠ v ∧ inc u.val e.val ∧ inc v.val e.val := by
    obtain ⟨u, v, hne, hu, hv⟩ := hloopless e.val
    exact ⟨⟨u, e.property ▸ hinc u e.val hu⟩, ⟨v, e.property ▸ hinc v e.val hv⟩,
      fun he => hne (congrArg Subtype.val he), hu, hv⟩
  choose patch hPatchPoint hPatchEdge using fun i => (P i).exists_arcLayout (localLoopless i)
  let term (e : E) : {f // owner f = owner e} := ⟨e, rfl⟩
  let first (e : E) := ((patch (owner e)).first (term e)).val
  let last (e : E) := ((patch (owner e)).last (term e)).val
  let arc (e : E) := (patch (owner e)).arc (term e)
  have arc_for_owner (e : E) (i : I) (he : owner e = i) :
      arc e = (patch i).arc ⟨e, he⟩ := by
    subst i
    rfl
  have region_edge (e : E) : arc e '' arcInterior ⊆ region (owner e) := by
    change (patch (owner e)).openEdge (term e) ⊆ _
    rw [hPatchEdge]
    exact hedge (owner e) (term e)
  let A : ArcLayout s inc := {
    point := point
    first := first
    last := last
    incident := by
      intro v e
      constructor
      · intro hv
        let w : vertices (owner e) := ⟨v, hinc v e hv⟩
        exact (((patch (owner e)).incident w (term e)).mp hv).imp
          (congrArg Subtype.val) (congrArg Subtype.val)
      · rintro (rfl | rfl)
        · exact ((patch (owner e)).incident _ (term e)).mpr (Or.inl rfl)
        · exact ((patch (owner e)).incident _ (term e)).mpr (Or.inr rfl)
    arc := arc
    continuous := fun e => (patch (owner e)).continuous (term e)
    injective := fun e => (patch (owner e)).injective (term e)
    at_first := fun e => ((patch (owner e)).at_first (term e)).trans
      ((hPatchPoint _ _).trans (hpoint _ _))
    at_last := fun e => ((patch (owner e)).at_last (term e)).trans
      ((hPatchPoint _ _).trans (hpoint _ _))
    avoids_vertices := by
      intro e
      refine Set.disjoint_left.2 ?_
      rintro x hx ⟨v, rfl⟩
      let w : vertices (owner e) := ⟨v, hvertex _ _ (region_edge e hx)⟩
      exact Set.disjoint_left.mp ((patch (owner e)).avoids_vertices (term e)) hx
        ⟨w, (hPatchPoint _ w).trans (hpoint _ w)⟩
    disjoint := by
      intro e f hne
      by_cases h : owner e = owner f
      · let f' : {g // owner g = owner e} := ⟨f, h.symm⟩
        have hff : arc f = (patch (owner e)).arc f' := arc_for_owner f (owner e) h.symm
        rw [hff]
        exact (patch (owner e)).disjoint (show term e ≠ f' from
          fun he => hne (congrArg Subtype.val he))
      · exact (hdisj h).mono (region_edge e) (region_edge f) }
  exact ⟨A.toLabelledDrawing, fun _ => rfl, fun e => hPatchEdge (owner e) (term e)⟩

end Paper2.Surfaces
