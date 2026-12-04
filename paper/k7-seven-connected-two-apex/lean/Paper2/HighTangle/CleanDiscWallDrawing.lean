module

public import Paper2.HighTangle.CleanDiscDrawing
public import Paper2.HighTangle.CleanDiscWall
public import GraphMinor.GM16.Section4WallDrawing

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface GM16 Set SimpleGraph

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}

/-- Read a drawing of a simple graph in its original vertex and edge labels. -/
def SurfaceGraphDrawing.ofGraphDrawing (D : GraphDrawing (Graph.ofSimpleGraph G) S) :
    SurfaceGraphDrawing S G := by
  let all : V ≃ (Graph.ofSimpleGraph G).vertexSet :=
    ⟨fun x => ⟨x, mem_univ _⟩, Subtype.val, fun _ => rfl, fun x => Subtype.ext rfl⟩
  let v := all.trans D.iso.vertexEquiv
  let point (x : V) : S := (v x).val
  have hinj : Function.Injective point := fun _ _ he => v.injective (Subtype.ext he)
  refine ⟨D.drawing, v, D.iso.edgeEquiv, ?_⟩
  intro x e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | _ a b =>
    let z : G.edgeSet := ⟨s(a, b), he⟩
    let E : D.drawing.E := D.iso.edgeEquiv z
    have hlink := (D.iso.isLink_iff z (all a) (all b)).1 ⟨rfl, he⟩
    have hEnds : closure E.val ∩ D.drawing.V = {point a, point b} := hlink.2.2.2
    change point x ∈ closure E.val ↔ x ∈ s(a, b)
    rw [Sym2.mem_iff]
    constructor
    · intro hx
      have hm : point x ∈ ({point a, point b} : Set S) := hEnds ▸
        (show point x ∈ closure E.val ∩ D.drawing.V from ⟨hx, (v x).property⟩)
      exact hm.elim (fun h => Or.inl (hinj h)) (fun h => Or.inr (hinj h))
    · rintro (hx | hx)
      · have ha : point a ∈ closure E.val ∩ D.drawing.V := hEnds.symm ▸ mem_insert _ _
        exact (congrArg point hx).symm ▸ ha.1
      · have hb : point b ∈ closure E.val ∩ D.drawing.V := hEnds.symm ▸ mem_insert_of_mem _ rfl
        exact (congrArg point hx).symm ▸ hb.1

/-- A linear order of the vertices of a finite wall for indexing its edges. -/
@[instance_reducible] noncomputable def wallVertexOrder (n : ℕ) : LinearOrder (WallVertex n) :=
  LinearOrder.lift' (Fintype.equivFin (WallVertex n)) (Fintype.equivFin (WallVertex n)).injective

/-- A wall of any fixed size can be planted in a surviving subdrawing by
Dvořák–Thomas Theorem 27 and the verified subcubic lift. -/
theorem plant_wall_in_subdrawing [T2Space S] (dt : DT2014_27) (hS : IsClosedSurface S)
    (hSphere : IsSphere S) (n : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {W : Type} [Finite W] {Q : SimpleGraph W}
      (core : SurfaceGraphDrawing S Q) {J : Drawing S} (_ : J.IsSubdrawing core.drawing)
      {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
      {metric : Set S → Set S → ℕ}, GM14.HasTangleMetric J θ T metric → d ≤ θ →
      Nonempty (@TemplateSubdivision (WallVertex n) (core.SurvivingVertices J) (wallVertexOrder n)
        (sphereWallSimpleGraph n) (core.restrictGraph J)) := by
  obtain ⟨_, Δ, _, _, _, _⟩ := exists_sphereWall_drawing hSphere n
  let : LinearOrder (WallVertex n) := wallVertexOrder n
  exact plant_subcubic_in_subdrawing dt hS (SurfaceGraphDrawing.ofGraphDrawing Δ)
    (sphereWall_neighborSet_ncard_le_three n)

end Paper2.HighTangle
