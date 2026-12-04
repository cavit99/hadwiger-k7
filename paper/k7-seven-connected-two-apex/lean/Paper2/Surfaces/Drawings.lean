module

public import Paper2.Surfaces.Subdivision
public import GraphMinor.GM11.Defs

/-! Geometric interfaces for the three surfaces in the arrangement theorem. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Topology Surface

inductive SurfaceKind
  | sphere
  | projective
  | klein
  deriving DecidableEq

abbrev Square := unitInterval × unitInterval

/-- Antipodal identification on the boundary of the square. -/
def projectiveSide (p q : Square) : Prop :=
  (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
    q = (unitInterval.symm p.1, unitInterval.symm p.2)

/-- Opposite horizontal sides are identified with reflection, and opposite
vertical sides are identified by translation. -/
def kleinSide (p q : Square) : Prop :=
  (p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2) ∨
  (p.2 = 0 ∧ q.2 = 1 ∧ q.1 = unitInterval.symm p.1)

def SurfaceKind.Space : SurfaceKind → Type
  | .sphere => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  | .projective => Quotient (Relation.EqvGen.setoid projectiveSide)
  | .klein => Quotient (Relation.EqvGen.setoid kleinSide)

instance (s : SurfaceKind) : TopologicalSpace s.Space := by
  cases s
  · exact inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  · exact inferInstanceAs (TopologicalSpace (Quotient (Relation.EqvGen.setoid projectiveSide)))
  · exact inferInstanceAs (TopologicalSpace (Quotient (Relation.EqvGen.setoid kleinSide)))

/-- A geometric drawing with its original vertex and edge labels. In the
multigraph case the edge labels distinguish parallel edges. -/
structure LabelledDrawing (s : SurfaceKind) {V E : Type} (inc : V → E → Prop) where
  drawing : Surface.Drawing s.Space
  vertex : V ≃ drawing.V
  edge : E ≃ drawing.E
  incident : ∀ v e, (vertex v).val ∈ closure (edge e).val ↔ inc v e

abbrev SimpleDrawing {V : Type} (s : SurfaceKind) (G : SimpleGraph V) :=
  LabelledDrawing s (fun (v : V) (e : G.edgeSet) => v ∈ e.val)

abbrev MultigraphDrawing {V E : Type} (s : SurfaceKind) (C : LooplessMultigraph V E) :=
  LabelledDrawing s (fun v e => v = C.left e ∨ v = C.right e)

/-- The representativity convention of Dvořák–Thomas §2.4 uses disc-bounding
normal curves. This formulation also retains the underlying geometric curve. -/
def FaceWidthAtLeast {s : SurfaceKind} (D : Surface.Drawing s.Space) (r : ℕ) : Prop :=
  ∀ F : Set s.Space, IsOArc F → D.IsNormal F → (F ∩ D.V).ncard < r →
    ∃ Δ : Set s.Space, IsClosedDisc Δ ∧ subBd Δ = F

/-- Graph Minors XI's geometric definition of a respectful tangle, attached
to the specific drawing. -/
structure RespectfulTangle {s : SurfaceKind} (D : Surface.Drawing s.Space) where
  order : ℕ
  orientation : Set (Hypergraph s.Space (Set s.Space) × Hypergraph s.Space (Set s.Space))
  tangle : GM10.IsTangle (GM11.PaintingOrDrawing.drawing D).toHypergraph order orientation
  respectful : (GM11.PaintingOrDrawing.drawing D).IsRespectful order orientation

theorem RespectfulTangle.faceWidth {s : SurfaceKind} {D : Surface.Drawing s.Space}
    (T : RespectfulTangle D) {r : ℕ} (hr : r ≤ T.order) : FaceWidthAtLeast D r := by
  intro F hF hnormal hcard
  obtain ⟨Δ, hΔ, heq, _⟩ := T.respectful.2 F hF hnormal (hcard.trans_le hr)
  exact ⟨Δ, hΔ, heq⟩

/-- A cellular drawing whose facial boundaries are three-edge cycles. -/
def Triangulates {s : SurfaceKind} {V : Type} {G : SimpleGraph V}
    (D : SimpleDrawing s G) : Prop :=
  D.drawing.IsTwoCell ∧ ∀ f ∈ D.drawing.R,
    ∃ (a b c : V) (ab bc ca : G.edgeSet),
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      ab.val = s(a, b) ∧ bc.val = s(b, c) ∧ ca.val = s(c, a) ∧
      frontier f = closure (D.edge ab).val ∪ closure (D.edge bc).val ∪ closure (D.edge ca).val

/-- The part of a Dvořák–Thomas arrangement used to exclude a surface.
In particular the minor model is in the graph with the exceptional vertices deleted. -/
structure ArrangementSkeleton {V : Type} (G : SimpleGraph V) where
  surface : SurfaceKind
  apices : Set V
  Vertex : Type
  Edge : Type
  graph : LooplessMultigraph Vertex Edge
  drawing : MultigraphDrawing surface graph
  cellular : drawing.drawing.IsTwoCell
  respectful : RespectfulTangle drawing.drawing
  minor : MinorModel graph.underlying (delete G apices)

end Paper2.Surfaces
