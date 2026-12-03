module

public import Paper2.Surfaces.Drawings
public import Paper2.Surfaces.GraphArguments
public import Paper2.Surfaces.LocallyPlanar
public import Paper2.Surfaces.Templates
public import Paper2.Surfaces.TriangularDisks

/-! Published inputs currently used by the formalisation. All fields are
explicit hypotheses. The arrangement theorem is used through its linked
skeleton projection, with the original exceptional set and minor ownership. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Topology Surface

/-- A tangle in the fixed host, with its orientation retained. -/
structure HostTangle {V : Type} [Finite V] (G : SimpleGraph V) where
  order : ℕ
  orientation : Set (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V))
  tangle : GM10.IsTangle (asHypergraph G) order orientation

def HasSurfaceEmbedding {V : Type} (s : SurfaceKind) (G : SimpleGraph V) : Prop :=
  Nonempty (SimpleDrawing s G)

/-- The fixed Klein-mesh consequence of Hegde–Thomas Theorem 2.1 used in
Section 3. The host has no complete minor of order seven. -/
def HT2018FixedMesh : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V},
    WeaklyFourConnected G → IsMinor (kleinMesh 4) G → ¬ HasK7Minor G →
    HegdeThomas.HasLocallyPlanarExtension (HegdeThomas.TriangularDisks (kleinMesh 4)) G

/-- Published theorems used in the surface elimination step. -/
structure SurfaceExternalInputs : Prop where
  /-- Dvořák–Thomas Theorem 23, used for loopless multigraphs by forgetting
  parallel edge identities in a minor model of a simple graph. -/
  DT2014_23 :
    ∀ {U : Type} [Finite U] {F : SimpleGraph U} {s : SurfaceKind},
      s ≠ .sphere → HasSurfaceEmbedding s F →
      ∃ r : ℕ, 1 ≤ r ∧ ∀ {V E : Type} (C : LooplessMultigraph V E)
        (D : MultigraphDrawing s C), FaceWidthAtLeast D.drawing r →
        IsMinor F C.underlying
  /-- Dvořák–Thomas Theorem 28, projected to the linked skeleton. -/
  DT2014_28_skeleton :
    ∀ φ : ℕ → ℕ, Monotone φ → (∀ a, 1 ≤ φ a) →
      ∃ Θ α : ℕ, α < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V)
        (T : HostTangle G), Θ ≤ T.order → ¬ HasK7Minor G →
        ∃ C : ArrangementSkeleton G, C.apices.ncard ≤ α ∧ φ C.apices.ncard ≤ C.respectful.order
  /-- Hegde and Thomas, *Non-embeddable extensions of embedded minors*,
  JCTB 131 (2018), 55–84, Theorem 2.1, specialised to the four-column mesh. -/
  HT2018_2_1 : HT2018FixedMesh
  /-- Koman §2.2, Table 13 and Figure 5, with the crossed edges labelled
  01 and 23. Cutting their unique crossing gives these four rim contacts. -/
  Koman1969 :
    HasSurfaceEmbedding .klein kleinMissing ∧
      ∃ (D : SimpleDrawing .klein kleinCut) (Δ : Set SurfaceKind.klein.Space),
        IsClosedDisc Δ ∧
        Δ ∩ D.drawing.U = range (fun i : Fin 4 => (D.vertex (Fin.natAdd 7 i)).val) ∧
        ∃ (rim : Circle ≃ₜ frontier Δ) (angle : Fin 4 → ℝ),
          StrictMono angle ∧ (∀ i, angle i < angle 0 + 2 * Real.pi) ∧
          ∀ i, (rim (Circle.exp (angle i))).val = (D.vertex (Fin.natAdd 7 i)).val
  /-- Thilikos–Wiederrecht §1.3 and §3.4. -/
  TW2022_K7 : HasK7Minor (shallowVortexGrid 18)
  /-- Euler's edge bound for finite simple graphs on the Klein bottle. -/
  kleinEuler :
    ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      HasSurfaceEmbedding .klein G → edgeCount G ≤ 3 * order V

end Paper2.Surfaces
