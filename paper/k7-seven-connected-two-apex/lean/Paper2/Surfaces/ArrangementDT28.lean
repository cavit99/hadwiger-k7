module

public import Paper2.Surfaces.ArrangementConformalCore
public import Paper2.Surfaces.TWDepth
public import GraphMinor.GM12.Section79

/-! The placed-society projection of the Dvořák–Thomas arrangement theorem. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Function GM09 GM14

/-- A placed Dvořák–Thomas arrangement with bounded distinguished
societies. It retains the metric and the linked-cell minor model. -/
structure DT2014PlacedArrangement {V : Type} [Finite V] (G : SimpleGraph V)
    (T : HostTangle G) (k p : ℕ) where
  surface : SurfaceKind
  t2 : T2Space surface.Space
  connected : ConnectedSpace surface.Space
  closed_surface : IsClosedSurface surface.Space
  apices : Set V
  Index : Type
  finiteIndex : Finite Index
  segregation : ApexSegregation G apices Index
  ordinary : Set Index
  placed : segregation.Placed ordinary surface
  distinguished_bound : ordinaryᶜ.ncard ≤ k
  cellular : placed.drawing.drawing.IsTwoCell
  respectful : RespectfulTangle placed.drawing.drawing
  metric : Set surface.Space → Set surface.Space → ℕ
  has_metric : HasTangleMetric placed.drawing.drawing respectful.order respectful.orientation metric
  spacing : ℕ
  separated : ∀ i ∉ ordinary, ∀ j ∉ ordinary, i ≠ j → spacing ≤ metric (placed.repr i) (placed.repr j)
  depth : ∀ i ∉ ordinary, ∃ Ω : CyclicPerm (segregation.society i).verts,
    Ω.bar = Subtype.val ⁻¹' segregation.boundary i ∧
    IsNaturalOrderFrom (placed.point ∘ Subtype.val) Ω (discBd (placed.disc i)) ∧
    twDepthAtMost (segregation.society i).coe Ω p
  model : HostDrawingRepresentatives ((asHypergraph G).deleteVertices apices) placed.drawing.drawing
  model_root : ∀ x : placed.vertices, x.val ∈ model.bag (placed.drawing.vertex x)
  model_owner : ∀ e : placed.Edge,
    model.edge (placed.drawing.edge e) ∈ (segregation.society (placed.owner e)).edgeSet
  conformal : model.ConformalWithHost T respectful
  minor : MinorModel placed.graph.underlying (delete G apices)

namespace DT2014PlacedArrangement

variable {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G} {k p : ℕ}

/-- The linked skeleton is the very same placed multigraph drawing. -/
def skeleton (C : DT2014PlacedArrangement G T k p) : ArrangementSkeleton G where
  surface := C.surface
  apices := C.apices
  Vertex := C.placed.vertices
  Edge := C.placed.Edge
  graph := C.placed.graph
  drawing := C.placed.drawing
  cellular := C.cellular
  respectful := C.respectful
  minor := C.minor

/-- The placed segregation covers every non-apex vertex. -/
theorem covers_vertices (C : DT2014PlacedArrangement G T k p) :
    ∀ x ∉ C.apices, ∃ i, x ∈ (C.segregation.society i).verts := C.placed.covers_vertices

/-- The ordinary societies are cells. -/
theorem ordinary_small (C : DT2014PlacedArrangement G T k p) (i : C.Index)
    (hi : i ∈ C.ordinary) : (C.segregation.boundary i).ncard ≤ 3 := by
  rcases C.placed.repr_ordinary i hi with ⟨x,hB,_⟩ | ⟨hB,_⟩ | ⟨hB,_,_,_⟩
  · rw [hB,ncard_singleton]
    decide
  · omega
  · omega

/-- The ordinary societies contain rooted cliques on their boundaries. -/
theorem ordinary_linked (C : DT2014PlacedArrangement G T k p) :
    ∀ i ∈ C.ordinary, ∃ M : MinorModel (⊤ : SimpleGraph (C.segregation.boundary i))
        (C.segregation.society i).coe,
      ∀ x : C.segregation.boundary i,
        (⟨x.val,C.segregation.boundary_subset i x.property⟩ : (C.segregation.society i).verts) ∈ M.bag x :=
  C.placed.linked

/-- Set a common order and spacing bound by truncating the tangle and
its metric. Conformality survives because every truncated orientation
was already present in the original tangle. -/
def truncate (C : DT2014PlacedArrangement G T k p) {n : ℕ}
    (hn : 1 ≤ n) (hOrder : n ≤ C.respectful.order) (hSpacing : n ≤ C.spacing) :
    DT2014PlacedArrangement G T k p := by
  letI : T2Space C.surface.Space := C.t2
  have hMetric := GM12.HasTangleMetric.truncation C.has_metric hn hOrder
  exact { C with
    respectful := ⟨n,GM10.truncation C.respectful.orientation n,hMetric.1.2.1,hMetric.1.2.2⟩
    metric := fun a b => min (C.metric a b) n
    has_metric := hMetric
    spacing := n
    separated := fun i hi j hj hne => le_min (hSpacing.trans (C.separated i hi j hj hne)) le_rfl
    conformal := by
      intro L R hSep hLt h
      obtain ⟨X,Y,hXY,hE⟩ := h
      exact C.conformal L R hSep (hLt.trans_le hOrder) ⟨X,Y,hXY.1,hE⟩ }

end DT2014PlacedArrangement

/-- Dvořák–Thomas, *List-coloring apex-minor-free graphs*, Theorem 28
(arXiv:1401.1399v2, p. 33), specialised to excluding `K₇` and projected
to the placed societies, linked skeleton and its conformal metric.
Depth uses transactions in the cyclic order of the boundary. -/
def DT2014_28Placed : Prop :=
  ∃ k p : ℕ, ∀ φ : ℕ → ℕ, Monotone φ → (∀ a, 1 ≤ φ a) →
    ∃ Θ α : ℕ, α < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V) (T : HostTangle G),
      Θ ≤ T.order → ¬ HasK7Minor G →
      ∃ C : DT2014PlacedArrangement G T k p, C.apices.ncard ≤ α ∧
        φ C.apices.ncard ≤ C.respectful.order ∧ φ C.apices.ncard ≤ C.spacing

/-- The requested lower bound can be used as the exact respectful order,
and then that order is itself a lower bound for every vortex spacing. -/
theorem DT2014_28Placed.exists_normalised (h28 : DT2014_28Placed) :
    ∃ k p : ℕ, ∀ φ : ℕ → ℕ, Monotone φ → (∀ a, 1 ≤ φ a) →
      ∃ Θ α : ℕ, α < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V) (T : HostTangle G),
        Θ ≤ T.order → ¬ HasK7Minor G →
        ∃ C : DT2014PlacedArrangement G T k p, C.apices.ncard ≤ α ∧
          C.respectful.order = φ C.apices.ncard ∧ C.spacing = C.respectful.order := by
  obtain ⟨k,p,h⟩ := h28
  refine ⟨k,p,?_⟩
  intro φ hMono hPos
  obtain ⟨Θ,α,hΘ,hArr⟩ := h φ hMono hPos
  refine ⟨Θ,α,hΘ,?_⟩
  intro V _ G T hOrder hFree
  obtain ⟨C,hA,hR,hS⟩ := hArr G T hOrder hFree
  exact ⟨C.truncate (hPos _) hR hS,hA,rfl,rfl⟩

end Paper2.Surfaces
