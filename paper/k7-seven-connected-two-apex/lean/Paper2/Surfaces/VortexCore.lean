module

public import Paper2.Surfaces.DesignatedFaces
public import Paper2.Surfaces.External

/-! Output data and two local arguments for the vortex surgery of
Proposition 3.4. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Topology Surface Hypergraph

namespace LiteralDrawing

variable {V : Type} {G : SimpleGraph V} {s : SurfaceKind}

/-- A drawing of an induced subgraph uses the corresponding host edges
literally. -/
def ofInduced {W : Set V} (D : SimpleDrawing s (G.induce W)) : LiteralDrawing G s where
  vertices := W
  graph := G.induce W
  literal := fun _ _ h => h
  drawing := D

/-- The tangle of the literal core is conformal with the deleted host
orientation. Edge restriction uses each actual host edge as its own
witness. -/
def Conformal [Finite V] (Q : LiteralDrawing G s) (T : HostTangle G)
    (A₀ : Set V) (τ : RespectfulTangle Q.drawing.drawing) : Prop :=
  ∀ A B : Hypergraph V (Sym2 V), ((asHypergraph G).deleteVertices A₀).IsSeparation A B →
    separationOrder A B < τ.order →
    (∃ L R, (L, R) ∈ τ.orientation ∧ ∀ e : Q.graph.edgeSet,
      (Q.drawing.edge e).val ∈ L.edgeSet ↔ Sym2.map Subtype.val e.val ∈ A.edgeSet) →
    ∃ A' B', (A', B') ∈ T.orientation ∧ A'.deleteVertices A₀ = A ∧ B'.deleteVertices A₀ = B

end LiteralDrawing

/-- The data required after vortex surgery, including a consistent drawing
of the entire induced graph on the retained vertices and its literal core. -/
structure VortexCutResult {V : Type} [Finite V] {G : SimpleGraph V}
    (T : HostTangle G) (s : SurfaceKind) (A₀ : Set V) (a₁ u₁ b₁ h : ℕ) where
  A₁ : Set V
  W : Set V
  disjoint : Disjoint A₁ W
  apices_subset : A₀ ⊆ A₁
  apices_card : A₁.ncard ≤ a₁
  embedding : SimpleDrawing s (G.induce W)
  core : LiteralDrawing G s
  core_subset : core.vertices ⊆ W
  same_vertices : ∀ x : core.vertices,
    (embedding.vertex ⟨x.val, core_subset x.property⟩).val = (core.drawing.vertex x).val
  same_edges : ∀ (x y : core.vertices) (hxy : core.graph.Adj x y),
    let a : W := ⟨x.val, core_subset x.property⟩
    let b : W := ⟨y.val, core_subset y.property⟩
    (embedding.edge ⟨s(a, b), core.literal hxy⟩).val =
      (core.drawing.edge ⟨s(x, y), hxy⟩).val
  connected : core.graph.Connected
  cellular : core.drawing.drawing.IsTwoCell
  respectful : RespectfulTangle core.drawing.drawing
  order_bound : h ≤ respectful.order
  conformal : core.Conformal T A₀ respectful
  contacts : Set V
  contacts_subset : contacts ⊆ W
  contacts_card : contacts.ncard ≤ u₁
  contacts_cover : ∀ x ∈ W, ∀ y ∉ W ∪ A₁, G.Adj x y → x ∈ contacts
  major : Set V
  major_subset : major ⊆ A₀
  major_card : major.ncard ≤ if s = .sphere then 2 else 0
  designated : Set (Set s.Space)
  designated_faces : designated ⊆ core.drawing.drawing.R
  designated_card : designated.ncard ≤ b₁
  incident_outside : core.IncidenceOutsideFaces major designated

/-- Enlarge the three cardinality bounds or lower the required tangle
order without changing the retained drawing. -/
def VortexCutResult.weaken {V : Type} [Finite V] {G : SimpleGraph V}
    {T : HostTangle G} {s : SurfaceKind} {A : Set V} {a u b h a' u' b' h' : ℕ}
    (D : VortexCutResult T s A a u b h) (ha : a ≤ a') (hu : u ≤ u') (hb : b ≤ b')
    (hh : h' ≤ h) : VortexCutResult T s A a' u' b' h' :=
  { D with
    apices_card := D.apices_card.trans ha
    contacts_card := D.contacts_card.trans hu
    designated_card := D.designated_card.trans hb
    order_bound := hh.trans D.order_bound }

/-- The no-surgery case of Proposition 3.4. A literal drawing of the entire
apex-deleted graph, with all remaining apex contacts major, has empty
contact and designated-face sets. -/
def VortexCutResult.ofVortexFreeInduced {V : Type} [Finite V] {G : SimpleGraph V}
    {T : HostTangle G} {s : SurfaceKind} {A₀ major : Set V} {a₁ u₁ b₁ h : ℕ}
    (D : SimpleDrawing s (delete G A₀)) (hA : A₀.ncard ≤ a₁)
    (hMajor : major ⊆ A₀) (hMajorCard : major.ncard ≤ if s = .sphere then 2 else 0)
    (hEdges : ∀ x ∉ A₀, ∀ y ∈ A₀ \ major, ¬ G.Adj x y)
    (hConn : (delete G A₀).Connected) (hCellular : D.drawing.IsTwoCell)
    (τ : RespectfulTangle D.drawing) (hOrder : h ≤ τ.order)
    (hConformal : (LiteralDrawing.ofInduced D).Conformal T A₀ τ) :
    VortexCutResult T s A₀ a₁ u₁ b₁ h where
  A₁ := A₀
  W := A₀ᶜ
  disjoint := disjoint_compl_right
  apices_subset := subset_rfl
  apices_card := hA
  embedding := D
  core := LiteralDrawing.ofInduced D
  core_subset := subset_rfl
  same_vertices := fun _ => rfl
  same_edges := fun _ _ _ => rfl
  connected := hConn
  cellular := hCellular
  respectful := τ
  order_bound := hOrder
  conformal := hConformal
  contacts := ∅
  contacts_subset := empty_subset _
  contacts_card := by simp
  contacts_cover := by
    classical
    intro x hx y hy _
    by_cases h : y ∈ A₀
    · exact (hy (Or.inr h)).elim
    · exact (hy (Or.inl h)).elim
  major := major
  major_subset := hMajor
  major_card := hMajorCard
  designated := ∅
  designated_faces := empty_subset _
  designated_card := by simp
  incident_outside := by
    classical
    intro x y _ hy hxy _
    by_cases h : y ∈ A₀
    · exact (hEdges x.val x.property y ⟨h, hy⟩ hxy).elim
    · exact ⟨⟨y, h⟩, rfl, hxy⟩

/-- The recorded incidence control implies the full disc conclusion, including
retention of every edge incident with a strict interior vertex. -/
theorem VortexCutResult.disc_portion {V : Type} [Finite V] {G : SimpleGraph V}
    {T : HostTangle G} {s : SurfaceKind} {A₀ : Set V} {a₁ u₁ b₁ h : ℕ}
    (D : VortexCutResult T s A₀ a₁ u₁ b₁ h) {Δ : Set s.Space}
    (hClosed : IsClosed Δ)
    {boundary : Set D.core.graph.edgeSet}
    (hBoundary : frontier Δ = ⋃ e ∈ boundary, closure (D.core.drawing.edge e).val)
    (hAvoid : ∀ f ∈ D.designated, Disjoint Δ f)
    (x : D.core.vertices) {y : V} (hx : (D.core.drawing.vertex x).val ∈ interior Δ)
    (hxMajor : x.val ∉ D.major) (hyMajor : y ∉ D.major) (hxy : G.Adj x.val y) :
    ∃ (z : D.core.vertices) (h : D.core.graph.Adj x z), z.val = y ∧
      closure (D.core.drawing.edge ⟨s(x, z), h⟩).val ⊆ Δ :=
  D.core.designated_face_preservation D.incident_outside hClosed
    (D.core.boundary_uses_whole_edges hBoundary) hAvoid x hx
    hxMajor hyMajor hxy

/-- A retained cell with boundary of size at most three has empty interior
when the only external neighbours of the interior are on the boundary or
among at most two major apices, and a vertex remains outside those sets. -/
theorem cell_interior_empty {V : Type} [Finite V] {G : SimpleGraph V}
    (hconn : IsSevenConnected G) {I B A : Set V}
    (hB : B.ncard ≤ 3) (hA : A.ncard ≤ 2) (hout : (I ∪ (A ∪ B))ᶜ.Nonempty)
    (hsep : ∀ x ∈ I, ∀ y ∈ (I ∪ (A ∪ B))ᶜ, ¬ G.Adj x y) :
    I = ∅ := by
  by_contra hne
  have hn : I.Nonempty := Set.nonempty_iff_ne_empty.2 hne
  have hd : Disjoint I (I ∪ (A ∪ B))ᶜ :=
    disjoint_compl_right.mono_left subset_union_left
  have hs := hconn.2 I _ hn hout hd hsep
  have hsub : (I ∪ (I ∪ (A ∪ B))ᶜ)ᶜ ⊆ A ∪ B := by
    intro x hx
    have hxI : x ∉ I := fun h => hx (Or.inl h)
    have hxAB : x ∈ I ∪ (A ∪ B) := not_not.mp (fun h => hx (Or.inr h))
    exact hxAB.resolve_left hxI
  have hc := Set.ncard_le_ncard hsub
  have hAB := Set.ncard_union_le A B
  omega

/-- The `S₁₈` minor alternative of TW Lemma 31 is ruled out in the host.
The premise is the published `K₇` minor in `S₁₈` from TW §1.3. -/
theorem excludes_shallow_vortex_grid {V : Type} {G : SimpleGraph V}
    (ext : SurfaceExternalInputs) (hfree : ¬ HasK7Minor G) :
    ¬ IsMinor (shallowVortexGrid 18) G :=
  fun model => hfree (ext.TW2022_K7.trans model)

end Paper2.Surfaces
