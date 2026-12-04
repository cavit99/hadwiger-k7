module

public import Paper2.HighTangle.LowContact
public import Paper2.HighTangle.RootedPlanting
public import Paper2.HighTangle.Threshold

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor SimpleGraph Set Surface

abbrev SphereSpace := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The spherical output of Proposition 3.4, using literal host vertices and
edges in both the induced plane graph and its embedded core. -/
structure SphericalCut {n : ℕ} {G : SimpleGraph (Fin n)} (T : HostTangle G)
    (A₀ : Set (Fin n)) (a₁ u₁ b₁ h : ℕ) where
  apices : Set (Fin n)
  vertices : Set (Fin n)
  disjoint : Disjoint apices vertices
  original_apices : A₀ ⊆ apices
  apex_bound : apices.ncard ≤ a₁
  drawing : SurfaceGraphDrawing SphereSpace (G.induce vertices)
  coreVertices : Set (Fin n)
  core_subset : coreVertices ⊆ vertices
  coreGraph : SimpleGraph coreVertices
  core_literal : coreGraph ≤ G.induce coreVertices
  coreDrawing : SurfaceGraphDrawing SphereSpace coreGraph
  same_vertex : ∀ x : coreVertices,
    (drawing.vertex ⟨x.val, core_subset x.property⟩).val = (coreDrawing.vertex x).val
  same_edge : ∀ (x y : coreVertices) (hxy : coreGraph.Adj x y),
    let a : vertices := ⟨x.val, core_subset x.property⟩
    let b : vertices := ⟨y.val, core_subset y.property⟩
    (drawing.edge ⟨s(a, b), core_literal hxy⟩).val = (coreDrawing.edge ⟨s(x, y), hxy⟩).val
  connected : coreGraph.Connected
  respectfulOrder : ℕ
  orientation :
    Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))
  respectful : GM14.IsRespectfulDrawingTangle coreDrawing.drawing respectfulOrder orientation
  order_bound : h ≤ respectfulOrder
  conformal : ∀ L R : Hypergraph (Fin n) (Sym2 (Fin n)),
    ((asHypergraph G).deleteVertices A₀).IsSeparation L R →
    Hypergraph.separationOrder L R < respectfulOrder →
    (∃ G₁ G₂, (G₁, G₂) ∈ orientation ∧ ∀ e : coreGraph.edgeSet,
      (coreDrawing.edge e).val ∈ G₁.edgeSet ↔ Sym2.map Subtype.val e.val ∈ L.edgeSet) →
    ∃ L' R', (L', R') ∈ T.orientation ∧ L'.deleteVertices A₀ = L ∧ R'.deleteVertices A₀ = R
  contacts : Set (Fin n)
  contacts_subset : contacts ⊆ vertices
  contacts_bound : contacts.ncard ≤ u₁
  contacts_cover : ∀ x ∈ vertices, ∀ y ∉ vertices ∪ apices, G.Adj x y → x ∈ contacts
  major : Set (Fin n)
  major_original : major ⊆ A₀
  major_bound : major.ncard ≤ 2
  designated : Set (Set SphereSpace)
  designated_faces : designated ⊆ coreDrawing.drawing.R
  designated_bound : designated.ncard ≤ b₁
  interior_core : ∀ (Δ : Set SphereSpace), IsClosedDisc Δ →
    ∀ boundary : Set coreGraph.edgeSet,
    frontier Δ = ⋃ e ∈ boundary, closure (coreDrawing.edge e).val →
    (∀ f ∈ designated, Disjoint Δ f) →
    ∀ x : vertices, (drawing.vertex x).val ∈ interior Δ → x.val ∈ coreVertices
  disc_portion : ∀ (Δ : Set SphereSpace), IsClosedDisc Δ →
    ∀ boundary : Set coreGraph.edgeSet,
    frontier Δ = ⋃ e ∈ boundary, closure (coreDrawing.edge e).val →
    (∀ f ∈ designated, Disjoint Δ f) →
    ∀ x : coreVertices, (coreDrawing.vertex x).val ∈ interior Δ →
    ∀ y, x.val ∉ major → y ∉ major → G.Adj x.val y →
    ∃ (z : coreVertices) (hxy : coreGraph.Adj x z), z.val = y ∧
      closure (coreDrawing.edge ⟨s(x, z), hxy⟩).val ⊆ Δ

/-- Restrict the induced planar graph to the connected component containing
the literal core, keeping the same bound on contacts outside the apices. -/
theorem SphericalCut.connected_core_component {n a₁ u₁ b₁ h : ℕ}
    {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
    (cut : SphericalCut T A₀ a₁ u₁ b₁ h) :
    ∃ W P : Set (Fin n), cut.coreVertices ⊆ W ∧ W ⊆ cut.vertices ∧ (G.induce W).Connected ∧
      P ⊆ W ∧ P.ncard ≤ u₁ ∧ (∀ x ∈ W, ∀ y ∉ W ∪ cut.apices, G.Adj x y → x ∈ P) := by
  obtain ⟨r⟩ := cut.connected.nonempty
  let X := cut.verticesᶜ
  let J := delete G X
  let f : cut.coreGraph →g J :=
    ⟨fun v => ⟨v.val, by simpa only [X, compl_compl] using cut.core_subset v.2⟩,
      fun e => cut.core_literal e⟩
  let C := J.connectedComponentMk (f r)
  let W := componentVertices C
  have hW : W ⊆ cut.vertices := by
    rintro _ ⟨v, _, rfl⟩
    have hv : v.val ∈ Xᶜ := v.2
    simpa only [X, compl_compl] using hv
  refine ⟨W, cut.contacts ∩ W, ?_, hW, componentVertices_connected C, inter_subset_right,
    (ncard_le_ncard inter_subset_left).trans cut.contacts_bound, ?_⟩
  · intro v hv
    let w : cut.coreVertices := ⟨v, hv⟩
    have hreach := ((cut.connected.preconnected w r).map f)
    exact ⟨f w, ConnectedComponent.sound hreach, rfl⟩
  · intro x hx y hy e
    have hnot : y ∉ cut.vertices := componentVertices_boundary_subset C
      ⟨fun hyW => hy (Or.inl hyW), x, hx, e.symm⟩
    exact ⟨cut.contacts_cover x (hW hx) y (fun hyW =>
      hyW.elim hnot (fun ha => hy (Or.inr ha))) e, hx⟩

/-- Section 3, Proposition 3.4 specialised to the sphere. The three
output bounds are chosen before the required respectful order. -/
def VortexSurgery (D : ArrangementProjection) : Prop :=
  ∀ k₀ p₀ : ℕ, 1 ≤ p₀ →
    ∀ a : ℕ, ∃ a₁ u₁ b₁ : ℕ, ∀ h : ℕ, 1 ≤ h →
      ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ {n} (G : SimpleGraph (Fin n)) (T : HostTangle G),
        IsSevenConnected G → ¬ HasK7Minor G → ∀ A : D.Arrangement G T,
        D.typeBound A p₀ k₀ → D.isSphere A → D.apexCount A ≤ a →
        b₀ ≤ D.respectfulOrder A → D.vorticesSeparated A b₀ →
        Nonempty (SphericalCut T (D.originalApices A) a₁ u₁ b₁ h)

/-- Theorem 4.9 through the application of Proposition 3.4. The required
respectful order can be chosen using the three output bound functions. -/
theorem spherical_cut_of_high_tangle (D : ArrangementProjection)
    (dt : DT2014_28_projection D) (sphere : SphereOnlyTangle D) (surgery : VortexSurgery D) :
    ∃ a₁ u₁ b₁ : ℕ → ℕ, ∀ h : ℕ → ℕ, (∀ a, 1 ≤ h a) →
      ∃ Θ : ℕ, 1 ≤ Θ ∧ ∀ {n} (G : SimpleGraph (Fin n)),
        IsSevenConnected G → ¬ HasK7Minor G → (∃ t ≥ Θ, HasTangle G t) →
        ∃ (A₀ : Set (Fin n)) (T : HostTangle G),
          Θ ≤ T.order ∧ Nonempty (SphericalCut T A₀ (a₁ A₀.ncard) (u₁ A₀.ncard)
            (b₁ A₀.ncard) (h A₀.ncard)) := by
  obtain ⟨k₀, p₀, hp₀, select⟩ := dt
  obtain ⟨θ, _, hsphere⟩ := sphere
  choose a₁ u₁ b₁ hbounds using surgery k₀ p₀ hp₀
  refine ⟨a₁, u₁, b₁, ?_⟩
  intro h hh
  choose r hr makeCut using fun a => hbounds a (h a) (hh a)
  let request := fun a => max θ (r a)
  let φ := thresholdMajorant request
  obtain ⟨Θ, α, hα, hDT⟩ := select φ (thresholdMajorant_mono _) (thresholdMajorant_pos _)
  refine ⟨Θ, by omega, ?_⟩
  intro n G hc hfree ht
  obtain ⟨t, ht, orient, hT⟩ := ht
  let T : HostTangle G := ⟨t, orient, hT⟩
  obtain ⟨A, htype, _, horder, hspacing⟩ := hDT G T ht hfree
  let a := D.apexCount A
  have hθ : θ ≤ φ a := (le_max_left ..).trans (le_thresholdMajorant request a)
  have ha : r a ≤ φ a := (le_max_right ..).trans (le_thresholdMajorant request a)
  have hp := hsphere G hc hfree A (hθ.trans horder)
  have hcut := makeCut a G T hc hfree A htype hp le_rfl (ha.trans horder)
    (D.vorticesSeparated_mono A ha hspacing)
  exact ⟨D.originalApices A, T, ht, hcut⟩

end Paper2.HighTangle
