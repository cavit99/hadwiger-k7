module

public import Paper2.HighTangle.VortexHandoff
public import Paper2.HighTangle.ZoneClearing
import GraphMinor.GM11.Section5b
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor SimpleGraph Surface Set Topology

variable {S : Type} [TopologicalSpace S]

/-- A subdrawing together with the faces containing all prior designations
and the part removed from the original drawing. -/
structure TrackedClearing (H : Drawing S) (original : Set (Set S)) (b : ℕ) where
  drawing : Drawing S
  subdrawing : drawing.IsSubdrawing H
  designated : Finset (Set S)
  designated_faces : (designated : Set (Set S)) ⊆ drawing.R
  bound : designated.card ≤ b
  carries : ∀ f ∈ original, ∃ g ∈ designated, f ⊆ g
  covers : H.U \ drawing.U ⊆ ⋃ f ∈ designated, f

theorem TrackedClearing.avoids_original {H : Drawing S} {original : Set (Set S)} {b : ℕ}
    (C : TrackedClearing H original b) {Δ : Set S}
    (hΔ : ∀ f ∈ C.designated, Disjoint Δ f) : ∀ f ∈ original, Disjoint Δ f := by
  intro f hf
  obtain ⟨g, hg, hfg⟩ := C.carries f hf
  exact (hΔ g hg).mono_right hfg

theorem TrackedClearing.retains_vertices {H : Drawing S} {original : Set (Set S)} {b : ℕ}
    (C : TrackedClearing H original b) {Δ : Set S}
    (hΔ : ∀ f ∈ C.designated, Disjoint Δ f) : H.V ∩ Δ ⊆ C.drawing.V := by
  rintro x ⟨hx, hxΔ⟩
  by_contra hn
  have hnU : x ∉ C.drawing.U := by
    intro hU
    obtain ⟨e, he, hxe⟩ := C.drawing.exists_edge_of_mem hU hn
    exact ((C.subdrawing.2 he).2.1 hxe).2 hx
  obtain ⟨f, hf⟩ := mem_iUnion.1 (C.covers ⟨H.V_subset_U hx, hnU⟩)
  obtain ⟨hfm, hxf⟩ := mem_iUnion.1 hf
  exact Set.disjoint_left.1 (hΔ f hfm) hxΔ hxf

theorem TrackedClearing.retains_edges {H : Drawing S} {original : Set (Set S)} {b : ℕ}
    (C : TrackedClearing H original b) {Δ e : Set S}
    (hΔ : ∀ f ∈ C.designated, Disjoint Δ f) (he : e ∈ H.E) (heΔ : e ⊆ Δ) :
    e ∈ C.drawing.E := by
  by_contra hn
  obtain ⟨x, hx⟩ := he.1
  have hxU := (he.2.1 hx).1
  have hxV := (he.2.1 hx).2
  have hnU : x ∉ C.drawing.U := by
    intro hU
    obtain ⟨g, hg, hxg⟩ := C.drawing.exists_edge_of_mem hU (fun h => hxV (C.subdrawing.1 h))
    exact hn (H.edge_eq_of_mem he (C.subdrawing.2 hg) hx hxg ▸ hg)
  obtain ⟨f, hf⟩ := mem_iUnion.1 (C.covers ⟨hxU, hnU⟩)
  obtain ⟨hfm, hxf⟩ := mem_iUnion.1 hf
  exact Set.disjoint_left.1 (hΔ f hfm) (heΔ hx) hxf

/-- Track two consecutive clearings in the original drawing. -/
def TrackedClearing.trans {H : Drawing S} {original : Set (Set S)} {b b' : ℕ}
    (C : TrackedClearing H original b)
    (C' : TrackedClearing C.drawing C.designated b') : TrackedClearing H original b' where
  drawing := C'.drawing
  subdrawing := ⟨C'.subdrawing.1.trans C.subdrawing.1, C'.subdrawing.2.trans C.subdrawing.2⟩
  designated := C'.designated
  designated_faces := C'.designated_faces
  bound := C'.bound
  carries := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := C.carries f hf
    obtain ⟨g', hg', hgg'⟩ := C'.carries g hg
    exact ⟨g', hg', hfg.trans hgg'⟩
  covers := by
    rintro x ⟨hx, hx'⟩
    by_cases hx₁ : x ∈ C.drawing.U
    · exact C'.covers ⟨hx₁, hx'⟩
    · obtain ⟨f, hf⟩ := mem_iUnion.1 (C.covers ⟨hx, hx₁⟩)
      obtain ⟨hfm, hxf⟩ := mem_iUnion.1 hf
      obtain ⟨g, hg, hfg⟩ := C'.carries f hfm
      exact mem_iUnion₂.2 ⟨g, hg, hfg hxf⟩

/-- The metric laws on the vertex atoms of a drawing. -/
def VertexTangleDistance (H : Drawing S) (d : Set S → Set S → ℕ) : Prop :=
  let δ : H.V → H.V → ℕ := fun x y => d {x.val} {y.val}
  (∀ x, δ x x = 0) ∧ (∀ x y, δ x y = δ y x) ∧
    ∀ x y z, δ x z ≤ δ x y + δ y z

/-- Clear one nondispersed set of labelled core vertices, preserving the order
and face bounds needed for the second application of the dispersion test. -/
theorem clear_nondispersed_and_track [T2Space S] (zone : DT2014_zone) (clear : DT2014_clear)
    (hS : IsClosedSurface S) {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {d : Set S → Set S → ℕ}
    (hMetric : GM14.HasTangleMetric H θ T d) (hLaws : VertexTangleDistance H d) (r m b : ℕ) (X : Set H.V)
    (F : Finset (Set S)) (hF : (F : Set (Set S)) ⊆ H.R) (hb : F.card ≤ b)
    (horder : (m - 1) * (4 * (4 * r + 4) + 2) + 1 ≤ θ)
    (hpack : ∀ Y ⊆ X, Separated (fun x y : H.V => d {x.val} {y.val}) (2 * r + 1) Y → Y.ncard < m) :
    ∃ (C : TrackedClearing H F (b + (m - 1))) (θ' : ℕ)
      (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ),
      θ - (m - 1) * (4 * (4 * r + 4) + 2) ≤ θ' ∧
      GM14.HasTangleMetric C.drawing θ' T' d' ∧ Disjoint C.drawing.V (Subtype.val '' X) := by
  obtain ⟨hrefl, hsymm, htri⟩ := hLaws
  obtain ⟨H', θ', T', d', newFaces, hsub, hθ', hMetric', hfree, hcard, hnew, _⟩ :=
    clear_nondispersed_vertices zone clear hS hMetric r m X horder hrefl hsymm htri hpack
  obtain ⟨F', hF', hFaces, hcarry, hcover⟩ := carry_designated_faces_cover hsub F newFaces hF hnew
  exact ⟨⟨H', hsub, F', hFaces, hF'.trans (Nat.add_le_add hb hcard), hcarry, hcover⟩,
    θ', T', d', hθ', hMetric', hfree⟩

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- The neighbours of an apex that are still vertices of a subdrawing of the
core, in the coordinates used by its tangle metric. -/
def SphericalCut.apexNeighbours (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    (H : Drawing SphereSpace) (a : Fin n) : Set H.V :=
  {x | ∃ v : cut.coreVertices, (cut.coreDrawing.vertex v).val = x.val ∧ G.Adj v.val a}

/-- Any disc bounded by surviving core edges and avoiding the carried faces
remains a genuine disc portion after clearing the indicated apices. -/
theorem SphericalCut.disc_portion_after_clearing (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    {b : ℕ} (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
    (remaining : Set (Fin n))
    (hclear : ∀ a ∈ cut.major \ remaining, cut.apexNeighbours C.drawing a = ∅)
    {Δ : Set SphereSpace} (hΔ : IsClosedDisc Δ) {B : Set cut.coreGraph.edgeSet}
    (hfront : frontier Δ = ⋃ e ∈ B, closure (cut.coreDrawing.edge e).val)
    (hfaces : ∀ f ∈ C.designated, Disjoint Δ f) :
    ∀ x : cut.vertices, (cut.drawing.vertex x).val ∈ interior Δ →
      ∃ v : cut.coreVertices, v.val = x.val ∧ (cut.coreDrawing.vertex v).val ∈ C.drawing.V ∧
      ∀ y ∉ remaining, G.Adj x.val y →
        ∃ (z : cut.coreVertices) (hvz : cut.coreGraph.Adj v z), z.val = y ∧
          (cut.coreDrawing.edge ⟨s(v, z), hvz⟩).val ∈ C.drawing.E ∧
          closure (cut.coreDrawing.edge ⟨s(v, z), hvz⟩).val ⊆ Δ := by
  intro x hx
  have hOldFaces := C.avoids_original hfaces
  have hxcore := cut.interior_core Δ hΔ B hfront hOldFaces x hx
  let v : cut.coreVertices := ⟨x.val, hxcore⟩
  have hsame : (cut.drawing.vertex x).val = (cut.coreDrawing.vertex v).val := cut.same_vertex v
  have hvΔ : (cut.coreDrawing.vertex v).val ∈ interior Δ := hsame ▸ hx
  have hvC := C.retains_vertices hfaces ⟨(cut.coreDrawing.vertex v).property, interior_subset hvΔ⟩
  have hxmajor : v.val ∉ cut.major := fun hv =>
    Set.disjoint_left.1 cut.disjoint (cut.original_apices (cut.major_original hv)) x.property
  refine ⟨v, rfl, hvC, ?_⟩
  intro y hy hxy
  by_cases hyMajor : y ∈ cut.major
  · have hc : (⟨(cut.coreDrawing.vertex v).val, hvC⟩ : C.drawing.V) ∈ cut.apexNeighbours C.drawing y :=
      ⟨v, rfl, hxy⟩
    rw [hclear y ⟨hyMajor, hy⟩] at hc
    exact hc.elim
  · obtain ⟨z, hvz, hzy, hzΔ⟩ := cut.disc_portion Δ hΔ B hfront hOldFaces v hvΔ y hxmajor hyMajor hxy
    exact ⟨z, hvz, hzy, C.retains_edges hfaces (cut.coreDrawing.edge ⟨s(v, z), hvz⟩).property
      (subset_closure.trans hzΔ), hzΔ⟩

/-- A protected copy can be chosen among more disjoint discs than there are
designated faces. Once the major-apex neighbours have been cleared, every
strict interior vertex of the induced plane graph is unlabelled. -/
theorem SphericalCut.some_unlabelled_copy (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    {b : ℕ} (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
    (hclear : ∀ a ∈ cut.major, cut.apexNeighbours C.drawing a = ∅)
    (Δ : Fin (b + 1) → Set SphereSpace) (hΔ : ∀ i, IsClosedDisc (Δ i))
    (B : Fin (b + 1) → Set cut.coreGraph.edgeSet)
    (hB : ∀ i e, e ∈ B i → (cut.coreDrawing.edge e).val ∈ C.drawing.E)
    (hfront : ∀ i, frontier (Δ i) = ⋃ e ∈ B i, closure (cut.coreDrawing.edge e).val)
    (hdisjoint : Pairwise fun i j => Disjoint (Δ i) (Δ j)) :
    ∃ i, (∀ f ∈ C.designated, Disjoint (Δ i) f) ∧
      ∀ x : cut.vertices, (cut.drawing.vertex x).val ∈ interior (Δ i) →
        ∀ a ∈ cut.apices, ¬ G.Adj x.val a := by
  have hboundary i : frontier (Δ i) ⊆ C.drawing.U := by
    rw [hfront i]
    exact iUnion₂_subset fun e he => C.drawing.closure_subset_U (hB i e he)
  obtain ⟨i, hfaces⟩ := some_disc_avoids_designated_faces C.designated C.designated_faces
    (C.bound.trans_lt (Nat.lt_succ_self _)) Δ (fun j => (hΔ j).isClosed) hboundary hdisjoint
  refine ⟨i, hfaces, fun x hx a ha hxa => ?_⟩
  obtain ⟨_, _, _, hincident⟩ := cut.disc_portion_after_clearing C ∅
    (fun y hy => hclear y hy.1) (hΔ i) (hfront i) hfaces x hx
  obtain ⟨z, _, rfl, _, _⟩ := hincident a (notMem_empty _) hxa
  exact Set.disjoint_left.1 cut.disjoint ha (cut.core_subset z.property)

/-- The dispersion test for an apex in the current core drawing. -/
def SphericalCut.ApexDispersed (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    (H : Drawing SphereSpace) (d : Set SphereSpace → Set SphereSpace → ℕ) (r m : ℕ) (a : Fin n) : Prop :=
  ∃ Y ⊆ cut.apexNeighbours H a,
    m ≤ Y.ncard ∧ Separated (fun x y : H.V => d {x.val} {y.val}) (2 * r + 1) Y

private theorem SphericalCut.apexNeighbours_empty_of_subdrawing (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    {H J : Drawing SphereSpace} (hsub : J.IsSubdrawing H) {a : Fin n}
    (ha : cut.apexNeighbours H a = ∅) : cut.apexNeighbours J a = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨v, hv, hadj⟩
  have hx : (⟨x.val, hsub.1 x.property⟩ : H.V) ∈ cut.apexNeighbours H a := ⟨v, hv, hadj⟩
  rw [ha] at hx
  exact hx

private theorem SphericalCut.clear_apex_neighbours (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    (zone : DT2014_zone) (clear : DT2014_clear) (hS : IsClosedSurface SphereSpace)
    {H : Drawing SphereSpace} {θ : ℕ}
    {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
    {d : Set SphereSpace → Set SphereSpace → ℕ} (hMetric : GM14.HasTangleMetric H θ t d)
    (hLaws : VertexTangleDistance H d) (a : Fin n) (r m b : ℕ)
    (F : Finset (Set SphereSpace)) (hF : (F : Set (Set SphereSpace)) ⊆ H.R) (hb : F.card ≤ b)
    (horder : (m - 1) * (4 * (4 * r + 4) + 2) + 1 ≤ θ)
    (hn : ¬ cut.ApexDispersed H d r m a) :
    ∃ (C : TrackedClearing H F (b + (m - 1))) (θ' : ℕ)
      (t' : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace)))
      (d' : Set SphereSpace → Set SphereSpace → ℕ), θ - (m - 1) * (4 * (4 * r + 4) + 2) ≤ θ' ∧
      GM14.HasTangleMetric C.drawing θ' t' d' ∧ cut.apexNeighbours C.drawing a = ∅ := by
  obtain ⟨C, θ', t', d', hlo, hMetric', hdis⟩ := clear_nondispersed_and_track zone clear hS hMetric hLaws
    r m b (cut.apexNeighbours H a) F hF hb horder
    (fun Y hY hsep => lt_of_not_ge (fun h => hn ⟨Y, hY, h, hsep⟩))
  refine ⟨C, θ', t', d', hlo, hMetric', Set.eq_empty_iff_forall_notMem.2 ?_⟩
  rintro x ⟨v, hv, hadj⟩
  exact Set.disjoint_left.1 hdis x.property
    ⟨⟨x.val, C.subdrawing.1 x.property⟩, ⟨v, hv, hadj⟩, rfl⟩

/-- The order budget for a single nondispersion clearing. -/
def apexClearingCost (r m : ℕ) : ℕ := (m - 1) * (4 * (4 * r + 4) + 2)

/-- Clear the at most two major apices in the spherical cut. The two
dispersion implications are the explicit inputs from Theorem 4.2 and
Proposition 4.3. The second implication is used on the surviving drawing,
with its face bound increased by the first clearing budget. -/
theorem SphericalCut.clear_major_apices (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    (zone : DT2014_zone) (clear : DT2014_clear) (hS : IsClosedSurface SphereSpace)
    {d : Set SphereSpace → Set SphereSpace → ℕ}
    (hMetric : GM14.HasTangleMetric cut.coreDrawing.drawing cut.respectfulOrder cut.orientation d)
    (metricLaws : ∀ {J : Drawing SphereSpace} {θ : ℕ}
      {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
      {δ : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric J θ t δ → VertexTangleDistance J δ)
    (r₁ m₁ r₂ m₂ reserve : ℕ) (hpos : 1 ≤ reserve)
    (htwoOrder : r₁ ≤ cut.respectfulOrder)
    (hbudget : apexClearingCost r₁ m₁ + max r₂ (apexClearingCost r₂ m₂ + reserve) ≤ cut.respectfulOrder)
    (two : ∀ a ∈ cut.major, ∀ c ∈ cut.major, a ≠ c → r₁ ≤ cut.respectfulOrder →
      cut.ApexDispersed cut.coreDrawing.drawing d r₁ m₁ a →
      cut.ApexDispersed cut.coreDrawing.drawing d r₁ m₁ c → IsTwoApex G)
    (one : ∀ (C : TrackedClearing cut.coreDrawing.drawing cut.designated (b₁ + (m₁ - 1)))
      {θ : ℕ} {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
      {d' : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric C.drawing θ t d' →
      r₂ ≤ θ → ∀ a ∈ cut.major, (∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅) →
      cut.ApexDispersed C.drawing d' r₂ m₂ a → IsTwoApex G) :
    IsTwoApex G ∨ ∃ (C : TrackedClearing cut.coreDrawing.drawing cut.designated
        (b₁ + (m₁ - 1) + (m₂ - 1))) (θ : ℕ)
      (t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace)))
      (δ : Set SphereSpace → Set SphereSpace → ℕ),
      reserve ≤ θ ∧ GM14.HasTangleMetric C.drawing θ t δ ∧
      ∀ a ∈ cut.major, cut.apexNeighbours C.drawing a = ∅ := by
  classical
  have : ConnectedSpace SphereSpace := hMetric.1.1.1
  let H := cut.coreDrawing.drawing
  let F := ((GM11.finite_R hS H).subset cut.designated_faces).toFinset
  have hF : (F : Set (Set SphereSpace)) = cut.designated := Set.Finite.coe_toFinset _
  have hFfaces : (F : Set (Set SphereSpace)) ⊆ H.R := hF.symm ▸ cut.designated_faces
  have hFcard : F.card ≤ b₁ := by
    rw [← Set.ncard_coe_finset, hF]
    exact cut.designated_bound
  let start (b : ℕ) (hb : b₁ ≤ b) : TrackedClearing H cut.designated b :=
    ⟨H, Drawing.IsSubdrawing.refl H, F, hFfaces, hFcard.trans hb,
      fun f hf => ⟨f, Finset.mem_coe.mp (hF.symm ▸ hf), Subset.rfl⟩, fun _ hx => (hx.2 hx.1).elim⟩
  let Done : Prop := IsTwoApex G ∨ ∃ (C : TrackedClearing H cut.designated (b₁ + (m₁ - 1) + (m₂ - 1)))
    (θ : ℕ) (t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace)))
    (δ : Set SphereSpace → Set SphereSpace → ℕ), reserve ≤ θ ∧
    GM14.HasTangleMetric C.drawing θ t δ ∧ ∀ a ∈ cut.major, cut.apexNeighbours C.drawing a = ∅
  change Done
  have hlast (C : TrackedClearing H cut.designated (b₁ + (m₁ - 1)))
      {θ : ℕ} {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
      {d' : Set SphereSpace → Set SphereSpace → ℕ} (hMetric' : GM14.HasTangleMetric C.drawing θ t d')
      (ho : max r₂ (apexClearingCost r₂ m₂ + reserve) ≤ θ)
      (a : Fin n) (ha : a ∈ cut.major)
      (hother : ∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅) : Done := by
    by_cases hdisp : cut.ApexDispersed C.drawing d' r₂ m₂ a
    · exact Or.inl (one C hMetric' ((le_max_left _ _).trans ho) a ha hother hdisp)
    · have hneed := (le_max_right r₂ (apexClearingCost r₂ m₂ + reserve)).trans ho
      have hb₂ : apexClearingCost r₂ m₂ + 1 ≤ θ := by omega
      obtain ⟨C', θ', t', d'', hθ', hm', hclear⟩ := cut.clear_apex_neighbours zone clear hS hMetric'
        (metricLaws hMetric') a r₂ m₂ _ C.designated C.designated_faces C.bound hb₂ hdisp
      change θ - apexClearingCost r₂ m₂ ≤ θ' at hθ'
      refine Or.inr ⟨C.trans C', θ', t', d'', by omega, hm', fun c hc => ?_⟩
      by_cases he : c = a
      · exact he.symm ▸ hclear
      · exact cut.apexNeighbours_empty_of_subdrawing C'.subdrawing (hother c hc he)
  by_cases hn : cut.major.Nonempty
  · obtain ⟨a, ha⟩ := hn
    by_cases hone : cut.major ⊆ {a}
    · exact hlast (start _ (Nat.le_add_right ..)) hMetric (by omega) a ha
        (fun c hc he => (he (hone hc)).elim)
    · obtain ⟨c, hc, hne⟩ := Set.not_subset.1 hone
      have hac : a ≠ c := fun he => hne (Set.mem_singleton_iff.2 he.symm)
      have heq : cut.major = {a, c} := by
        symm
        apply Set.eq_of_subset_of_ncard_le
        · exact insert_subset ha (singleton_subset_iff.2 hc)
        · rw [ncard_pair hac]
          exact cut.major_bound
        · exact Set.toFinite _
      have hfirst (v w : Fin n) (hw : w ∈ cut.major)
          (hpair : ∀ y ∈ cut.major, y ≠ w → y = v)
          (hv : ¬ cut.ApexDispersed H d r₁ m₁ v) : Done := by
        have ho : apexClearingCost r₁ m₁ + 1 ≤ cut.respectfulOrder := by
          have := le_max_right r₂ (apexClearingCost r₂ m₂ + reserve)
          omega
        obtain ⟨C, θ', t', d', hθ', hMetric', hclear⟩ := cut.clear_apex_neighbours zone clear hS hMetric
          (metricLaws hMetric) v r₁ m₁ b₁ F hFfaces hFcard ho hv
        change cut.respectfulOrder - apexClearingCost r₁ m₁ ≤ θ' at hθ'
        let C₀ := (start b₁ le_rfl).trans C
        exact hlast C₀ hMetric' (by omega) w hw (fun y hy hyw => (hpair y hy hyw).symm ▸ hclear)
      by_cases hda : cut.ApexDispersed H d r₁ m₁ a
      · by_cases hdc : cut.ApexDispersed H d r₁ m₁ c
        · exact Or.inl (two a ha c hc hac htwoOrder hda hdc)
        · exact hfirst c a ha (fun y hy hn => by simpa [heq, hn] using hy) hdc
      · exact hfirst a c hc (fun y hy hn => by simpa [heq, hn] using hy) hda
  · have hr : reserve ≤ cut.respectfulOrder := by
      have := le_max_right r₂ (apexClearingCost r₂ m₂ + reserve)
      omega
    exact Or.inr ⟨start _ (by omega), cut.respectfulOrder, cut.orientation, d, hr, hMetric,
      fun a ha => (hn ⟨a, ha⟩).elim⟩

end Paper2.HighTangle
