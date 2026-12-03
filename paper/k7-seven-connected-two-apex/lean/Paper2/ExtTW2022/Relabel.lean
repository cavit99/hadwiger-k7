module

public import Paper2.Surfaces.TWRendition
import GraphMinor.GM09.Basic

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem iterate_pullback {U V : Type} (e : U ≃ V) (f : V → V) (k : ℕ) (x : U) :
    e ((e.symm ∘ f ∘ e)^[k] x) = f^[k] (e x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp [Function.comp_apply, ih]

/-- Transport a cyclic permutation along a bijection of the labels. -/
def cyclicPermPullback {U V : Type} (e : U ≃ V) (Ω : CyclicPerm V) : CyclicPerm U where
  bar := e ⁻¹' Ω.bar
  toFun := e.symm ∘ Ω ∘ e
  finite_bar := Ω.finite_bar.preimage e.injective.injOn
  bijOn := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simpa using Ω.bijOn.mapsTo hx
    · intro x hx y hy he
      exact e.injective (Ω.bijOn.injOn hx hy (e.symm.injective he))
    · intro y hy
      obtain ⟨x, hx, he⟩ := Ω.bijOn.surjOn hy
      refine ⟨e.symm x, ?_, ?_⟩
      · simpa using hx
      · simp [Function.comp_apply, he]
  single_orbit := by
    intro x hx y hy
    obtain ⟨k, hk⟩ := Ω.single_orbit (e x) hx (e y) hy
    exact ⟨k, e.injective ((iterate_pullback e Ω k x).trans hk)⟩

private theorem cyclicPermPullback_clockwise3 {U V : Type} (e : U ≃ V) (Ω : CyclicPerm V)
    {a b c : U} (h : (cyclicPermPullback e Ω).IsClockwise3 a b c) :
    Ω.IsClockwise3 (e a) (e b) (e c) := by
  let Ω' := cyclicPermPullback e Ω
  have hFirst {X : Set U} {x y : U} (hh : Ω'.FirstHitIn X x y) :
      Ω.FirstHitIn (e '' X) (e x) (e y) := by
    obtain ⟨k, hk, he, hy, hless⟩ := hh
    refine ⟨k, hk, (iterate_pullback e Ω k x).symm.trans (congrArg e he),
      mem_image_of_mem _ hy, ?_⟩
    rintro j hj hjk ⟨z, hz, hzEq⟩
    exact hless j hj hjk (e.injective (hzEq.trans (iterate_pullback e Ω j x).symm) ▸ hz)
  obtain ⟨hab, hac, hbc, ha, hb, hc, h₁, h₂, h₃⟩ := Ω'.isClockwise3_iff.mp h
  have hImage : e '' ({a, b, c} : Set U) = ({e a, e b, e c} : Set V) := by
    simp [image_insert_eq]
  exact Ω.isClockwise3_iff.mpr
    ⟨e.injective.ne hab, e.injective.ne hac, e.injective.ne hbc, ha, hb, hc,
      hImage ▸ hFirst h₁, hImage ▸ hFirst h₂, hImage ▸ hFirst h₃⟩

/-- Relabel a disc rendition by a graph isomorphism, preserving every
cell and the number of contacts of every cell. -/
theorem exists_relabelled_disc_rendition {S U V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {H : SimpleGraph U} {Ω : CyclicPerm V}
    (D : TWDiscRendition S G Ω) (iso : H ≃g G) :
    ∃ D' : TWDiscRendition S H (cyclicPermPullback iso.toEquiv Ω),
      D'.disk = D.disk ∧ D'.dec.cells = D.dec.cells ∧
      ∀ Γ, (D'.dec.boundary Γ).ncard = (D.dec.boundary Γ).ncard := by
  let point := iso.toEquiv.toEmbedding.trans D.dec.drawing.point
  have hRange : range point = range D.dec.drawing.point := by
    ext p
    exact ⟨fun ⟨x, hx⟩ => ⟨iso x, hx⟩, fun ⟨x, hx⟩ =>
      ⟨iso.symm x, by change D.dec.drawing.point (iso (iso.symm x)) = p; simpa using hx⟩⟩
  let Q : TWCrossingDrawing S H := {
    point := point
    line := fun e => D.dec.drawing.line (iso.mapEdgeSet e)
    ends := by
      intro e x y he
      exact D.dec.drawing.ends _ (congrArg (Sym2.map iso.toEquiv) he)
    line_vertices := by
      intro e v
      change D.dec.drawing.point (iso v) ∈ D.dec.drawing.line (iso.mapEdgeSet e) ↔ v ∈ e.val
      rw [D.dec.drawing.line_vertices]
      apply (Sym2.mem_map).trans
      constructor
      · rintro ⟨x, hx, hEq⟩
        exact iso.injective hEq ▸ hx
      · intro hv
        exact ⟨v, hv, rfl⟩
    finite_crossings := by
      intro e f hne
      rw [hRange]
      exact D.dec.drawing.finite_crossings (iso.mapEdgeSet.injective.ne hne) }
  have hSupport : Q.support = D.dec.drawing.support := by
    change (range point ∪ ⋃ e, D.dec.drawing.line (iso.mapEdgeSet e)) =
      range D.dec.drawing.point ∪ ⋃ e, D.dec.drawing.line e
    rw [hRange, iso.mapEdgeSet.surjective.iUnion_comp]
  let D' : TWDecomposition S H := {
    drawing := Q
    cells := D.dec.cells
    closedDisc := D.dec.closedDisc
    disjoint_interiors := D.dec.disjoint_interiors
    boundary_vertices := fun Γ hΓ => by
      change discBd Γ ∩ Q.support ⊆ range point
      rw [hSupport, hRange]
      exact D.dec.boundary_vertices Γ hΓ
    meet_vertices := by
      intro Γ hΓ Λ hΛ hne
      change Γ ∩ Λ ⊆ range point
      rw [hRange]
      exact D.dec.meet_vertices hΓ hΛ hne
    edges_in_cells := fun e => by
      change ∃ Γ ∈ D.dec.cells, D.dec.drawing.line (iso.mapEdgeSet e) \ range point ⊆ discInt Γ
      rw [hRange]
      exact D.dec.edges_in_cells _ }
  have hNode : D'.nodes = iso.toEquiv ⁻¹' D.dec.nodes := rfl
  have hBoundary (Γ : Set S) : D'.boundary Γ = iso.toEquiv ⁻¹' D.dec.boundary Γ := rfl
  let Ω' := cyclicPermPullback iso.toEquiv Ω
  have hBar : Ω'.bar = iso.toEquiv ⁻¹' Ω.bar := rfl
  obtain ⟨hCircle, φ, hMem, hClock⟩ := D.order
  refine ⟨{ dec := D', disk := D.disk, isDisc := D.isDisc
            drawing_le := hSupport.symm ▸ D.drawing_le
            cells_le := D.cells_le
            rim := ?_
            order := ?_
            rim_nodes := ?_
            rim_drawing := ?_ }, rfl, rfl, ?_⟩
  · rw [hBoundary, hBar, D.rim]
  · exact ⟨hCircle, φ, fun x hx => hMem (iso x) hx, fun a b c h =>
      hClock _ _ _ (cyclicPermPullback_clockwise3 iso.toEquiv Ω h)⟩
  · rw [hNode, hBar]
    exact preimage_mono D.rim_nodes
  · intro p hp
    have hp' : p ∈ discBd D.disk ∩ D.dec.drawing.support := by rwa [← hSupport]
    obtain ⟨v, hv, he⟩ := D.rim_drawing hp'
    exact ⟨iso.symm v, by change iso (iso.symm v) ∈ Ω.bar; simpa using hv,
      by change D.dec.drawing.point (iso (iso.symm v)) = p; simpa using he⟩
  · intro Γ
    rw [hBoundary]
    exact ncard_preimage_of_injective_subset_range iso.toEquiv.injective
      (by rw [iso.toEquiv.surjective.range_eq]; exact subset_univ _)

/-- A vortex-free rendition of the full graph gives a separation of
order zero, with the whole graph on the retained side. -/
theorem vortexFreeSide_zero_of_vortexFree_rendition {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (D : TWDiscRendition S G Ω)
    (hSmall : ∀ Γ ∈ D.dec.cells, ¬ D.dec.IsVortex Γ) : TWVortexFreeSide S G Ω 0 := by
  refine ⟨univ, ∅, by simp, by simp, by simp, by simp, Ω, ?_⟩
  let iso : G.induce (univ \ ∅) ≃g G :=
    { toEquiv := { toFun := Subtype.val
                   invFun := fun x => ⟨x, mem_univ _, by simp⟩
                   left_inv := fun _ => rfl
                   right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have hRestrict : Ω.IsRestriction (univ \ ∅) Ω := by
    refine ⟨by simp, ?_⟩
    intro x hx
    exact ⟨1, le_rfl, rfl, Ω.bijOn.mapsTo hx, fun j hj hlt => (Nat.not_lt_of_ge hj hlt).elim⟩
  obtain ⟨D', _, hCells, hBound⟩ := exists_relabelled_disc_rendition D iso
  refine ⟨cyclicPermPullback iso.toEquiv Ω, D', hRestrict, rfl, ?_, ?_⟩
  · intro x _
    rfl
  · intro Γ hΓ hVortex
    apply hSmall Γ (hCells ▸ hΓ)
    unfold TWDecomposition.IsVortex at hVortex ⊢
    rwa [← hBound Γ]

end Paper2.ExtTW2022
