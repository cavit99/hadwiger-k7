module

public import Paper2.HighTangle.ReceiverCylinderSociety
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM14.AnnulusRural
import GraphMinor.GM14.Section5

@[expose] public section

namespace Paper2.HighTangle

open Set Topology Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type}

/-- Reverse both orders of a neighbourhood on the same graph labels. -/
noncomputable def reverseReceiverNeighborhood (N : Neighborhood V E) : Neighborhood V E :=
  { N with Ω := N.Ω.reverse, Ω₀ := N.Ω₀.reverse }

private theorem receiver_reflect_clockwise {G : Graph V E} {Γ Γ' : GraphDrawing G EuclideanPlane}
    (points : ∀ v, graphDrawingVertexSet Γ' v = conjPlane '' graphDrawingVertexSet Γ v)
    {A : Set EuclideanPlane} {Ω : CyclicPerm V}
    (h : ∃ φ : Circle ≃ₜ subBd A,
      IsClockwiseDiscHomeo A φ ∧ DrawingAgreesWithOArcHomeo Γ Ω (subBd A) φ) :
    ∃ ψ : Circle ≃ₜ subBd (conjPlane '' A),
      IsClockwiseDiscHomeo (conjPlane '' A) ψ ∧
        DrawingAgreesWithOArcHomeo Γ' Ω.reverse (subBd (conjPlane '' A)) ψ := by
  obtain ⟨φ, clockwise, agree⟩ := h
  let φ₁ := (Homeomorph.inv Circle).trans φ
  let φ₂ := φ₁.trans (conjPlane.toHomeomorph.image (subBd A))
  let ψ := φ₂.trans (Homeomorph.setCongr (subBd_image_conjPlane A).symm)
  have hψ (t : Circle) : (ψ t).val = conjPlane (φ₁ t).val := rfl
  have off (t : Circle) : (φ t).val ∉ interior A := by
    have hm : (φ t).val ∈ frontier A := by
      rw [← Surface.subBd_eq_frontier]
      exact (φ t).property
    exact hm.2
  have hclock : IsClockwiseDiscHomeo (conjPlane '' A) φ₂ :=
    isClockwiseDiscHomeo_conjPlane_inv off clockwise
  have hRev := GM14.drawingAgreesWithOArcHomeo_inv agree
  refine ⟨ψ, ?_, ?_, ?_⟩
  · exact hclock
  · intro v hv
    rw [points, subBd_image_conjPlane]
    exact image_mono (hRev.1 v hv)
  · intro a b c order
    obtain ⟨x, y, z, xy, yz, zx, hx, hy, hz⟩ := hRev.2 a b c order
    refine ⟨x, y, z, xy, yz, zx, ?_, ?_, ?_⟩
    · rw [hψ, points]
      exact mem_image_of_mem _ hx
    · rw [hψ, points]
      exact mem_image_of_mem _ hy
    · rw [hψ, points]
      exact mem_image_of_mem _ hz

/-- Reflect the whole cylinder drawing. Both boundaries reverse
together, and the same labelled circuits witness the reflected nest. -/
theorem receiver_reflect_cylinder_presentation {N : Neighborhood V E} (P : Presentation N)
    (inner : IsClosedDisc P.Δ₀) {r : ℕ} (C : Fin r → Graph V E) (nest : N.IsNest P C) :
    ∃ Q : Presentation (reverseReceiverNeighborhood N),
      IsClosedDisc Q.Δ₀ ∧ (reverseReceiverNeighborhood N).IsNest Q C := by
  let M := reverseReceiverNeighborhood N
  let A := conjPlane '' P.Δ
  let B := conjPlane '' P.Δ₀
  have compact := P.isClosedDisc_Δ.isCompact.of_isClosed_subset
    P.Γ.drawing.isClosed_U (P.U_subset.trans sdiff_subset)
  obtain ⟨Γ, support, _, _, points, _, trace⟩ := GM09.GraphDrawing.transportOn P.Γ compact
    conjPlane.continuous.continuousOn conjPlane.injective.injOn
  have inside : Γ.drawing.U ⊆ A \ interior B := by
    rw [support]
    change conjPlane '' P.Γ.drawing.U ⊆ conjPlane '' P.Δ \ interior (conjPlane '' P.Δ₀)
    rw [interior_image_conjPlane, ← Set.image_sdiff conjPlane.injective]
    exact image_mono P.U_subset
  have onInner : ∃ φ : Circle ≃ₜ subBd P.Δ₀,
      IsClockwiseDiscHomeo P.Δ₀ φ ∧ DrawingAgreesWithOArcHomeo P.Γ N.Ω₀ (subBd P.Δ₀) φ := by
    rcases P.agrees_Δ₀ with ⟨eq, _⟩ | ⟨_, h⟩
    · exact ((GM14.IsClosedDisc.nonempty inner).ne_empty eq).elim
    · exact h
  let Q : Presentation M :=
    { Γ := Γ
      Δ := A
      Δ₀ := B
      isClosedDisc_Δ := isClosedDisc_image_conjPlane P.isClosedDisc_Δ
      Δ₀_subset_Δ := image_mono P.Δ₀_subset_Δ
      U_subset := inside
      mem_bd_Δ_iff := fun v hv => by
        change graphDrawingVertexSet Γ v ⊆ subBd (conjPlane '' P.Δ) ↔ v ∈ N.Ω.bar
        rw [points, subBd_image_conjPlane, Set.image_subset_image_iff conjPlane.injective]
        exact P.mem_bd_Δ_iff v hv
      mem_bd_Δ₀_iff := fun v hv => by
        change graphDrawingVertexSet Γ v ⊆ subBd (conjPlane '' P.Δ₀) ↔ v ∈ N.Ω₀.bar
        rw [points, subBd_image_conjPlane, Set.image_subset_image_iff conjPlane.injective]
        exact P.mem_bd_Δ₀_iff v hv
      agrees_Δ := receiver_reflect_clockwise points P.agrees_Δ
      agrees_Δ₀ := Or.inr ⟨isClosedDisc_image_conjPlane inner, receiver_reflect_clockwise points onInner⟩ }
  obtain ⟨circuits, apart, D, disc, containment, order⟩ := nest
  refine ⟨Q, isClosedDisc_image_conjPlane inner, circuits, apart, fun i => conjPlane '' D i, ?_, ?_, ?_⟩
  · intro i
    refine ⟨isClosedDisc_image_conjPlane (disc i).1, ?_⟩
    change subBd (conjPlane '' D i) = graphDrawingSubgraphU Γ (C i)
    rw [subBd_image_conjPlane, (disc i).2, trace]
  · exact fun i => ⟨image_mono (containment i).1, image_mono (containment i).2⟩
  · exact fun _ _ h => image_mono (order _ _ h)

/-- Attach the cylinder in the orientation registered by the two rims.
Reflection carries the very same labelled graph and nest in the second
case. -/
theorem receiver_join_cylinder_in_either_orientation {I : Type} [Finite V] [Finite E]
    {S : Society V E} {N : Neighborhood V E} (P : Presentation N) (inner : IsClosedDisc P.Δ₀)
    (G : Graph V E) (left : S.G ≤ G) (right : N.G ≤ G)
    (union : subgraphUnion G S.G N.G = G)
    (shared : S.G.vertexSet ∩ N.G.vertexSet = S.Ω.bar) (rims : Disjoint N.Ω₀.bar N.Ω.bar)
    {r : ℕ} (C : Fin r → Graph V E) (nest : N.IsNest P C)
    (a b : I ↪ V) (aRange : range a = S.Ω.bar)
    (rail : I → Graph V E) (path : ∀ i, IsGraphPathWithEnds N.G (rail i) (a i) (b i))
    (near : ∀ i, (rail i).vertexSet ∩ N.Ω₀.bar = {a i})
    (far : ∀ i, (rail i).vertexSet ∩ N.Ω.bar = {b i})
    (apart : Pairwise fun i j => Disjoint (rail i).vertexSet (rail j).vertexSet)
    (orientation :
      (N.Ω₀ = S.Ω ∧ ∀ i j k, S.Ω.IsClockwise3 (a i) (a j) (a k) → N.Ω.IsClockwise3 (b i) (b j) (b k)) ∨
      (N.Ω₀.reverse = S.Ω ∧
        ∀ i j k, S.Ω.IsClockwise3 (a i) (a j) (a k) → N.Ω.reverse.IsClockwise3 (b i) (b j) (b k)))
    (obstruction : HasSocietyObstruction S) :
    ∃ U : Society V E, U.G = G ∧ (U.Ω = N.Ω ∨ U.Ω = N.Ω.reverse) ∧
      IsNestedSociety U r ∧ HasSocietyObstruction U := by
  rcases orientation with ⟨h, order⟩ | ⟨h, order⟩
  · obtain ⟨U, hU, rim, hNest, hObs⟩ := receiver_join_registered_cylinder P inner G left right union
      h shared rims C nest a b aRange rail path near far apart order obstruction
    exact ⟨U, hU, Or.inl rim, hNest, hObs⟩
  · obtain ⟨Q, hQ, hNest⟩ := receiver_reflect_cylinder_presentation P inner C nest
    obtain ⟨U, hU, rim, hNest, hObs⟩ := receiver_join_registered_cylinder Q hQ G left right union
      h shared rims C hNest a b aRange rail path near far apart order obstruction
    exact ⟨U, hU, Or.inr rim, hNest, hObs⟩

end Paper2.HighTangle
