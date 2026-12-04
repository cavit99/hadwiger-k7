module

public import Paper2.HighTangle.AnnulusComplement
public import Paper2.HighTangle.ReceiverDiscDrawing
public import Paper2.HighTangle.ReceiverSocietyReduction
import GraphMinor.HP25.SplitTools

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph Graph GraphMinor GraphMinor.HP25 GraphMinor.Surface GraphMinor.GM09

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- Cut the apex-deleted host along a clean surviving cycle. The exterior
uses the entire host outside the strict disc, with the exact rim order
needed for society truncation and rural gluing. -/
theorem SphericalCut.receiver_cut_after_clearing (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    {b : ℕ} (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
    (a : Fin n) (ha : a ∈ cut.major)
    (cleared : ∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅)
    {Δ : Set SphereSpace} (hΔ : IsClosedDisc Δ) (outside : Δᶜ.Nonempty)
    (clean : ∀ p ∈ C.designated, Disjoint Δ p)
    {z : cut.coreVertices} (P : cut.coreGraph.Walk z z) (hP : P.IsCycle)
    (front : frontier Δ = cut.coreDrawing.walkTrace P) :
    let V := ↥({a}ᶜ : Set (Fin n))
    let J := delete G {a}
    let B := (interior Δ)ᶜ
    ∃ (K : Graph V (Sym2 V)) (E : Society V (Sym2 V)) (Γ : GraphDrawing K SphereSpace)
      (ν : V → SphereSpace) (φ : Circle ≃ₜ discBd B),
      K ≤ Graph.ofSimpleGraph J ∧ E.G ≤ Graph.ofSimpleGraph J ∧
      K.vertexSet ∩ E.G.vertexSet = E.Ω.bar ∧ K.vertexSet ∪ E.G.vertexSet = univ ∧
      K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph J).edgeSet ∧
      Disjoint K.edgeSet E.G.edgeSet ∧ IsClosedDisc B ∧
      Γ.drawing.U ⊆ Δ ∧ Δ ∩ B ⊆ discBd B ∧
      (∀ v : K.vertexSet, (Γ.iso.vertexEquiv v).val = ν v.val) ∧
      AgreesWithOArcHomeo ν E.Ω (discBd B) φ ∧
      K.vertexSet \ E.G.vertexSet = {v ∈ K.vertexSet | ν v ∈ interior Δ} := by
  classical
  intro V J B
  obtain ⟨f, L, R, _, hR, trace, partition, sep, host, incidence, _, _⟩ :=
    cut.literal_receiver_disc C a ha cleared hΔ outside clean P hP front
  let F := L.drawing.cycleImage R.support.dropLast
  let rim : Set V := {x | x ∈ R.support.dropLast}
  let I := strictCycleVertices L.drawing R.support.dropLast
  have rimverts : rim ⊆ L.vertices := fun _ hx => partition.symm ▸ Or.inr hx
  have hO : IsOArc F := L.drawing.isOArc_cycleImage (cycle_list_of_walk R hR) rimverts
  let φ₀ := hO.some
  have nonempty : rim.Nonempty := by
    use f z
    change f z ∈ R.support.dropLast
    rw [← R.support_dropLast hR.not_nil]
    exact R.dropLast.start_mem_support
  obtain ⟨Ω, hΩ, agree⟩ := receiver_cyclic_order_in_plane φ₀ rim nonempty L.drawing.pt
    (L.drawing.injOn.mono rimverts)
    (fun _ hx => L.drawing.pt_mem_cycleImage (cycle_list_of_walk R hR) rimverts hx)
  have onRim : Ω.bar ⊆ Iᶜ := by
    intro x hx hxi
    have hxr : x ∈ rim := hΩ ▸ hx
    exact Set.disjoint_left.1 sep hxi hxr
  let K := (Graph.ofSimpleGraph L.graph).induce L.vertices
  obtain ⟨hK, Γ, support, vertex, _⟩ :=
    draw_receiver_disc_portion L.drawing host L.chart L.chart_open.isEmbedding
  have cover (e : Sym2 V) (x y : V) (link : (Graph.ofSimpleGraph J).IsLink e x y)
      (strict : x ∈ I ∨ y ∈ I) : e ∈ K.edgeSet := by
    obtain ⟨same, old⟩ := link
    have hxy : J.Adj x y := J.mem_edgeSet.1 (same ▸ old)
    rcases strict with hx | hy
    · obtain ⟨hy, edge⟩ := incidence x hx y hxy
      have keep : K.IsLink e x y :=
        ⟨⟨same, same.symm ▸ L.graph.mem_edgeSet.2 edge⟩, partition.symm ▸ Or.inl hx, hy⟩
      exact keep.edge_mem
    · obtain ⟨hx, edge⟩ := incidence y hy x hxy.symm
      have keep : K.IsLink e x y :=
        ⟨⟨same, same.symm ▸ L.graph.mem_edgeSet.2 edge.symm⟩, hx, partition.symm ▸ Or.inl hy⟩
      exact keep.edge_mem
  let E := receiverCutSociety J K I Ω onRim
  have Kparts : K.vertexSet = I ∪ Ω.bar := partition.trans (congrArg (I ∪ ·) hΩ.symm)
  obtain ⟨hE, meetV, coverV, coverE, apart⟩ :=
    receiver_cut_decomposition hK I Ω onRim Kparts (@cover)
  obtain ⟨hB, bdB⟩ := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere hΔ
  have bd : frontier Δ = discBd B :=
    (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hΔ).trans bdB.symm
  have chartImage : L.chart '' F = discBd B := by
    change L.chart '' (L.drawing.cycleImage R.support.dropLast) = _
    rw [trace, image_preimage_eq_of_subset (hΔ.isClosed.frontier_subset.trans L.disc_in_range), bd]
  let φ := φ₀.trans ((L.chart_open.isEmbedding.homeomorphImage F).trans
    (Homeomorph.setCongr chartImage))
  let ν := L.chart ∘ L.drawing.pt
  have order : AgreesWithOArcHomeo ν Ω (discBd B) φ := by
    refine ⟨fun x hx => chartImage ▸ mem_image_of_mem L.chart (agree.1 x hx), ?_⟩
    intro x y z clockwise
    obtain ⟨t₁, t₂, t₃, h₁, h₂, h₃, hx, hy, hz⟩ := agree.2 x y z clockwise
    exact ⟨t₁, t₂, t₃, h₁, h₂, h₃, congrArg L.chart hx, congrArg L.chart hy, congrArg L.chart hz⟩
  have hPΔ : cut.coreDrawing.walkTrace P ⊆ Δ := front ▸ hΔ.isClosed.frontier_subset
  have locateI {x : V} : x ∈ I ↔ x ∈ K.vertexSet ∧ ν x ∈ interior Δ := by
    change (x ∈ L.vertices ∧ L.drawing.pt x ∈ Surface.inner F) ↔ _
    have inner_eq : Surface.inner F = L.chart ⁻¹' interior Δ := by
      have lift_eq : F = L.drawing.cycleImage (L.liftWalk P hPΔ).support.dropLast := by
        change L.drawing.cycleImage R.support.dropLast = _
        rw [trace, L.liftWalk_cycle_image P hPΔ hP, front]
      rw [lift_eq]
      exact (L.liftWalk_cycle_domains P hPΔ hP hΔ Subset.rfl front).2.2
    rw [inner_eq]
    rfl
  refine ⟨K, E, Γ, ν, φ, hK, hE, meetV, coverV, coverE, apart, hB, ?_, ?_, vertex, order, ?_⟩
  · rw [support]
    rintro _ ⟨p, hp, rfl⟩
    exact L.drawing_inside hp
  · rintro p ⟨hp, hnot⟩
    exact bd ▸ (show p ∈ frontier Δ from ⟨subset_closure hp, hnot⟩)
  · ext x
    change (x ∈ K.vertexSet ∧ x ∉ Iᶜ) ↔ _
    rw [notMem_compl_iff]
    exact ⟨fun hx => locateI.1 hx.2, fun hx => ⟨hx.1, locateI.2 hx⟩⟩

end Paper2.HighTangle
