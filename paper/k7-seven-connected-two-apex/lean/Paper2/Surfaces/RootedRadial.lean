module

public import GraphMinor.GM14.Defs
import GraphMinor.GM09.PlanarNests
import GraphMinor.GM12.Section1
import GraphMinor.GM12.Section4WalkMetric
import GraphMinor.Surface.DiscsInSurface

/-! A short radial circuit through separator vertices traps any tail
that starts on the small side and misses the separator. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface GM10 GM11 GM14 Hypergraph Set Topology

private theorem support_of_vertex_on_walk {S : Type} [TopologicalSpace S] [T1Space S]
    {Γ : Drawing S} {u v x : S} (W : GraphWalk Γ.toGraph u v) (hx : x ∈ Γ.V)
    (hWalk : x ∈ (walkDrawing Γ W).U) : x ∈ W.support := by
  rw [mem_walkDrawing_U] at hWalk
  rcases hWalk with h | ⟨e, he, hxe⟩
  · exact h
  · have hSub := walkDrawing_isSubdrawing Γ W
    have hEdge : e ∈ (walkDrawing Γ W).E := by rwa [walkDrawing_E]
    have hx' : x ∈ closure e ∩ (walkDrawing Γ W).V :=
      (hSub.closure_inter_V hEdge).symm ▸ ⟨hxe, hx⟩
    simpa only [walkDrawing_V, mem_ofPred_eq] using hx'.2

/-- A nontrivial tail of the drawing whose start lies on the small side
and whose vertices avoid the separator lies in one closed disc bounded
by a radial circuit of length at most twice the separation order. -/
theorem short_radial_enclosure_of_tail {S : Type} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) {Γ : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hm : HasTangleMetric Γ θ T d)
    {A B : Hypergraph S (Set S)} (hSmall : (A, B) ∈ T)
    {a b : S} (W : GraphWalk Γ.toGraph a b) (hW : W.IsSimple) (hab : a ≠ b)
    (ha : a ∈ A.vertexSet) (hAvoid : ∀ x ∈ W.support, x ∉ (A ∩ B).vertexSet) :
    ∃ (K C : Drawing S) (Δ : Set S),
      (PaintingOrDrawing.drawing Γ).IsRadialDrawing K ∧ C.IsSubdrawing K ∧ C.IsCircuit ∧
      C.length < 2 * θ ∧ C.length ≤ 2 * separationOrder A B ∧
      C.V ∩ Γ.V ⊆ (A ∩ B).vertexSet ∧ IsClosedDisc Δ ∧ subBd Δ = C.U ∧
      (walkDrawing Γ W).U ⊆ Δ := by
  obtain ⟨e, c, he, heW⟩ : ∃ e c, Γ.toGraph.IsLink e a c ∧ e ∈ W.edges := by
    cases W with
    | nil _ => exact (hab rfl).elim
    | cons h W => exact ⟨_, _, h, List.mem_cons_self⟩
  have haE : a ∈ closure e := (show a ∈ closure e ∩ Γ.V from
    he.2.2.2.symm ▸ mem_insert a _).1
  obtain ⟨hT, K, ins, hK, hslope, _⟩ := hm
  have hsep := hT.2.1.isSeparation hSmall
  have heA : e ∈ A.edgeSet := by
    have h : e ∈ A.edgeSet ∪ B.edgeSet := hsep.edgeSet_union.symm ▸ he.edge_mem
    refine h.resolve_right fun heB => hAvoid a W.start_mem_support ⟨ha, ?_⟩
    exact B.vertex_mem_of_inc ((inc_iff_of_le hsep.right_le heB).mpr ⟨he.edge_mem, he.left_mem, haE⟩)
  obtain ⟨C, hC, hCK, hLen, hCut, hE⟩ :=
    (GM12.theorem_1_1_proof hS hT ⟨e, he.edge_mem⟩ hK hslope hsep
      (hT.2.1.order_lt hSmall)).mp hSmall e heA
  obtain ⟨hΔ, hBd, _⟩ := hslope C hC hCK hLen
  have hLenBound : C.length ≤ 2 * separationOrder A B := by
    rw [(GM12.circuit_length_eq_two_mul_ncard hK.2.1 hC hCK).1]
    exact Nat.mul_le_mul_left 2 (ncard_le_ncard hCut (A ∩ B).vertexSet_finite)
  have hDis : Disjoint (walkDrawing Γ W).U (frontier (ins C)) := by
    rw [← subBd_eq_frontier, hBd]
    refine Set.disjoint_left.mpr fun x hx hxc => ?_
    have hxU := (walkDrawing_isSubdrawing Γ W).U_subset hx
    have hMeet : Γ.U ∩ K.U = Γ.V := hK.2.1.1
    have hxV : x ∈ Γ.V := hMeet.subset ⟨hxU, hCK.U_subset hxc⟩
    have hCV : x ∈ C.V := by
      rw [C.U_eq] at hxc
      rcases hxc with hxC | hxC
      · exact hxC
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hxC
        exact ((hCK.closure_inter_V hf).symm.subset ⟨hxf, hK.2.1.2.1 hxV⟩).2
    exact hAvoid x (support_of_vertex_on_walk W hxV hx) (hCut ⟨hCV, hxV⟩)
  have hPre := GM09.PlanarNests.Drawing.IsPathBetween.isPreconnected_U (walkDrawing_isPathBetween Γ hW)
  have haW : a ∈ (walkDrawing Γ W).U := (mem_walkDrawing_U Γ W).mpr
    (Or.inl W.start_mem_support)
  exact ⟨K, C, ins C, hK, hCK, hC, hLen, hLenBound, hCut, hΔ, hBd,
    GM12.subset_of_disjoint_frontier hPre hΔ.isClosed hDis haW
      (closure_minimal hE hΔ.isClosed haE)⟩

/-- Linkage starts are free when no one of the disjoint tails lies in a
closed disc bounded by a sufficiently short radial circuit. -/
theorem free_roots_of_no_short_radial_enclosure {S : Type} [TopologicalSpace S]
    [T2Space S] [ConnectedSpace S] (hS : IsClosedSurface S) {Γ : Drawing S} {θ n : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hm : HasTangleMetric Γ θ T d) (hθ : n ≤ θ)
    {a : Fin n ↪ S} {b : Fin n → S} (W : ∀ i, GraphWalk Γ.toGraph (a i) (b i))
    (hPath : ∀ i, (W i).IsSimple) (hEnds : ∀ i, a i ≠ b i)
    (hDisj : Pairwise fun i j => Disjoint {x | x ∈ (W i).support} {x | x ∈ (W j).support})
    (hOutside : ∀ i (K C : Drawing S) (Δ : Set S),
      (PaintingOrDrawing.drawing Γ).IsRadialDrawing K → C.IsSubdrawing K → C.IsCircuit →
      C.length < 2 * n → IsClosedDisc Δ → subBd Δ = C.U →
      ¬ (walkDrawing Γ (W i)).U ⊆ Δ) :
    IsFreeSet Γ.toHypergraph T θ (range a) := by
  have hCard : (range a).ncard = n := by
    rw [ncard_range_of_injective a.injective, Nat.card_fin]
  refine ⟨?_, hCard.symm ▸ hθ, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (W i).mem_vertexSet_of_mem_support (W i).start_mem_support
  intro A B hSmall hA
  by_contra h
  have hOrder : separationOrder A B < n := hCard ▸ Nat.lt_of_not_ge h
  have hOne : ∃ i, ∀ x ∈ (W i).support, x ∉ (A ∩ B).vertexSet := by
    by_contra! hn
    choose hit hPathHit hSepHit using hn
    have hinj : Function.Injective hit := by
      intro i j he
      by_contra hij
      exact Set.disjoint_left.mp (hDisj hij) (hPathHit i) (he.symm ▸ hPathHit j)
    have hCount := ncard_le_ncard
      (show range hit ⊆ (A ∩ B).vertexSet from range_subset_iff.mpr hSepHit)
      (A ∩ B).vertexSet_finite
    rw [ncard_range_of_injective hinj, Nat.card_fin] at hCount
    exact hOrder.not_ge hCount
  obtain ⟨i, hi⟩ := hOne
  obtain ⟨K, C, Δ, hK, hCK, hC, _, hLen, _, hΔ, hBd, hTail⟩ :=
    short_radial_enclosure_of_tail hS hm hSmall (W i) (hPath i) (hEnds i) (hA (mem_range_self i)) hi
  exact hOutside i K C Δ hK hCK hC (hLen.trans_lt (Nat.mul_lt_mul_of_pos_left hOrder (by decide)))
    hΔ hBd hTail

/-- On a closed nonspherical surface, a disc whose boundary misses
the rim of an outer nest disc contains that nest disc if it meets it
and also contains a point outside it. -/
theorem nest_disc_subset_of_enclosure {S : Type} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) (hSphere : ¬ IsSphere S)
    {B Δ : Set S} (hB : IsClosedDisc B) (hΔ : IsClosedDisc Δ)
    {C : Drawing S} (hC : C.IsCircuit) (hBd : subBd Δ = C.U)
    (hDisj : Disjoint C.U (frontier B)) (hMeet : (B ∩ Δ).Nonempty)
    (hOut : (Δ \ B).Nonempty) : B ⊆ Δ := by
  have hBC : Disjoint B C.U := by
    refine Set.disjoint_left.mpr fun x hxB hxC => ?_
    have hCsub : C.U ⊆ B := GM12.subset_of_disjoint_frontier
      (isOArc_of_isCircuit hC).isPreconnected hB.isClosed hDisj hxC hxB
    obtain ⟨⟨hSub, hDisc, hRim⟩, _⟩ := discIns_spec hB hC hCsub
    have hSurf : IsSurface S := ⟨hS.1, hS.2.1, fun y => (hS.2.2 y).isManifoldPoint⟩
    have hΔBd : discBd Δ = C.U := (GM14.IsClosedDisc.subBd_eq_discBd hS hΔ).symm.trans hBd
    have heq := eq_of_discBd_eq hSurf hSphere hΔ hDisc (hΔBd.trans hRim.symm)
    exact hOut.some_mem.2 (hSub (heq ▸ hOut.some_mem.1))
  have hBconn : IsPreconnected B := by
    obtain ⟨e⟩ := hB
    have he : Continuous fun p : ClosedUnitDisc => (e p).val :=
      continuous_subtype_val.comp e.continuous
    have hr : range (fun p : ClosedUnitDisc => (e p).val) = B := by
      ext x
      constructor
      · rintro ⟨p, hp⟩
        exact hp ▸ (e p).property
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    let : PreconnectedSpace ClosedUnitDisc :=
      Subtype.preconnectedSpace (convex_closedBall (0 : EuclideanPlane) 1).isPreconnected
    exact hr ▸ isPreconnected_range he
  have hFrontier : Disjoint B (frontier Δ) := by rwa [← subBd_eq_frontier, hBd]
  exact GM12.subset_of_disjoint_frontier hBconn hΔ.isClosed hFrontier
    hMeet.some_mem.1 hMeet.some_mem.2

end Paper2.Surfaces
