module

public import GraphMinor.GM14.Defs
import GraphMinor.GM14.Section3b
import GraphMinor.GM10.TangleLemmas
import GraphMinor.GM11.Section88
import GraphMinor.GM14.Section3
import GraphMinor.GM15.Section3
import GraphMinor.GM15.Section4
import GraphMinor.GM16.Section9Zones
import GraphMinor.GM16.Section9Dials
import GraphMinor.GM16.Section9ZonePreservation

/-! Clear a family of disjoint zones centred at arbitrary atoms and retain
the restricted tangle orientation on the resulting drawing. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Hypergraph GM10 GM11 GM14 GM15 GM16

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]

omit [ConnectedSpace S] in
private theorem atom_mem_clear_of_disjoint {H : Drawing S} {d : Set S → Set S → ℕ}
    {γ : ℕ} {z Ω a : Set S} (hΩ : IsLambdaZoneAround H d γ z Ω) (ha : a ∈ H.A)
    (hDisjoint : Disjoint a Ω) : a ∈ (clearedSubdrawing H Ω).A := by
  obtain ⟨x,hxa⟩ := atom_nonempty ha
  obtain ⟨b,hb,hxb⟩ := exists_atom_of_point (clearedSubdrawing H Ω) x
  have hbOld : b ∈ H.A := by
    rcases hb with (⟨v,hv,rfl⟩ | he) | hr
    · exact Or.inl (Or.inl ⟨v,(clearedSubdrawing_isSubdrawing H Ω).1 hv,rfl⟩)
    · exact Or.inl (Or.inr ((clearedSubdrawing_isSubdrawing H Ω).2 he))
    · rcases clearedSubdrawing_region_eq_or_mem_R hΩ hr with hEq | hRegion
      · exact (Set.disjoint_left.mp hDisjoint hxa (hEq ▸ hxb)).elim
      · exact Or.inr hRegion
  exact (atom_eq_of_mem ha hbOld hxa hxb).symm ▸ hb

/-- A zone with arbitrary central atom remains a zone after clearing
another zone with disjoint closure. -/
theorem vortex_zone_after_clear {H : Drawing S} {θ γ : ℕ}
    {T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' : Set S → Set S → ℕ} {a b Λ Ω : Set S}
    (hΛ : IsLambdaZoneAround H d γ a Λ) (hΩ : IsLambdaZoneAround H d γ b Ω)
    (hDisjoint : Disjoint (closure Λ) (closure Ω))
    (hClear : IsClearedTangle H T d θ γ Ω T' d') :
    IsLambdaZoneAround (clearedSubdrawing H Ω) d' γ a Λ := by
  have ha : a ∈ (clearedSubdrawing H Ω).A :=
    atom_mem_clear_of_disjoint hΩ hΛ.z_mem
      (hDisjoint.mono (hΛ.z_subset.trans subset_closure) subset_closure)
  refine ⟨ha,hΛ.isOpenDisc,hΛ.z_subset,hΛ.isOArc_bd,hΛ.isClosedDisc_closure,?_,?_,?_⟩
  · exact oArc_subset_interSet_U hΛ.isOArc_bd hΛ.bd_subset_U
      (fun _ hx => ⟨mem_univ _,fun h => hDisjoint.notMem_of_mem_left hx.1 (subset_closure h)⟩)
  · intro c hc hcΛ
    have hcOld := cleared_atom_mem_of_disjoint hΩ (hDisjoint.mono_right subset_closure) hc hcΛ
    exact ((hClear.dist_bounds a hΛ.z_mem c hcOld a ha c hc Subset.rfl Subset.rfl).2).trans
      (hΛ.dist_le c hcOld hcΛ)
  · intro he
    exact hΛ.two_le_of_edge ((clearedSubdrawing_isSubdrawing H Ω).2 he)

omit [T2Space S] [ConnectedSpace S] in
/-- The exterior left after clearing the indicated open zones. -/
def drawingOutsideZones {I : Type} (H : Drawing S) (Λ : I → Set S) (J : Finset I) :
    Drawing S := H.interSet (univ \ ⋃ i ∈ J, Λ i)

/-- At the total clearing cost, low-order tangle orientations restrict
to the exterior of all the zones, including zones centred at faces. -/
theorem exists_tangle_after_clearing_vortex_zones (hS : IsClosedSurface S)
    {H : Drawing S} {θ γ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hMetric : HasTangleMetric H θ T d)
    {I : Type} (J : Finset I) (z Λ : I → Set S)
    (hZones : ∀ i ∈ J, IsLambdaZoneAround H d γ (z i) (Λ i))
    (hDisjoint : Pairwise fun i j => Disjoint (closure (Λ i)) (closure (Λ j)))
    (hθ : (4*γ+2)*J.card < θ) :
    ∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ),
      HasTangleMetric (drawingOutsideZones H Λ J) (θ-(4*γ+2)*J.card) T' d' ∧
      ∀ A B, (A,B) ∈ T → separationOrder A B < θ-(4*γ+2)*J.card →
        (A ∩ (drawingOutsideZones H Λ J).toHypergraph,
          B ∩ (drawingOutsideZones H Λ J).toHypergraph) ∈ T' := by
  classical
  have hInter {A B : Hypergraph S (Set S)} (hAB : A ≤ B) : A ∩ B = A :=
    eq_of_le_of_vertexSet_eq_of_edgeSet_eq (inter_le_left hAB le_rfl) le_rfl
      (Set.inter_eq_left.mpr hAB.vertexSet_subset) (Set.inter_eq_left.mpr hAB.edgeSet_subset)
  induction J using Finset.induction_on generalizing H θ T d with
  | empty =>
    have hEq : drawingOutsideZones H Λ ∅ = H := by
      unfold drawingOutsideZones
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty]
      exact drawing_interSet_univ H
    rw [hEq,Finset.card_empty,Nat.mul_zero,Nat.sub_zero]
    refine ⟨T,d,hMetric,?_⟩
    intro A B hAB _
    have hSep := hMetric.1.2.1.isSeparation hAB
    simpa only [hInter hSep.left_le,hInter hSep.right_le] using hAB
  | @insert j J hj ih =>
    have hjMem : j ∈ insert j J := Finset.mem_insert_self _ _
    have hOne : 4*γ+3 ≤ θ := by
      rw [Finset.card_insert_of_notMem hj,Nat.mul_succ] at hθ
      omega
    obtain ⟨T₁,d₁,hClear,_⟩ := theorem_3_2_proof hS inferInstance hOne hMetric (hZones j hjMem)
    let H₁ := clearedSubdrawing H (Λ j)
    have hMetric₁ : HasTangleMetric H₁ (θ-(4*γ+2)) T₁ d₁ := by
      simpa only [Nat.sub_sub] using hClear.hasMetric
    have hZone₁ (i : I) (hi : i ∈ J) : IsLambdaZoneAround H₁ d₁ γ (z i) (Λ i) :=
      vortex_zone_after_clear (hZones i (Finset.mem_insert_of_mem hi)) (hZones j hjMem)
        (hDisjoint (fun h => hj (h ▸ hi))) hClear
    have hθ₁ : (4*γ+2)*J.card < θ-(4*γ+2) := by
      rw [Finset.card_insert_of_notMem hj,Nat.mul_succ] at hθ
      omega
    obtain ⟨T₂,d₂,hMetric₂,hRestrict⟩ := ih hMetric₁ hZone₁ hθ₁
    have hEq : drawingOutsideZones H₁ Λ J = drawingOutsideZones H Λ (insert j J) := by
      have hClosed := isClosed_univ.sdiff (isOpen_iUnion fun i => isOpen_iUnion fun hi : i ∈ J =>
        (hZones i (Finset.mem_insert_of_mem hi)).isOpenDisc.1)
      unfold drawingOutsideZones H₁ clearedSubdrawing
      rw [drawing_interSet_inter_closed H (isClosed_univ.sdiff (hZones j hjMem).isOpenDisc.1) hClosed]
      congr 1
      ext x
      simp only [mem_inter_iff,mem_sdiff,mem_univ,true_and,mem_iUnion,Finset.mem_insert]
      constructor
      · rintro ⟨hxj,hxJ⟩ ⟨i,hi,hxi⟩
        rcases hi with rfl | hi
        · exact hxj hxi
        · exact hxJ ⟨i,hi,hxi⟩
      · intro hx
        exact ⟨fun hxj => hx ⟨j,Or.inl rfl,hxj⟩,fun ⟨i,hi,hxi⟩ => hx ⟨i,Or.inr hi,hxi⟩⟩
    have hOrder : θ-(4*γ+2)*((insert j J).card) = θ-(4*γ+2)-(4*γ+2)*J.card := by
      rw [Finset.card_insert_of_notMem hj,Nat.mul_succ]
      omega
    refine ⟨T₂,d₂,?_,?_⟩
    · rw [hOrder,← hEq]
      exact hMetric₂
    intro A B hAB hABorder
    have hAB₁ : (A ∩ H₁.toHypergraph,B ∩ H₁.toHypergraph) ∈ T₁ :=
      hClear.mem_of_order_lt A B hAB (by rw [hOrder] at hABorder; omega)
    have hAfter : separationOrder (A ∩ H₁.toHypergraph) (B ∩ H₁.toHypergraph) ≤ separationOrder A B := by
      exact ncard_le_ncard (fun _ h => ⟨h.1.1,h.2.1⟩) (A ∩ B).vertexSet_finite
    have hNew := hRestrict _ _ hAB₁ (hAfter.trans_lt (hOrder ▸ hABorder))
    have hSub : (drawingOutsideZones H₁ Λ J).toHypergraph ≤ H₁.toHypergraph :=
      toHypergraph_le_of_isSubdrawing (Drawing.span_isSubdrawing H₁ _ _)
    rw [← hEq]
    have hSubInter : H₁.toHypergraph ∩ (drawingOutsideZones H₁ Λ J).toHypergraph =
        (drawingOutsideZones H₁ Λ J).toHypergraph :=
      (GM10.inter_comm _ _).trans (hInter hSub)
    simpa only [GM10.inter_assoc,hSubInter] using hNew

end Paper2.Surfaces
