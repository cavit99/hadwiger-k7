module

public import Paper2.ExtKNTW18.RegionConnectivity
public import Paper2.ExtKNTW18.Truncations
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section10
import GraphMinor.GM09.Section10g
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11 GraphMinor.Surface

variable {V E : Type} {S T : Society V E} {Z : Set V} {A B : Graph V E}

private theorem escape_from_disjoint_region (hTG : T.G = deleteVertices S.G Z)
    (hsep : IsGraphSeparation T.G A B) (hdis : Disjoint V(A) V(B))
    {a b : V} (W : GraphWalk S.G a b) (ha : a ∈ V(A)) (hb : b ∉ V(A)) :
    ∃ v, v ∈ W.support ∧ v ∈ regionInteriorAttachments S A B Z := by
  induction W with
  | nil => exact (hb ha).elim
  | @cons u v _ e he W ih =>
    by_cases hv : v ∈ V(A)
    · obtain ⟨w, hw, hwA⟩ := ih hv hb
      exact ⟨w, List.mem_cons_of_mem u hw, hwA⟩
    · have hvZ : v ∈ Z := by
        by_contra hn
        have huZ := (show u ∈ V(deleteVertices S.G Z) from hTG ▸ hsep.1.vertexSet_mono ha).2
        have heT : T.G.IsLink e u v := hTG.symm ▸ (deleteVertices_isLink _ _).mpr ⟨he, huZ, hn⟩
        rcases (hsep.2.2.2.1.symm ▸ heT.edge_mem : e ∈ E(A) ∪ E(B)) with h | h
        · exact hv ((hsep.1.isLink_iff h).mpr heT).right_mem
        · exact Set.disjoint_left.mp hdis ha ((hsep.2.1.isLink_iff h).mpr heT).left_mem
      exact ⟨v, List.mem_cons_of_mem _ W.start_mem_support,
        ⟨hvZ, u, ⟨ha, fun h => Set.disjoint_left.mp hdis ha h⟩, e, he⟩⟩

/-- A circuit through a region with empty interface and at most one
strict attachment stays inside the region away from the deletion set.
Otherwise both arcs of the circuit would use its only attachment. -/
theorem circuit_off_deletion_stays_in_disjoint_region
    (hTG : T.G = deleteVertices S.G Z) (hsep : IsGraphSeparation T.G A B)
    (hdis : Disjoint V(A) V(B))
    (hattach : (regionInteriorAttachments S A B Z).ncard ≤ 1)
    {C : Graph V E} (hC : IsGraphCircuit S.G C) (hmeet : (V(C) ∩ V(A)).Nonempty) :
    V(C) \ Z ⊆ V(A) := by
  obtain ⟨a, haC, haA⟩ := hmeet
  intro b hb
  by_contra hbA
  obtain ⟨P, Q, _, _, hP, hQ, _, _, heq, _, _⟩ := hC.exists_two_paths haC hb.1
    (fun h => hbA (h ▸ haA))
  have escape {P : Graph V E} (hP : IsGraphPathWithEnds S.G P a b) :
      ∃ z ∈ V(P), z ∈ regionInteriorAttachments S A B Z := by
    obtain ⟨W, _, hV, _⟩ := hP.2
    obtain ⟨W', hsupp, _⟩ := exists_walk_up_of_le hP.le W
    obtain ⟨v, hv, hvA⟩ := escape_from_disjoint_region hTG hsep hdis W' haA hbA
    exact ⟨v, hV.symm ▸ hsupp ▸ hv, hvA⟩
  obtain ⟨u, huP, hu⟩ := escape hP
  obtain ⟨v, hvQ, hv⟩ := escape hQ
  have hne : u ≠ v := by
    intro he
    rcases (heq ▸ ⟨huP, he.symm ▸ hvQ⟩ : u ∈ ({a, b} : Set V)) with ha' | hb'
    · exact (show a ∈ V(deleteVertices S.G Z) from hTG ▸ hsep.1.vertexSet_mono haA).2 (ha' ▸ hu.1)
    · exact hb.2 (hb' ▸ hu.1)
  have hfin : (regionInteriorAttachments S A B Z).Finite :=
    S.finite_V.subset fun v hv => by
      obtain ⟨_, _, _, e, he⟩ := hv
      exact he.right_mem
  have hm := ncard_le_ncard (pair_subset hu hv) hfin
  rw [ncard_pair hne] at hm
  omega

/-- A ring can meet at most one member of the family of poor minimum
regions whose interfaces are empty. -/
theorem OrderedMinimumBumpRegions.disjoint_poor_regions_meet_circuit_at_most_once
    {k r : ℕ} (R : OrderedMinimumBumpRegions T k r)
    (hTG : T.G = deleteVertices S.G Z) {C : Graph V E}
    (hC : IsGraphCircuit S.G C) {i j : Fin r}
    (hKi : V(R.left i) ∩ V(R.right i) = ∅) (hKj : V(R.left j) ∩ V(R.right j) = ∅)
    (hi : (regionInteriorAttachments S (R.left i) (R.right i) Z).ncard ≤ 1)
    (hCi : (V(C) ∩ V(R.left i)).Nonempty) (hCj : (V(C) ∩ V(R.left j)).Nonempty) :
    i = j := by
  by_contra hn
  obtain ⟨v, hvC, hvj⟩ := hCj
  have hvZ : v ∉ Z := (show v ∈ V(deleteVertices S.G Z) from
    hTG ▸ (R.separation j).1.vertexSet_mono hvj).2
  have hvi := circuit_off_deletion_stays_in_disjoint_region hTG (R.separation i)
    (Set.disjoint_iff_inter_eq_empty.mpr hKi) hi hC hCi ⟨hvC, hvZ⟩
  have left {L M : Graph V E} (h : V(L) ∩ V(M) = ∅) {v : V} (hv : v ∈ V(L)) :
      v ∈ V(L) \ V(M) :=
    ⟨hv, fun hw => (h ▸ ⟨hv, hw⟩ : v ∈ (∅ : Set V)).elim⟩
  exact Set.disjoint_left.mp (R.disjoint_interiors hn) (left hKi hvi) (left hKj hvj)

/-- The strict side of a minimum region lies outside the core if it misses
a displayed ring. Its paths to the outer boundary avoid the interface. -/
theorem OrderedMinimumBumpRegions.strict_interior_outside_core_of_misses_ring
    {k r s : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {U : Society V E} {N : Neighborhood V E} (hc : S.IsComposition U N)
    {D : Presentation N} {C : Fin s → Graph V E} (hN : N.IsNest D C)
    {j : Fin s} (hd : Disjoint (V(R.left i) \ V(R.right i)) V(C j)) :
    Disjoint (V(R.left i) \ V(R.right i)) V(U.G) := by
  have hAS : R.left i ≤ S.G := (R.separation i).1.trans (hTG ▸ deleteVertices_le _ _)
  refine Set.disjoint_left.mpr fun v hv hvU => ?_
  obtain ⟨u, hu, ⟨W⟩⟩ := R.reaches_root i v hv
  have hsub := (induce_le (sdiff_subset : V(R.left i) \ V(R.right i) ⊆ V(R.left i))).trans hAS
  obtain ⟨W', hsupp, _⟩ := exists_walk_up_of_le hsub W.reverse
  obtain ⟨a, _, b, _, P, _, hP, hends⟩ := exists_isFromToPathWithEnds_of_walk W'
    (hΩ.bar_subset (R.roots_boundary i hu)) hvU
  obtain ⟨a', haP, haC⟩ :=
    nonempty_inter_circuit_of_isFromToPath_comp hc Subset.rfl hN j ⟨a, b, hends⟩
  have hm := hP haP
  rw [hsupp] at hm
  exact Set.disjoint_left.mp hd (W.reverse.mem_vertexSet_of_mem_support hm) haC

/-- A minimum region with empty interface belongs to the rural
neighbourhood whenever it misses a displayed ring. -/
theorem OrderedMinimumBumpRegions.left_outside_core_of_misses_ring
    {k r s : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hK : V(R.left i) ∩ V(R.right i) = ∅)
    {U : Society V E} {N : Neighborhood V E} (hc : S.IsComposition U N)
    {D : Presentation N} {C : Fin s → Graph V E} (hN : N.IsNest D C)
    {j : Fin s} (hd : Disjoint V(R.left i) V(C j)) :
    R.left i ≤ N.G ∧ Disjoint V(R.left i) V(U.G) := by
  have hAS : R.left i ≤ S.G := (R.separation i).1.trans (hTG ▸ deleteVertices_le _ _)
  have he := sdiff_eq_left.mpr (Set.disjoint_iff_inter_eq_empty.mpr hK)
  have hU := R.strict_interior_outside_core_of_misses_ring i hTG hΩ hc hN (j := j) (he.symm ▸ hd)
  rw [he] at hU
  exact ⟨IsGraphSeparation.le_left_of_disjoint (IsGraphSeparation.symm hc.1.1) hAS hU, hU⟩

/-- A deletion outside the core and all displayed rings retains those
rings with the restricted outer boundary. This permits descent within
the nested truncations rather than discarding nesting at minimisation. -/
theorem nested_of_deletion_disjoint_from_core_and_rings
    {U W : Society V E} {N : Neighborhood V E} {D : Presentation N}
    {s : ℕ} {C : Fin s → Graph V E}
    (hcomp : S.IsComposition U N) (hdisc : IsClosedDisc D.Δ₀) (hN : N.IsNest D C)
    (hW : W.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ W.Ω)
    (hU : Disjoint V(U.G) Z) (hC : ∀ i, Disjoint V(C i) Z) :
    IsNestedSociety W s := by
  let G := deleteVertices N.G Z
  have hs := hcomp.1.1
  have hG : G ≤ N.G := deleteVertices_le _ _
  have hGU : U.G ≤ W.G := by
    rw [hW]
    refine ⟨fun v hv => ⟨hs.1.vertexSet_mono hv, Set.disjoint_left.mp hU hv⟩, ?_⟩
    intro e a b h
    exact (deleteVertices_isLink _ _).mpr
      ⟨h.mono hs.1, Set.disjoint_left.mp hU h.left_mem, Set.disjoint_left.mp hU h.right_mem⟩
  have hGW : G ≤ W.G := by
    rw [hW]
    refine ⟨fun v hv => ⟨hs.2.1.vertexSet_mono hv.1, hv.2⟩, ?_⟩
    intro e a b he
    obtain ⟨h, ha, hb⟩ := (deleteVertices_isLink _ _).mp he
    exact (deleteVertices_isLink _ _).mpr ⟨h.mono hs.2.1, ha, hb⟩
  have houter {v : V} (hv : v ∈ W.Ω.bar) : v ∈ V(G) :=
    ⟨N.bar_subset (hcomp.2.1.symm ▸ hΩ.bar_subset hv), (show v ∈ S.Ω.bar ∩ Zᶜ from hΩ.1 ▸ hv).2⟩
  have hinner {v : V} (hv : v ∈ N.Ω₀.bar) : v ∈ V(G) :=
    ⟨N.bar₀_subset hv, Set.disjoint_left.mp hU (U.bar_subset (hcomp.2.2.1 ▸ hv))⟩
  let N' : Neighborhood V E :=
    ⟨G, W.Ω, N.Ω₀, N.finite_V.subset hG.vertexSet_mono,
      N.finite_E.subset hG.edgeSet_mono, fun _ => houter, fun _ => hinner⟩
  have hsep : IsGraphSeparation W.G U.G N'.G := by
    refine ⟨hGU, hGW, ?_, ?_, hs.2.2.2.2.mono_right hG.edgeSet_mono⟩
    · refine (union_subset hGU.vertexSet_mono hGW.vertexSet_mono).antisymm ?_
      intro v hv
      have hw : v ∈ V(deleteVertices S.G Z) := hW ▸ hv
      rcases (hs.2.2.1.symm ▸ hw.1 : v ∈ V(U.G) ∪ V(N.G)) with hm | hm
      · exact Or.inl hm
      · exact Or.inr ⟨hm, hw.2⟩
    · refine (union_subset hGU.edgeSet_mono hGW.edgeSet_mono).antisymm ?_
      intro e he
      obtain ⟨a, b, hab⟩ := W.G.exists_isLink_of_mem_edgeSet he
      obtain ⟨h, ha, hb⟩ := (deleteVertices_isLink _ _).mp (hW ▸ hab)
      rcases (hs.2.2.2.1.symm ▸ h.edge_mem : e ∈ E(U.G) ∪ E(N.G)) with hUe | hNe
      · exact Or.inl hUe
      · exact Or.inr ((deleteVertices_isLink _ _).mpr ⟨(hs.2.1.isLink_iff hNe).mpr h, ha, hb⟩).edge_mem
  have hcomp' : W.IsComposition U N' := by
    refine ⟨⟨hsep, N'.bar_subset⟩, rfl, hcomp.2.2.1, ?_⟩
    change U.Ω.bar = V(U.G) ∩ (V(N.G) \ Z)
    rw [hcomp.2.2.2]
    exact subset_antisymm (fun v hv => ⟨hv.1, hv.2, Set.disjoint_left.mp hU hv.1⟩)
      (fun v hv => ⟨hv.1, hv.2.1⟩)
  have hsub (i : Fin s) : C i ≤ G := by
    have he := (hN.1 i).1
    refine ⟨fun v hv => ⟨he.vertexSet_mono hv, Set.disjoint_left.mp (hC i) hv⟩, ?_⟩
    intro e a b hl
    exact (deleteVertices_isLink _ _).mpr
      ⟨hl.mono he, Set.disjoint_left.mp (hC i) hl.left_mem, Set.disjoint_left.mp (hC i) hl.right_mem⟩
  obtain ⟨φ, hφ, hag⟩ := D.agrees_Δ
  have hag' : DrawingAgreesWithOArcHomeo D.Γ W.Ω (subBd D.Δ) φ :=
    ⟨fun v hv => hag.1 v (hcomp.2.1.symm ▸ hΩ.bar_subset hv), fun a b c h =>
      hag.2 a b c (hcomp.2.1.symm ▸ (hΩ.isClockwiseSeq_iff.mp h).2)⟩
  obtain ⟨D', hΔ, hΔ₀, _, hdraw⟩ := D.exists_of_le (N' := N') hG
    D.isClosedDisc_Δ D.Δ₀_subset_Δ ((graphDrawingSubgraphU_subset_U D.Γ _).trans D.U_subset)
    (fun v hv => by
      rw [D.mem_bd_Δ_iff v hv.1, hcomp.2.1, hΩ.1]
      exact ⟨fun hh => ⟨hh, hv.2⟩, And.left⟩)
    (fun v hv => D.mem_bd_Δ₀_iff v hv.1) ⟨φ, hφ, hag'⟩ D.agrees_Δ₀
  obtain ⟨hcircs, hpair, K, hK, hsubK, hnest⟩ := hN
  have hrural : N'.IsRural := ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ,
    D'.U_subset, D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩
  refine ⟨U, N', isPlanarTruncation_of_composition hcomp' hrural, D', C, hΔ₀.symm ▸ hdisc,
    fun i => ⟨hsub i, (hcircs i).2⟩, hpair, K, ?_, ?_, hnest⟩
  · intro i
    exact ⟨(hK i).1, (hK i).2.trans (hdraw _ (hsub i)).symm⟩
  · intro i
    rw [hΔ, hΔ₀]
    exact hsubK i

end Paper2.ExtKNTW18
