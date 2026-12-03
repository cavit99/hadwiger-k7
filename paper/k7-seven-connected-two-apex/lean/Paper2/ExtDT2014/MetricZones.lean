module

public import GraphMinor.GM14.Defs
import GraphMinor.GM12.Section4DistantEdges
import GraphMinor.GM12.Section710
import GraphMinor.GM11.CitedResults
import GraphMinor.GM11.Section85
import GraphMinor.GM14.Section7a
import GraphMinor.GM14.Section9a

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM14 GraphMinor.Surface

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
variable {H : Drawing S} {θ : ℕ}
variable {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
variable {d : Set S → Set S → ℕ} {z : Set S}

/-- Dvořák–Thomas (26), with the edge-count condition of Graph Minors XIV (7.1).
The same conclusion holds with a single edge when the centre is a different atom. -/
theorem DT2014_26 (hS : IsClosedSurface S) (hMetric : HasTangleMetric H θ T d)
    (hE : H.E.Nonempty) (hz : z ∈ H.A) (hcentre : 2 ≤ H.E.ncard ∨ z ∉ H.E) :
    ∃ e ∈ H.E, d z e = θ :=
  GM12.exists_edge_dist_eq_theta_uncond hS hMetric hE hz hcentre

/-- At order at least three the edge-count condition in (26) is automatic. -/
theorem DT2014_26_of_large_order (hS : IsClosedSurface S)
    (hMetric : HasTangleMetric H θ T d) (hθ : 3 ≤ θ) (hz : z ∈ H.A) :
    ∃ e ∈ H.E, d z e = θ := by
  have hT := hMetric.1.2.1
  exact DT2014_26 hS hMetric (edgeSet_nonempty_of_isTangle hT (by omega)) hz
    (Or.inl (GM12.two_le_edge_count_of_tangle_order_three hT hθ))

/-- Dvořák–Thomas (33). The boundary cycle and the radius bound on the entire
closed disc are retained for subsequent clearing. -/
theorem DT2014_33 (hS : IsClosedSurface S) (hMetric : HasTangleMetric H θ T d)
    (hz : z ∈ H.A) {t : ℕ} (ht : 2 ≤ t) (htθ : t + 3 ≤ θ) :
    ∃ (C : Drawing S) (Λ : Set S),
      C.IsSubdrawing H ∧ C.IsCircuit ∧
        subBd Λ = C.U ∧ subBd (closure Λ) = C.U ∧ closure Λ \ C.U = Λ ∧
        IsLambdaZoneAround H d (t + 2) z Λ ∧
        ∀ x ∈ H.A, d z x < t → x ⊆ Λ :=
  GM14.full_of_9_2 hS inferInstance H θ t T d z hMetric hz ht htθ

private theorem region_dist_le_one_of_edge_dist_le_one
    (hS : IsClosedSurface S) (hMetric : HasTangleMetric H θ T d) (hθ : 1 < θ)
    {r e f : Set S} (hr : r ∈ H.R) (he : e ∈ H.E) (hf : f ∈ H.E)
    (her : e ⊆ closure r) (hne : e ≠ f) (hef : d e f ≤ 1) : d r f ≤ 1 := by
  let : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨hResp, K, ins, hK, hDerived, hd⟩ := hMetric
  have heA : e ∈ H.A := Or.inl (Or.inr he)
  have hfA : f ∈ H.A := Or.inl (Or.inr hf)
  have hrA : r ∈ H.A := Or.inr hr
  rw [hd e heA f hfA] at hef
  rcases tangleMetric_cases (ins := ins) (θ := θ) hK.2.1 hne with h | ⟨_, u, W, e', f', he', hf', hlen, heq, heW, hfW⟩
  · omega
  · obtain ⟨x, hxe, hxW⟩ := (theorem_3_1_proof hS hK hDerived he' W hlen).mp heW
    have hslope := GM11.isSlope_of_derived (Γ := PaintingOrDrawing.drawing H) hS hResp.2.1.isPretangle hK.2.1.1 hDerived
    have hfront := (frontier_insOf_subset hslope (walkDrawing_isSubdrawing K W)
      (isConfined_walk W hlen)).2
    have hi : x ∈ interior (insWalk ins K W) := by
      rw [← self_sdiff_frontier]
      refine ⟨hxW, fun hx => ?_⟩
      have hxK := (walkDrawing_isSubdrawing K W).U_subset (hfront hx)
      exact (he.2.1 hxe).2 (radial_inter ⟨hK.1, hK.2.1⟩ ▸ (show x ∈ H.U ∩ K.U from ⟨(he.2.1 hxe).1, hxK⟩))
    obtain ⟨y, hyW, hyr⟩ := mem_closure_iff.mp (her hxe) _ isOpen_interior hi
    obtain ⟨r', hr', _⟩ := existsUnique_correspondingAtom hK hrA
    have hrW := (theorem_3_1_proof hS hK hDerived hr' W hlen).mpr
      ⟨y, hyr, interior_subset hyW⟩
    rw [hd r hrA f hfA]
    exact (tangleMetric_le ⟨u, W, r', f', hr', hf', hlen, heq, hrW, hfW⟩).trans hef

/-- Dvořák–Thomas (34), using the interior distance bound from their zone
definition. At radius one, an edge centre can be replaced by an incident
region inside the zone. -/
theorem DT2014_34 (hS : IsClosedSurface S) (hMetric : HasTangleMetric H θ T d)
    {t : ℕ} {Λ : Set S} (htθ : 4 * t + 3 ≤ θ) (hz : z ∈ H.A)
    (hzΛ : z ⊆ Λ) (hΛ : IsOpenDisc Λ) (hcl : IsClosedDisc (closure Λ))
    (hbd : IsOArc (subBd Λ)) (hbdH : subBd Λ ⊆ H.U)
    (hdist : ∀ x ∈ H.A, x ⊆ Λ → d z x ≤ t) (ht : 1 ≤ t) :
    ∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ),
      IsClearedTangle H T d θ t Λ T' d' ∧
        ∀ T'' d'', IsClearedTangle H T d θ t Λ T'' d'' → T'' = T' := by
  -- These two facts about clearing use only the geometry of the zone.
  have hGeometry : IsLambdaZoneAround H (fun _ _ => 0) 2 z Λ :=
    ⟨hz, hΛ, hzΛ, hbd, hcl, hbdH, fun _ _ _ => by decide, fun _ => le_rfl⟩
  have hSub := clearedSubdrawing_isSubdrawing H Λ
  have hCell := clearedSubdrawing_isTwoCell hMetric.1.1 hGeometry
  have hEdist : ∀ e ∈ H.E \ (clearedSubdrawing H Λ).E, d z e ≤ t := by
    intro e he
    rcases edge_subset_or_subset_compl_of_zone hGeometry he.1 with heΛ | heOutside
    · exact hdist e (Or.inl (Or.inr he.1)) heΛ
    · exfalso
      apply he.2
      change e ∈ (H.span _ _).E
      rw [H.span_E]
      exact ⟨⟨he.1, heOutside⟩, he.1⟩
  obtain ⟨c, hc, hcDist, hcRad⟩ : ∃ c ∈ H.A,
      (∀ e ∈ H.E \ (clearedSubdrawing H Λ).E, d c e ≤ t) ∧
        (c ∈ H.E \ (clearedSubdrawing H Λ).E → 2 ≤ t) := by
    by_cases h : z ∈ H.E ∧ t = 1
    · obtain ⟨he, rfl⟩ := h
      obtain ⟨r, hr, her⟩ := exists_region_incident hS he
      obtain ⟨x, hxe⟩ := he.1
      obtain ⟨y, hyΛ, hyr⟩ := mem_closure_iff.mp (her hxe) Λ hΛ.1 (hzΛ hxe)
      have hFr : frontier Λ ⊆ H.U := (subBd_eq_frontier Λ) ▸ hbdH
      have hrΛ : r ⊆ Λ := by
        have hCov : r ⊆ Λ ∪ (closure Λ)ᶜ := by
          intro w hw
          by_cases h : w ∈ closure Λ
          · exact Or.inl (by_contra fun hn => region_subset hr hw (hFr ⟨h, by simpa [hΛ.1.interior_eq] using hn⟩))
          · exact Or.inr h
        exact (region_isPreconnected hr).subset_left_of_subset_union hΛ.1 isClosed_closure.isOpen_compl
          (disjoint_left.mpr fun _ h₁ h₂ => h₂ (subset_closure h₁)) hCov ⟨y, hyr, hyΛ⟩
      refine ⟨r, Or.inr hr, ?_, fun h => (region_subset hr hyr ((h.1.2.1 hyr).1)).elim⟩
      intro e he'
      by_cases hez : z = e
      · subst e
        have hsym := (GM11.gm15_theorem_9_1 H θ T d hS inferInstance hMetric).2.2.2.1
        rw [hsym r (Or.inr hr) z hz]
        exact hdist r (Or.inr hr) hrΛ
      · exact region_dist_le_one_of_edge_dist_le_one hS hMetric (by omega) hr he he'.1 her hez (hEdist e he')
    · exact ⟨z, hz, hEdist, fun hz' => by
        have hn : t ≠ 1 := fun ht' => h ⟨hz'.1, ht'⟩
        omega⟩
  obtain ⟨T', d', ⟨hM', hMem', hDist'⟩, hUniq⟩ :=
    GM12.theorem_7_10_proof hS htθ hMetric hc hSub hCell hcDist hcRad
  exact ⟨T', d', ⟨hM', hMem', hDist'⟩, fun T'' d'' hC =>
    hUniq T'' d'' hC.hasMetric fun a ha b hb a' ha' b' hb' haa' hbb' =>
      (hC.dist_bounds a ha b hb a' ha' b' hb' haa' hbb').1⟩

end Paper2.ExtDT2014
