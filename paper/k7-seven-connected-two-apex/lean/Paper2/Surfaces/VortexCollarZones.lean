module

public import GraphMinor.GM14.Defs
import GraphMinor.GM14.Section9a
import GraphMinor.GM11.NiceStatements
import GraphMinor.GM11.CitedResults
import GraphMinor.GM11.Section91
import GraphMinor.GM11.Section6
import GraphMinor.GM16.Section9Zones

/-! Nested zones about the actual vortex atoms of a respectful drawing. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set GM10 GM11 GM14 GM16

/-- About every specified vortex atom, choose a nested sequence of zones
with radii `r + 2 + 7*j`. The outer zones are disjoint under the assumed
distance lower bound, and their boundaries are circuits in the drawing. -/
theorem exists_separated_vortex_collars_from
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H : Drawing S} {θ r n : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hMetric : HasTangleMetric H θ T d)
    {I : Type} (z : I → Set S) (hz : ∀ i, z i ∈ H.A)
    (hr : 2 ≤ r) (hθ : r + 3 + 7*n ≤ θ)
    (hSeparate : ∀ ⦃i j⦄, i ≠ j → 2*(r+2+7*n) < d (z i) (z j)) :
    ∃ Λ : I → Fin (n+1) → Set S,
      (∀ i k, IsLambdaZoneAround H d (r+2+7*k.val) (z i) (Λ i k)) ∧
      (∀ i k a, a ∈ H.A → d (z i) a < r+7*k.val → a ⊆ Λ i k) ∧
      (∀ i k l, k < l → closure (Λ i k) ⊆ Λ i l) ∧
      (Pairwise fun i j => Disjoint (closure (Λ i (Fin.last n))) (closure (Λ j (Fin.last n)))) ∧
      (∀ i k, (H.interSet (subBd (Λ i k))).IsCircuit) := by
  have hExists (i : I) (k : Fin (n+1)) :
      ∃ A, IsLambdaZoneAround H d (r+2+7*k.val) (z i) A ∧
        ∀ a ∈ H.A, d (z i) a < r+7*k.val → a ⊆ A := by
    have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    obtain ⟨A,hA,hCover⟩ := theorem_9_2_proof H θ (r+7*k.val) T d (z i) hS inferInstance
      hMetric (hz i) (by omega) (by omega)
    exact ⟨A,by convert hA using 1; omega,hCover⟩
  choose Λ hΛ hCover using hExists
  refine ⟨Λ,hΛ,hCover,?_,?_,?_⟩
  · intro i k l hkl p hp
    obtain ⟨a,ha,hpa⟩ := exists_atom H p
    have hUpper := (hΛ i k).dist_le a ha (zone_atom_subset_closure (hΛ i k) ha ⟨p,hpa,hp⟩)
    have hkl' : k.val < l.val := hkl
    exact hCover i l a ha (by omega) hpa
  · have hSymm : ∀ a ∈ H.A, ∀ b ∈ H.A, d a b = d b a := by
      intro a ha b hb
      obtain ⟨_,K,ins,_,_,hdeq⟩ := hMetric
      rw [hdeq a ha b hb,hdeq b hb a ha]
      exact GM11.tangleMetric_comm H K ins θ a b
    have hTriangle : ∀ a ∈ H.A, ∀ b ∈ H.A, ∀ c ∈ H.A, d a c ≤ d a b + d b c := by
      intro a ha b hb c hc
      obtain ⟨hResp,K,ins,hK,hd,hdeq⟩ := hMetric
      have hT : IsPretangle (PaintingOrDrawing.drawing H).toHypergraph θ T :=
        hResp.2.1.isPretangle
      have hs := GM11.isSlope_of_derived hS hT hK.2.1.1 hd
      rw [hdeq a ha c hc,hdeq a ha b hb,hdeq b hb c hc]
      exact GM11.tangleMetric_triangle hS hK.2.1 hs a b c
    intro i j hij
    exact section9_disjoint_zones (hΛ i (Fin.last n)) (hΛ j (Fin.last n))
      hSymm hTriangle le_rfl (hSeparate hij)
  · intro i k
    exact interSet_isCircuit_of_oArc (hΛ i k).isOArc_bd (hΛ i k).bd_subset_U

/-- About every specified vortex atom, choose a nested sequence of zones
with radii (4+7j). The outer zones are disjoint under the assumed
distance lower bound, and their boundaries are circuits in the drawing. -/
theorem exists_separated_vortex_collars
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H : Drawing S} {θ n : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hMetric : HasTangleMetric H θ T d)
    {I : Type} (z : I → Set S) (hz : ∀ i, z i ∈ H.A)
    (hθ : 5 + 7*n ≤ θ)
    (hSeparate : ∀ ⦃i j⦄, i ≠ j → 2*(4+7*n) < d (z i) (z j)) :
    ∃ Λ : I → Fin (n+1) → Set S,
      (∀ i k, IsLambdaZoneAround H d (4+7*k.val) (z i) (Λ i k)) ∧
      (∀ i k a, a ∈ H.A → d (z i) a < 2+7*k.val → a ⊆ Λ i k) ∧
      (∀ i k l, k < l → closure (Λ i k) ⊆ Λ i l) ∧
      (Pairwise fun i j => Disjoint (closure (Λ i (Fin.last n))) (closure (Λ j (Fin.last n)))) ∧
      (∀ i k, (H.interSet (subBd (Λ i k))).IsCircuit) := by
  simpa only [Nat.reduceAdd] using
    exists_separated_vortex_collars_from hS hMetric z hz (r := 2) (n := n) le_rfl hθ hSeparate

end Paper2.Surfaces
