module

public import GraphMinor.GM14.Defs
import GraphMinor.GM12.Section3DiscRegion
import GraphMinor.GM12.Section4FreeEdgeDiscs
import GraphMinor.GM11.CitedResults

/-! Ten pairwise separated free-edge discs away from the disc carrying
the five roots. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface GM10 GM11 GM14 Set Topology

/-- Choose eleven mutually distant free edges and omit the unique one
whose disc can be close to the root disc. The remaining ten supply the
adjacencies for the rooted clique. -/
theorem exists_ten_free_edge_discs_off_root_disc {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] (hX : IsClosedSurface X) {Γ : Drawing X} {θ k : ℕ}
    {T : Set (Hypergraph X (Set X) × Hypergraph X (Set X))}
    {d : Set X → Set X → ℕ} (hm : HasTangleMetric Γ θ T d)
    (hθ : 5 + 11 * (2 * max k 3 + 7) ≤ θ)
    {B : Set X} (hB : IsClosedDisc B) (hBnormal : Γ.U ∩ B = Γ.V ∩ discBd B) :
    ∃ (edge : Fin 10 → Set X) (x y : Fin 10 → X) (D r : Fin 10 → Set X) (r₀ : Set X),
      r₀ ∈ Γ.R ∧ (r₀ ∩ B).Nonempty ∧
      (∀ i, Γ.toGraph.IsLink (edge i) (x i) (y i) ∧ x i ≠ y i ∧
        IsClosedDisc (D i) ∧ Γ.U ∩ D i = {x i, y i} ∧
        Γ.U ∩ D i = Γ.V ∩ discBd (D i) ∧
        IsFreeSet Γ.toHypergraph T θ (Γ.V ∩ discBd (D i)) ∧
        r i ∈ Γ.R ∧ (r i ∩ D i).Nonempty ∧ Disjoint B (D i) ∧ k ≤ d r₀ (r i)) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      (∀ i j, i ≠ j → k ≤ d (r i) (r j)) := by
  let m := max k 3
  have hm₃ : 3 ≤ m := le_max_right _ _
  obtain ⟨f, a, b, Δ, ρ, hΔ, hDisj, hSep, _⟩ :=
    GM12.exists_spaced_free_edge_discs (t := 11) (k := 2*m) hX hm (by omega) hθ
  obtain ⟨r₀, hr₀, hBint, hBcl, hr₀unique⟩ :=
    GM12.exists_unique_region_meeting_disc hX hB hBnormal
  obtain ⟨z, hz⟩ := hB.nonempty_discInt
  have hr₀B : (r₀ ∩ B).Nonempty := ⟨z, hBint hz, hz.1⟩
  obtain ⟨_, hzero, _, hSymm, hTriangle, hVertexRegion, _⟩ :=
    gm15_theorem_9_1 Γ θ T d hX inferInstance hm
  have hρ i : ρ i ∈ Γ.R := (hΔ i).2.2.2.2.2.2.2.1
  have hMeet i : (ρ i ∩ Δ i).Nonempty := (hΔ i).2.2.2.2.2.2.2.2.2
  have hFar : ∃ j : Fin 11, ∀ i, i ≠ j → m ≤ d r₀ (ρ i) := by
    by_cases hNear : ∃ j, d r₀ (ρ j) < m
    · obtain ⟨j, hj⟩ := hNear
      refine ⟨j, fun i hij => ?_⟩
      have hSep' := hSep j i hij.symm
      have hD := hTriangle (ρ j) (Or.inr (hρ j)) r₀ (Or.inr hr₀) (ρ i) (Or.inr (hρ i))
      rw [hSymm (ρ j) (Or.inr (hρ j)) r₀ (Or.inr hr₀)] at hD
      omega
    · exact ⟨0, fun i _ => Nat.le_of_not_gt (fun hi => hNear ⟨i, hi⟩)⟩
  obtain ⟨j, hj⟩ := hFar
  have hAvoid (i : Fin 11) (hi : i ≠ j) : Disjoint B (Δ i) := by
    have hFar₀ := hj i hi
    have hRne : r₀ ≠ ρ i := by
      intro he
      rw [← he, hzero r₀ (Or.inr hr₀)] at hFar₀
      omega
    have hDiscNormal := (hΔ i).2.2.2.2.2.1
    obtain ⟨r, hr, _, hDcl, hRunique⟩ :=
      GM12.exists_unique_region_meeting_disc hX (hΔ i).2.2.1 hDiscNormal
    have hrρ := hRunique (ρ i) (hρ i) (hMeet i)
    rw [← hrρ] at hDcl
    apply Set.disjoint_left.mpr
    intro p hpB hpD
    by_cases hp : p ∈ Γ.U
    · have hpV : p ∈ Γ.V := (hBnormal.subset ⟨hp,hpB⟩).1
      have hE : Γ.E.Nonempty := ⟨f i, (hΔ i).1.edge_mem⟩
      have hAtom : ({p} : Set X) ∈ Γ.A := Or.inl (Or.inl ⟨p,hpV,rfl⟩)
      have h1 := hVertexRegion hE p hpV r₀ hr₀ (hBcl hpB)
      have h2 := hVertexRegion hE p hpV (ρ i) (hρ i) (hDcl hpD)
      have hTri := hTriangle r₀ (Or.inr hr₀) {p} hAtom (ρ i) (Or.inr (hρ i))
      rw [hSymm r₀ (Or.inr hr₀) {p} hAtom] at hTri
      omega
    · obtain ⟨r', hr', hpr'⟩ := exists_region_of_notMem hp
      exact hRne ((hr₀unique r' hr' ⟨p,hpr',hpB⟩).symm.trans
        ((hRunique r' hr' ⟨p,hpr',hpD⟩).trans hrρ.symm))
  let i : Fin 10 → Fin 11 := j.succAbove
  have hi : Function.Injective i := Fin.succAbove_right_injective
  refine ⟨f ∘ i, a ∘ i, b ∘ i, Δ ∘ i, ρ ∘ i, r₀, hr₀, hr₀B, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨hf, hab, hD, hMarks, _, hNormal, hFree, hr, _, hMeet⟩ := hΔ (i t)
    exact ⟨hf, hab, hD, hMarks, hNormal, hFree, hr, hMeet, hAvoid _ (j.succAbove_ne t),
      (le_max_left k 3).trans (hj _ (j.succAbove_ne t))⟩
  · exact fun _ _ h => hDisj _ _ (hi.ne h)
  · intro t t' hne
    exact (show k ≤ 2*m by have := le_max_left k 3; omega).trans
      (hSep _ _ (hi.ne hne))

end Paper2.Surfaces
