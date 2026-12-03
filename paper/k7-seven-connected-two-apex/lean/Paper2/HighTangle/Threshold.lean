module

public import Paper2.Parameters

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph GraphMinor

universe u

/-- A monotone positive majorant of the thresholds selected separately
for each number of exceptional vertices. -/
def thresholdMajorant (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => max 1 (f 0)
  | k + 1 => max (thresholdMajorant f k) (f (k + 1))

theorem le_thresholdMajorant (f : ℕ → ℕ) (k : ℕ) : f k ≤ thresholdMajorant f k := by
  cases k <;> apply le_max_right

theorem thresholdMajorant_mono (f : ℕ → ℕ) : Monotone (thresholdMajorant f) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

theorem thresholdMajorant_pos (f : ℕ → ℕ) (k : ℕ) : 1 ≤ thresholdMajorant f k :=
  (le_max_left 1 (f 0)).trans (thresholdMajorant_mono f (Nat.zero_le k))

/-- The host tangle is retained so the arrangement and the surgery use
the same orientation. -/
structure HostTangle {n : ℕ} (G : SimpleGraph (Fin n)) where
  order : ℕ
  orientation : Set (Hypergraph (Fin n) (Sym2 (Fin n)) × Hypergraph (Fin n) (Sym2 (Fin n)))
  isTangle : GM10.IsTangle (asHypergraph G) order orientation

/-- The data from a linked-skeleton arrangement inspected by the final
threshold argument. The arrangement itself is retained as a parameter. -/
structure ArrangementProjection where
  Arrangement : {n : ℕ} → (G : SimpleGraph (Fin n)) → HostTangle G → Type u
  originalApices : ∀ {n} {G : SimpleGraph (Fin n)} {T}, Arrangement G T → Set (Fin n)
  respectfulOrder : ∀ {n} {G : SimpleGraph (Fin n)} {T}, Arrangement G T → ℕ
  isSphere : ∀ {n} {G : SimpleGraph (Fin n)} {T}, Arrangement G T → Prop
  typeBound : ∀ {n} {G : SimpleGraph (Fin n)} {T}, Arrangement G T → ℕ → ℕ → Prop
  vorticesSeparated : ∀ {n} {G : SimpleGraph (Fin n)} {T}, Arrangement G T → ℕ → Prop
  vorticesSeparated_mono : ∀ {n} {G : SimpleGraph (Fin n)} {T} (A : Arrangement G T) {r s},
    r ≤ s → vorticesSeparated A s → vorticesSeparated A r

noncomputable def ArrangementProjection.apexCount (D : ArrangementProjection)
    {n : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} (A : D.Arrangement G T) : ℕ :=
  (D.originalApices A).ncard

/-- The fixed segregation bounds and the exceptional-set, respectful-order
and vortex-spacing bounds of Dvořák–Thomas Theorem 28, including (iii). -/
def DT2014_28_projection (D : ArrangementProjection) : Prop :=
  ∃ k₀ p₀ : ℕ, 1 ≤ p₀ ∧ ∀ φ : ℕ → ℕ, Monotone φ → (∀ a, 1 ≤ φ a) →
    ∃ Θ α : ℕ, α < Θ ∧ ∀ {n} (G : SimpleGraph (Fin n)) (T : HostTangle G),
      Θ ≤ T.order → ¬ HasK7Minor G →
      ∃ A : D.Arrangement G T, D.typeBound A p₀ k₀ ∧ D.apexCount A ≤ α ∧
        φ (D.apexCount A) ≤ D.respectfulOrder A ∧ D.vorticesSeparated A (φ (D.apexCount A))

/-- The Section 3 sphere-only conclusion, specialised to the arrangement projection. -/
def SphereOnlyTangle (D : ArrangementProjection) : Prop :=
  ∃ θ : ℕ, 1 ≤ θ ∧ ∀ {n} (G : SimpleGraph (Fin n)), IsSevenConnected G →
    ¬ HasK7Minor G → ∀ {T : HostTangle G} (A : D.Arrangement G T),
      θ ≤ D.respectfulOrder A → D.isSphere A

/-- The threshold assembly in Theorem 4.9. The spherical reduction is an
explicit premise of this intermediate result. -/
theorem highTangle_of_spherical_arrangements (D : ArrangementProjection)
    (dt : DT2014_28_projection D) (sphere : SphereOnlyTangle D) (b : ℕ → ℕ)
    (spherical : ∀ {n} (G : SimpleGraph (Fin n)), IsSevenConnected G → ¬ HasK7Minor G →
      ∀ {T : HostTangle G} (A : D.Arrangement G T),
        D.isSphere A → b (D.apexCount A) ≤ D.respectfulOrder A → IsTwoApex G) :
    HighTangleConclusion := by
  obtain ⟨θ, _, hsphere⟩ := sphere
  let φ := thresholdMajorant (fun a => max θ (b a))
  obtain ⟨_, _, _, hdt⟩ := dt
  obtain ⟨Θ, α, hα, hDT⟩ := hdt φ (thresholdMajorant_mono _) (thresholdMajorant_pos _)
  refine ⟨Θ, by omega, ?_⟩
  intro n G hc hfree ht
  obtain ⟨t, ht, orientation, hT⟩ := ht
  obtain ⟨A, _, _, hA, _⟩ := hDT G ⟨t, orientation, hT⟩ ht hfree
  have hbig : max θ (b (D.apexCount A)) ≤ D.respectfulOrder A :=
    (le_thresholdMajorant (fun a => max θ (b a)) _).trans hA
  exact spherical G hc hfree A (hsphere G hc hfree A ((le_max_left _ _).trans hbig))
    ((le_max_right _ _).trans hbig)

end Paper2.HighTangle
