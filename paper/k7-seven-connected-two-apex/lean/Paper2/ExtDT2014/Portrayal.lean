module

public import Paper2.ExtDT2014.ControlledMinor
public import Paper2.ExtDT2014.PortrayalDiscs
public import GraphMinor.GM17.Section13Proved
import GraphMinor.GM10.Section8
import GraphMinor.GM17.Section8Proved

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface SimpleGraph

variable {W : Type} [Finite W]

private theorem boundaries_of_redundant_portrayal {V E : Type} {G : Hypergraph V E}
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r)) :
    π.domγ = π.Γ.N ∧ (∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard) ∧
      (∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c) := by
  have hred' := hred.mono (z₁ := 2 * p + 3) (by unfold portrayalRedundancy; omega)
  have hb := hred.1
  unfold portrayalRedundancy at hb
  have hord : 4 * p + 5 < θ := by omega
  obtain ⟨_, hcells, hnodes⟩ := GM17.theorem_8_2_proof hT π htrue hred' hw hord
  exact ⟨GM17.theorem_8_4_proof hT π htrue hred' hw hord, hcells, hnodes⟩

/-- The redundant portrayal and its boundary data for a prescribed
redundancy function. -/
theorem exists_redundant_portrayal (H : SimpleGraph W) (φ : ℕ → ℕ) :
    ∃ p q α θ : ℕ, α < θ ∧
      ∀ {V : Type} [Finite V] (G : SimpleGraph V) (η : ℕ) (T : Set
        (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V))),
        IsTangle (asHypergraph G) η T → θ ≤ η → ¬ IsMinor H G →
        ∃ A : Set V, A.ncard ≤ α ∧
          IsTangle ((asHypergraph G).deleteVertices A) (η - A.ncard)
            (deleteVerticesTangle (asHypergraph G) A T η) ∧
          ∃ π : Portrayal ((asHypergraph G).deleteVertices A),
            π.warp ≤ p ∧ (cuffs π.S).encard ≤ q ∧ ¬ CanBeDrawn π.S (asHypergraph H) ∧
            π.IsTrue (deleteVerticesTangle (asHypergraph G) A T η) ∧
            π.IsRedundant (deleteVerticesTangle (asHypergraph G) A T η) (η - A.ncard)
              (portrayalRedundancy p A.ncard (φ A.ncard)) ∧
            π.domγ = π.Γ.N ∧ (∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard) ∧
            (∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c) := by
  let σ : (S : Type) → [TopologicalSpace S] → ℕ → ℕ → ℕ :=
    fun _ _ p z => portrayalRedundancy p z (φ z)
  obtain ⟨p, q, α, θ, hθ, h⟩ := theorem_13_4_proof.{0, 0}
    (asHypergraph H) (asHypergraph_isGraph H) σ (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
  refine ⟨p, q, α, θ, hθ, ?_⟩
  intro V _ G η T hT hη hfree
  rcases h (asHypergraph G) (asHypergraph_isGraph G) η T hT hη with hminor | ⟨A, hAs, hA, π, hπ⟩
  · exact (hfree (isMinor_of_controlsMinor hminor)).elim
  · have hAη : A.ncard < η := hA.trans_lt (hθ.trans_le hη)
    have hdel := GM10.theorem_8_5_proof (asHypergraph_isGraph G) hT hAs hAη
    obtain ⟨hw, hc, hno, htrue, hred⟩ := hπ
    exact ⟨A, hA, hdel, π, hw, hc, hno, htrue, hred,
      boundaries_of_redundant_portrayal (a := A.ncard) (r := φ A.ncard) hdel π htrue hw hred⟩

end Paper2.ExtDT2014
