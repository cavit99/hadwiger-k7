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

private theorem uniformPortrayalInput {A B : Type} (H : Hypergraph A B) (hH : H.IsGraph) :
    ∃ p q : ℕ, ∀ φ : ℕ → ℕ, ∃ α θ : ℕ, α < θ ∧
      ∀ {V E : Type} (G : Hypergraph V E), G.IsGraph → ∀ (η : ℕ)
        (T : Set (Hypergraph V E × Hypergraph V E)), IsTangle G η T → θ ≤ η →
        ControlsMinor G T H ∨ ∃ A ⊆ G.vertexSet, A.ncard ≤ α ∧
          ∃ π : Portrayal (G.deleteVertices A),
            π.warp ≤ p ∧ (cuffs π.S).encard ≤ q ∧ ¬ CanBeDrawn π.S H ∧
            π.IsTrue (deleteVerticesTangle G A T η) ∧
            π.IsRedundant (deleteVerticesTangle G A T η) (η - A.ncard)
              (portrayalRedundancy p A.ncard (φ A.ncard)) := by
  let v := H.vertexSet.ncard
  let e := H.edgeSet.ncard
  let base := theorem_13_1_bound GM07.vModel v e
  let p := max base.1 1
  let q := 6 * GM20.Draw.drawBound e + base.2.1
  refine ⟨p, q, fun φ => ?_⟩
  let σ : (S : Type) → [TopologicalSpace S] → ℕ → ℕ → ℕ :=
    fun _ _ p z => portrayalRedundancy p z (φ z)
  let σM : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := fun _ _ _ p z => portrayalRedundancy p z (φ z)
  let res := theorem_13_3_bound σM p (q ^ 2 * p + base.2.1 * p) base.2.2.1
  refine ⟨res.2, max base.2.2.2 res.1, ?_⟩
  have h := theorem_13_4_explicit.{0, 0} GM07.vModel (fun _ _ _ _ => le_rfl)
    H hH (vB := v) (eB := e) le_rfl le_rfl σ (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    σM (fun _ _ _ _ _ => le_rfl)
  simpa only [theorem_13_4_bound, res, p, q, base, σ] using h

/-- The redundant portrayal and its boundary data for a prescribed
redundancy function. The warp and cuff bounds depend only on the
excluded graph. -/
theorem exists_redundant_portrayal (H : SimpleGraph W) :
    ∃ p q : ℕ, ∀ φ : ℕ → ℕ, ∃ α θ : ℕ, α < θ ∧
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
  obtain ⟨p, q, h⟩ := uniformPortrayalInput (asHypergraph H) (asHypergraph_isGraph H)
  refine ⟨p, q, fun φ => ?_⟩
  obtain ⟨α, θ, hθ, h⟩ := h φ
  refine ⟨α, θ, hθ, ?_⟩
  intro V _ G η T hT hη hfree
  rcases h (asHypergraph G) (asHypergraph_isGraph G) η T hT hη with hminor | ⟨A, hAs, hA, π, hπ⟩
  · exact (hfree (isMinor_of_controlsMinor hminor)).elim
  · have hAη : A.ncard < η := hA.trans_lt (hθ.trans_le hη)
    have hdel := GM10.theorem_8_5_proof (asHypergraph_isGraph G) hT hAs hAη
    obtain ⟨hw, hc, hno, htrue, hred⟩ := hπ
    exact ⟨A, hA, hdel, π, hw, hc, hno, htrue, hred,
      boundaries_of_redundant_portrayal hdel π htrue hw hred⟩

end Paper2.ExtDT2014
