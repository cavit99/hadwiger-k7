module

public import Paper2.ExtDT2014.K7Surface
public import Paper2.ExtDT2014.Portrayal
public import Paper2.ExtDT2014.RespectfulCappedMinor
public import Paper2.ExtDT2014.MinorEdgeOrientation
public import Paper2.ExtDT2014.CellEdgeRepresentatives

import GraphMinor.GM12.Section79

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface

/-- The rooted cellular minor and respectful metric conclusions of
Dvořák–Thomas (28) for a seven-clique exclusion, with edge-signature
conformality. The prescribed order and cuff spacing are uniform in the host. -/
theorem DT2014_28_metric :
    ∃ p q : ℕ, ∀ φ : ℕ → ℕ, ∃ α θ : ℕ, α < θ ∧
      ∀ {V : Type} [Finite V] (G : SimpleGraph V) (η : ℕ)
        (T : Set (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V))),
        IsTangle (asHypergraph G) η T → θ ≤ η →
        ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G →
        ∃ A : Set V, A.ncard ≤ α ∧
          ∃ π : Portrayal ((asHypergraph G).deleteVertices A),
            π.warp ≤ p ∧ (cuffs π.S).ncard ≤ q ∧
            π.IsTrue (deleteVerticesTangle (asHypergraph G) A T η) ∧
            IsTangle ((asHypergraph G).deleteVertices A) (η - A.ncard)
              (deleteVerticesTangle (asHypergraph G) A T η) ∧
            π.domγ = π.Γ.N ∧
            (∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard) ∧
            (∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c) ∧
            4 * (2 * p + 2) ≤ η - A.ncard ∧
            (∃ r, π.IsRedundant (deleteVerticesTangle (asHypergraph G) A T η) (η - A.ncard)
              (portrayalRedundancy p A.ncard r)) ∧
            ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (cap : GM19.IsCappedSurface π.S Z),
              (∃ b ≤ 2, Nonempty (Z ≃ₜ SurfaceModel 0 b 0)) ∧
              (¬ CanBeDrawn Z (asHypergraph (⊤ : SimpleGraph (Fin 7)))) ∧
              ∃ (D : Drawing Z) (hV : D.V = cap.emb '' π.Γ.N) (m : ℕ),
                φ A.ncard ≤ m ∧
                (∀ e ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧ ¬ (c ∩ bd π.S).Nonempty ∧
                  e = cap.emb '' (L \ π.Γ.N)) ∧
                (∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
                  ∃! L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E) ∧
                ∃ (T' : Set (Hypergraph Z (Set Z) × Hypergraph Z (Set Z)))
                  (d : Set Z → Set Z → ℕ),
                  GM14.HasTangleMetric D m T' d ∧
                  (∃ M : MinorModel D.toGraph.toSimpleGraph ((asHypergraph G).deleteVertices A).skeleton,
                    (∀ (n : π.S) (hn : n ∈ π.Γ.N), π.nodeVertex n ∈
                      M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hV.symm ▸ mem_image_of_mem cap.emb hn⟩) ∧
                    (∃ μ : DrawingEdgeRepresentatives D M, Function.Injective μ.edge ∧
                      DrawingMinorConformal μ m (deleteVerticesTangle (asHypergraph G) A T η) T')) ∧
                  ∃ f : cuffs π.S → D.R, Function.Injective f ∧
                    (∀ Θ, discInt (portrayalPartDisc π cap (.inr Θ)) ⊆ (f Θ).val) ∧
                    ∀ Θ Ψ, Θ ≠ Ψ → m ≤ d (f Θ).val (f Ψ).val := by
  obtain ⟨p, q, hPortrayal⟩ := exists_redundant_portrayal (⊤ : SimpleGraph (Fin 7))
  refine ⟨p, q, fun φ => ?_⟩
  let k (a : ℕ) := max 2 (φ a)
  let m (a : ℕ) := 3 * k a + 14 * q + 2
  let r (a : ℕ) := 3 * m a + (2 * m a) * p + 7 * k a + (3 * k a) * p + 2 * p + 1
  obtain ⟨α, θ, hαθ, hInput⟩ := hPortrayal r
  refine ⟨α, θ, hαθ, ?_⟩
  intro V _ G η T hT hθη hNo
  obtain ⟨A, hA, hTdel, π, hw, hq, hNoS, htrue, hred, hdom, hcell, hnode⟩ := hInput G η T hT hθη hNo
  have hq' : (cuffs π.S).ncard ≤ q := by
    exact_mod_cast ((finite_of_encard_le_coe hq).cast_ncard_eq.trans_le hq)
  let : T2Space π.S := π.isSurface.2.1
  obtain ⟨Z, _, cap, hNoZ⟩ := exists_cappedPortrayal π (asHypergraph_isGraph _) hNoS
  let : T2Space Z := cap.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  have hSurface := closed_surface_K7_restriction cap.isClosedSurface hNoZ
  have hm : 14 * (cuffs π.S).ncard + 2 ≤ m A.ncard := by
    dsimp [m]
    omega
  have hmR : 3 * m A.ncard ≤ r A.ncard := by
    dsimp [r]
    omega
  have hBound : 2 * m A.ncard + (2 * m A.ncard) * p < η - A.ncard := by
    have hR := hred.1
    unfold portrayalRedundancy at hR
    dsimp [r] at hR
    omega
  have hHostBound : 7 * k A.ncard + (3 * k A.ncard) * p + 2 * p < η - A.ncard := by
    have hR := hred.1
    unfold portrayalRedundancy at hR
    dsimp [r] at hR
    omega
  obtain ⟨D, Q, hDV, T', d, hDQ, hQV, hQE, hQ, hEdges, hGap, hMetric, _hModel, hConf,
    f, hf, hPart, hDist⟩ := exists_respectful_capped_drawnMinor hTdel π htrue hw hred cap hm hmR hBound
  let s := m A.ncard - 14 * (cuffs π.S).ncard
  have hks : 3 * k A.ncard ≤ min (m A.ncard) s := by
    dsimp [s, m]
    omega
  have hk : 2 ≤ k A.ncard := le_max_left _ _
  have hk' : k A.ncard ≤ s := by omega
  have hG : ((asHypergraph G).deleteVertices A).IsGraph := by
    intro e he
    have hle := deleteVertices_le (asHypergraph G) A
    rw [← hle.ends_eq e he]
    exact asHypergraph_isGraph G e (hle.edgeSet_subset he)
  obtain ⟨M, hRoot, μ, hInj⟩ := exists_injective_cell_edge_representatives π hG hTdel htrue hw hred
    hdom hnode cap hDV hEdges hGap
  have hμ := conformal_drawing_edge_representatives π hTdel htrue hw hred hdom hnode
    cap hDV hDQ hQV hQE
    (fun c hc hi u hu v hv hne => (hGap c hc hi u hu v hv hne).exists)
    hQ hMetric.1.2.1 hConf M μ hRoot hk hks hHostBound
  have hMetric' := GM12.HasTangleMetric.truncation hMetric (by omega : 1 ≤ k A.ncard) hk'
  have hθDel : 4 * (2 * p + 2) ≤ η - A.ncard := by
    have hProd := Nat.mul_le_mul_right p (show 6 ≤ 3 * k A.ncard by omega)
    omega
  refine ⟨A, hA, π, hw, hq', htrue, hTdel, hdom, hcell, hnode, hθDel, ⟨_, hred⟩,
    Z, inferInstance, inferInstance, cap, hSurface, hNoZ, D, hDV, k A.ncard, le_max_right _ _,
    hEdges, hGap, _, _, hMetric', ⟨M, hRoot, μ, hInj, hμ⟩, f, hf, hPart, ?_⟩
  intro Θ Ψ hne
  exact le_min (hk'.trans (hDist Θ Ψ hne)) le_rfl

end Paper2.ExtDT2014
