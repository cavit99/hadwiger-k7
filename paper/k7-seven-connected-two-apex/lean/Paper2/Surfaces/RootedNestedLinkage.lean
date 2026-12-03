module

public import Paper2.Surfaces.RootedClearing
import GraphMinor.GM14.Section3b

/-! Clearing and routing through a concentric projective nest once
the six leads have been made to meet the innermost rim in paths. -/

public section

namespace Paper2.Surfaces

open GraphMinor GM14 Surface Set SimpleGraph

/-- Clear the inner disc of a nested six-path linkage and extend a
rooted minor back along the five prefixes. Three intervening disjoint
circuits suffice when all atoms of distance below six lie in the outer
zone. -/
theorem rooted_five_of_nested_linkage (LT2019_5_8 : GM19.GM12Theorem32Statement.{0}) :
    ∃ threshold : ℕ, ∀ {V : Type} {F : SimpleGraph V}
      (D : SimpleDrawing .projective F)
      {θ lam : ℕ} {T : Set (Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space) ×
        Hypergraph SurfaceKind.projective.Space (Set SurfaceKind.projective.Space))}
      {d : Set SurfaceKind.projective.Space → Set SurfaceKind.projective.Space → ℕ}
      {z B₀ B₁ : Set SurfaceKind.projective.Space}
      {C₀ C₁ : Drawing SurfaceKind.projective.Space},
      threshold + 5 * lam + 8 ≤ θ →
      HasTangleMetric D.drawing θ T d →
      C₀.IsCircuit → C₀.IsSubdrawing D.drawing → IsClosedDisc B₀ → subBd B₀ = C₀.U →
      C₁.IsCircuit → C₁.IsSubdrawing D.drawing → IsClosedDisc B₁ → subBd B₁ = C₁.U →
      B₀ ⊆ B₁ \ subBd B₁ →
      IsLambdaZoneAround D.drawing d lam z (B₀ \ subBd B₀) →
      IsLambdaZoneAround D.drawing d lam z (B₁ \ subBd B₁) →
      (∀ x ∈ D.drawing.A, d z x < 6 → x ⊆ B₁ \ subBd B₁) →
      ∀ (C : Fin 3 → Drawing SurfaceKind.projective.Space)
        (B : Fin 3 → Set SurfaceKind.projective.Space),
        (∀ i, (C i).IsCircuit ∧ (C i).IsSubdrawing D.drawing ∧ IsClosedDisc (B i) ∧
          subBd (B i) = (C i).U ∧ B₀ ⊆ B i ∧ B i ⊆ B₁) →
        (Pairwise fun i j => Disjoint (C i).V (C j).V) →
        ∀ (rim : Fin 6 ↪ V) (tails : Fin 6 → Drawing SurfaceKind.projective.Space)
          (finish : Fin 6 → SurfaceKind.projective.Space),
          (∀ i, (tails i).IsPathBetween (D.vertex (rim i)).val (finish i) ∧
            (tails i).IsSubdrawing D.drawing ∧ (D.vertex (rim i)).val ∈ C₀.V ∧
            finish i ∈ C₁.V ∧ Disjoint (tails i).U (B₀ \ subBd B₀)) →
          (Pairwise fun i j => Disjoint (tails i).V (tails j).V) →
          ∀ {start : Fin 6 → V} (lead : ∀ i, F.Walk (start i) (rim i)),
            (Pairwise fun i j => Disjoint {x | x ∈ (lead i).support} {x | x ∈ (lead j).support}) →
            (∀ i x, x ∈ (lead i).support → x ≠ rim i → (D.vertex x).val ∈ B₀ \ subBd B₀) →
            (D.vertex (start 5)).val ∈ B₀ \ subBd B₀ →
            ∃ M : MinorModel (clique 5) F, ∀ i : Fin 5,
              start i.castSucc ∈ M.bag i ∧ start 5 ∉ M.bag i := by
  obtain ⟨threshold,hRooted⟩ := rooted_five_after_clearing LT2019_5_8
  refine ⟨threshold,?_⟩
  intro V F D θ lam T d z B₀ B₁ C₀ C₁ hθ hm hC₀ hC₀s hB₀ hb₀
    hC₁ hC₁s hB₁ hb₁ hNest hZone₀ hZone₁ hBall C B hC hCD rim tails finish
    hTail hTailDis start lead hLeadDis hLeadInt hSixth
  have : ConnectedSpace SurfaceKind.projective.Space := by
    change ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide))
    infer_instance
  have hX := ProjectiveCharts.projective_isClosedSurface
  obtain ⟨T',d',hClear,_⟩ :=
    theorem_3_2_proof hX inferInstance (by omega) hm hZone₀
  have hRootFree := free_five_rim_contacts_after_clearing hX (by omega) hm hClear
    hC₀ hC₀s hB₀ hb₀ hC₁ hC₁s hB₁ hb₁ hNest hZone₀ hZone₁ hBall hC hCD hTail hTailDis
  let root : Fin 5 ↪ V :=
    (⟨Fin.castSucc,Fin.castSucc_injective _⟩ : Fin 5 ↪ Fin 6).trans rim
  have hRoot (i : Fin 5) : (D.vertex (root i)).val ∈ subBd B₀ :=
    hb₀.symm ▸ C₀.V_subset_U (hTail i.castSucc).2.2.1
  refine hRooted D (by omega) hB₀ hZone₀ hClear root hRoot hRootFree
    (fun i => lead i.castSucc) (fun i j h => hLeadDis (fun e => h (Fin.castSucc_inj.mp e)))
    (fun i => hLeadInt i.castSucc) (start 5) hSixth ?_
  intro i hm'
  have hi : i.castSucc ≠ (5 : Fin 6) := by
    intro hi
    have he := congrArg Fin.val hi
    exact i.isLt.ne he
  exact Set.disjoint_left.mp (hLeadDis hi) hm' (lead 5).start_mem_support

end Paper2.Surfaces
