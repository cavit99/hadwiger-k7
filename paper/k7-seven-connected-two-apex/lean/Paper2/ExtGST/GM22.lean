module

public import Paper2.ExtGST.Insulation
public import GraphMinor.GM22.Section3
public import GraphMinor.GM22.Section4

@[expose] public section

namespace Paper2.ExtGST

open Set Graph GraphMinor Surface GM09 GM22

/-- The single-vertex insulation bound of Graph Minors XXII (3.1). -/
theorem exists_deleteInsulatedVertex (k : ℕ) :
    ∃ h ≥ 1, DeleteInsulatedVertex k h :=
  GraphMinor.GM22.theorem_3_1_proof.{0, 0, 0} k

/-- GM XXII (3.1) applied to a finite forbidden vertex set whose
insulation boundaries survive in one fixed subdrawing. -/
theorem exists_deleteInsulatedSet (k : ℕ) :
    ∃ h ≥ 1, ∀ {S : Type} [TopologicalSpace S] [T2Space S], IsSurface S →
      ∀ {α β : Type} (ιV : S ↪ α) (ιE : Set S ↪ β) (D B : Drawing S)
        (G K L : Graph α β) (F : Set S) (Z : Set α),
        let Γ := D.toEmbeddedGraph ιV ιE
        V(G).Finite → E(G).Finite → Γ ≤ G → K ≤ G →
        V(G) = V(Γ) ∪ V(K) → E(G) = E(Γ) ∪ E(K) →
        L ≤ G → Z ⊆ V(K) → Z.ncard ≤ k →
        B.IsSubdrawing D → F ⊆ D.V → Disjoint F B.V →
        Disjoint (ιV '' F) V(K) →
        (∀ v ∈ F, IsInsulated B (ιV ⁻¹' (V(Γ) ∩ V(K))) h v) →
        ∃ L' ≤ G.deleteVerts (ιV '' F),
          HasSameEffectOn L' L Z ∧ subgraphInter G L' K ≤ L := by
  obtain ⟨h, hh, h31⟩ := exists_deleteInsulatedVertex k
  exact ⟨h, hh, delete_insulated_set h31⟩

end Paper2.ExtGST
