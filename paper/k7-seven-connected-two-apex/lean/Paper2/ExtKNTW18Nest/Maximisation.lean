module

public import Paper2.ExtKNTW18Nest.ExteriorEar
import Paper2.ExtKNTW18Nest.CircuitExpansion
import Paper2.ExtKNTW18Nest.RingReplacement
import Paper2.ExtKNTW18Nest.TightNest

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- The compatible-start maximisation reduces to a cut inside the first
missing ring with no ring edge and at most one contact. With two or more
contacts, a retained exterior ear strictly improves the retained-edge
score even when its cap extends outside the ring. -/
theorem restore_compatible_start_of_annular_transfer (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀)
    {s d : ℕ} (hd : 1 ≤ d) {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : N.IsNest P C)
    (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hcontain : ∀ j, P.Δ₀ ⊆ R j ∧ R j ⊆ P.Δ)
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (htight : ∀ i (Q : Graph V E) (B : Set EuclideanPlane), IsGraphCircuit N.G Q →
      IsClosedDisc B → discBd B = graphDrawingSubgraphU P.Γ Q →
      P.Δ₀ ⊆ B → B ⊆ R i → (∀ j < i, R j ⊆ interior B) → B = R i)
    (hstart : Nonempty (WeightedCut S U P C R d))
    (hannular : ∀ (W : WeightedCut S U P C R d) (i : Fin s),
      (∀ j < i, R j ⊆ W.disc) → W.disc ⊆ R i →
      (W.disc ∩ discBd (R i)).Subsingleton →
      (∀ e ∈ E(C i), ¬ graphDrawingEdgeSet P.Γ e ⊆ W.disc) →
      2 * d + 1 < V(C i).ncard →
      ∃ W' : WeightedCut S U P C R d, W'.disc = R i) :
    ∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧
      T.HasLinearDecompositionOfDepthLE (2 * (d + 2 * s)) := by
  apply WeightedCut.restore_of_retained_improvement hcomp P hinner hC hstart
  intro W i hprior hmiss
  have hcontains (j : Fin s) (hj : j < i) : R j ⊆ W.disc :=
    subset_of_discBd_subset W.closedDisc (hR j) (hbd j ▸ hprior j hj)
  have hring := normal_of_circuit_boundary P.Γ (hC.1 i).1 (hR i) (hbd i)
  have hconv {Q : Graph V E} {u v : V} (hQ : IsGraphPathWithEnds N.G Q u v) (hne : u ≠ v)
      (hV : V(Q) ∩ V(C i) = {u, v}) (hE : Disjoint E(Q) E(C i))
      (hQR : graphDrawingSubgraphU P.Γ Q ⊆ R i)
      (havoid : Disjoint W.disc (graphDrawingSubgraphU P.Γ Q \ {vertexPt P.Γ u, vertexPt P.Γ v})) :
      False :=
    no_internal_chord_avoiding_cut P hinner hR (fun j => (hcontain j).1) hnest
      (hC.1 i) (hbd i) (htight i) W.inner hcontains hQ hne hV hE hQR havoid
  by_cases hcontact : ∃ x y, x ≠ y ∧
      x ∈ discBd (R i) ∩ (frontier W.disc ∩ P.Γ.drawing.V) ∧
      y ∈ discBd (R i) ∩ (frontier W.disc ∩ P.Γ.drawing.V)
  · obtain ⟨ι, I, c, L, A, B, x, y, F, hbanks, _, _, hcover, houter⟩ :=
      exists_ear_expansion_at_circuit P.Γ W.closedDisc (hR i)
        P.isClosedDisc_Δ W.outer (hcontain i).2 W.normal hring
        ((hbd i).symm ▸ subgraphU_subset_U P.Γ (hC.1 i).1) hcontact
    obtain ⟨z, hz, hzW⟩ := not_subset.mp hmiss
    have hzR : z ∈ R i := discBd_subset _ (hbd i ▸ hz)
    obtain ⟨j, hj, _⟩ := mem_iUnion₂.mp ((hcover hzR).resolve_left hzW)
    obtain ⟨W', _, _, hlt⟩ := WeightedCut.improve_at_retained_ear hcomp P hinner
      hC.1 hR hbd hC.2.1 hnest W hd F hj hcover (fun j hj => (hbanks j hj).1)
      (fun _ h => houter (EarFamily.L_subset_union hj h))
      (hbanks j hj).2 hconv
    exact ⟨W', hlt⟩
  · obtain ⟨e, he, heout⟩ := exists_circuit_edge_outside P.Γ (hC.1 i)
      W.closedDisc.isCompact.isClosed hmiss
    have hno (f : E) (hf : f ∈ E(C i)) : ¬ graphDrawingEdgeSet P.Γ f ⊆ W.disc :=
      fun hfW => hcontact (two_contacts_of_mixed_circuit P.Γ (hC.1 i).1
        W.closedDisc (hR i) W.normal (hbd i) ⟨f, hf, hfW⟩ ⟨e, he, heout⟩)
    obtain ⟨z, hz⟩ := hinner.nonempty_discInt
    rw [← interior_eq_discInt_plane hinner] at hz
    obtain ⟨hWR, hWbd⟩ := disc_inside_circuit_of_no_edge P.Γ (hC.1 i)
      W.closedDisc (hR i) W.normal (hbd i)
      ⟨z, interior_mono W.inner hz, interior_mono (hcontain i).1 hz⟩ hno
    have hsingle : (W.disc ∩ discBd (R i)).Subsingleton := by
      intro u hu v hv
      by_contra hne
      exact hcontact ⟨u, v, hne, ⟨hu.2, hWbd hu⟩, ⟨hv.2, hWbd hv⟩⟩
    obtain ⟨W', hW'⟩ : ∃ W' : WeightedCut S U P C R d, W'.disc = R i := by
      by_cases hshort : V(C i).ncard ≤ 2 * d + 1
      · exact weighted_cut_at_short_circuit hcomp P hinner (hC.1 i) (hR i) (hbd i)
          (hcontain i).1 (hcontain i).2 hshort
      · exact hannular W i hcontains hWR hsingle hno (Nat.lt_of_not_ge hshort)
    refine ⟨W', hW' ▸ retainedRingScore_lt_of_new_edge P (fun j => (hC.1 j).1) hWR he heout ?_⟩
    exact (graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ he).trans
      ((hbd i) ▸ discBd_subset (R i))

end Paper2.ExtKNTW18Nest
