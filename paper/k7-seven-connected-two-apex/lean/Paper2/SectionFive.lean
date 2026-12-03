module

public import Paper2.CylinderTheorem
public import Paper2.ExtremeStripClosure
public import Paper2.RuralFaceApex

/-! The remaining facial-cycle step in the bounded-treewidth proof. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph GraphMinor RuralStrip

/-- The exposed marked rail is part of a facial cycle. Complete its
rim in a plane drawing with the chosen face made unbounded, keeping
the other returned rim and the marked rungs on the closed disc side.
Deleting the facial cycle leaves a connected graph. -/
def FacialRimCompletion : Prop :=
  ∀ {v q n : ℕ} {G : SimpleGraph (Fin v)} {D : RailDecomp G q (n + 1)}
    (M : MarkedRimPair D), IsKConnected 4 (delete G (range M.apices)) →
    ∀ (F : HP25.PlaneEmbedding G (range M.apices)ᶜ) (f : Set ℂ), f ∈ F.faces →
      (let p := D.route M.F.middleOrder (M.rails 0)
       DrawnPath.lines F p p.length ⊆ frontier f) →
      ∃ (R : OrderedRimPair M) (E : HP25.PlaneEmbedding G (range M.apices)ᶜ),
        E.U ⊆ Surface.closedInner (R.facialCurve E) ∧
        (G.induce (walkVertices (R.rim 0) ∪ range M.apices)ᶜ).Connected

/-- At the stated order threshold, the remaining obligation is the
facial-cycle step on the actual exposed marked return frame. -/
theorem boundedTreewidth_of_facial_completion (input : ExternalInputs)
    (facial : FacialRimCompletion) : BoundedTreewidthConclusion := by
  refine boundedTreewidth_of_extreme_triple_with_rails input (theorem_5_3_1 input) ?_
  intro n q w G D j hG hfree hq hqw hm T
  have hg : 7 ≤ sectionGroupSize w := by
    have h : 0 < (w + 2) ^ 2 := by positivity
    unfold sectionGroupSize
    omega
  obtain ⟨M, conn, F, f, hf, exposed⟩ :=
    T.exposed_rural_configuration input hq hm hg (long_groupedSectionCount hqw) hG hfree hqw
  obtain ⟨R, E, inside, offFace⟩ := facial M conn F f hf exposed
  exact R.two_apex_of_facial_disc D.grouped_homogeneous inside offFace hfree

end Paper2
