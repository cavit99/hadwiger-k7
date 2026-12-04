module

public import Paper2.CylinderTheorem
public import Paper2.ExtremeStripClosure
public import Paper2.ExposedFacialRims

/-! The bounded-treewidth theorem of Paper 2. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph GraphMinor RuralStrip

/-- Paper 2, Theorem 5.7, at the manuscript's explicit threshold. -/
theorem theorem_5_7_of_boundedTwInputs (input : BoundedTwExternalInputs) :
    BoundedTreewidthConclusion := by
  refine boundedTreewidth_of_extreme_triple_with_rails input (theorem_5_3_1 input) ?_
  intro n q w G D j hG hfree hq hqw hm T
  have hg : 7 ≤ sectionGroupSize w := by
    have h : 0 < (w + 2) ^ 2 := by positivity
    unfold sectionGroupSize
    omega
  obtain ⟨M, conn, F, f, hf, exposed⟩ :=
    T.exposed_rural_configuration input hq hm hg (long_groupedSectionCount hqw) hG hfree hqw
  obtain ⟨R, E, inside⟩ :=
    M.facial_rims_of_exposed D.grouped_homogeneous input.EulerBipartite conn F hf exposed
  have offFace := R.connected_off_facial_rim input D.grouped_homogeneous conn E inside
  exact R.two_apex_of_facial_disc D.grouped_homogeneous inside offFace hfree

theorem theorem_5_7 (input : ExternalInputs) : BoundedTreewidthConclusion :=
  theorem_5_7_of_boundedTwInputs input.toBoundedTwExternalInputs

/-- Theorem 5.7 supplies the bounded-treewidth field of the
introduction's proof interface. -/
theorem PaperObligations.ofHighTangle (input : ExternalInputs)
    (highTangle : HighTangleConclusion) : PaperObligations :=
  ⟨highTangle, theorem_5_7 input⟩

theorem theorem_1_1_of_highTangle (input : ExternalInputs) (highTangle : HighTangleConclusion) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G :=
  theorem_1_1 (PaperObligations.ofHighTangle input highTangle)

end Paper2
