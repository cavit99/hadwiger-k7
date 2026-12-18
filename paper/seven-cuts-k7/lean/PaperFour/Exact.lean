import PaperFour
import Paper2.ExtMader.ComponentColouring

namespace PaperFour.Exact
open C21 C21.Graph Finset
open scoped Classical
theorem exact_stable_class : ∀ (G : Graph) (C T U : Set (Fin G.n)), G.Critical →
    C.Nonempty → U.Nonempty → U ⊆ T → Disjoint C T →
    (G.graph.induce (C ∪ U)).Connected → G.graph.IsIndepSet U →
    (∀ v ∈ T, ∃ w ∈ C, G.graph.Adj w v) →
    ∃ (f : Fin G.n → Fin 6) (i : Fin 6),
      (∀ u ∉ C, ∀ v ∉ C, G.graph.Adj u v → f u ≠ f v) ∧
      ∀ v ∈ T, (f v = i ↔ v ∈ U) := by
  intro G C T U hcrit hCne hUne hUT hdis hconn hindep htouch
  obtain ⟨a, ha⟩ := hCne
  obtain ⟨b, hb⟩ := hUne
  have haCU : a ∈ C ∪ U := Set.mem_union_left U ha
  have hbCU : b ∈ C ∪ U := Set.mem_union_right C hb
  have hab : a ≠ b := by
    intro hEq
    rw [hEq] at ha
    exact Set.disjoint_left.mp hdis ha (hUT hb)
  have hlabel : ∀ u ∈ C ∪ U, (u ∈ C ∪ U) = (a ∈ C ∪ U) := by
    intro u hu
    exact propext ⟨fun _ => haCU, fun _ => hu⟩
  have hOverlap :
      ∀ u ∈ (C ∪ U) ∩ Cᶜ, ∀ v ∈ (C ∪ U) ∩ Cᶜ,
        G.graph.Adj u v → (u ∈ C ∪ U) ≠ (v ∈ C ∪ U) := by
    intro u hu v hv hadj
    rcases hu with ⟨huCU, hnu⟩
    rcases hv with ⟨hvCU, hnv⟩
    have huU : u ∈ U := by
      rcases huCU with hC | hU
      · exact absurd hC hnu
      · exact hU
    have hvU : v ∈ U := by
      rcases hvCU with hC | hU
      · exact absurd hC hnv
      · exact hU
    have hpair : U.Pairwise (fun x y => ¬ G.graph.Adj x y) := hindep
    exact absurd hadj (hpair huU hvU hadj.ne)
  obtain ⟨f, hD, _, hcross, hproper⟩ :=
    Paper2.ExtMader.sixColourable_after_label_contractions
      ((critical_iff_paper2 G).mp hcrit)
      (X := C ∪ U) (Y := Cᶜ) (C := C ∪ U) (a := a) (b := b)
      (label := fun v => v ∈ C ∪ U)
      le_rfl hconn haCU hbCU hab hlabel hOverlap
  have hconst : ∀ u ∈ C ∪ U, ∀ v ∈ C ∪ U, f u = f v :=
    hD (C ∪ U) le_rfl hconn (fun u hu v hv => (hlabel u hu).trans (hlabel v hv).symm)
  refine ⟨f, f a, ?_, ?_⟩
  · intro u hu v hv hadj
    exact hproper u hu v hv hadj
  · intro v hvT
    constructor
    · intro hcol
      apply Classical.byContradiction
      intro hvU
      obtain ⟨w, hw, hwadj⟩ := htouch v hvT
      have hwCU : w ∈ C ∪ U := Set.mem_union_left U hw
      have hvOut : v ∉ C ∪ U := by
        intro hvCU
        rcases hvCU with hC | hU
        · exact Set.disjoint_left.mp hdis hC hvT
        · exact hvU hU
      have hlab : (w ∈ C ∪ U) ≠ (v ∈ C ∪ U) := by
        intro hEq
        exact hvOut (hEq ▸ hwCU)
      exact hcross w v hwadj hlab ((hconst w hwCU a haCU).trans hcol.symm)
    · intro hvU
      exact hconst v (Set.mem_union_right C hvU) a haCU

end PaperFour.Exact

#print axioms PaperFour.Exact.exact_stable_class
