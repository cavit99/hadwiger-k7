import PaperFour

namespace PaperFour.Minimal
open C21 C21.Graph Finset
open scoped Classical
theorem minimal_cover_cut : ∀ (G : Graph) (T W : Finset (Fin G.n)), PaperFour.Cut G T →
  W.card ≤ 3 → (∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → x ∈ W ∨ y ∈ W) →
  ∃ S ⊆ T, PaperFour.Cut G S ∧ (∀ R ⊂ S, ¬ PaperFour.Cut G R) ∧
    ∃ D ⊆ S, D.card ≤ 3 ∧ ∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → x ∈ D ∨ y ∈ D := by
  intro G T W hT hWcard hcov
  have : DecidablePred (fun S : Finset (Fin G.n) => PaperFour.Cut G S) :=
    fun _ => Classical.propDecidable _
  let C := T.powerset.filter (fun S => PaperFour.Cut G S)
  have hC : C.Nonempty :=
    ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ ha => ha), hT⟩⟩
  obtain ⟨S, hSm, hSmin⟩ := Finset.exists_min_image C Finset.card hC
  have hSsub : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
  have hScut : PaperFour.Cut G S := (Finset.mem_filter.mp hSm).2
  refine ⟨S, hSsub, hScut, ?_, ⟨S ∩ W, Finset.inter_subset_left, ?_, ?_⟩⟩
  · intro R hRsub hRcut
    have hRT : R ⊆ T := fun a ha => hSsub ((le_of_lt hRsub) ha)
    have hRm : R ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRT, hRcut⟩
    exact (Nat.not_le.mpr (Finset.card_lt_card hRsub)) (hSmin R hRm)
  · exact le_trans (Finset.card_le_card (Finset.inter_subset_right : S ∩ W ⊆ W)) hWcard
  · intro x hx y hy hxy
    rcases hcov x (hSsub hx) y (hSsub hy) hxy with hxW | hyW
    · left
      exact Finset.mem_inter.mpr ⟨hx, hxW⟩
    · right
      exact Finset.mem_inter.mpr ⟨hy, hyW⟩

end PaperFour.Minimal

#print axioms PaperFour.Minimal.minimal_cover_cut
