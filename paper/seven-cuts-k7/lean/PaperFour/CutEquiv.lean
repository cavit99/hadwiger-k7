import PaperFour.SideComponent

namespace PaperFour.CutEquiv
open C21 C21.Graph Finset
open scoped Classical
theorem cut_equiv : ∀ (G : Graph) (T : Finset (Fin G.n)), PaperFour.Cut G T ↔
    ∃ a ∉ T, ∃ b ∉ T, ¬ Within G.graph (fun z => z ∉ T) a b := by
  intro G T
  constructor
  · intro h
    obtain ⟨A, hAne, hdis, hbnd, b, hbA, hbT⟩ := h
    obtain ⟨a, haA⟩ := hAne
    have haT : a ∉ T := by
      intro hat
      have hx : a ∈ A ∩ T := Finset.mem_inter.mpr ⟨haA, hat⟩
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdis] at hx
      simp at hx
    refine ⟨a, haT, b, hbT, ?_⟩
    intro p
    exact hbA (PaperFour.SideComponent.boundary_within_mem G hbnd haA p)
  · rintro ⟨a, haT, b, hbT, hsep⟩
    set A : Finset (Fin G.n) :=
      Finset.univ.filter (fun z => Within G.graph (fun w => w ∉ T) a z) with hAdef
    refine ⟨A, ?_, ?_, ?_, b, ?_, hbT⟩
    · refine ⟨a, ?_⟩
      simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Within.refl haT
    · rw [Finset.disjoint_left]
      intro z hz hzT
      have hW : Within G.graph (fun w => w ∉ T) a z := by
        simpa only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and] using hz
      exact (Within.finish hW) hzT
    · intro x hx
      rw [PaperFour.Bundle.boundary_mem_iff] at hx
      obtain ⟨hxA, y, hyA, hAdj⟩ := hx
      by_cases hxT : x ∈ T
      · exact hxT
      · exfalso
        apply hxA
        simp only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Within.step
          (by simpa only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and] using hyA) hAdj hxT
    · intro hbA
      exact hsep (by simpa only [hAdef, Finset.mem_filter, Finset.mem_univ, true_and] using hbA)

end PaperFour.CutEquiv

#print axioms PaperFour.CutEquiv.cut_equiv
