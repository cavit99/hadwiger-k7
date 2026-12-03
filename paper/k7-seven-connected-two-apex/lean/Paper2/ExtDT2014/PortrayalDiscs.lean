module

public import GraphMinor.GM17.Section8
import GraphMinor.GM17.ArcDisc
import GraphMinor.GM17.Section6Proved

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface

/-- The redundancy required in the Dvořák–Thomas proof, with `p` the portrayal
warp bound and `r` the required order of the respectful tangle. -/
def portrayalRedundancy (p a r : ℕ) : ℕ :=
  max a r + 4 * (2 * p + 2) + 5

/-- The short normal curves used to choose the small side of the skeleton
tangle. This applies before capping the cuffs, with the same redundancy
budget for closed curves and arcs across the portrayal. -/
theorem smallDiscs_of_redundant_portrayal {V E : Type*} {G : Hypergraph V E}
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r)) :
    (∀ F : Set π.S, IsOArc F → π.Γ.IsNormal F → (F ∩ π.Γ.N).ncard ≤ r →
      ∃ Δ : Set π.S, IsClosedDisc Δ ∧ discBd Δ = F ∧ IsSmallWrt T (π.areaGraph Δ)) ∧
    (∀ (F : Set π.S) (x y : π.S), IsLineWithEnds F x y → F ∩ bd π.S = {x, y} →
      π.Γ.IsNormal F → (F ∩ π.Γ.N).ncard ≤ r →
      ∃ Δ Θ : Set π.S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd π.S ∧
        IsSmallWrt T (π.areaGraph Δ) ∧ Θ ∈ cuffs π.S ∧ x ∈ Θ ∧ y ∈ Θ) := by
  have hbudget := hred.1
  unfold portrayalRedundancy at hbudget
  have hcut : π.IsRedundant T θ (r + 2 * p) :=
    hred.mono (by unfold portrayalRedundancy; omega)
  have ht : r + 2 * p + max 3 (2 * p + 2) < θ := by omega
  have hcount (F : Set π.S) (hF : (F ∩ π.Γ.N).ncard ≤ r) :
      (F ∩ π.domγ).ncard ≤ r :=
    (Set.ncard_le_ncard (inter_subset_inter_right F π.domγ_subset)
      (π.Γ.finite_N.inter_of_right F)).trans hF
  constructor
  · intro F hO hnormal hF
    exact GM17.theorem_6_4_proof hT π htrue.1 hw hcut ht hO hnormal
      ((hcount F hF).trans (by omega))
  · intro F x y hline hbd hnormal hF
    obtain ⟨Δ, hΔ, hsub, hsup, hsmall⟩ :=
      GM17.theorem_6_3_proof hT π htrue.1 hw hcut ht hnormal hline hbd
        ⟨by omega, (hcount F hF).trans (by omega)⟩
    obtain ⟨I, J, Θ, hΘ, hI, _, hIΘ, _⟩ :=
      GM17.arc_disc_data π.isSurface hline hbd hΔ hsub hsup
    have hI_sub : I ⊆ Θ := (show I ⊆ I ∪ J from subset_union_left).trans hIΘ.subset
    exact ⟨Δ, Θ, hΔ, hsub, hsup, hsmall, hΘ, hI_sub hI.left_mem, hI_sub hI.right_mem⟩

end Paper2.ExtDT2014
