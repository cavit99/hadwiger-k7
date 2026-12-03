module

public import Paper2.ExtKNTW18.Truncations
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.DiscDrawing
public import GraphMinor.GM09.Section6b
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

private theorem isRestriction_deleteBarVertex (S : Society V E) (v : V) :
    S.Ω.IsRestriction ({v}ᶜ : Set V) (S.deleteBarVertex v).Ω := by
  obtain ⟨_, hstep⟩ := S.Ω.isRestriction_restrict
    (sdiff_subset : S.Ω.bar \ {v} ⊆ S.Ω.bar)
  exact ⟨S.Ω.restrict_bar sdiff_subset, hstep⟩

private theorem rural_of_same_boundary {A B : Society V E}
    (hG : A.G ≤ B.G) (hbar : A.Ω.bar = B.Ω.bar)
    (hclock : ∀ a b c, A.Ω.IsClockwise3 a b c → B.Ω.IsClockwise3 a b c)
    (hr : B.IsRuralSociety) : A.IsRuralSociety := by
  obtain ⟨I, hI, he, hr⟩ := hr
  have hI' : I.bar ⊆ V(A.G) := he.symm ▸ empty_subset _
  let M : Neighborhood V E := ⟨A.G, A.Ω, I, A.finite_V, A.finite_E, A.bar_subset, hI'⟩
  refine ⟨I, hI', he, hr.ofSubgraph (N' := M) hG ?_ hclock ?_ (fun _ _ _ h => h)⟩
  · exact hbar.trans (inter_eq_left.mpr (hbar ▸ A.bar_subset)).symm
  · exact (inter_eq_left.mpr hI').symm

/-- The nearly rural outcome is equivalent to rurality of a canonical
single-vertex deletion of the society. -/
theorem nearlyRural_iff_deleteBarVertex :
    IsNearlyRural S ↔ ∃ v ∈ V(S.G), (S.deleteBarVertex v).IsRuralSociety := by
  constructor
  · rintro ⟨v, hv, A, hG, hA, hr⟩
    have hD := isRestriction_deleteBarVertex S v
    have hbar := hD.1.trans hA.1.symm
    refine ⟨v, hv, rural_of_same_boundary (le_of_eq hG.symm) hbar ?_ hr⟩
    intro a b c h
    obtain ⟨ha, hb, hc, habc⟩ := hD.isClockwise3_iff.mp h
    exact hA.isClockwise3_iff.mpr ⟨hbar ▸ ha, hbar ▸ hb, hbar ▸ hc, habc⟩
  · rintro ⟨v, hv, hr⟩
    exact ⟨v, hv, S.deleteBarVertex v, rfl, isRestriction_deleteBarVertex S v, hr⟩

/-- Near-rurality of a rural truncation lifts through the same deletion. -/
theorem nearlyRural_of_nearlyRural_core (hc : S.IsKConnected 5)
    (ht : S.IsComposition U N) (hr : N.IsRural) (hU : IsNearlyRural U) :
    IsNearlyRural S := by
  obtain ⟨v, hv, hrv⟩ := nearlyRural_iff_deleteBarVertex.mp hU
  exact nearlyRural_iff_deleteBarVertex.mpr
    ⟨v, ht.1.1.1.vertexSet_mono hv, ExtLinkages.rural_delete_of_rural_core_delete hc ht hr v hrv⟩

end Paper2.ExtKNTW18
