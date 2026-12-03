module

public import Paper2.ExtLinkages.CylinderCertificates
public import Paper2.ExtLinkages.CylinderReduction

public section

namespace Paper2.ExtLinkages

open SimpleGraph

/-- KNTW Lemma 8.1 on Paper 2's ordered double-crossed cylinder. -/
theorem kntwbdtw_8_1 : KNTWbdtw_8_1 := by
  intro t r ht hr ends he
  have hmodel :
      IsMinor (doubleCrossedRingGrid 5 fourRails) (doubleCrossedRingGrid r ends) := by
    have chord (s p : Fin 2) : (doubleCrossedRingGrid r ends).Adj
        (toLex (capRing r s, ends s (firstCrossEnd p)))
        (toLex (capRing r s, ends s (secondCrossEnd p))) := by
      refine Or.inr ⟨?_, s, p, Or.inl ⟨rfl, rfl⟩⟩
      intro h
      have h' := (he s).injective (congrArg (fun v => (ofLex v).2) h)
      have hval := congrArg Fin.val h'
      change p.val = 2 + p.val at hval
      omega
    apply compress_cylinder (m := 4) (e := ends) (by omega) (by omega) (fun _ _ h => Or.inl h) he
    intro z w h
    rcases h with hg | ⟨_, s, p, hzw | hwz⟩
    · exact Or.inl hg
    · exact Or.inr ⟨s, s, firstCrossEnd p, secondCrossEnd p, hzw.1, hzw.2, chord s p⟩
    · exact Or.inr ⟨s, s, secondCrossEnd p, firstCrossEnd p, hwz.2, hwz.1, (chord s p).symm⟩
  exact double_cross_certificate.trans hmodel

end Paper2.ExtLinkages
