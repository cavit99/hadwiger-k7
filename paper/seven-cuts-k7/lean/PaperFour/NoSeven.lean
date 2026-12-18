import PaperFour

namespace PaperFour.NoSeven
open C21 C21.Graph Finset
open scoped Classical
theorem exclude_clique_minor : ∀ (G : Graph), G.Critical → KConnected 7 G →
    ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G hCrit hK hMinor
  have hP : (⟨7, ⊤⟩ : Graph).ProperMinor G := by
    refine ⟨hMinor, ?_⟩
    intro hiso
    obtain ⟨e⟩ := hiso
    have hcard : 7 = G.n := by
      simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv
    exact Nat.ne_of_lt hK.1 hcard
  have hCol := hCrit.2 (⟨7, ⊤⟩ : Graph) hP
  obtain ⟨c⟩ := hCol
  have hinj : Function.Injective (⇑c) := by
    intro a b hab
    by_contra hne
    exact absurd hab (c.valid (by simpa using hne))
  have hle := Fintype.card_le_of_injective (⇑c) hinj
  simp only [Fintype.card_fin] at hle
  exact Nat.not_succ_le_self 6 hle

end PaperFour.NoSeven

#print axioms PaperFour.NoSeven.exclude_clique_minor
