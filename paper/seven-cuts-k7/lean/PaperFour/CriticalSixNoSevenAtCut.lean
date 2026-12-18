import PaperFour.CutEquiv
import PaperFour.Order

namespace PaperFour.CriticalSixNoSevenAtCut
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_no_seven_at_cut : ∀ (G : Graph) (T : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → T.card = 7 → PaperFour.Cut G T → ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G T hcrit hT hcut hminor
  obtain ⟨a, ha, b, hb, hab⟩ := (PaperFour.CutEquiv.cut_equiv G T).mp hcut
  have hba : b ≠ a := by
    intro e
    apply hab
    rw [e]
    exact .refl ha
  have hb' : b ∉ insert a T := by
    simp [hba, hb]
  have hcard : (insert b (insert a T)).card = 9 := by
    rw [Finset.card_insert_of_notMem hb', Finset.card_insert_of_notMem ha, hT]
  have hn : 7 < G.n := by
    have h := Finset.card_le_card (Finset.subset_univ (insert b (insert a T)))
    rw [hcard, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hminimal : Paper2.MinorMinimalNonSixColourable G.graph := by
    simpa only [SevenColour.six_critical, C21.Graph.critical_iff_paper2] using hcrit
  have hm : Paper2.IsMinor (Paper2.clique 7) G.graph := by
    obtain ⟨m⟩ := hminor
    exact ⟨m.toPaper2⟩
  have hempty : IsEmpty (Paper2.clique 7 ≃g G.graph) := by
    constructor
    intro e
    have he := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at he
    omega
  have hno :
      ¬ ∃ f : Fin 7 → Fin 6,
        ∀ ⦃i j⦄, (Paper2.clique 7).Adj i j → f i ≠ f j := by
    rintro ⟨f, hf⟩
    have hinj : Function.Injective f := by
      intro i j e
      by_contra hne
      have hadj : (Paper2.clique 7).Adj i j := by
        first
        | exact hne
        | simpa [Paper2.clique] using hne
      exact hf hadj e
    have h := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at h
    omega
  have hnc : ¬ (Paper2.clique 7).Colorable 6 := by
    rintro ⟨c⟩
    apply hno
    refine ⟨fun i => c i, ?_⟩
    intro i j e
    first
    | exact c.valid e
    | exact c.map_rel e
  first
  | apply hno
    first
    | apply hminimal.2 (H := Paper2.clique 7)
    | apply hminimal.2 (Paper2.clique 7)
    | apply hminimal.2
  | apply hnc
    first
    | apply hminimal.2 (H := Paper2.clique 7)
    | apply hminimal.2 (Paper2.clique 7)
    | apply hminimal.2
  all_goals first | exact hm | exact hempty | exact ⟨hm, hempty⟩

end PaperFour.CriticalSixNoSevenAtCut

#print axioms PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut
