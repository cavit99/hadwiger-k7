import PaperFour.CriticalSixNoSevenAtCut
import PaperFour.SixMinor
import PaperFour.CliqueCap

namespace PaperFour.FiveCliqueBudgetAtCutFromPublishedAlternative
open C21 C21.Graph Finset
open scoped Classical
theorem five_clique_budget_at_cut_from_published_alternative : ∀ (G : Graph) (T : Finset (Fin G.n)) (F : Finset (Finset (Fin G.n))), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ X ∈ F, X.card = 5 ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v)) → (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) → ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) → (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C → (A ∩ B).card ≤ 3 → (A ∩ C).card ≤ 3 → (B ∩ C).card ≤ 3 → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph ∨ ∃ a b : Fin G.n, a ≠ b ∧ ∃ f : Fin G.n → Fin 4, ∀ x y : Fin G.n, x ≠ a → x ≠ b → y ≠ a → y ≠ b → G.graph.Adj x y → f x ≠ f y) → F.card ≤ 4 := by
  intro G T F hcritical hconn hT hcut hfive htriangle halt
  have hno : ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph :=
    PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut
      G T hcritical hT hcut
  refine PaperFour.CliqueCap.clique_cap G F hfive htriangle ?_ ?_
  · intro X hX hclique
    exact hno (PaperFour.SixMinor.six_minor G X hconn hX hclique)
  · intro A hAF B hBF C hCF hAB hAC hBC hABcard hACcard hBCcard
    rcases halt A hAF B hBF C hCF hAB hAC hBC hABcard hACcard hBCcard with
      hminor | ⟨a, b, hab, f, hf⟩
    · exact hno hminor
    · let c : Fin G.n → Fin 6 := fun x =>
        if x = a then 4 else if x = b then 5 else ⟨(f x).val, by
          have h := (f x).isLt
          omega⟩
      have hca : (c a).val = 4 := by
        simp [c] <;> rfl
      have hcb : (c b).val = 5 := by
        simp [c, Ne.symm hab] <;> rfl
      have hco (x : Fin G.n) (hxa : x ≠ a) (hxb : x ≠ b) :
          (c x).val = (f x).val := by
        simp [c, hxa, hxb]
      have hc (x y : Fin G.n) (hxy : G.graph.Adj x y) : c x ≠ c y := by
        have hne : x ≠ y := hxy.ne
        intro he
        have hv : (c x).val = (c y).val := congrArg Fin.val he
        have hxlt := (f x).isLt
        have hylt := (f y).isLt
        by_cases hxa : x = a
        · by_cases hya : y = a
          · exact hne (hxa.trans hya.symm)
          · by_cases hyb : y = b
            · rw [hxa, hyb, hca, hcb] at hv
              omega
            · rw [hxa, hca, hco y hya hyb] at hv
              omega
        · by_cases hxb : x = b
          · by_cases hya : y = a
            · rw [hxb, hya, hcb, hca] at hv
              omega
            · by_cases hyb : y = b
              · exact hne (hxb.trans hyb.symm)
              · rw [hxb, hcb, hco y hya hyb] at hv
                omega
          · by_cases hya : y = a
            · rw [hya, hca, hco x hxa hxb] at hv
              omega
            · by_cases hyb : y = b
              · rw [hyb, hcb, hco x hxa hxb] at hv
                omega
              · rw [hco x hxa hxb, hco y hya hyb] at hv
                exact (hf x y hxa hxb hya hyb hxy) (Fin.ext hv)
      have hcolor : G.graph.Colorable 6 := by
        refine ⟨⟨c, ?_⟩⟩
        intro x y hxy
        change c x ≠ c y
        exact hc x y hxy
      first
      | exact hcritical.1 hcolor
      | exact hcritical.1 ⟨c, hc⟩
      | exact hcritical.2 hcolor
      | exact hcritical.2 ⟨c, hc⟩
      | have hnot : ¬ G.graph.Colorable 6 := by exact?
        exact hnot hcolor

end PaperFour.FiveCliqueBudgetAtCutFromPublishedAlternative

#print axioms PaperFour.FiveCliqueBudgetAtCutFromPublishedAlternative.five_clique_budget_at_cut_from_published_alternative
