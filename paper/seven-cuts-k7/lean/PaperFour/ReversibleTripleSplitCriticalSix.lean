import PaperFour.AttachmentRuleCriticalSix
import PaperFour.MonochromaticTripleNoSpanningSpare
import PaperFour.ReversibleTripleFixedSplit

namespace PaperFour.ReversibleTripleSplitCriticalSix
open C21 C21.Graph Finset
open scoped Classical
theorem reversible_triple_split_critical_six : ∀ (G : Graph) (T A B U V : Finset (Fin G.n)) (y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let S := ({3,4,5} : Finset (Fin 6)); let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let link := fun (g : Fin G.n → Fin 6) (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (g w = i ∨ g w = j)) a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → T = U ∪ V ∪ {y} → U.card = 3 → V.card = 3 → Disjoint U V → y ∉ U ∪ V → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → (∀ a ∈ V, ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ (∀ v ∈ V.erase a, g v = 1) ∧ g y = 2 ∧ g a ∈ S) ∨ ∃ (t : Fin G.n) (σ : Equiv (Fin 6) (Fin 6)), t ∈ V ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ let c := fun w => σ (f w); let d := fun w => if link c 1 3 t w then Equiv.swap (1 : Fin 6) 3 (c w) else c w; proper c ∧ proper d ∧ (∀ u ∈ U, c u = 0 ∧ d u = 0) ∧ (∀ v ∈ V, c v = 1) ∧ c y = 2 ∧ d y = 2 ∧ d t = 3 ∧ (∀ v ∈ V.erase t, d v = 1) ∧ (∀ i ∈ S, ∀ a ∈ V.erase t, ∀ b ∈ V.erase t, link c 1 i a b) ∧ (∀ i ∈ ({4,5} : Finset (Fin 6)), ∀ a ∈ V.erase t, ∀ b ∈ V.erase t, link d 1 i a b) ∧ (∀ w ∈ D, c w = if link d 1 3 t w then Equiv.swap (1 : Fin 6) 3 (d w) else d w) := by
  classical
  intro G T A B U V y f D S proper link
  intro hcrit hsep hpart hA hT hU hV hUV hy hind hf hfU hfV hfy
  by_cases hsplit : ∀ a ∈ V, ∃ g : Fin G.n → Fin 6, proper g ∧
      (∀ u ∈ U, g u = 0) ∧ (∀ v ∈ V.erase a, g v = 1) ∧ g y = 2 ∧ g a ∈ S
  · exact Or.inl hsplit
  · right
    obtain ⟨a, ha, hforbid⟩ : ∃ a ∈ V, ∀ g : Fin G.n → Fin 6,
        proper g → (∀ u ∈ U, g u = 0) → (∀ v ∈ V.erase a, g v = 1) →
        g y = 2 → g a ∉ S := by
      by_contra h
      apply hsplit
      intro a ha
      by_contra hmissing
      exact h ⟨a, ha, fun g hg hgU hgV hgy hga =>
        hmissing ⟨g, hg, hgU, hgV, hgy, hga⟩⟩
    have hcutD : U ∪ V ∪ {y} ⊆ D := by
      rw [← hT]
      intro w hw
      exact Finset.mem_union.mpr (Or.inr hw)
    have hnoSpan : ∀ i ∈ S, ¬ ∀ u ∈ V, ∀ v ∈ V, link f 1 i u v := by
      intro i hi
      exact PaperFour.MonochromaticTripleNoSpanningSpare.monochromatic_triple_no_spanning_spare
        G T A B U V y i f hcrit hsep hpart hA hT hUV hy hU hV hind hi hf hfU hfV hfy
    have hmark :=
      (PaperFour.AttachmentRuleCriticalSix.attachment_rule_critical_six
        G T A B U V y f hcrit hsep hpart hA hT hU hV hUV hy hind hf hfU hfV hfy).1
    obtain ⟨t, σ, ht, hta, hσ0, hσ1, hσ2, hd, hdt, hdV, hlinkC, hlinkD⟩ :=
      PaperFour.ReversibleTripleFixedSplit.reversible_triple_fixed_split
        G D U V y a f hUV hy hcutD hV ha hf hfU hfV hfy hnoSpan hmark hforbid
    let c := fun w => σ (f w)
    let d := fun w => if link c 1 3 t w then Equiv.swap (1 : Fin 6) 3 (c w) else c w
    have hc : proper c := by
      intro u hu v hv adj he
      exact hf u hu v hv adj (σ.injective he)
    have hcU : ∀ u ∈ U, c u = 0 := fun u hu => (congrArg σ (hfU u hu)).trans hσ0
    have hcV : ∀ v ∈ V, c v = 1 := fun v hv => (congrArg σ (hfV v hv)).trans hσ1
    have hcy : c y = 2 := (congrArg σ hfy).trans hσ2
    have unchanged (w : Fin G.n) (h1 : c w ≠ 1) (h3 : c w ≠ 3) : d w = c w := by
      have hn : ¬ link c 1 3 t w := fun p => p.finish.2.elim h1 h3
      exact if_neg hn
    have hbothU : ∀ u ∈ U, c u = 0 ∧ d u = 0 := by
      intro u hu
      have hcu := hcU u hu
      exact ⟨hcu, (unchanged u (by rw [hcu] <;> decide) (by rw [hcu] <;> decide)).trans hcu⟩
    have hdy : d y = 2 :=
      (unchanged y (by rw [hcy] <;> decide) (by rw [hcy] <;> decide)).trans hcy
    have hpalette (w : Fin G.n) :
        (c w = 1 ∨ c w = 3) ↔ (d w = 1 ∨ d w = 3) := by
      by_cases hw : link c 1 3 t w
      · have hcw : c w = 1 ∨ c w = 3 := hw.finish.2
        have hswap : d w = Equiv.swap (1 : Fin 6) 3 (c w) := if_pos hw
        have hdw : d w = 1 ∨ d w = 3 := by
          rw [hswap]
          rcases hcw with h | h
          · right
            rw [h, Equiv.swap_apply_left]
          · left
            rw [h, Equiv.swap_apply_right]
        exact ⟨fun _ => hdw, fun _ => hcw⟩
      · have hsame : d w = c w := if_neg hw
        rw [hsame]
    have hcomponent (w : Fin G.n) : link c 1 3 t w ↔ link d 1 3 t w := by
      constructor
      · intro p
        exact p.mono (fun z hz => ⟨hz.1, (hpalette z).mp hz.2⟩)
      · intro p
        exact p.mono (fun z hz => ⟨hz.1, (hpalette z).mpr hz.2⟩)
    have swap_twice (r : Fin 6) :
        Equiv.swap (1 : Fin 6) 3 (Equiv.swap (1 : Fin 6) 3 r) = r := by
      by_cases h1 : r = 1
      · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · by_cases h3 : r = 3
        · rw [h3, Equiv.swap_apply_right, Equiv.swap_apply_left]
        · simp only [Equiv.swap_apply_of_ne_of_ne h1 h3]
    have hrestore : ∀ w ∈ D, c w =
        if link d 1 3 t w then Equiv.swap (1 : Fin 6) 3 (d w) else d w := by
      intro w hwD
      by_cases hw : link c 1 3 t w
      · have hswap : d w = Equiv.swap (1 : Fin 6) 3 (c w) := if_pos hw
        rw [if_pos ((hcomponent w).mp hw), hswap, swap_twice]
      · have hn : ¬ link d 1 3 t w := fun p => hw ((hcomponent w).mpr p)
        have hsame : d w = c w := if_neg hw
        rw [if_neg hn, hsame]
    exact ⟨t, σ, ht, hσ0, hσ1, hσ2, hc, hd, hbothU, hcV, hcy, hdy, hdt, hdV,
      hlinkC, hlinkD, hrestore⟩

end PaperFour.ReversibleTripleSplitCriticalSix

#print axioms PaperFour.ReversibleTripleSplitCriticalSix.reversible_triple_split_critical_six
