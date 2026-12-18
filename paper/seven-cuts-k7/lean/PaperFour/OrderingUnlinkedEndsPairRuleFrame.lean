import PaperFour.SwitchOne

namespace PaperFour.OrderingUnlinkedEndsPairRuleFrame
open C21 C21.Graph Finset
open scoped Classical
theorem ordering_unlinked_ends_pair_rule_frame : ∀ (G : Graph) (A T U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W := ({p,q,z,t} : Finset (Fin G.n)); let K := ({1,2,3} : Finset (Fin 6)); let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let link := fun (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b; [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (G.graph.Adj z p ∨ G.graph.Adj z q) → ((G.graph.Adj t p ∨ G.graph.Adj t q) ∨ ∃ g, proper g ∧ g p = 1 ∧ g q = 1 ∧ g t = 1 ∧ (∀ w ∈ D, g w = f w ∨ g w = Equiv.swap (1 : Fin 6) 3 (f w))) → ¬ link 2 3 z t → ∀ i ∈ K, ∀ j ∈ K, i < j → (∀ a ∈ W, ∀ b ∈ W, f a = i → f b = j → ¬ G.graph.Adj a b) → ∃ g, proper g ∧ (∀ w ∈ D, g w = f w ∨ g w = Equiv.swap i j (f w)) ∧ (∀ w ∈ W, f w = i ∨ f w = j → g w = i) := by
  intro G A T U p q z t f
  dsimp only
  intro _ hT _ hf _ hp hq hz ht hContact hSetting hUnlinked i hi j hj hij hNo
  let D := A ∪ T
  let W : Finset (Fin G.n) := {p,q,z,t}
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hzW : z ∈ W := by simp [W]
  have htW : t ∈ W := by simp [W]
  have hWD : W ⊆ D := by
    intro w hw
    apply Finset.mem_union.mpr
    right
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr hw)
  have hPairs : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      subst i <;> subst j
    all_goals
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | exfalso
        revert hij
        decide
  rcases hPairs with ⟨ei, ej⟩ | ⟨ei, ej⟩ | ⟨ei, ej⟩
  · subst i
    subst j
    exfalso
    rcases hContact with e | e
    · exact hNo p hpW z hzW hp hz e.symm
    · exact hNo q hqW z hzW hq hz e.symm
  · subst i
    subst j
    rcases hSetting with (e | e) | ⟨g, hg, hgp, hgq, hgt, hgs⟩
    · exact False.elim (hNo p hpW t htW hp ht e.symm)
    · exact False.elim (hNo q hqW t htW hq ht e.symm)
    · refine ⟨g, hg, hgs, ?_⟩
      intro w hw hc
      change w ∈ W at hw
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with e | e | e | e
      · simpa only [e] using hgp
      · simpa only [e] using hgq
      · rw [e, hz] at hc
        exact False.elim ((by decide : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 3)) hc)
      · simpa only [e] using hgt
  · subst i
    subst j
    have hne : f t ≠ f z := by
      rw [ht, hz]
      decide
    rcases PaperFour.SwitchOne.switch_one G D f t z (hWD htW) (hWD hzW) hne hf with
      ⟨g, hg, hswitched, hfixed⟩
    have htz : ¬ Within G.graph
        (fun w => w ∈ D ∧ (f w = f t ∨ f w = f z)) t z := by
      intro h
      apply hUnlinked
      refine Within.mono (fun w hw => ⟨hw.1, ?_⟩) (Within.reverse h)
      rcases hw.2 with e | e
      · exact Or.inr (e.trans ht)
      · exact Or.inl (e.trans hz)
    have hgz : g z = 2 := (hfixed z (hWD hzW) htz).trans hz
    have htt : Within G.graph (fun w => w ∈ D ∧ (f w = f t ∨ f w = f z)) t t :=
      .refl ⟨hWD htW, Or.inl rfl⟩
    have hgt : g t = 2 := by
      simpa only [Equiv.swap_apply_left, hz] using hswitched t (hWD htW) htt
    have hswap (c : Fin 6) :
        Equiv.swap (f t) (f z) c = Equiv.swap (2 : Fin 6) 3 c := by
      rw [ht, hz]
      first
      | rw [Equiv.swap_comm (3 : Fin 6) 2]
      | by_cases h2 : c = 2 <;> by_cases h3 : c = 3 <;>
          simp [Equiv.swap_apply_def, h2, h3]
    refine ⟨g, hg, ?_, ?_⟩
    · intro w hw
      by_cases h : Within G.graph (fun v => v ∈ D ∧ (f v = f t ∨ f v = f z)) t w
      · exact Or.inr ((hswitched w hw h).trans (hswap (f w)))
      · exact Or.inl (hfixed w hw h)
    · intro w hw hc
      change w ∈ W at hw
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with e | e | e | e
      · rw [e, hp] at hc
        exact False.elim ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hc)
      · rw [e, hq] at hc
        exact False.elim ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hc)
      · simpa only [e] using hgz
      · simpa only [e] using hgt

end PaperFour.OrderingUnlinkedEndsPairRuleFrame

#print axioms PaperFour.OrderingUnlinkedEndsPairRuleFrame.ordering_unlinked_ends_pair_rule_frame
