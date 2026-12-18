import PaperFour.Palette
import PaperFour.SwitchOne

namespace PaperFour.TwoPairRainbowFromDistinctSpareChoices
open C21 C21.Graph Finset
open scoped Classical
theorem two_pair_rainbow_from_distinct_spare_choices : ∀ (G : Graph) (D U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let S := ({3,4,5} : Finset (Fin 6)); let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let link := fun (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b; [p,q,z,t].Nodup → U ∪ {p,q,z,t} ⊆ D → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 2 → 2 ≤ (S.filter (fun i => ¬ link 1 i p q)).card → 2 ≤ (S.filter (fun j => ¬ link 2 j z t)).card → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ link 1 i p q ∧ ¬ link 2 j z t ∧ ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ g p = 1 ∧ g q = i ∧ g z = 2 ∧ g t = j := by
  classical
  intro G D U p q z t f S proper link _ hD hf hU hp hq hz ht hA hB
  have pick (A : Finset (Fin 6)) (hcard : 2 ≤ A.card) (k : Fin 6) :
      ∃ a ∈ A, a ≠ k := by
    by_contra hn
    have hsub : A ⊆ ({k} : Finset (Fin 6)) := by
      intro a ha
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact hn ⟨a, ha, hne⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    omega
  obtain ⟨i, hiA, _⟩ := pick _ hA 0
  obtain ⟨j, hjB, hji⟩ := pick _ hB i
  obtain ⟨hi, hiLink⟩ := Finset.mem_filter.mp hiA
  obtain ⟨hj, hjLink⟩ := Finset.mem_filter.mp hjB
  have spare (k : Fin 6) (hk : k ∈ S) : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by
    have he : k = 3 ∨ k = 4 ∨ k = 5 := by
      simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hk
    rcases he with he | he | he <;> rw [he] <;> decide
  obtain ⟨hi0, hi1, hi2⟩ := spare i hi
  obtain ⟨hj0, hj1, hj2⟩ := spare j hj
  have hpD : p ∈ D := hD (by simp)
  have hqD : q ∈ D := hD (by simp)
  have hzD : z ∈ D := hD (by simp)
  have htD : t ∈ D := hD (by simp)
  have hUD (u : Fin G.n) (hu : u ∈ U) : u ∈ D :=
    hD (Finset.mem_union.mpr (Or.inl hu))
  have switchPair (h : Fin G.n → Fin 6) (r s : Fin 6) (a b : Fin G.n)
      (ha : a ∈ D) (hb : b ∈ D) (hrs : r ≠ s) (hproper : proper h)
      (hca : h a = r) (hcb : h b = r)
      (hno : ¬ Within G.graph (fun x => x ∈ D ∧ (h x = r ∨ h x = s)) a b) :
      ∃ g : Fin G.n → Fin 6, proper g ∧ g a = s ∧ g b = r ∧
        ∀ x ∈ D, g x = h x ∨ ((h x = r ∨ h x = s) ∧ (g x = r ∨ g x = s)) := by
    have hroot :
        Within G.graph (fun x => x ∈ D ∧ (h x = r ∨ h x = s)) a a :=
      Within.refl ⟨ha, Or.inl hca⟩
    by_cases hex : ∃ v ∈ D, h v = s
    · obtain ⟨v, hv, hcv⟩ := hex
      have hne : h a ≠ h v := by
        simpa only [hca, hcv] using hrs
      obtain ⟨g, hg, hswap, hstay⟩ :=
        PaperFour.SwitchOne.switch_one G D h a v ha hv hne hproper
      rw [hca, hcv] at hswap hstay
      refine ⟨g, hg, ?_, (hstay b hb hno).trans hcb, ?_⟩
      · calc
          g a = (Equiv.swap r s) (h a) := hswap a ha hroot
          _ = s := by simp only [hca, Equiv.swap_apply_left]
      · intro x hx
        by_cases hw : Within G.graph (fun x => x ∈ D ∧ (h x = r ∨ h x = s)) a x
        · have hc := (Within.finish hw).2
          refine Or.inr ⟨hc, ?_⟩
          rw [hswap x hx hw]
          rcases hc with he | he
          · exact Or.inr (by simp only [he, Equiv.swap_apply_left])
          · exact Or.inl (by simp only [he, Equiv.swap_apply_right])
        · exact Or.inl (hstay x hx hw)
    · have hab : a ≠ b := by
        intro he
        apply hno
        rw [← he]
        exact hroot
      have hs (x : Fin G.n) (hx : x ∈ D) : h x ≠ s :=
        fun he => hex ⟨x, hx, he⟩
      let g : Fin G.n → Fin 6 := fun x => if x = a then s else h x
      refine ⟨g, ?_, by simp [g], ?_, ?_⟩
      · intro x hx y hy e
        by_cases hxa : x = a
        · by_cases hya : y = a
          · exact False.elim (hproper x hx y hy e (by rw [hxa, hya]))
          · simpa only [g, if_pos hxa, if_neg hya] using (hs y hy).symm
        · by_cases hya : y = a
          · simpa only [g, if_neg hxa, if_pos hya] using hs x hx
          · simpa only [g, if_neg hxa, if_neg hya] using hproper x hx y hy e
      · simpa only [g, if_neg hab.symm] using hcb
      · intro x hx
        by_cases hxa : x = a
        · exact Or.inr ⟨Or.inl ((congrArg h hxa).trans hca), Or.inr (by simp [g, hxa])⟩
        · exact Or.inl (by simp [g, hxa])
  have keep {h g : Fin G.n → Fin 6} {r s : Fin 6}
      (hc : ∀ x ∈ D, g x = h x ∨ ((h x = r ∨ h x = s) ∧ (g x = r ∨ g x = s)))
      {x : Fin G.n} (hx : x ∈ D) (hr : h x ≠ r) (hs : h x ≠ s) :
      g x = h x := by
    rcases hc x hx with he | ⟨he, _⟩
    · exact he
    · exact (he.elim hr hs).elim
  have hqp : ¬ link 1 i q p := fun hw => hiLink (Within.reverse hw)
  obtain ⟨g₁, hg₁, hg₁q, hg₁p, hchange₁⟩ :=
    switchPair f 1 i q p hqD hpD hi1.symm hf hq hp hqp
  have fixed₁ (x : Fin G.n) (hx : x ∈ D) (hc : f x = 0 ∨ f x = 2) :
      g₁ x = f x := by
    apply keep hchange₁ hx
    · rcases hc with he | he <;> rw [he] <;> decide
    · rcases hc with he | he
      · simpa only [he] using hi0.symm
      · simpa only [he] using hi2.symm
  have hg₁z : g₁ z = 2 := (fixed₁ z hzD (Or.inr hz)).trans hz
  have hg₁t : g₁ t = 2 := (fixed₁ t htD (Or.inr ht)).trans ht
  have disj {k : Fin 6} (h₁ : k = 1 ∨ k = i) (h₂ : k = 2 ∨ k = j) : False := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (by decide : (1 : Fin 6) ≠ 2) (h₁.symm.trans h₂)
    · exact hj1 (h₂.symm.trans h₁)
    · exact hi2 (h₁.symm.trans h₂)
    · exact hji (h₂.symm.trans h₁)
  have htz :
      ¬ Within G.graph (fun x => x ∈ D ∧ (g₁ x = 2 ∨ g₁ x = j)) t z := by
    intro hw
    have hold : link 2 j t z := by
      refine Within.mono ?_ hw
      intro x hx
      refine ⟨hx.1, ?_⟩
      rcases hchange₁ x hx.1 with he | ⟨_, hc⟩
      · simpa only [he] using hx.2
      · exact (disj hc hx.2).elim
    exact hjLink (Within.reverse hold)
  obtain ⟨g₂, hg₂, hg₂t, hg₂z, hchange₂⟩ :=
    switchPair g₁ 2 j t z htD hzD hj2.symm hg₁ hg₁t hg₁z htz
  have fixed₂ (x : Fin G.n) (hx : x ∈ D)
      (hc : g₁ x = 0 ∨ g₁ x = 1 ∨ g₁ x = i) : g₂ x = g₁ x := by
    apply keep hchange₂ hx
    · rcases hc with he | he | he
      · rw [he]
        decide
      · rw [he]
        decide
      · simpa only [he] using hi2
    · rcases hc with he | he | he
      · simpa only [he] using hj0.symm
      · simpa only [he] using hj1.symm
      · simpa only [he] using hji.symm
  refine ⟨i, hi, j, hj, hji.symm, hiLink, hjLink, g₂, hg₂, ?_, ?_, ?_, hg₂z, hg₂t⟩
  · intro u hu
    have h₀ := hU u hu
    have h₁ := (fixed₁ u (hUD u hu) (Or.inl h₀)).trans h₀
    exact (fixed₂ u (hUD u hu) (Or.inl h₁)).trans h₁
  · exact (fixed₂ p hpD (Or.inr (Or.inl hg₁p))).trans hg₁p
  · exact (fixed₂ q hqD (Or.inr (Or.inr hg₁q))).trans hg₁q

end PaperFour.TwoPairRainbowFromDistinctSpareChoices

#print axioms PaperFour.TwoPairRainbowFromDistinctSpareChoices.two_pair_rainbow_from_distinct_spare_choices
