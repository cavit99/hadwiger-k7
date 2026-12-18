import PaperFour.SwitchOne

namespace PaperFour.UniqueNeighbourFixedSpareNormalization
open C21 C21.Graph Finset
open scoped Classical
theorem unique_neighbour_fixed_spare_normalization : ∀ (G : Graph) (D U : Finset (Fin G.n)) (p q x y : Fin G.n) (f : Fin G.n → Fin 6), let V := ({p,q,x} : Finset (Fin G.n)); let S := ({3,4,5} : Finset (Fin 6)); let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let link := fun (g : Fin G.n → Fin 6) (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (g w = i ∨ g w = j)) a b; let mark := fun (i j : Fin 6) => ∀ a ∈ V, ∀ b ∈ V, Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i ∨ f w = j)) a b; [p,q,x,y].Nodup → U ∪ {p,q,x,y} ⊆ D → proper f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → (∀ i ∈ S, ¬ ∀ a ∈ V, ∀ b ∈ V, link f 1 i a b) → (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → (∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ link f 1 i a b) → mark i j → ¬ mark i k) → (∃ w ∈ ({p,q} : Finset (Fin G.n)), ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ g y = 2 ∧ (∀ v ∈ V.erase w, g v = 1) ∧ g w ∈ S) ∨ ∃ σ : Equiv (Fin 6) (Fin 6), σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ let c := fun w => σ (f w); link c 1 3 p q ∧ (∀ j ∈ ({4,5} : Finset (Fin 6)), ¬ Within G.graph (fun w => w ∈ D ∧ (c w = 1 ∨ c w = 3 ∨ c w = j)) x p) := by
  classical
  intro G D U p q x y f V S proper link mark hnodup hD hf hU hV hy _hnon hattach
  have hp : p ∈ V := by simp [V]
  have hq : q ∈ V := by simp [V]
  have hpq : p ≠ q := by
    intro e
    exact (List.nodup_cons.mp hnodup).1 (by simp [e])
  have vertices (a : Fin G.n) (ha : a ∈ V) : a = p ∨ a = q ∨ a = x := by
    simpa [V] using ha
  have spares (i : Fin 6) (hi : i ∈ S) : i = 3 ∨ i = 4 ∨ i = 5 := by
    simpa [S] using hi
  have base (i : Fin 6) (hi : i ∈ S) : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by
    rcases spares i hi with e | e | e <;> rw [e] <;> decide
  have hVD (a : Fin G.n) (ha : a ∈ V) : a ∈ D := by
    refine hD (Finset.mem_union.mpr (Or.inr ?_))
    rcases vertices a ha with e | e | e <;> rw [e] <;> simp
  have hUD (u : Fin G.n) (hu : u ∈ U) : u ∈ D :=
    hD (Finset.mem_union.mpr (Or.inl hu))
  have hyD : y ∈ D := hD (Finset.mem_union.mpr (Or.inr (by simp)))
  have isolate (i : Fin 6) (hi : i ∈ S) (w : Fin G.n) (hw : w ∈ V)
      (hsolo : ∀ z ∈ V.erase w, ¬ link f 1 i w z) :
      ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ g y = 2 ∧
        (∀ v ∈ V.erase w, g v = 1) ∧ g w ∈ S := by
    have hwD := hVD w hw
    have hw1 := hV w hw
    obtain ⟨hi0, hi1, hi2⟩ := base i hi
    by_cases hex : ∃ a ∈ D, f a = i
    · obtain ⟨a, haD, hai⟩ := hex
      have hne : f w ≠ f a := by
        rw [hw1, hai]
        exact hi1.symm
      obtain ⟨g, hg, hchange, hkeep⟩ :=
        PaperFour.SwitchOne.switch_one G D f w a hwD haD hne hf
      rw [hw1, hai] at hchange hkeep
      have hww : link f 1 i w w := Within.refl ⟨hwD, Or.inl hw1⟩
      have hgw : g w = i := by
        rw [hchange w hwD hww, hw1, Equiv.swap_apply_left]
      have fixed (z : Fin G.n) (hz : z ∈ D) (hz1 : f z ≠ 1) (hzi : f z ≠ i) :
          g z = f z := by
        apply hkeep z hz
        intro h
        exact (Within.finish h).2.elim hz1 hzi
      refine ⟨g, hg, ?_, ?_, ?_, by rw [hgw]; exact hi⟩
      · intro u hu
        rw [fixed u (hUD u hu) (by rw [hU u hu]; decide) (by rw [hU u hu]; exact hi0.symm)]
        exact hU u hu
      · rw [fixed y hyD (by rw [hy]; decide) (by rw [hy]; exact hi2.symm)]
        exact hy
      · intro z hz
        exact (hkeep z (hVD z (Finset.mem_erase.mp hz).2) (hsolo z hz)).trans
          (hV z (Finset.mem_erase.mp hz).2)
    · have hno (z : Fin G.n) (hz : z ∈ D) : f z ≠ i := fun e => hex ⟨z, hz, e⟩
      let g : Fin G.n → Fin 6 := fun z => if z = w then i else f z
      refine ⟨g, ?_, ?_, ?_, ?_, by simpa [g] using hi⟩
      · intro a ha b hb hab
        by_cases e : a = w
        · have e' : b ≠ w := fun h =>
            hf a ha b hb hab (congrArg f (e.trans h.symm))
          simpa [g, e, e'] using (hno b hb).symm
        · by_cases e' : b = w
          · simpa [g, e, e'] using hno a ha
          · simpa [g, e, e'] using hf a ha b hb hab
      · intro u hu
        have e : u ≠ w := fun h =>
          (by decide : (0 : Fin 6) ≠ 1)
            ((hU u hu).symm.trans ((congrArg f h).trans hw1))
        simpa [g, e] using hU u hu
      · have e : y ≠ w := fun h =>
          (by decide : (2 : Fin 6) ≠ 1) (hy.symm.trans ((congrArg f h).trans hw1))
        simpa [g, e] using hy
      · intro z hz
        obtain ⟨hne, hzV⟩ := Finset.mem_erase.mp hz
        simpa [g, hne] using hV z hzV
  by_cases hall : ∀ i ∈ S, link f 1 i p q
  · let tri (i j : Fin 6) (w : Fin G.n) :=
      w ∈ D ∧ (f w = 1 ∨ f w = i ∨ f w = j)
    let touch (i j : Fin 6) := Within G.graph (tri i j) x p
    have touchSym (i j : Fin 6) (h : touch i j) : touch j i := by
      change Within G.graph (tri j i) x p
      refine Within.mono ?_ (show Within G.graph (tri i j) x p from h)
      intro w hw
      refine ⟨hw.1, ?_⟩
      rcases hw.2 with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)
    have toMark (i j : Fin 6) (hi : i ∈ S) (h : touch i j) : mark i j := by
      have hpq' : Within G.graph (tri i j) p q := by
        refine Within.mono ?_ (hall i hi)
        intro w hw
        exact ⟨hw.1, hw.2.elim Or.inl (fun e => Or.inr (Or.inl e))⟩
      have fromP (a : Fin G.n) (ha : a ∈ V) : Within G.graph (tri i j) p a := by
        rcases vertices a ha with e | e | e
        · rw [e]
          exact Within.refl ⟨hVD p hp, Or.inl (hV p hp)⟩
        · rw [e]
          exact hpq'
        · rw [e]
          exact Within.reverse (show Within G.graph (tri i j) x p from h)
      intro a ha b hb
      exact Within.trans (Within.reverse (fromP a ha)) (fromP b hb)
    have excludes (i j k : Fin 6) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
        (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : touch i j) : ¬ touch i k := by
      intro h'
      exact hattach i hi j hj k hk hij hik hjk
        ⟨p, hp, q, hq, hpq, hall i hi⟩ (toMark i j hi h) (toMark i k hi h')
    have h3 : (3 : Fin 6) ∈ S := by simp [S]
    have h4 : (4 : Fin 6) ∈ S := by simp [S]
    have h5 : (5 : Fin 6) ∈ S := by simp [S]
    have h34 : (3 : Fin 6) ≠ 4 := by decide
    have h35 : (3 : Fin 6) ≠ 5 := by decide
    have h45 : (4 : Fin 6) ≠ 5 := by decide
    have choice : ∃ i ∈ S, ∀ j ∈ S, j ≠ i → ¬ touch i j := by
      by_cases ht34 : touch 3 4
      · have hn35 := excludes 3 4 5 h3 h4 h5 h34 h35 h45 ht34
        have hn45 := excludes 4 3 5 h4 h3 h5 h34.symm h45 h35 (touchSym 3 4 ht34)
        refine ⟨5, h5, ?_⟩
        intro j hj hne ht
        rcases spares j hj with e | e | e
        · rw [e] at ht
          exact hn35 (touchSym 5 3 ht)
        · rw [e] at ht
          exact hn45 (touchSym 5 4 ht)
        · exact hne e
      · by_cases ht35 : touch 3 5
        · have hn54 := excludes 5 3 4 h5 h3 h4 h35.symm h45.symm h34
            (touchSym 3 5 ht35)
          refine ⟨4, h4, ?_⟩
          intro j hj hne ht
          rcases spares j hj with e | e | e
          · rw [e] at ht
            exact ht34 (touchSym 4 3 ht)
          · exact hne e
          · rw [e] at ht
            exact hn54 (touchSym 4 5 ht)
        · refine ⟨3, h3, ?_⟩
          intro j hj hne ht
          rcases spares j hj with e | e | e
          · exact hne e
          · rw [e] at ht
            exact ht34 ht
          · rw [e] at ht
            exact ht35 ht
    obtain ⟨i, hi, hchosen⟩ := choice
    obtain ⟨hi0, hi1, hi2⟩ := base i hi
    let σ : Equiv (Fin 6) (Fin 6) := Equiv.swap i 3
    have hfix (a : Fin 6) (hai : a ≠ i) (ha3 : a ≠ 3) : σ a = a :=
      Equiv.swap_apply_of_ne_of_ne hai ha3
    have hσ0 := hfix 0 hi0.symm (by decide)
    have hσ1 := hfix 1 hi1.symm (by decide)
    have hσ2 := hfix 2 hi2.symm (by decide)
    have hσi : σ i = 3 := by simp [σ]
    have spare_of_ne (a : Fin 6) : a ≠ 0 → a ≠ 1 → a ≠ 2 → a ∈ S := by
      change a ≠ 0 → a ≠ 1 → a ≠ 2 → a ∈ ({3,4,5} : Finset (Fin 6))
      fin_cases a <;> decide
    right
    refine ⟨σ, hσ0, hσ1, hσ2, ?_, ?_⟩
    · change Within G.graph (fun w => w ∈ D ∧ (σ (f w) = 1 ∨ σ (f w) = 3)) p q
      refine Within.mono ?_ (hall i hi)
      intro w hw
      refine ⟨hw.1, ?_⟩
      rcases hw.2 with e | e
      · exact Or.inl ((congrArg σ e).trans hσ1)
      · exact Or.inr ((congrArg σ e).trans hσi)
    · intro j hj ht
      have hj' : j = 4 ∨ j = 5 := by simpa using hj
      have hjbase : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 := by
        rcases hj' with e | e <;> rw [e] <;> decide
      let k := σ.symm j
      have hk : σ k = j := σ.apply_symm_apply j
      have hki : k ≠ i := fun e => hjbase.2.2.2 (hk.symm.trans ((congrArg σ e).trans hσi))
      have hkS : k ∈ S := spare_of_ne k
        (fun e => hjbase.1 (hk.symm.trans ((congrArg σ e).trans hσ0)))
        (fun e => hjbase.2.1 (hk.symm.trans ((congrArg σ e).trans hσ1)))
        (fun e => hjbase.2.2.1 (hk.symm.trans ((congrArg σ e).trans hσ2)))
      apply hchosen k hkS hki
      change Within G.graph (tri i k) x p
      change Within G.graph
        (fun w => w ∈ D ∧ (σ (f w) = 1 ∨ σ (f w) = 3 ∨ σ (f w) = j)) x p at ht
      refine Within.mono ?_ ht
      intro w hw
      refine ⟨hw.1, ?_⟩
      rcases hw.2 with e | e | e
      · exact Or.inl (σ.injective (e.trans hσ1.symm))
      · exact Or.inr (Or.inl (σ.injective (e.trans hσi.symm)))
      · exact Or.inr (Or.inr (σ.injective (e.trans hk.symm)))
  · have hex : ∃ i ∈ S, ¬ link f 1 i p q := by
      by_contra h
      apply hall
      intro i hi
      by_contra hnot
      exact h ⟨i, hi, hnot⟩
    obtain ⟨i, hi, hnot⟩ := hex
    left
    by_cases hpx : link f 1 i p x
    · have hqp : ¬ link f 1 i q p := fun h => hnot (Within.reverse h)
      have hqx : ¬ link f 1 i q x := fun h => hnot (Within.trans hpx (Within.reverse h))
      refine ⟨q, by simp, isolate i hi q hq ?_⟩
      intro z hz
      obtain ⟨hne, hzV⟩ := Finset.mem_erase.mp hz
      rcases vertices z hzV with e | e | e
      · rw [e]
        exact hqp
      · exact (hne e).elim
      · rw [e]
        exact hqx
    · refine ⟨p, by simp, isolate i hi p hp ?_⟩
      intro z hz
      obtain ⟨hne, hzV⟩ := Finset.mem_erase.mp hz
      rcases vertices z hzV with e | e | e
      · exact (hne e).elim
      · rw [e]
        exact hnot
      · rw [e]
        exact hpx

end PaperFour.UniqueNeighbourFixedSpareNormalization

#print axioms PaperFour.UniqueNeighbourFixedSpareNormalization.unique_neighbour_fixed_spare_normalization
