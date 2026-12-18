import PaperFour.SwitchOne

namespace PaperFour.TwoPairSeeingBothReversalObstruction
open C21 C21.Graph Finset
open scoped Classical
private theorem select_joined_spares (P : Fin 6 → Prop) :
    let J := ({3,4,5} : Finset (Fin 6))
    2 ≤ (J.filter (fun i => ¬ P i)).card ∨
      ∃ i j k : Fin 6, i ∈ J ∧ j ∈ J ∧ k ∈ J ∧ [i,j,k].Nodup ∧
        P i ∧ P j ∧ ∃ e : Fin 6 ≃ Fin 6,
          e 0 = 0 ∧ e 1 = 1 ∧ e 2 = 2 ∧ e i = 4 ∧ e j = 5 ∧ e k = 3 := by
  classical
  intro J
  have failPair (i j : Fin 6) (hc : ({i,j} : Finset (Fin 6)).card = 2)
      (hi : i ∈ J) (hj : j ∈ J) (hni : ¬ P i) (hnj : ¬ P j) :
      2 ≤ (J.filter (fun a => ¬ P a)).card := by
    rw [← hc]
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · rw [ha]
      exact Finset.mem_filter.mpr ⟨hi, hni⟩
    · rw [ha]
      exact Finset.mem_filter.mpr ⟨hj, hnj⟩
  have h3J : (3 : Fin 6) ∈ J := by decide
  have h4J : (4 : Fin 6) ∈ J := by decide
  have h5J : (5 : Fin 6) ∈ J := by decide
  by_cases h3 : P 3 <;> by_cases h4 : P 4 <;> by_cases h5 : P 5
  all_goals
    first
    | exact Or.inr ⟨3, 4, 5, h3J, h4J, h5J, by decide, h3, h4,
        (Equiv.swap (3 : Fin 6) 4).trans (Equiv.swap 3 5),
        by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact Or.inr ⟨3, 5, 4, h3J, h5J, h4J, by decide, h3, h5,
        Equiv.swap 3 4, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact Or.inr ⟨4, 5, 3, h4J, h5J, h3J, by decide, h4, h5,
        Equiv.refl _, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact Or.inl (failPair 3 4 (by decide) h3J h4J h3 h4)
    | exact Or.inl (failPair 3 5 (by decide) h3J h5J h3 h5)
    | exact Or.inl (failPair 4 5 (by decide) h4J h5J h4 h5)

private theorem switch_split_two_ends
    (G : Graph) (D : Finset (Fin G.n)) (c : Fin G.n → Fin 6) (z t : Fin G.n)
    (hz : z ∈ D) (ht : t ∈ D)
    (hc : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → c x ≠ c y)
    (hcz : c z = 2) (hct : c t = 2)
    (hsplit : ¬ Within G.graph (fun w => w ∈ D ∧ (c w = 2 ∨ c w = 3)) z t) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      g z = 2 ∧ g t = 3 ∧
      (∀ w ∈ D, c w ≠ 2 → c w ≠ 3 → g w = c w) ∧
      ∀ w ∈ D, c w = g w ∨ c w = Equiv.swap (2 : Fin 6) 3 (g w) := by
  classical
  by_cases hex : ∃ v ∈ D, c v = 3
  · obtain ⟨v, hv, hcv⟩ := hex
    have htv : c t ≠ c v := by
      rw [hct, hcv]
      decide
    obtain ⟨g, hg, hon, hoff⟩ :=
      PaperFour.SwitchOne.switch_one G D c t v ht hv htv hc
    rw [hct, hcv] at hon hoff
    refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
    · exact (hoff z hz (fun path => hsplit path.reverse)).trans hcz
    · have htt : Within G.graph (fun w => w ∈ D ∧ (c w = 2 ∨ c w = 3)) t t :=
        .refl ⟨ht, Or.inl hct⟩
      rw [hon t ht htt, hct, Equiv.swap_apply_left]
    · intro w hw hw2 hw3
      apply hoff w hw
      intro path
      exact path.finish.2.elim hw2 hw3
    · intro w hw
      by_cases path : Within G.graph (fun a => a ∈ D ∧ (c a = 2 ∨ c a = 3)) t w
      · right
        rw [hon w hw path]
        rcases path.finish.2 with hw2 | hw3
        · rw [hw2, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · rw [hw3, Equiv.swap_apply_right, Equiv.swap_apply_left]
      · exact Or.inl (hoff w hw path).symm
  · have hn3 : ∀ w ∈ D, c w ≠ 3 := fun w hw h => hex ⟨w, hw, h⟩
    have hzt : z ≠ t := by
      intro he
      apply hsplit
      rw [← he]
      exact .refl ⟨hz, Or.inl hcz⟩
    let g : Fin G.n → Fin 6 := fun w => if w = t then 3 else c w
    have gt : g t = 3 := by simp [g]
    have goff (w : Fin G.n) (hw : w ≠ t) : g w = c w := by simp [g, hw]
    refine ⟨g, ?_, (goff z hzt).trans hcz, gt, ?_, ?_⟩
    · intro x hx y hy hadj
      by_cases hxt : x = t
      · by_cases hyt : y = t
        · rw [hxt, hyt] at hadj
          exact (hc t ht t ht hadj rfl).elim
        · rw [hxt, gt, goff y hyt]
          exact Ne.symm (hn3 y hy)
      · by_cases hyt : y = t
        · rw [hyt, gt, goff x hxt]
          exact hn3 x hx
        · rw [goff x hxt, goff y hyt]
          exact hc x hx y hy hadj
    · intro w hw hw2 _
      apply goff
      intro hwt
      apply hw2
      rw [hwt]
      exact hct
    · intro w hw
      by_cases hwt : w = t
      · right
        rw [hwt, gt, hct, Equiv.swap_apply_right]
      · exact Or.inl (goff w hwt).symm

theorem two_pair_seeing_both_reversal_obstruction : ∀ (G : Graph) (A T U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let J := ({3,4,5} : Finset (Fin 6)); let proper := fun (g : Fin G.n → Fin 6) => ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y; let link := fun (g : Fin G.n → Fin 6) (i j : Fin 6) (x y : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (g w = i ∨ g w = j)) x y; [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 2 → (G.graph.Adj p z ∨ G.graph.Adj q z) → (G.graph.Adj p t ∨ G.graph.Adj q t) → (∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, [i,j,k].Nodup → link f 1 i p q → link f 1 j p q → ¬ link f 2 k z t) → 2 ≤ (J.filter (fun i => ¬ link f 1 i p q)).card ∨ ∃ g h, proper g ∧ proper h ∧ (∀ u ∈ U, g u = 0) ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3 ∧ link g 1 4 p q ∧ link g 1 5 p q ∧ h z = 2 ∧ h t = 2 ∧ (∀ w ∈ D, h w = g w ∨ h w = Equiv.swap (2 : Fin 6) 3 (g w)) := by
  classical
  intro G A T U p q z t f D J proper link _ hT _ hf hU hp hq hz ht _ _ hexcl
  rcases select_joined_spares (fun i => link f 1 i p q) with
    hbad | ⟨i, j, k, hi, hj, hk, hijk, hpi, hpj, e, he0, he1, he2, hei, hej, hek⟩
  · exact Or.inl hbad
  have hD (w : Fin G.n) (hw : w ∈ ({p,q,z,t} : Finset (Fin G.n))) : w ∈ D := by
    apply Finset.mem_union.mpr
    right
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr hw)
  let c : Fin G.n → Fin 6 := fun w => e (f w)
  have hc : proper c := by
    intro x hx y hy hadj hxy
    exact hf x hx y hy hadj (e.injective hxy)
  have hcp : c p = 1 := by change e (f p) = 1; rw [hp, he1]
  have hcq : c q = 1 := by change e (f q) = 1; rw [hq, he1]
  have hcz : c z = 2 := by change e (f z) = 2; rw [hz, he2]
  have hct : c t = 2 := by change e (f t) = 2; rw [ht, he2]
  have forward (a b : Fin 6) (hab : e a = b) (path : link f 1 a p q) :
      link c 1 b p q := by
    refine Within.mono ?_ path
    intro w hw
    refine ⟨hw.1, ?_⟩
    rcases hw.2 with hw1 | hwa
    · exact Or.inl ((congrArg e hw1).trans he1)
    · exact Or.inr ((congrArg e hwa).trans hab)
  have hsplit : ¬ link c 2 3 z t := by
    intro path
    apply hexcl i hi j hj k hk hijk hpi hpj
    refine Within.mono ?_ path
    intro w hw
    refine ⟨hw.1, ?_⟩
    rcases hw.2 with hw2 | hw3
    · exact Or.inl (e.injective (hw2.trans he2.symm))
    · exact Or.inr (e.injective (hw3.trans hek.symm))
  obtain ⟨g, hg, hgz, hgt, hkeep, hreverse⟩ :=
    switch_split_two_ends G D c z t (hD z (by simp)) (hD t (by simp)) hc hcz hct hsplit
  have keep (w : Fin G.n) (hw : w ∈ D) (a : Fin 6) (ha : c w = a)
      (ha2 : a ≠ 2) (ha3 : a ≠ 3) : g w = a :=
    (hkeep w hw (fun h => ha2 (ha.symm.trans h)) (fun h => ha3 (ha.symm.trans h))).trans ha
  have kept_link (a : Fin 6) (ha2 : a ≠ 2) (ha3 : a ≠ 3) (path : link c 1 a p q) :
      link g 1 a p q := by
    refine Within.mono ?_ path
    intro w hw
    refine ⟨hw.1, ?_⟩
    rcases hw.2 with hw1 | hwa
    · exact Or.inl (keep w hw.1 1 hw1 (by decide) (by decide))
    · exact Or.inr (keep w hw.1 a hwa ha2 ha3)
  refine Or.inr ⟨g, c, hg, hc, ?_, ?_, ?_, hgz, hgt, ?_, ?_, hcz, hct, hreverse⟩
  · intro u hu
    have huD : u ∈ D := by
      apply Finset.mem_union.mpr
      right
      rw [hT]
      exact Finset.mem_union.mpr (Or.inl hu)
    exact keep u huD 0 ((congrArg e (hU u hu)).trans he0) (by decide) (by decide)
  · exact keep p (hD p (by simp)) 1 hcp (by decide) (by decide)
  · exact keep q (hD q (by simp)) 1 hcq (by decide) (by decide)
  · exact kept_link 4 (by decide) (by decide) (forward i 4 hei hpi)
  · exact kept_link 5 (by decide) (by decide) (forward j 5 hej hpj)

end PaperFour.TwoPairSeeingBothReversalObstruction

#print axioms PaperFour.TwoPairSeeingBothReversalObstruction.two_pair_seeing_both_reversal_obstruction
