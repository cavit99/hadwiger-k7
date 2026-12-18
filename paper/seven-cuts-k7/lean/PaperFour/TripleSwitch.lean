import PaperFour

namespace PaperFour.TripleSwitch
open C21 C21.Graph Finset
open scoped Classical
theorem exists_isolated_member
    (G : Graph) (q : ℕ) (c : G.graph.Coloring (Fin q)) (i j : Fin q)
    (T : Finset (Fin G.n))
    (hT : ∀ t ∈ T, c t = i) (hcard : T.card = 3)
    (hsep : ¬ ∀ x ∈ T, ∀ y ∈ T,
      Within G.graph (fun v => c v = i ∨ c v = j) x y) :
    ∃ z ∈ T, ∀ t ∈ T,
      Within G.graph (fun v => c v = i ∨ c v = j) z t → t = z := by
  classical
  let B : Fin G.n → Prop := fun v => c v = i ∨ c v = j
  push_neg at hsep
  obtain ⟨x, hx, y, hy, hxy⟩ := hsep
  have hBx : B x := Or.inl (hT x hx)
  have hxney : x ≠ y := by
    intro h
    apply hxy
    subst h
    exact Within.refl hBx
  have hpair : ({x, y} : Finset (Fin G.n)) ⊆ T := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  have hne2 : ({x, y} : Finset (Fin G.n)) ≠ T := by
    intro heq
    apply_fun Finset.card at heq
    rw [Finset.card_pair hxney, hcard] at heq
    omega
  have hss : ({x, y} : Finset (Fin G.n)) ⊂ T := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨hpair, hne2⟩
  obtain ⟨w, hw, hwn⟩ := Finset.exists_of_ssubset hss
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  have hx_not : x ∉ ({y, w} : Finset (Fin G.n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxney, Ne.symm hwn.1⟩
  have hy_not : y ∉ ({w} : Finset (Fin G.n)) := by
    simpa [Finset.mem_singleton] using Ne.symm hwn.2
  have hTeq : T = ({x, y, w} : Finset (Fin G.n)) := by
    have hsub : ({x, y, w} : Finset (Fin G.n)) ⊆ T := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hw
    have hc : ({x, y, w} : Finset (Fin G.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard])).symm
  by_cases h : ∃ s ∈ T, s ≠ x ∧ Within G.graph B x s
  · obtain ⟨s, hs, hsne, hxs⟩ := h
    refine ⟨y, hy, ?_⟩
    intro t ht hyt
    by_contra htne
    have hsy : s ≠ y := by
      intro hsy
      apply hxy
      subst hsy
      exact hxs
    have htx : t ≠ x := by
      intro htx
      apply hxy
      subst htx
      exact Within.reverse hyt
    have hst : s = t := by
      have hs' : s ∈ ({x, y, w} : Finset (Fin G.n)) := by
        rw [hTeq] at hs
        exact hs
      have ht' : t ∈ ({x, y, w} : Finset (Fin G.n)) := by
        rw [hTeq] at ht
        exact ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs' ht'
      rcases hs' with rfl | rfl | rfl
      · exact absurd rfl hsne
      · exact absurd rfl hsy
      · rcases ht' with rfl | rfl | rfl
        · exact absurd rfl htx
        · exact absurd rfl htne
        · rfl
    subst hst
    exact hxy (Within.trans hxs (Within.reverse hyt))
  · refine ⟨x, hx, ?_⟩
    intro t ht hxt
    by_contra htne
    exact h ⟨t, ht, htne, hxt⟩
theorem bichromaticComponent_swapClosed
    (G : Graph) (q : ℕ) (c : G.graph.Coloring (Fin q)) (i j : Fin q)
    (z : Fin G.n) :
    ∀ ⦃x y : Fin G.n⦄,
      Within G.graph (fun v => c v = i ∨ c v = j) z x →
      ¬ Within G.graph (fun v => c v = i ∨ c v = j) z y →
      G.graph.Adj x y →
      c x ∈ ({i, j} : Set (Fin q)) →
      c y ∉ ({i, j} : Set (Fin q)) := by
  intro x y hx hy hxy _
  intro hmem
  exact hy (Within.step hx hxy hmem)
theorem isolate_one : ∀ (G : Graph) (q : ℕ) (c : G.graph.Coloring (Fin q)) (i j : Fin q)
    (T : Finset (Fin G.n)), i ≠ j → T.card = 3 → (∀ t ∈ T, c t = i) →
    (¬ ∀ x ∈ T, ∀ y ∈ T, Within G.graph (fun v => c v = i ∨ c v = j) x y) →
    ∃ (d : G.graph.Coloring (Fin q)) (z : Fin G.n), z ∈ T ∧ d z = j ∧
      (∀ x ∈ T, x ≠ z → d x = i) ∧ (∀ x, c x ≠ i → c x ≠ j → d x = c x) := by
  intro G q c i j T hij hcard hT hsep
  obtain ⟨z, hzT, honly⟩ := exists_isolated_member G q c i j T hT hcard hsep
  let U : Set (Fin G.n) := {x | Within G.graph (fun v => c v = i ∨ c v = j) z x}
  have hU := bichromaticComponent_swapClosed G q c i j z
  refine ⟨Paper2.ExtMader.swapOn c i j U hU, z, hzT, ?_, ?_, ?_⟩
  · have hzU : z ∈ U := by
      change Within G.graph (fun v => c v = i ∨ c v = j) z z
      exact Within.refl (Or.inl (hT z hzT))
    rw [Paper2.ExtMader.swapOn_of_mem c i j (U := U) hU hzU, hT z hzT]
    by_cases h : i = j
    · exact absurd h hij
    · exact Equiv.swap_apply_left i j
  · intro x hxT hxz
    have hxU : x ∉ U := by
      intro hx
      exact hxz (honly x hxT (hx : Within G.graph (fun v => c v = i ∨ c v = j) z x))
    rw [Paper2.ExtMader.swapOn_of_notMem c i j (U := U) hU hxU, hT x hxT]
  · intro x hi hj
    have hxU : x ∉ U := by
      intro hx
      rcases Within.finish (hx : Within G.graph (fun v => c v = i ∨ c v = j) z x) with hxi | hxj
      · exact hi hxi
      · exact hj hxj
    exact Paper2.ExtMader.swapOn_of_notMem c i j (U := U) hU hxU

end PaperFour.TripleSwitch

#print axioms PaperFour.TripleSwitch.isolate_one
