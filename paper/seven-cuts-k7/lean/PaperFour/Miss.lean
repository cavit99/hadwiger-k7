import PaperFour.TwoBoundary
import Paper2.ExtMader.ComponentColouring

namespace PaperFour.Miss
open C21 C21.Graph Finset
open scoped Classical
theorem force_complete_pair : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v p : Fin G.n),
    G.Critical → G.graph.Adj u v → u ∉ T → v ∉ T → p ∈ T →
    ¬ G.graph.Adj u p → G.graph.Adj v p →
    (∀ z, G.graph.Adj u z → z = v ∨ z ∈ T) →
    (∀ z, G.graph.Adj v z → z = u ∨ z ∈ T) →
    (∀ z ∈ T, z ≠ p → G.graph.Adj u z) →
    (T \ G.neighbours v).card ≤ 1 → False := by
  intro G T u v p hcrit huv huT hvT hp hup hvp huN hvN hTu hmiss
  have hpaper : Paper2.MinorMinimalNonSixColourable G.graph :=
    (critical_iff_paper2 G).mp hcrit
  have hv_ne_p : v ≠ p := fun h => hvT (h.symm ▸ hp)
  have hu_ne_p : u ≠ p := fun h => huT (h.symm ▸ hp)
  have hv_not_miss : v ∉ T \ G.neighbours v := fun h => hvT (Finset.mem_sdiff.mp h).1
  have hu_not_miss : u ∉ T \ G.neighbours v := fun h => huT (Finset.mem_sdiff.mp h).1
  let label : Fin G.n → Fin G.n := fun z =>
    if z = p then v else if z ∈ T \ G.neighbours v then u else z
  have label_self : ∀ z, z ≠ p → z ∉ T \ G.neighbours v → label z = z := by
    intro z hzp hzm
    dsimp only [label]
    exact (ite_eq_right hzp).trans (ite_eq_right hzm)
  have label_miss : ∀ z, z ≠ p → z ∈ T \ G.neighbours v → label z = u := by
    intro z hzp hzm
    dsimp only [label]
    exact (ite_eq_right hzp).trans (ite_eq_left hzm)
  have label_v : label v = v := label_self v hv_ne_p hv_not_miss
  have label_u : label u = u := label_self u hu_ne_p hu_not_miss
  have label_p : label p = v := by
    dsimp only [label]
    exact ite_eq_left rfl
  have hunique : ∀ x ∈ T \ G.neighbours v, ∀ y ∈ T \ G.neighbours v, x = y := by
    intro x hx y hy
    apply Finset.card_le_one.mp hmiss
    · exact hx
    · exact hy
  have hc : (SimpleGraph.induce ({v, p} : Set (Fin G.n)) G.graph).Connected := by
    refine @SimpleGraph.Connected.mk _ _ ?_ ?_
    · intro a b
      have ha : a.1 = v ∨ a.1 = p := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using a.2
      have hb : b.1 = v ∨ b.1 = p := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using b.2
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have hab : a = b := Subtype.ext (ha.trans hb.symm)
        rw [hab]
      · have h_adj : (SimpleGraph.induce ({v, p} : Set (Fin G.n)) G.graph).Adj a b := by
          rw [SimpleGraph.induce_adj, ha, hb]
          exact hvp
        exact h_adj.reachable
      · have h_adj : (SimpleGraph.induce ({v, p} : Set (Fin G.n)) G.graph).Adj a b := by
          rw [SimpleGraph.induce_adj, ha, hb]
          exact hvp.symm
        exact h_adj.reachable
      · have hab : a = b := Subtype.ext (ha.trans hb.symm)
        rw [hab]
    · exact ⟨⟨v, by simp⟩⟩
  have hlabel : ∀ x ∈ ({v, p} : Set (Fin G.n)), label x = label v := by
    intro x hx
    have hx' : x = v ∨ x = p := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
    rcases hx' with hx' | hx'
    · exact congrArg label hx'
    · exact (congrArg label hx').trans (label_p.trans label_v.symm)
  have hY : ∀ a ∈ Set.univ ∩ ({u, v} : Set (Fin G.n))ᶜ,
      ∀ b ∈ Set.univ ∩ ({u, v} : Set (Fin G.n))ᶜ,
        G.graph.Adj a b → label a ≠ label b := by
    intro a ha b hb hab hlab
    have ha' : a ≠ u ∧ a ≠ v := by
      simpa [Set.mem_inter_iff, Set.mem_univ, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] using ha
    have hb' : b ≠ u ∧ b ≠ v := by
      simpa [Set.mem_inter_iff, Set.mem_univ, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] using hb
    by_cases hap : a = p <;> by_cases hbp : b = p
    · exact hab.ne (hap.trans hbp.symm)
    · have hla : label a = v := (congrArg label hap).trans label_p
      rw [hla] at hlab
      by_cases hbm : b ∈ T \ G.neighbours v
      · rw [label_miss b hbp hbm] at hlab
        exact huv.ne hlab.symm
      · rw [label_self b hbp hbm] at hlab
        exact hb'.2 hlab.symm
    · have hlb : label b = v := (congrArg label hbp).trans label_p
      rw [hlb] at hlab
      by_cases ham : a ∈ T \ G.neighbours v
      · rw [label_miss a hap ham] at hlab
        exact huv.ne hlab
      · rw [label_self a hap ham] at hlab
        exact ha'.2 hlab
    · by_cases ham : a ∈ T \ G.neighbours v <;> by_cases hbm : b ∈ T \ G.neighbours v
      · exact hab.ne (hunique a ham b hbm)
      · rw [label_miss a hap ham, label_self b hbp hbm] at hlab
        exact hb'.1 hlab.symm
      · rw [label_self a hap ham, label_miss b hbp hbm] at hlab
        exact ha'.1 hlab
      · rw [label_self a hap ham, label_self b hbp hbm] at hlab
        exact hab.ne hlab
  obtain ⟨f, -, hfAgree, hfSep, hfYcol⟩ :=
    Paper2.ExtMader.sixColourable_after_label_contractions
      (G := G.graph) hpaper (X := Set.univ) (Y := ({u, v} : Set (Fin G.n))ᶜ)
      label (a := v) (b := p) (C := ({v, p} : Set (Fin G.n)))
      (Set.subset_univ _) hc
      (by simp : v ∈ ({v, p} : Set (Fin G.n)))
      (by simp : p ∈ ({v, p} : Set (Fin G.n)))
      hv_ne_p hlabel hY
  have hf_vp : f v = f p :=
    hfAgree v (by simp) p (by simp) hvp (label_v.trans label_p.symm)
  have hf_uv : f u ≠ f v :=
    hfSep u v huv (by
      intro h
      rw [label_u, label_v] at h
      exact huv.ne h)
  have f_ne_u_side : ∀ y, G.graph.Adj u y → y ≠ v → f v ≠ f y := by
    intro y huy hyv
    have hyT : y ∈ T := by
      rcases huN y huy with h | h
      · exact absurd h hyv
      · exact h
    have hy_ne_p : y ≠ p := by
      intro hyp
      exact hup (hyp ▸ huy)
    by_cases hym : y ∈ G.neighbours v
    · have hvy : G.graph.Adj v y := (G.mem_neighbours v y).mp hym
      have hy_not : y ∉ T \ G.neighbours v := fun h => (Finset.mem_sdiff.mp h).2 hym
      have hly : label y = y := label_self y hy_ne_p hy_not
      exact hfSep v y hvy (by
        intro h
        rw [label_v, hly] at h
        exact hyv h.symm)
    · have hymem : y ∈ T \ G.neighbours v := Finset.mem_sdiff.mpr ⟨hyT, hym⟩
      have hly : label y = u := label_miss y hy_ne_p hymem
      have heq : f u = f y :=
        hfAgree u (by simp) y (by simp) huy (label_u.trans hly.symm)
      rw [← heq]
      exact hf_uv.symm
  have f_ne_v_side : ∀ y, G.graph.Adj v y → y ≠ u → f u ≠ f y := by
    intro y hvy hyu
    have hyT : y ∈ T := by
      rcases hvN y hvy with h | h
      · exact absurd h hyu
      · exact h
    by_cases hyp : y = p
    · rw [hyp, ← hf_vp]
      exact hf_uv
    · have huy : G.graph.Adj u y := hTu y hyT hyp
      have hy_not : y ∉ T \ G.neighbours v :=
        fun h => (Finset.mem_sdiff.mp h).2 ((G.mem_neighbours v y).mpr hvy)
      have hly : label y = y := label_self y hyp hy_not
      exact hfSep u y huy (by
        intro h
        rw [label_u, hly] at h
        exact hyu h.symm)
  let g : Fin G.n → Fin 6 := fun z => if z = u then f v else if z = v then f u else f z
  have g_u : g u = f v := by
    dsimp only [g]
    exact ite_eq_left rfl
  have g_v : g v = f u := by
    dsimp only [g]
    exact (ite_eq_right huv.ne.symm).trans (ite_eq_left rfl)
  have g_out : ∀ z, z ≠ u → z ≠ v → g z = f z := by
    intro z hzu hzv
    dsimp only [g]
    exact (ite_eq_right hzu).trans (ite_eq_right hzv)
  have hcol : G.graph.Coloring (Fin 6) := by
    refine ⟨g, ?_⟩
    intro x y hxy
    by_cases hxu : x = u
    · by_cases hyv : y = v
      · rw [hxu, hyv, g_u, g_v]
        exact hf_uv.symm
      · have hyu : y ≠ u := by
          intro h
          exact (hxu ▸ hxy).ne h.symm
        rw [hxu, g_u, g_out y hyu hyv]
        exact f_ne_u_side y (hxu ▸ hxy) hyv
    · by_cases hxv : x = v
      · by_cases hyu : y = u
        · rw [hxv, hyu, g_v, g_u]
          exact hf_uv
        · have hyv : y ≠ v := by
            intro h
            exact (hxv ▸ hxy).ne h.symm
          rw [hxv, g_v, g_out y hyu hyv]
          exact f_ne_v_side y (hxv ▸ hxy) hyu
      · by_cases hyu : y = u
        · rw [hyu, g_u, g_out x hxu hxv]
          exact (f_ne_u_side x (hyu ▸ hxy.symm) hxv).symm
        · by_cases hyv : y = v
          · rw [hyv, g_v, g_out x hxu hxv]
            exact (f_ne_v_side x (hyv ▸ hxy.symm) hxu).symm
          · have hxY : x ∈ ({u, v} : Set (Fin G.n))ᶜ := by
              intro h
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
              rcases h with h | h
              · exact hxu h
              · exact hxv h
            have hyY : y ∈ ({u, v} : Set (Fin G.n))ᶜ := by
              intro h
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
              rcases h with h | h
              · exact hyu h
              · exact hyv h
            rw [g_out x hxu hxv, g_out y hyu hyv]
            exact hfYcol x hxY y hyY hxy
  exact hpaper.1 ⟨hcol⟩

end PaperFour.Miss

#print axioms PaperFour.Miss.force_complete_pair
