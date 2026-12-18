import PaperFour.DoubleClass

namespace PaperFour.TwoFresh
open C21 C21.Graph Finset
open scoped Classical
theorem induce_star_connected {V : Type*} (G : SimpleGraph V) (c : V) (S : Set V)
    (hS : ∀ s ∈ S, G.Adj c s) :
    (SimpleGraph.induce (Set.insert c S) G).Connected where
  preconnected := by
    let H := SimpleGraph.induce (Set.insert c S) G
    let r : ↥(Set.insert c S) := ⟨c,Set.mem_insert c S⟩
    have reach : ∀ x : ↥(Set.insert c S), H.Reachable r x := by
      intro x
      rcases Set.mem_insert_iff.mp x.property with h | h
      · have he : x = r := Subtype.ext h
        exact he.symm ▸ SimpleGraph.Reachable.refl r
      · exact SimpleGraph.Adj.reachable (show H.Adj r x from hS x.val h)
    exact fun x y => (reach x).symm.trans (reach y)
  nonempty := ⟨⟨c, Set.mem_insert c S⟩⟩
theorem two_spare_classes
    (G : Graph) (T U P : Finset (Fin G.n)) (u v : Fin G.n)
    (hcrit : G.Critical) (huv : u ≠ v) (huT : u ∉ T) (hvT : v ∉ T)
    (hUT : U ⊆ T) (hPT : P ⊆ T) (hUP : Disjoint U P)
    (hUc : U.card = 3) (hPc : P.card = 2)
    (hUi : G.graph.IsIndepSet (↑U : Set (Fin G.n)))
    (hPi : G.graph.IsIndepSet (↑P : Set (Fin G.n)))
    (hadj : ∀ t ∈ T, G.graph.Adj u t ∧ G.graph.Adj v t) :
    ∃ (f : Fin G.n → Fin 6) (i j : Fin 6),
      i ≠ j ∧
      (∀ x ∉ ({u} : Set (Fin G.n)) ∪ ({v} : Set (Fin G.n)),
        ∀ y ∉ ({u} : Set (Fin G.n)) ∪ ({v} : Set (Fin G.n)),
          G.graph.Adj x y → f x ≠ f y) ∧
      ∀ t ∈ (↑T : Set (Fin G.n)),
        (f t = i ↔ t ∈ (↑U : Set (Fin G.n))) ∧
          (f t = j ↔ t ∈ (↑P : Set (Fin G.n))) := by
  refine PaperFour.DoubleClass.two_exact_classes G ({u} : Set (Fin G.n)) ({v} : Set (Fin G.n))
      (↑T : Set (Fin G.n)) (↑U : Set (Fin G.n)) (↑P : Set (Fin G.n)) hcrit
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hUi hPi ?_ ?_
  · exact Set.singleton_nonempty u
  · exact Set.singleton_nonempty v
  · exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by rw [hUc]; decide))
  · exact Finset.coe_nonempty.mpr (Finset.card_pos.mp (by rw [hPc]; decide))
  · exact Set.disjoint_singleton.mpr huv
  · exact Set.disjoint_singleton_left.mpr (fun h => huT (Finset.mem_coe.mp h))
  · exact Set.disjoint_singleton_left.mpr (fun h => hvT (Finset.mem_coe.mp h))
  · exact Finset.coe_subset.mpr hUT
  · exact Finset.coe_subset.mpr hPT
  · exact Finset.disjoint_coe.mpr hUP
  · rw [show ({u} : Set (Fin G.n)) ∪ (↑U : Set (Fin G.n)) =
        Set.insert u (↑U : Set (Fin G.n)) by
      ext x
      rw [Set.mem_union, Set.mem_singleton_iff]
      exact Iff.rfl]
    exact induce_star_connected G.graph u (↑U : Set (Fin G.n))
      (fun s hs => (hadj s (Finset.mem_of_subset hUT (Finset.mem_coe.mp hs))).1)
  · rw [show ({v} : Set (Fin G.n)) ∪ (↑P : Set (Fin G.n)) =
        Set.insert v (↑P : Set (Fin G.n)) by
      ext x
      rw [Set.mem_union, Set.mem_singleton_iff]
      exact Iff.rfl]
    exact induce_star_connected G.graph v (↑P : Set (Fin G.n))
      (fun s hs => (hadj s (Finset.mem_of_subset hPT (Finset.mem_coe.mp hs))).2)
  · intro t ht
    exact ⟨u, rfl, (hadj t (Finset.mem_coe.mp ht)).1⟩
  · intro t ht
    exact ⟨v, rfl, (hadj t (Finset.mem_coe.mp ht)).2⟩
theorem colour_pool_card_le
    {n : ℕ} (T U P : Finset (Fin n)) (f : Fin n → Fin 6) (i j : Fin 6)
    (hT : T.card = 7) (hUc : U.card = 3) (hPc : P.card = 2)
    (hUT : U ⊆ T) (hPT : P ⊆ T) (hUP : Disjoint U P) :
    (insert i (insert j ((T \ (U ∪ P)).image f))).card ≤ 4 := by
  have hsubset : U ∪ P ⊆ T := union_subset hUT hPT
  have hunion : (U ∪ P).card = 5 := by
    rw [card_union_of_disjoint hUP, hUc, hPc]
  have hinter : (U ∪ P) ∩ T = U ∪ P :=
    subset_antisymm inter_subset_left (subset_inter (subset_refl _) hsubset)
  have hrem : (T \ (U ∪ P)).card = 2 := by
    rw [card_sdiff, hinter, hT, hunion]
  calc
    (insert i (insert j ((T \ (U ∪ P)).image f))).card
        ≤ (insert j ((T \ (U ∪ P)).image f)).card + 1 := card_insert_le _ _
    _ ≤ ((T \ (U ∪ P)).image f).card + 1 + 1 :=
          Nat.add_le_add_right (card_insert_le _ _) 1
    _ ≤ (T \ (U ∪ P)).card + 1 + 1 :=
          Nat.add_le_add_right
            (Nat.add_le_add_right (card_image_le (s := T \ (U ∪ P)) (f := f)) 1) 1
    _ = 4 := by
          rw [hrem]
theorem two_unused_colours
    {n : ℕ} (T U P : Finset (Fin n)) (f : Fin n → Fin 6) (i j : Fin 6)
    (hT : T.card = 7) (hUc : U.card = 3) (hPc : P.card = 2)
    (hUT : U ⊆ T) (hPT : P ⊆ T) (hUP : Disjoint U P) :
    ∃ a b : Fin 6, a ≠ b ∧
      a ∉ insert i (insert j ((T \ (U ∪ P)).image f)) ∧
      b ∉ insert i (insert j ((T \ (U ∪ P)).image f)) := by
  let S : Finset (Fin 6) := insert i (insert j ((T \ (U ∪ P)).image f))
  have hS : S.card ≤ 4 :=
    colour_pool_card_le T U P f i j hT hUc hPc hUT hPT hUP
  have hcard : (univ \ S).card = 6 - S.card := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have h2 : 2 ≤ (univ \ S).card := by
    rw [hcard]
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two h2)
  have hert : 0 < ((univ \ S).erase a).card := by
    rw [card_erase_of_mem ha]
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le Nat.one_lt_two h2)
  obtain ⟨b, hb⟩ := card_pos.mp hert
  exact ⟨a, b, (ne_of_mem_erase hb).symm, (mem_sdiff.mp ha).2,
    (mem_sdiff.mp (mem_of_mem_erase hb)).2⟩
theorem two_spare_colours : ∀ (G : Graph) (T U P : Finset (Fin G.n)) (u v : Fin G.n),
    G.Critical → u ≠ v → u ∉ T → v ∉ T →
    T.card = 7 → U.card = 3 → P.card = 2 → U ⊆ T → P ⊆ T → Disjoint U P →
    G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑P : Set (Fin G.n)) →
    (∀ t ∈ T, G.graph.Adj u t ∧ G.graph.Adj v t) →
    (∀ z, G.graph.Adj u z → z = v ∨ z ∈ T) →
    (∀ z, G.graph.Adj v z → z = u ∨ z ∈ T) → False := by
  intro G T U P u v hcrit huv huT hvT hT hUc hPc hUT hPT hUP hUi hPi hadj huN hvN
  obtain ⟨f, i, j, _, hf, hclass⟩ :=
    two_spare_classes G T U P u v hcrit huv huT hvT hUT hPT hUP hUc hPc hUi hPi hadj
  obtain ⟨a, b, hab, ha, hb⟩ :=
    two_unused_colours T U P f i j hT hUc hPc hUT hPT hUP
  have hmiss : ∀ (c : Fin 6), c ∉ insert i (insert j ((T \ (U ∪ P)).image f)) →
      ∀ t ∈ T, f t ≠ c := by
    intro c hc t ht hft
    apply hc
    by_cases hU : t ∈ U
    · have hfi : f t = i := (hclass t ht).1.mpr hU
      rw [← hft, hfi]
      exact Finset.mem_insert_self _ _
    · by_cases hP : t ∈ P
      · have hfj : f t = j := (hclass t ht).2.mpr hP
        rw [← hft, hfj]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
        refine Or.inr (Or.inr ⟨t, ?_, hft⟩)
        rw [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨ht, fun h => h.elim hU hP⟩
  let color : Fin G.n → Fin 6 := fun x => if x = u then a else if x = v then b else f x
  have hcu : color u = a := by
    change (if u = u then a else if u = v then b else f u) = a
    exact ite_eq_left rfl
  have hcv : color v = b := by
    change (if v = u then a else if v = v then b else f v) = b
    exact (ite_eq_right huv.symm).trans (ite_eq_left rfl)
  have hco : ∀ x, x ≠ u → x ≠ v → color x = f x := by
    intro x hxu hxv
    change (if x = u then a else if x = v then b else f x) = f x
    exact (ite_eq_right hxu).trans (ite_eq_right hxv)
  have hproper : ∀ {x y : Fin G.n}, G.graph.Adj x y → color x ≠ color y := by
    intro x y hxy
    by_cases hxu : x = u
    · rw [hxu, hcu]
      rcases huN y (hxu ▸ hxy) with hy | hyT
      · rw [hy, hcv]
        exact hab
      · have hyu : y ≠ u := by
          intro h
          rw [h] at hyT
          exact huT hyT
        have hyv : y ≠ v := by
          intro h
          rw [h] at hyT
          exact hvT hyT
        rw [hco y hyu hyv]
        exact (hmiss a ha y hyT).symm
    · by_cases hxv : x = v
      · rw [hxv, hcv]
        rcases hvN y (hxv ▸ hxy) with hy | hyT
        · rw [hy, hcu]
          exact hab.symm
        · have hyu : y ≠ u := by
            intro h
            rw [h] at hyT
            exact huT hyT
          have hyv : y ≠ v := by
            intro h
            rw [h] at hyT
            exact hvT hyT
          rw [hco y hyu hyv]
          exact (hmiss b hb y hyT).symm
      · by_cases hyu : y = u
        · rw [hyu, hcu]
          rcases huN x (hyu ▸ hxy.symm) with hx | hxT
          · exact absurd hx hxv
          · rw [hco x hxu hxv]
            exact hmiss a ha x hxT
        · by_cases hyv : y = v
          · rw [hyv, hcv]
            rcases hvN x (hyv ▸ hxy.symm) with hx | hxT
            · exact absurd hx hxu
            · rw [hco x hxu hxv]
              exact hmiss b hb x hxT
          · rw [hco x hxu hxv, hco y hyu hyv]
            have hxS : x ∉ ({u} : Set (Fin G.n)) ∪ ({v} : Set (Fin G.n)) := by
              intro hx
              simp only [Set.mem_union, Set.mem_singleton_iff] at hx
              rcases hx with hx | hx
              · exact hxu hx
              · exact hxv hx
            have hyS : y ∉ ({u} : Set (Fin G.n)) ∪ ({v} : Set (Fin G.n)) := by
              intro hy
              simp only [Set.mem_union, Set.mem_singleton_iff] at hy
              rcases hy with hy | hy
              · exact hyu hy
              · exact hyv hy
            exact hf x hxS y hyS hxy
  have c : G.graph.Coloring (Fin 6) := by
    refine ⟨color, ?_⟩
    intro x y hxy
    simpa [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj] using hproper hxy
  exact ((critical_iff_paper2 G).mp hcrit).1 (⟨c⟩ : G.graph.Colorable 6)

end PaperFour.TwoFresh

#print axioms PaperFour.TwoFresh.two_spare_colours
