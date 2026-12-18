import PaperFour

namespace PaperFour.HighLink
open C21 C21.Graph Finset
open scoped Classical
theorem vertex_in_triangle_meets_rest
    (G : Graph) (T A : Finset (Fin G.n)) (x : Fin G.n)
    (hA : A ⊆ T) (hAc : A.card = 3) (hx : x ∈ A)
    (hdeg : 3 ≤ (T ∩ G.neighbours x).card) :
    ∃ y ∈ T \ A, G.graph.Adj x y := by
  have _ := hA
  have hsing : ({x} : Finset (Fin G.n)) ⊆ A := Finset.singleton_subset_iff.mpr hx
  have h2 : (A \ {x}).card = 2 := by
    have hc : (A \ {x}).card = 3 - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsing, Finset.card_singleton, hAc]
    exact hc.trans (rfl : (3 - 1 : ℕ) = 2)
  have hnot : ¬ T ∩ G.neighbours x ⊆ A \ {x} := by
    intro hsub
    have hle : (T ∩ G.neighbours x).card ≤ 2 := by
      have hle' := Finset.card_le_card hsub
      rw [h2] at hle'
      exact hle'
    exact absurd (Nat.le_trans hdeg hle) (Nat.not_le_of_lt (Nat.lt_succ_self 2))
  obtain ⟨y, hy, hyout⟩ := Finset.not_subset.mp hnot
  have hyT : y ∈ T := (Finset.mem_inter.mp hy).1
  have hyN : y ∈ G.neighbours x := (Finset.mem_inter.mp hy).2
  have hadj : G.graph.Adj x y := (G.mem_neighbours x y).mp hyN
  have hyA : y ∉ A := by
    intro hyA
    apply hyout
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨hyA, hadj.ne.symm⟩
  exact ⟨y, Finset.mem_sdiff.mpr ⟨hyT, hyA⟩, hadj⟩
theorem three_no_isolate_within
    (G : Graph) (B : Finset (Fin G.n))
    (hB : B.card = 3)
    (hlink : ∀ x ∈ B, ∃ y ∈ B, G.graph.Adj x y) :
    ∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y := by
  intro a ha b hb
  by_cases hab : a = b
  · subst hab
    exact Within.refl ha
  · have ha_not_b : a ∉ ({b} : Finset (Fin G.n)) := by
      intro h
      exact hab (mem_singleton.mp h)
    have hcardab : ({a, b} : Finset (Fin G.n)).card = 2 := by
      rw [card_insert_of_notMem ha_not_b, card_singleton]
    have hsub : ({a, b} : Finset (Fin G.n)) ⊆ B := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with h | h
      · rw [h]
        exact ha
      · rw [h]
        exact hb
    have hdiff : (B \ {a, b}).card = 1 := by
      have hinter : ({a, b} : Finset (Fin G.n)) ∩ B = {a, b} := inter_eq_left.mpr hsub
      rw [card_sdiff, hinter, hcardab, hB]
    have hne : (B \ {a, b}).Nonempty := by
      rw [← card_pos, hdiff]
      decide
    obtain ⟨c, hc⟩ := hne
    have hcB : c ∈ B := (mem_sdiff.mp hc).1
    have hc_not : c ∉ ({a, b} : Finset (Fin G.n)) := (mem_sdiff.mp hc).2
    have hca : c ≠ a := by
      intro h
      apply hc_not
      rw [h]
      exact mem_insert_self a {b}
    have hcb : c ≠ b := by
      intro h
      apply hc_not
      rw [h]
      exact mem_insert_of_mem (mem_singleton_self b)
    have hcard3 : ({a, b, c} : Finset (Fin G.n)).card = 3 := by
      have hb_not_c : b ∉ ({c} : Finset (Fin G.n)) := by
        intro h
        exact hcb (mem_singleton.mp h).symm
      have ha_not_bc : a ∉ ({b, c} : Finset (Fin G.n)) := by
        intro h
        simp only [mem_insert, mem_singleton] at h
        rcases h with h | h
        · exact hab h
        · exact hca h.symm
      rw [card_insert_of_notMem ha_not_bc, card_insert_of_notMem hb_not_c, card_singleton]
    have htriple_sub : ({a, b, c} : Finset (Fin G.n)) ⊆ B := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with h | h | h
      · rw [h]
        exact ha
      · rw [h]
        exact hb
      · rw [h]
        exact hcB
    have hBeq : B = {a, b, c} := by
      symm
      exact eq_of_subset_of_card_le htriple_sub (by rw [hB, hcard3])
    obtain ⟨na, hnaB, hnaadj⟩ := hlink a ha
    have hna_ne : na ≠ a := by
      intro h
      rw [h] at hnaadj
      exact G.graph.loopless.irrefl a hnaadj
    have hna_bc : na = b ∨ na = c := by
      have hnaB' : na ∈ ({a, b, c} : Finset (Fin G.n)) := by
        rw [← hBeq]
        exact hnaB
      simp only [mem_insert, mem_singleton] at hnaB'
      rcases hnaB' with h | h | h
      · exact absurd h hna_ne
      · exact Or.inl h
      · exact Or.inr h
    by_cases hadj : G.graph.Adj a b
    · exact (Within.refl ha).step hadj hb
    · have hna_c : na = c := by
        rcases hna_bc with h | h
        · rw [h] at hnaadj
          exact absurd hnaadj hadj
        · exact h
      obtain ⟨nb, hnbB, hnbadj⟩ := hlink b hb
      have hnb_ne : nb ≠ b := by
        intro h
        rw [h] at hnbadj
        exact G.graph.loopless.irrefl b hnbadj
      have hnb_ac : nb = a ∨ nb = c := by
        have hnbB' : nb ∈ ({a, b, c} : Finset (Fin G.n)) := by
          rw [← hBeq]
          exact hnbB
        simp only [mem_insert, mem_singleton] at hnbB'
        rcases hnbB' with h | h | h
        · exact Or.inl h
        · exact absurd h hnb_ne
        · exact Or.inr h
      have hnb_c : nb = c := by
        rcases hnb_ac with h | h
        · rw [h] at hnbadj
          exact absurd hnbadj.symm hadj
        · exact h
      have hac : G.graph.Adj a c := by
        rw [← hna_c]
        exact hnaadj
      have hbc : G.graph.Adj b c := by
        rw [← hnb_c]
        exact hnbadj
      exact ((Within.refl ha).step hac hcB).trans ((Within.refl hcB).step hbc.symm hb)
theorem isolate_rest_adj_all
    (G : Graph) (T A : Finset (Fin G.n)) (y : Fin G.n)
    (hAc : A.card = 3)
    (hiso : ∀ z ∈ T \ A, ¬ G.graph.Adj y z)
    (hdeg : 3 ≤ (T ∩ G.neighbours y).card) :
    ∀ x ∈ A, G.graph.Adj x y := by
  have hsub : T ∩ G.neighbours y ⊆ A := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzT, hzN⟩
    have hzAdj : G.graph.Adj y z := (mem_neighbours G y z).mp hzN
    by_contra hzA
    exact hiso z (Finset.mem_sdiff.mpr ⟨hzT, hzA⟩) hzAdj
  have hle : (T ∩ G.neighbours y).card ≤ 3 := by
    simpa [hAc] using Finset.card_le_card hsub
  have hcard : (T ∩ G.neighbours y).card = 3 := Nat.le_antisymm hle hdeg
  have heq : T ∩ G.neighbours y = A :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hAc, hcard])
  intro x hx
  have hxI : x ∈ T ∩ G.neighbours y := by rw [heq]; exact hx
  exact G.graph.symm.symm y x ((mem_neighbours G y x).mp (Finset.mem_inter.mp hxI).2)
theorem high_link_witness : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 6 →
    (∀ x ∈ T, 3 ≤ (T ∩ G.neighbours x).card) →
    (∃ A ⊆ T, A.card = 3 ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y)) →
    ∃ A B : Finset (Fin G.n), A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card ≤ 3 ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y) := by
  intro G T hT hdeg htri
  rcases htri with ⟨A, hAT, hAc, hA⟩
  by_cases hiso : ∃ y ∈ T \ A, ∀ z ∈ T \ A, ¬ G.graph.Adj y z
  · rcases hiso with ⟨y, hy, hyz⟩
    have hyT : y ∈ T := (Finset.mem_sdiff.mp hy).1
    have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
    have hcard : ({y} : Finset (Fin G.n)).card ≤ 3 :=
      le_trans (le_of_eq (Finset.card_singleton y)) (Nat.le_add_right 1 2)
    have hwithin : ∀ a ∈ ({y} : Finset (Fin G.n)), ∀ b ∈ ({y} : Finset (Fin G.n)),
        Within G.graph (fun v => v ∈ ({y} : Finset (Fin G.n))) a b := by
      intro a ha b hb
      have ha' : a = y := Finset.mem_singleton.mp ha
      have hb' : b = y := Finset.mem_singleton.mp hb
      rw [ha']
      rw [hb']
      exact Within.refl (Finset.mem_singleton_self y)
    exact ⟨A, ({y} : Finset (Fin G.n)), hAT, Finset.singleton_subset_iff.mpr hyT,
      Finset.disjoint_singleton_right.mpr hyA, hAc, hcard, Finset.singleton_nonempty y, hA,
      hwithin, fun x hx => ⟨y, Finset.mem_singleton_self y,
        isolate_rest_adj_all G T A y hAc hyz (hdeg y hyT) x hx⟩⟩
  · have hlink : ∀ x ∈ T \ A, ∃ z ∈ T \ A, G.graph.Adj x z := by
      intro x hx
      by_contra hc
      exact hiso ⟨x, hx, fun z hz hzadj => hc ⟨z, hz, hzadj⟩⟩
    have hTA : T ∩ A = A := Finset.inter_eq_right.mpr hAT
    have hs : (T \ A).card = T.card - (T ∩ A).card :=
      (show (T \ A).card = T.card - (A ∩ T).card from Finset.card_sdiff).trans
        (congrArg (fun n : ℕ => T.card - n) (congrArg Finset.card (Finset.inter_comm A T)))
    have hi : T.card - (T ∩ A).card = T.card - A.card :=
      congrArg (fun n : ℕ => T.card - n) (congrArg Finset.card hTA)
    have ht : T.card - A.card = 6 - A.card := congrArg (fun n : ℕ => n - A.card) hT
    have ha : 6 - A.card = 6 - 3 := congrArg (fun n : ℕ => (6 : ℕ) - n) hAc
    have hnum : (6 : ℕ) - 3 = 3 := rfl
    have hRc : (T \ A).card = 3 := hs.trans (hi.trans (ht.trans (ha.trans hnum)))
    exact ⟨A, T \ A, hAT, Finset.sdiff_subset,
      by
        rw [Finset.disjoint_left]
        intro a ha hR
        exact (Finset.mem_sdiff.mp hR).2 ha,
      hAc, le_of_eq hRc,
      Finset.card_pos.mp (by
        rw [hRc]
        exact Nat.zero_lt_succ 2),
      hA, three_no_isolate_within G (T \ A) hRc hlink,
      fun x hx => vertex_in_triangle_meets_rest G T A x hAT hAc hx (hdeg x (hAT hx))⟩

end PaperFour.HighLink

#print axioms PaperFour.HighLink.high_link_witness
