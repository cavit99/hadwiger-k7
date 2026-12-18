import PaperFour.AdjacentFoldRestorationBudgetCriticalSix

namespace PaperFour.RotationExceptionCliqueDegreeOwnership
open C21 C21.Graph Finset
open scoped Classical
theorem rotation_exception_clique_degree_ownership : ∀ (G : Graph) (z : Fin G.n) (D K : Finset (Fin G.n)) (q : Fin 5 → Fin G.n), SevenColour.CriticalAt 6 G → G.deg z = 7 → D.card = 2 → Function.Injective q → (∀ i, q i ∉ D) → (∀ x, x ∈ G.neighbours z ↔ x ∈ D ∨ ∃ i, q i = x) → (∀ i j, G.graph.Adj (q i) (q j) ↔ i + 1 = j ∨ j + 1 = i) → (∀ X : Finset (Fin G.n), X.card = 3 → (∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.graph.Adj a b) → ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) → K.card = 5 → z ∈ K → (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) → D ⊆ K ∧ (∀ v ∈ K, v ∉ D → G.deg v = 7 → v = z) := by
  intro G z D K q hcrit hzdeg hD hq hqD hN hcycle hcommon hK hz hclique
  have htriangle : ∀ i j k : Fin 5,
      (i + 1 = j ∨ j + 1 = i) → (i + 1 = k ∨ k + 1 = i) →
      ¬ (j + 1 = k ∨ k + 1 = j) := by
    first
    | decide
    | intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hflank : ∀ i k : Fin 5,
      (i + 1 = k ∨ k + 1 = i) ↔ k = i + 1 ∨ k = i + 4 := by decide
  have hflankPair : ∀ i : Fin 5, i + 1 ≠ i + 4 ∧
      ¬ ((i + 1) + 1 = i + 4 ∨ (i + 4) + 1 = i + 1) := by decide
  have hopposite : ∀ i k : Fin 5, (k = i + 2 ∨ k = i + 3) →
      k ≠ i ∧ k ≠ i + 1 ∧ k ≠ i + 4 := by decide
  have hfour : ∀ i j : Fin 5, (i + 1 = j ∨ j + 1 = i) →
      ({i, j, i + 2, i + 3} : Finset (Fin 5)).card = 4 := by decide
  have hrot (i : Fin 5) : q i ∈ G.neighbours z :=
    (hN _).2 (Or.inr ⟨i, rfl⟩)
  have hzne (x : Fin G.n) (hx : x ∈ G.neighbours z) : x ≠ z :=
    ((G.mem_neighbours z x).1 hx).ne.symm
  have hErase : (K.erase z).card = 4 := by
    rw [Finset.card_erase_of_mem hz, hK]
  have hKN : K.erase z ⊆ G.neighbours z := by
    intro x hx
    obtain ⟨hne, hxK⟩ := Finset.mem_erase.mp hx
    exact (G.mem_neighbours z x).2 (hclique z hz x hxK hne.symm)
  have hpick (a : Fin G.n) : ∃ i : Fin 5, q i ∈ K ∧ q i ≠ a := by
    by_contra hn
    have hs : K.erase z ⊆ insert a D := by
      intro x hx
      rcases (hN x).1 (hKN hx) with hxD | ⟨i, hi⟩
      · exact Finset.mem_insert.mpr (Or.inr hxD)
      · by_cases he : q i = a
        · exact Finset.mem_insert.mpr (Or.inl (hi.symm.trans he))
        · have hiK : q i ∈ K := by
            rw [hi]
            exact (Finset.mem_erase.mp hx).2
          exact (hn ⟨i, hiK, he⟩).elim
    have hle := Finset.card_le_card hs
    have hle' : (insert a D).card ≤ D.card + 1 := Finset.card_insert_le _ _
    omega
  have hDK : D ⊆ K := by
    obtain ⟨i, hi, _⟩ := hpick z
    obtain ⟨j, hj, hji⟩ := hpick (q i)
    have hij := (hcycle i j).1 (hclique _ hi _ hj hji.symm)
    have hs : K.erase z ⊆ insert (q i) (insert (q j) D) := by
      intro x hx
      rcases (hN x).1 (hKN hx) with hxD | ⟨k, hk⟩
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hxD)))
      · by_cases hki : x = q i
        · exact Finset.mem_insert.mpr (Or.inl hki)
        by_cases hkj : x = q j
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hkj)))
        have hxK := (Finset.mem_erase.mp hx).2
        have hik : G.graph.Adj (q i) (q k) := by
          rw [hk]
          exact hclique _ hi _ hxK (fun he => hki he.symm)
        have hjk : G.graph.Adj (q j) (q k) := by
          rw [hk]
          exact hclique _ hj _ hxK (fun he => hkj he.symm)
        exact (htriangle i j k hij ((hcycle i k).1 hik) ((hcycle j k).1 hjk)).elim
    have hle₁ : (insert (q j) D).card ≤ D.card + 1 := Finset.card_insert_le _ _
    have hle₂ : (insert (q i) (insert (q j) D)).card ≤
        (insert (q j) D).card + 1 := Finset.card_insert_le _ _
    have heq : K.erase z = insert (q i) (insert (q j) D) :=
      Finset.eq_of_subset_of_card_le hs (by omega)
    intro x hx
    have hx' : x ∈ K.erase z := by
      rw [heq]
      simp [hx]
    exact (Finset.mem_erase.mp hx').2
  refine ⟨hDK, ?_⟩
  intro v hv hvD hvdeg
  by_contra hvz
  have hvN : v ∈ G.neighbours z := hKN (Finset.mem_erase.mpr ⟨hvz, hv⟩)
  obtain ⟨i, hi⟩ := ((hN v).1 hvN).resolve_left hvD
  subst v
  obtain ⟨j, hj, hji⟩ := hpick (q i)
  have hij := (hcycle i j).1 (hclique _ hv _ hj hji.symm)
  let Q : Finset (Fin G.n) := {q (i + 1), q (i + 4)}
  let S := G.neighbours z \ insert (q i) Q
  have hDS : D ⊆ S := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨(hN x).2 (Or.inl hx), ?_⟩
    intro he
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he
    · exact hqD i (by simpa only [he] using hx)
    · exact hqD (i + 1) (by simpa only [he] using hx)
    · exact hqD (i + 4) (by simpa only [he] using hx)
  have hfarS (k : Fin 5) (hk : k = i + 2 ∨ k = i + 3) : q k ∈ S := by
    obtain ⟨hn, hn₁, hn₄⟩ := hopposite i k hk
    refine Finset.mem_sdiff.mpr ⟨hrot k, ?_⟩
    intro he
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he
    · exact hn (hq he)
    · exact hn₁ (hq he)
    · exact hn₄ (hq he)
  have hnon : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.graph.Adj a b := by
    by_contra hn
    have hSclique (a : Fin G.n) (ha : a ∈ S) (b : Fin G.n) (hb : b ∈ S)
        (hab : a ≠ b) : G.graph.Adj a b := by
      by_contra he
      exact hn ⟨a, ha, b, hb, hab, he⟩
    let X := insert z D
    let I : Finset (Fin 5) := {i, j, i + 2, i + 3}
    let Y := I.image q
    have hzD : z ∉ D := fun h => hzne z ((hN z).2 (Or.inl h)) rfl
    have hXcard : X.card = 3 := by
      rw [show X = insert z D from rfl, Finset.card_insert_of_notMem hzD, hD]
    have hXK : X ⊆ K := by
      intro x hx
      rcases Finset.mem_insert.mp hx with he | hxD
      · simpa only [he] using hz
      · exact hDK hxD
    have hYcard : Y.card = 4 := by
      change (I.image q).card = 4
      rw [Finset.card_image_of_injective _ hq]
      exact hfour i j hij
    have hY : ∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x := by
      intro y hy x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hx with he | hxD
      · rw [he]
        exact ((G.mem_neighbours z _).1 (hrot k)).symm
      have hne : q k ≠ x := fun he => hqD k (by simpa only [he] using hxD)
      have hks : q k ∈ K ∨ q k ∈ S := by
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with hk | hk | hk | hk
        · exact Or.inl (by simpa only [hk] using hv)
        · exact Or.inl (by simpa only [hk] using hj)
        · exact Or.inr (hfarS k (Or.inl hk))
        · exact Or.inr (hfarS k (Or.inr hk))
      rcases hks with hkK | hkS
      · exact hclique _ hkK _ (hDK hxD) hne
      · exact hSclique _ hkS _ (hDS hxD) hne
    have hle := hcommon X hXcard
      (by intro a ha b hb hab; exact hclique a (hXK ha) b (hXK hb) hab) Y hY
    omega
  obtain ⟨a, ha, b, hb, hab, habNon⟩ := hnon
  let P : Finset (Fin G.n) := {a, b}
  have hPS : P ⊆ S := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · simpa only [hx] using ha
    · simpa only [hx] using hb
  have hPcard : P.card = 2 := by simp [P, hab]
  have hQne : q (i + 1) ≠ q (i + 4) := fun he => (hflankPair i).1 (hq he)
  have hQcard : Q.card = 2 := by simp [Q, hQne]
  have hQnon : ¬ G.graph.Adj (q (i + 1)) (q (i + 4)) :=
    fun he => (hflankPair i).2 ((hcycle _ _).1 he)
  have hindep (c d : Fin G.n) (hn : ¬ G.graph.Adj c d) :
      G.graph.IsIndepSet (↑({c, d} : Finset (Fin G.n)) : Set (Fin G.n)) := by
    intro x hx y hy hxy he
    change x ∈ ({c, d} : Finset (Fin G.n)) at hx
    change y ∈ ({c, d} : Finset (Fin G.n)) at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hxy (hx.trans hy.symm)
    · rw [hx, hy] at he
      exact hn he
    · rw [hx, hy] at he
      exact hn he.symm
    · exact hxy (hx.trans hy.symm)
  have hPQ : Disjoint P Q := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxQ
    exact (Finset.mem_sdiff.mp (hPS hx)).2 (Finset.mem_insert.mpr (Or.inr hxQ))
  have hPsub : P ⊆ G.neighbours z \ {q i} := by
    intro x hx
    obtain ⟨hxN, hxout⟩ := Finset.mem_sdiff.mp (hPS hx)
    exact Finset.mem_sdiff.mpr ⟨hxN, fun he =>
      hxout (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp he)))⟩
  have hQsub (x : Fin G.n) (hx : x ∈ Q) :
      x ∈ G.neighbours z \ {q i} ∧ x ∈ G.neighbours (q i) \ {z} := by
    have hex : ∃ k : Fin 5, q k = x ∧ (k = i + 1 ∨ k = i + 4) := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · exact ⟨i + 1, hx.symm, Or.inl rfl⟩
      · exact ⟨i + 4, hx.symm, Or.inr rfl⟩
    obtain ⟨k, hkx, hk⟩ := hex
    rw [← hkx]
    have he : G.graph.Adj (q i) (q k) := (hcycle i k).2 ((hflank i k).2 hk)
    exact ⟨Finset.mem_sdiff.mpr ⟨hrot k, fun h => he.ne (Finset.mem_singleton.mp h).symm⟩,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighbours _ _).2 he,
        fun h => hzne _ (hrot k) (Finset.mem_singleton.mp h)⟩⟩
  exact PaperFour.AdjacentFoldRestorationBudgetCriticalSix.adjacent_fold_restoration_budget_critical_six
    G z (q i) P Q hcrit ((G.mem_neighbours _ _).1 (hrot i)) (by omega)
    hPcard hQcard hPQ hPsub
    (by intro x hx; exact (hQsub x hx).1)
    (by intro x hx; exact (hQsub x hx).2)
    (hindep a b habNon) (hindep (q (i + 1)) (q (i + 4)) hQnon)
    (Or.inl (by omega))

end PaperFour.RotationExceptionCliqueDegreeOwnership

#print axioms PaperFour.RotationExceptionCliqueDegreeOwnership.rotation_exception_clique_degree_ownership
