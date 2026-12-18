import PaperFour

namespace PaperFour.SameExtra
open C21 C21.Graph Finset
open scoped Classical
theorem extra_pair_of_five_four
    {n : ℕ} {A B : Finset (Fin n)}
    (hA : A.card = 5) (hB : B.card = 5) (hAB : (A ∩ B).card = 4) :
    ∃ a b, A \ B = {a} ∧ B \ A = {b} ∧ a ≠ b := by
  have hAs : (A \ B).card = 1 := by
    have h := card_sdiff_add_card_inter A B
    rw [hAB, hA] at h
    omega
  have hBs : (B \ A).card = 1 := by
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm, hAB, hB] at h
    omega
  obtain ⟨a, ha⟩ := card_eq_one.mp hAs
  obtain ⟨b, hb⟩ := card_eq_one.mp hBs
  refine ⟨a, b, ha, hb, ?_⟩
  intro hab
  have haB : a ∉ B := (mem_sdiff.mp (ha.symm ▸ mem_singleton_self a)).2
  have hbB : b ∈ B := (mem_sdiff.mp (hb.symm ▸ mem_singleton_self b)).1
  exact haB (hab ▸ hbB)
theorem same_extra : ∀ (G : Graph) (F : Finset (Finset (Fin G.n))), (∀ X ∈ F, X.card = 5 ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v)) →
    (∀ X : Finset (Fin G.n), X.card = 6 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) → False) →
    ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
    (A ∩ B).card = 4 → (A ∩ C).card = 4 → (∀ x ∈ B \ A, x ∈ C) → False := by
  intro G F hF h6 A hA B hB C hC _ _ hBC hAB4 hAC4 hBA
  rcases hF A hA with ⟨hA5, hAcl⟩
  rcases hF B hB with ⟨hB5, hBcl⟩
  rcases hF C hC with ⟨hC5, hCcl⟩
  obtain ⟨a, b, hABs, hBAs, _⟩ := extra_pair_of_five_four hA5 hB5 hAB4
  obtain ⟨d, _, hACs, _, _⟩ := extra_pair_of_five_four hA5 hC5 hAC4
  have hbMem : b ∈ B \ A := by
    rw [hBAs]
    exact mem_singleton_self b
  have hbB : b ∈ B := (mem_sdiff.mp hbMem).1
  have hbA : b ∉ A := (mem_sdiff.mp hbMem).2
  have hbC : b ∈ C := hBA b hbMem
  have haA : a ∈ A := by
    have haMem : a ∈ A \ B := by
      rw [hABs]
      exact mem_singleton_self a
    exact (mem_sdiff.mp haMem).1
  have hAB_eq : A ∩ B = A \ {a} := by
    rw [← hABs]
    ext x
    constructor
    · intro hx
      have hxA : x ∈ A := (mem_inter.mp hx).1
      have hxB : x ∈ B := (mem_inter.mp hx).2
      refine mem_sdiff.mpr ⟨hxA, ?_⟩
      intro hxAB
      exact (mem_sdiff.mp hxAB).2 hxB
    · intro hx
      have hxA : x ∈ A := (mem_sdiff.mp hx).1
      have hxAB : x ∉ A \ B := (mem_sdiff.mp hx).2
      refine mem_inter.mpr ⟨hxA, ?_⟩
      by_contra hxB
      exact hxAB (mem_sdiff.mpr ⟨hxA, hxB⟩)
  have hAC_eq : A ∩ C = A \ {d} := by
    rw [← hACs]
    ext x
    constructor
    · intro hx
      have hxA : x ∈ A := (mem_inter.mp hx).1
      have hxC : x ∈ C := (mem_inter.mp hx).2
      refine mem_sdiff.mpr ⟨hxA, ?_⟩
      intro hxAC
      exact (mem_sdiff.mp hxAC).2 hxC
    · intro hx
      have hxA : x ∈ A := (mem_sdiff.mp hx).1
      have hxAC : x ∉ A \ C := (mem_sdiff.mp hx).2
      refine mem_inter.mpr ⟨hxA, ?_⟩
      by_contra hxC
      exact hxAC (mem_sdiff.mpr ⟨hxA, hxC⟩)
  have had : a ≠ d := by
    intro had'
    have hBsub : B ⊆ C := by
      intro x hx
      by_cases hxA : x ∈ A
      · have hxI : x ∈ A ∩ C := by
          rw [hAC_eq, ← had', ← hAB_eq]
          exact mem_inter.mpr ⟨hxA, hx⟩
        exact (mem_inter.mp hxI).2
      · have hxD : x ∈ B \ A := mem_sdiff.mpr ⟨hx, hxA⟩
        rw [hBAs] at hxD
        simp only [mem_singleton] at hxD
        rw [hxD]
        exact hbC
    exact hBC (eq_of_subset_of_card_le hBsub (by rw [hC5, hB5]))
  have hadj : ∀ x ∈ A, G.graph.Adj x b := by
    intro x hx
    by_cases hxa : x = a
    · have hxC : x ∈ C := by
        have hxI : x ∈ A ∩ C := by
          rw [hAC_eq, hxa]
          refine mem_sdiff.mpr ⟨haA, ?_⟩
          intro hd
          simp only [mem_singleton] at hd
          exact had hd
        exact (mem_inter.mp hxI).2
      exact hCcl x hxC b hbC (fun hxb => hbA (hxb ▸ hx))
    · have hxB : x ∈ B := by
        have hxI : x ∈ A ∩ B := by
          rw [hAB_eq]
          refine mem_sdiff.mpr ⟨hx, ?_⟩
          intro ha
          simp only [mem_singleton] at ha
          exact hxa ha
        exact (mem_inter.mp hxI).2
      exact hBcl x hxB b hbB (fun hxb => hbA (hxb ▸ hx))
  have hcl : ∀ u ∈ insert b A, ∀ v ∈ insert b A, u ≠ v → G.graph.Adj u v := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with hub | huA
    · rcases mem_insert.mp hv with hvb | hvA
      · exact absurd (hub.trans hvb.symm) huv
      · rw [hub]
        exact (hadj v hvA).symm
    · rcases mem_insert.mp hv with hvb | hvA
      · rw [hvb]
        exact hadj u huA
      · exact hAcl u huA v hvA huv
  have hcard : (insert b A).card = 6 := by
    rw [card_insert_of_notMem hbA, hA5]
  exact h6 (insert b A) hcard hcl

end PaperFour.SameExtra

#print axioms PaperFour.SameExtra.same_extra
