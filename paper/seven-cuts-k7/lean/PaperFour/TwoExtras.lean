import PaperFour

namespace PaperFour.TwoExtras
open C21 C21.Graph Finset
open scoped Classical
lemma triple_inter_card_ge_three {n : ℕ} (A B C : Finset (Fin n))
    (hA : A.card = 5) (hAB : (A ∩ B).card = 4) (hAC : (A ∩ C).card = 4) :
    3 ≤ (A ∩ B ∩ C).card := by
  have hDcard : ((A ∩ B) \ C).card = 4 - (A ∩ B ∩ C).card := by
    have hcap : C ∩ (A ∩ B) = A ∩ B ∩ C := by
      ext x
      constructor
      · intro hx
        exact mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
      · intro hx
        exact mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
    rw [card_sdiff, hcap, hAB]
  have hEcard : ((A ∩ C) \ B).card = 4 - (A ∩ B ∩ C).card := by
    have hcap : B ∩ (A ∩ C) = A ∩ B ∩ C := by
      ext x
      constructor
      · intro hx
        have hxB : x ∈ B := (mem_inter.mp hx).1
        have hxAC : x ∈ A ∩ C := (mem_inter.mp hx).2
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hxAC).1, hxB⟩,
          (mem_inter.mp hxAC).2⟩
      · intro hx
        have hxAB : x ∈ A ∩ B := (mem_inter.mp hx).1
        exact mem_inter.mpr ⟨(mem_inter.mp hxAB).2,
          mem_inter.mpr ⟨(mem_inter.mp hxAB).1, (mem_inter.mp hx).2⟩⟩
    rw [card_sdiff, hcap, hAC]
  have hdisj : Disjoint ((A ∩ B) \ C) ((A ∩ C) \ B) := by
    rw [disjoint_left]
    intro x hxD hxE
    exact (mem_sdiff.mp hxE).2 (mem_of_mem_inter_right (mem_sdiff.mp hxD).1)
  have hsubU : ((A ∩ B) \ C) ∪ ((A ∩ C) \ B) ⊆ A \ (A ∩ B ∩ C) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_sdiff.mpr ⟨mem_of_mem_inter_left (mem_sdiff.mp hx).1, fun hxI =>
        (mem_sdiff.mp hx).2 (mem_of_mem_inter_right hxI)⟩
    · exact mem_sdiff.mpr ⟨mem_of_mem_inter_left (mem_sdiff.mp hx).1, fun hxI =>
        (mem_sdiff.mp hx).2 (mem_of_mem_inter_right (mem_of_mem_inter_left hxI))⟩
  have hAcard : (A \ (A ∩ B ∩ C)).card = 5 - (A ∩ B ∩ C).card := by
    have hcap : (A ∩ B ∩ C) ∩ A = A ∩ B ∩ C := by
      ext x
      constructor
      · intro hx
        exact (mem_inter.mp hx).1
      · intro hx
        exact mem_inter.mpr ⟨hx, mem_of_mem_inter_left (mem_of_mem_inter_left hx)⟩
    rw [card_sdiff, hcap, hA]
  have hle : (((A ∩ B) \ C) ∪ ((A ∩ C) \ B)).card ≤ (A \ (A ∩ B ∩ C)).card :=
    card_le_card hsubU
  have hzero : (((A ∩ B) \ C) ∩ ((A ∩ C) \ B)).card = 0 := by
    rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty]
  rw [card_union ((A ∩ B) \ C) ((A ∩ C) \ B), hDcard, hEcard, hAcard, hzero,
    Nat.sub_zero] at hle
  have hk4 : (A ∩ B ∩ C).card ≤ 4 := by
    rw [← hAB]
    exact card_le_card inter_subset_left
  have hk5 : (A ∩ B ∩ C).card ≤ 5 := le_trans hk4 (Nat.le_succ 4)
  have hmono : (4 - (A ∩ B ∩ C).card) + (4 - (A ∩ B ∩ C).card) + (A ∩ B ∩ C).card ≤
      (5 - (A ∩ B ∩ C).card) + (A ∩ B ∩ C).card :=
    Nat.add_le_add_right hle (A ∩ B ∩ C).card
  have hleft : (4 - (A ∩ B ∩ C).card) + (4 - (A ∩ B ∩ C).card) + (A ∩ B ∩ C).card =
      (4 - (A ∩ B ∩ C).card) + 4 := by
    rw [Nat.add_assoc, Nat.sub_add_cancel hk4]
  have hright : (5 - (A ∩ B ∩ C).card) + (A ∩ B ∩ C).card = 5 :=
    Nat.sub_add_cancel hk5
  rw [hleft, hright] at hmono
  have hrest : 4 - (A ∩ B ∩ C).card ≤ 1 := Nat.le_of_add_le_add_right hmono
  have h4 : 4 ≤ 1 + (A ∩ B ∩ C).card := (Nat.sub_le_iff_le_add).mp hrest
  rw [Nat.add_comm] at h4
  exact Nat.le_of_succ_le_succ h4
lemma sdiff_inter_card_one {n : ℕ} (A B : Finset (Fin n))
    (hB : B.card = 5) (hAB : (A ∩ B).card = 4) : (B \ A).card = 1 := by
  rw [Finset.card_sdiff, hB, hAB]
lemma union_extras_card_four {n : ℕ} (A B C : Finset (Fin n))
    (hA : A.card = 5) (hB : B.card = 5) (hC : C.card = 5)
    (hAB : (A ∩ B).card = 4) (hAC : (A ∩ C).card = 4)
    (hextra : ∃ x ∈ B \ A, x ∉ C) :
    ∃ (X : Finset (Fin n)) (b c : Fin n),
      X.card = 3 ∧ X ⊆ A ∩ B ∩ C ∧ B \ A = {b} ∧ b ∉ C ∧
      C \ A = {c} ∧ b ≠ c ∧ ((A \ X) ∪ {b, c}).card = 4 := by
  obtain ⟨b, hbmem, hbnC⟩ := hextra
  have hBdiff : (B \ A).card = 1 := sdiff_inter_card_one A B hB hAB
  have hCdiff : (C \ A).card = 1 := sdiff_inter_card_one A C hC hAC
  have hb_singleton : B \ A = {b} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [singleton_subset_iff]
      exact hbmem
    · rw [hBdiff, card_singleton]
  obtain ⟨c, hc_singleton⟩ := card_eq_one.mp hCdiff
  have hcmem : c ∈ C \ A := by
    rw [hc_singleton]
    exact mem_singleton_self c
  have hne : b ≠ c := by
    intro hbc
    apply hbnC
    rw [hbc]
    exact (mem_sdiff.mp hcmem).1
  have hI : 3 ≤ (A ∩ B ∩ C).card := triple_inter_card_ge_three A B C hA hAB hAC
  obtain ⟨X, hXsub, hXcard⟩ := exists_subset_card_eq hI
  have hXA : X ⊆ A := by
    intro z hz
    exact mem_of_mem_inter_left (mem_of_mem_inter_left (hXsub hz))
  have hAX : (A \ X).card = 2 := by
    have hcap : X ∩ A = X := by
      ext z
      constructor
      · intro hz
        exact (mem_inter.mp hz).1
      · intro hz
        exact mem_inter.mpr ⟨hz, hXA hz⟩
    rw [card_sdiff, hcap, hA, hXcard]
  have hinter : (A \ X) ∩ ({b, c} : Finset (Fin n)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    have hzA : z ∈ A := (mem_sdiff.mp (mem_inter.mp hz).1).1
    have hzbc := (mem_inter.mp hz).2
    simp only [mem_insert, mem_singleton] at hzbc
    rcases hzbc with hzb | hzc
    · rw [hzb] at hzA
      exact (mem_sdiff.mp hbmem).2 hzA
    · rw [hzc] at hzA
      exact (mem_sdiff.mp hcmem).2 hzA
  have hpair : ({b, c} : Finset (Fin n)).card = 2 := card_pair hne
  have hY : ((A \ X) ∪ {b, c}).card = 4 := by
    have hcu := card_union (A \ X) ({b, c} : Finset (Fin n))
    rw [hinter, card_empty, Nat.sub_zero, hAX, hpair] at hcu
    exact hcu
  exact ⟨X, b, c, hXcard, hXsub, hb_singleton, hbnC, hc_singleton, hne, hY⟩
theorem two_extras : ∀ (G : Graph) (F : Finset (Finset (Fin G.n))), (∀ X ∈ F, X.card = 5 ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v)) →
    (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) →
      ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) →
    ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
    (A ∩ B).card = 4 → (A ∩ C).card = 4 → (∃ x ∈ B \ A, x ∉ C) → False := by
  intro G F hF hN A hAmem B hBmem C hCmem _ _ _ hAB hAC hextra
  have hAcard : A.card = 5 := (hF A hAmem).1
  have hBcard : B.card = 5 := (hF B hBmem).1
  have hCcard : C.card = 5 := (hF C hCmem).1
  have hAcl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.graph.Adj u v := (hF A hAmem).2
  have hBcl : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.graph.Adj u v := (hF B hBmem).2
  have hCcl : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.graph.Adj u v := (hF C hCmem).2
  obtain ⟨X, b, c, hXcard, hXsub, hBA, hbC, hCA, hbc, hYcard⟩ :=
    union_extras_card_four A B C hAcard hBcard hCcard hAB hAC hextra
  have memABC : ∀ x, x ∈ X → x ∈ A ∧ x ∈ B ∧ x ∈ C := by
    intro x hx
    have hx3 := hXsub hx
    have hxAB : x ∈ A ∩ B := (Finset.mem_inter.mp hx3).1
    exact ⟨(Finset.mem_inter.mp hxAB).1, (Finset.mem_inter.mp hxAB).2, (Finset.mem_inter.mp hx3).2⟩
  have hXcl : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v := by
    intro u hu v hv huv
    exact hAcl u (memABC u hu).1 v (memABC v hv).1 huv
  have hb_mem : b ∈ B \ A := by
    rw [hBA]
    exact Finset.mem_singleton_self b
  have hc_mem : c ∈ C \ A := by
    rw [hCA]
    exact Finset.mem_singleton_self c
  have hbB : b ∈ B := (Finset.mem_sdiff.mp hb_mem).1
  have hbA : b ∉ A := (Finset.mem_sdiff.mp hb_mem).2
  have hcC : c ∈ C := (Finset.mem_sdiff.mp hc_mem).1
  have hcA : c ∉ A := (Finset.mem_sdiff.mp hc_mem).2
  have hcomm : ∀ y ∈ (A \ X) ∪ {b, c}, ∀ x ∈ X, G.graph.Adj y x := by
    intro y hy x hx
    have hxA : x ∈ A := (memABC x hx).1
    have hxB : x ∈ B := (memABC x hx).2.1
    have hxC : x ∈ C := (memABC x hx).2.2
    rcases Finset.mem_union.mp hy with hyA | hybc
    · have hyA' : y ∈ A := (Finset.mem_sdiff.mp hyA).1
      have hynX : y ∉ X := (Finset.mem_sdiff.mp hyA).2
      have hne : y ≠ x := by
        intro heq
        apply hynX
        rw [heq]
        exact hx
      exact hAcl y hyA' x hxA hne
    · rcases Finset.mem_insert.mp hybc with hyb | hyc
      · rw [hyb]
        have hne : b ≠ x := by
          intro heq
          apply hbA
          rw [heq]
          exact hxA
        exact hBcl b hbB x hxB hne
      · have hyc' : y = c := Finset.mem_singleton.mp hyc
        rw [hyc']
        have hne : c ≠ x := by
          intro heq
          apply hcA
          rw [heq]
          exact hxA
        exact hCcl c hcC x hxC hne
  have hle : ((A \ X) ∪ {b, c}).card ≤ 3 :=
    hN X hXcard hXcl ((A \ X) ∪ {b, c}) hcomm
  rw [hYcard] at hle
  exact Nat.not_succ_le_self 3 hle

end PaperFour.TwoExtras

#print axioms PaperFour.TwoExtras.two_extras
