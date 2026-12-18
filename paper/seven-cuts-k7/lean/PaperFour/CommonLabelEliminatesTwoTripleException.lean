import PaperFour.IntersectingCommonLabelShape

namespace PaperFour.CommonLabelEliminatesTwoTripleException
open C21 C21.Graph Finset
open scoped Classical
private def exceptionNonedges : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (2, 5), (0, 6), (1, 6), (2, 6)]

private theorem exception_triples :
    ∀ i j k : Fin 7,
      i ≠ j → i ≠ k → j ≠ k →
      ((i, j) ∈ exceptionNonedges ∨ (j, i) ∈ exceptionNonedges) →
      ((i, k) ∈ exceptionNonedges ∨ (k, i) ∈ exceptionNonedges) →
      ((j, k) ∈ exceptionNonedges ∨ (k, j) ∈ exceptionNonedges) →
      ({i, j, k} : Finset (Fin 7)) = {0, 1, 6} ∨
        ({i, j, k} : Finset (Fin 7)) = {1, 2, 6} := by
  have hcheck : ∀ i j k : Fin 7,
      (!(decide (i ≠ j) && decide (i ≠ k) && decide (j ≠ k) &&
          decide ((i, j) ∈ exceptionNonedges ∨ (j, i) ∈ exceptionNonedges) &&
          decide ((i, k) ∈ exceptionNonedges ∨ (k, i) ∈ exceptionNonedges) &&
          decide ((j, k) ∈ exceptionNonedges ∨ (k, j) ∈ exceptionNonedges)) ||
        decide ((i, j, k) ∈
          ([(0, 1, 6), (0, 6, 1), (1, 0, 6), (1, 6, 0), (6, 0, 1), (6, 1, 0)] ++
            [(1, 2, 6), (1, 6, 2), (2, 1, 6), (2, 6, 1), (6, 1, 2), (6, 2, 1)]))) =
        true := by
    decide
  intro i j k hij hik hjk eij eik ejk
  have hmem : (i, j, k) ∈
      ([(0, 1, 6), (0, 6, 1), (1, 0, 6), (1, 6, 0), (6, 0, 1), (6, 1, 0)] ++
        [(1, 2, 6), (1, 6, 2), (2, 1, 6), (2, 6, 1), (6, 1, 2), (6, 2, 1)]) := by
    simpa [hij, hik, hjk, eij, eik, ejk] using hcheck i j k
  rcases List.mem_append.mp hmem with h | h
  · left
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h <;>
      rcases h with ⟨hi, hj, hk⟩ <;> rw [hi, hj, hk] <;>
      ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h <;>
      rcases h with ⟨hi, hj, hk⟩ <;> rw [hi, hj, hk] <;>
      ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]
theorem common_label_eliminates_two_triple_exception : ∀ (G : Graph) (T : Finset (Fin G.n)), let stable := fun (X : Finset (Fin G.n)) => G.graph.IsIndepSet (↑X : Set (Fin G.n)); let clique := fun (X : Finset (Fin G.n)) => ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.graph.Adj a b; let S := (T.powersetCard 3).filter stable; T.card = 7 → 3 ≤ S.card → (∀ U ∈ S, ∀ V ∈ S, ¬ Disjoint U V) → (∀ X ⊆ T, X.card = 4 → ¬ stable X) → (∀ r a b c d : Fin G.n, [r,a,b,c,d].Nodup → ({r,a,b,c,d} : Finset (Fin G.n)) ⊆ T → (∀ x ∈ ({a,b,c,d} : Finset (Fin G.n)), ¬ G.graph.Adj r x) → ¬ (¬ G.graph.Adj a b ∧ ¬ G.graph.Adj b c ∧ ¬ G.graph.Adj c d ∧ ¬ G.graph.Adj d a)) → (∀ U ∈ S, ¬ ∃ X ⊆ T \ U, X.card = 3 ∧ clique X) → (∀ U ∈ S, ∃ X Y : Finset (Fin G.n), X.card = 2 ∧ Y.card = 2 ∧ stable X ∧ stable Y ∧ X ∪ Y = T \ U) → ∃ r ∈ T, (∀ U ∈ S, r ∈ U) ∧ ∃ L R : Finset (Fin G.n), L.card = 3 ∧ R.card = 3 ∧ clique L ∧ clique R ∧ Disjoint L R ∧ L ∪ R = T.erase r := by
  intro G T stable clique S hT hcount hinter hfour hcycle htriangle hsplit
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr, hroot, hshape⟩ :=
    PaperFour.IntersectingCommonLabelShape.intersecting_common_label_shape G T
      hT hnonempty hinter hfour hcycle htriangle hsplit
  refine ⟨r, hr, hroot, ?_⟩
  rcases hshape with hshores | ⟨e, he, heT, _, hpattern⟩
  · exact hshores
  · exfalso
    have hlabel (i j : Fin 7) (hij : i < j)
        (h : ¬ G.graph.Adj (e i) (e j)) : (i, j) ∈ exceptionNonedges := by
      simpa only [exceptionNonedges] using (hpattern i j hij).mp h
    let P : Finset (Fin G.n) := Finset.image e {0, 1, 6}
    let Q : Finset (Fin G.n) := Finset.image e {1, 2, 6}
    have hclass : ∀ U ∈ S, U = P ∨ U = Q := by
      intro U hU
      change U ∈ (T.powersetCard 3).filter stable at hU
      obtain ⟨hmem, hind⟩ := Finset.mem_filter.mp hU
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hmem
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
      have hcarda : (U.erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha, hcard]
      obtain ⟨b, hb⟩ := Finset.card_pos.mp
        (show 0 < (U.erase a).card by omega)
      have hcardab : ((U.erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb, hcarda]
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (show 0 < ((U.erase a).erase b).card by omega)
      have hbU : b ∈ U := (Finset.mem_erase.mp hb).2
      have hcUa : c ∈ U.erase a := (Finset.mem_erase.mp hc).2
      have hcU : c ∈ U := (Finset.mem_erase.mp hcUa).2
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp hcUa).1.symm
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hlift (v : Fin G.n) (hv : v ∈ U) : ∃ i : Fin 7, e i = v := by
        have hv' : v ∈ Finset.image e Finset.univ := by
          rw [heT]
          exact hsub hv
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv'
        exact ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hlift a ha
      obtain ⟨j, hj⟩ := hlift b hbU
      obtain ⟨k, hk⟩ := hlift c hcU
      have hiU : e i ∈ U := by rwa [hi]
      have hjU : e j ∈ U := by rwa [hj]
      have hkU : e k ∈ U := by rwa [hk]
      have hij : i ≠ j := by
        intro h
        apply hab
        rw [← hi, ← hj, h]
      have hik : i ≠ k := by
        intro h
        apply hac
        rw [← hi, ← hk, h]
      have hjk : j ≠ k := by
        intro h
        apply hbc
        rw [← hj, ← hk, h]
      have hedge (x y : Fin 7) (hx : e x ∈ U) (hy : e y ∈ U) (hne : x ≠ y) :
          (x, y) ∈ exceptionNonedges ∨ (y, x) ∈ exceptionNonedges := by
        have hn : ¬ G.graph.Adj (e x) (e y) :=
          hind (show e x ∈ (↑U : Set (Fin G.n)) from hx)
            (show e y ∈ (↑U : Set (Fin G.n)) from hy) (fun h => hne (he h))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (hlabel x y hlt hn)
        · exact Or.inr (hlabel y x hgt (fun h => hn h.symm))
      have hlabels := exception_triples i j k hij hik hjk
        (hedge i j hiU hjU hij) (hedge i k hiU hkU hik) (hedge j k hjU hkU hjk)
      have himageSub : Finset.image e ({i, j, k} : Finset (Fin 7)) ⊆ U := by
        intro v hv
        obtain ⟨l, hl, hlv⟩ := Finset.mem_image.mp hv
        rw [← hlv]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with h | h | h
        · simpa only [h] using hiU
        · simpa only [h] using hjU
        · simpa only [h] using hkU
      have himageCard : (Finset.image e ({i, j, k} : Finset (Fin 7))).card = 3 := by
        rw [Finset.card_image_of_injective _ he]
        rcases hlabels with h | h <;> rw [h] <;> decide
      have himage : Finset.image e ({i, j, k} : Finset (Fin 7)) = U :=
        Finset.eq_of_subset_of_card_le himageSub (by simp only [hcard, himageCard, le_refl])
      rcases hlabels with h | h
      · exact Or.inl (by simpa only [h, P] using himage.symm)
      · exact Or.inr (by simpa only [h, Q] using himage.symm)
    have hsubset : S ⊆ ({P, Q} : Finset (Finset (Fin G.n))) := by
      intro U hU
      rcases hclass U hU with h | h <;> simp [h]
    have hbound : ({P, Q} : Finset (Finset (Fin G.n))).card ≤ 2 := by
      calc
        _ ≤ ({Q} : Finset (Finset (Fin G.n))).card + 1 :=
          Finset.card_insert_le _ _
        _ = 2 := by simp
    have hle : S.card ≤ 2 := (Finset.card_le_card hsubset).trans hbound
    omega

end PaperFour.CommonLabelEliminatesTwoTripleException

#print axioms PaperFour.CommonLabelEliminatesTwoTripleException.common_label_eliminates_two_triple_exception
