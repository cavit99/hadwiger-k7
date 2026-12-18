import PaperFour.FirstExit
import PaperFour.EnlargeBag

namespace PaperFour.ExtendPartition
open C21 C21.Graph Finset
open scoped Classical
theorem extend_partition : ∀ (G : Graph) (E X Y : Finset (Fin G.n)), (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) → X ⊆ E → Y ⊆ E → (X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)) → ∃ H L : Finset (Fin G.n), X ⊆ H ∧ Y ⊆ L ∧ H ∪ L = E ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧ (∀ x ∈ H, ∀ y ∈ H, Within G.graph (fun z => z ∈ H) x y) ∧ (∀ x ∈ L, ∀ y ∈ L, Within G.graph (fun z => z ∈ L) x y) := by
  classical
  intro G E X Y hE hX hY hbags
  have grow : ∀ (m : ℕ) (A B : Finset (Fin G.n)),
      E.card - (A ∪ B).card = m →
      A ⊆ E → B ⊆ E → A.Nonempty → B.Nonempty → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) →
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) →
      ∃ H L : Finset (Fin G.n), A ⊆ H ∧ B ⊆ L ∧ H ∪ L = E ∧
        H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧
        (∀ x ∈ H, ∀ y ∈ H, Within G.graph (fun z => z ∈ H) x y) ∧
        (∀ x ∈ L, ∀ y ∈ L, Within G.graph (fun z => z ∈ L) x y) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A B hm hA hB hAn hBn hAB hAc hBc
      by_cases hEq : A ∪ B = E
      · exact ⟨A, B, fun _ hx => hx, fun _ hx => hx, hEq, hAn, hBn, hAB, hAc, hBc⟩
      · have hU : A ∪ B ⊆ E := by
          intro z hz
          rcases Finset.mem_union.mp hz with hzA | hzB
          · exact hA hzA
          · exact hB hzB
        have hUn : (A ∪ B).Nonempty := by
          obtain ⟨a, ha⟩ := hAn
          exact ⟨a, Finset.mem_union.mpr (Or.inl ha)⟩
        have hStrict : A ∪ B ⊂ E := by
          first
          | exact Finset.ssubset_iff_subset_ne.mpr ⟨hU, hEq⟩
          | exact Finset.ssubset_of_subset_of_ne hU hEq
          | exact lt_of_le_of_ne hU hEq
        obtain ⟨u, hu, v, hv, huv⟩ :=
          PaperFour.FirstExit.first_exit G E (A ∪ B) hE hUn hStrict
        obtain ⟨hvE, hvU⟩ := Finset.mem_sdiff.mp hv
        have hvA : v ∉ A := fun ha => hvU (Finset.mem_union.mpr (Or.inl ha))
        have hvB : v ∉ B := fun hb => hvU (Finset.mem_union.mpr (Or.inr hb))
        have insertE : ∀ {S : Finset (Fin G.n)}, S ⊆ E → insert v S ⊆ E := by
          intro S hS z hz
          rcases Finset.mem_insert.mp hz with hzv | hzS
          · rw [hzv]
            exact hvE
          · exact hS hzS
        have hCard : (insert v (A ∪ B)).card = (A ∪ B).card + 1 := by
          first
          | exact Finset.card_insert_of_notMem hvU
          | exact Finset.card_insert_of_not_mem hvU
        have hBound : (insert v (A ∪ B)).card ≤ E.card :=
          Finset.card_le_card (insertE hU)
        have hSmaller : E.card - (insert v (A ∪ B)).card < m := by
          omega
        rcases Finset.mem_union.mp hu with huA | huB
        · have hDis : Disjoint (insert v A) B := by
            apply Finset.disjoint_left.mpr
            intro z hz hzB
            rcases Finset.mem_insert.mp hz with hzv | hzA
            · rw [hzv] at hzB
              exact hvB hzB
            · exact (Finset.disjoint_left.mp hAB) hzA hzB
          have hUnion : insert v A ∪ B = insert v (A ∪ B) := by
            ext z
            simp only [Finset.mem_union, Finset.mem_insert, or_assoc]
          have hLt : E.card - (insert v A ∪ B).card < m := by
            rw [hUnion]
            exact hSmaller
          obtain ⟨H, L, hAH, hBL, hRest⟩ :=
            ih _ hLt (insert v A) B rfl (insertE hA) hB
              ⟨v, Finset.mem_insert_self _ _⟩ hBn hDis
              (PaperFour.EnlargeBag.enlarge_bag G A u v hAc huA huv) hBc
          refine ⟨H, L, ?_, hBL, hRest⟩
          intro z hz
          exact hAH (Finset.mem_insert.mpr (Or.inr hz))
        · have hDis : Disjoint A (insert v B) := by
            apply Finset.disjoint_left.mpr
            intro z hzA hz
            rcases Finset.mem_insert.mp hz with hzv | hzB
            · rw [hzv] at hzA
              exact hvA hzA
            · exact (Finset.disjoint_left.mp hAB) hzA hzB
          have hUnion : A ∪ insert v B = insert v (A ∪ B) := by
            ext z
            simp only [Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro (ha | hz | hb)
              · exact Or.inr (Or.inl ha)
              · exact Or.inl hz
              · exact Or.inr (Or.inr hb)
            · rintro (hz | ha | hb)
              · exact Or.inr (Or.inl hz)
              · exact Or.inl ha
              · exact Or.inr (Or.inr hb)
          have hLt : E.card - (A ∪ insert v B).card < m := by
            rw [hUnion]
            exact hSmaller
          obtain ⟨H, L, hAH, hBL, hRest⟩ :=
            ih _ hLt A (insert v B) rfl hA (insertE hB)
              hAn ⟨v, Finset.mem_insert_self _ _⟩ hDis hAc
              (PaperFour.EnlargeBag.enlarge_bag G B u v hBc huB huv)
          refine ⟨H, L, hAH, ?_, hRest⟩
          intro z hz
          exact hBL (Finset.mem_insert.mpr (Or.inr hz))
  obtain ⟨hXn, hYn, hXY, hXc, hYc⟩ := hbags
  exact grow _ X Y rfl hX hY hXn hYn hXY hXc hYc

end PaperFour.ExtendPartition

#print axioms PaperFour.ExtendPartition.extend_partition
