import PaperFour

namespace PaperFour.HeptMergeConnected
open C21 C21.Graph Finset
open scoped Classical
theorem hept_merge_connected : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B W : Finset (Fin G.n)) (P Q : Fin 7 → Finset (Fin G.n)) (X Y Z R : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → let side := fun (A : Finset (Fin G.n)) (M : Fin 7 → Finset (Fin G.n)) (X Y : Finset (Fin G.n)) => (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A ∧ (t i ∈ W → M i = {t i})) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ X ⊆ A ∧ Y ⊆ A ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i, Disjoint (M i) X ∧ Disjoint (M i) Y) ∧ (∀ i, (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i, t i ∉ W → (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)); side A P X Y → side B Q Z R → let M := fun i => P i ∪ Q i; (∀ i, t i ∈ M i) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) := by
  classical
  intro G t A B W P Q X Y Z R ht hAB hout
  dsimp only
  intro hP hQ
  have hcross : ∀ i j, i ≠ j → Disjoint (P i) (Q j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_insert.mp ((hP.1 i).2.1 ha) with hai | haA
    · rcases Finset.mem_insert.mp ((hQ.1 j).2.1 hb) with haj | haB
      · exact hij (ht (hai.symm.trans haj))
      · exact (hout i).2 (hai ▸ haB)
    · rcases Finset.mem_insert.mp ((hQ.1 j).2.1 hb) with haj | haB
      · exact (hout j).1 (haj ▸ haA)
      · exact Finset.disjoint_left.mp hAB haA haB
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact Finset.mem_union.mpr (Or.inl (hP.1 i).1)
  · intro i u hu v hv
    have toRoot : ∀ a ∈ P i ∪ Q i,
        Within G.graph (fun z => z ∈ P i ∪ Q i) a (t i) := by
      intro a ha
      rcases Finset.mem_union.mp ha with hp | hq
      · exact ((hP.2.2.1 i) a hp (t i) (hP.1 i).1).mono
          (fun _ hz => Finset.mem_union.mpr (Or.inl hz))
      · exact ((hQ.2.2.1 i) a hq (t i) (hQ.1 i).1).mono
          (fun _ hz => Finset.mem_union.mpr (Or.inr hz))
    exact (toRoot u hu).trans (toRoot v hv).reverse
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_union.mp ha with hpi | hqi
    · rcases Finset.mem_union.mp hb with hpj | hqj
      · exact Finset.disjoint_left.mp (hP.2.1 i j hij) hpi hpj
      · exact Finset.disjoint_left.mp (hcross i j hij) hpi hqj
    · rcases Finset.mem_union.mp hb with hpj | hqj
      · exact Finset.disjoint_left.mp (hcross j i hij.symm) hpj hqi
      · exact Finset.disjoint_left.mp (hQ.2.1 i j hij) hqi hqj

end PaperFour.HeptMergeConnected

#print axioms PaperFour.HeptMergeConnected.hept_merge_connected
