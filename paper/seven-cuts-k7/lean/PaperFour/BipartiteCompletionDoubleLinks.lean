import PaperFour.ArrayDoubleSymmetric

namespace PaperFour.BipartiteCompletionDoubleLinks
open C21 C21.Graph Finset
open scoped Classical
private theorem completion_rows_certificate
    (M : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4))
    (hM : M ∈
      ([({0,1},{0,1,2,3},{0,1,2,3}),({0,1,2},{0,1,3},{0,1,2,3}),
        ({0,1},{0,1,2},{0,1,2,3}),({0,1},{0,2,3},{0,1,2,3}),
        ({0,1},{0,2},{0,1,2,3}),({0,1},{0,2,3},{1,2,3}),
        ({0},{0,1,2,3},{0,1,2,3}),({0},{0,1,2},{0,1,2,3}),
        ({0},{1,2,3},{0,1,2,3}),({0,1,2},{0,1,3},{0,2,3})] :
        List (Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4)))) :
    let R : Fin 3 → Finset (Fin 4) :=
      fun i => if i = 0 then M.1 else if i = 1 then M.2.1 else M.2.2
    (∀ j : Fin 4, ∃ i : Fin 3, j ∈ R i) ∧
      (∀ (c : Fin 3) (j j' : Fin 4), j ≠ j' →
        (∀ i : Fin 3, j ∈ R i ↔ i = c) →
        ¬ (∀ i : Fin 3, j' ∈ R i ↔ i = c)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with h | h | h | h | h | h | h | h | h | h <;>
    subst M <;> decide

theorem bipartite_completion_double_links : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)) (r : Fin 3 → Fin 7) (s : Fin 4 → Fin 7) (f : Fin 7 → Fin 7 → Bool) (N : Fin 3 → Finset (Fin 4)), Function.Injective r → Function.Injective s → (∀ i j, r i ≠ s j) → (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → (∀ i j, f (r i) (s j) = true ↔ j ∈ N i) → (N 0,N 1,N 2) ∈ ([({0,1},{0,1,2,3},{0,1,2,3}),({0,1,2},{0,1,3},{0,1,2,3}),({0,1},{0,1,2},{0,1,2,3}),({0,1},{0,2,3},{0,1,2,3}),({0,1},{0,2},{0,1,2,3}),({0,1},{0,2,3},{1,2,3}),({0},{0,1,2,3},{0,1,2,3}),({0},{0,1,2},{0,1,2,3}),({0},{1,2,3},{0,1,2,3}),({0,1,2},{0,1,3},{0,2,3})] : List (Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4))) → let linked := fun (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → f i j = true → [a,b,c,d].any (f k) = false) → ∀ (a b c : Fin 3) (j k l : Fin 4), [a,b,c].Nodup → [j,k,l].Nodup → j ∈ N a → k ∈ N b → l ∈ N c → linked (r a) (s j) (r b) (s k) := by
  intro G t A r s f N hr hs hrs hf hN hTable
  have hRow (i : Fin 3) :
      (if i = 0 then N 0 else if i = 1 then N 1 else N 2) = N i := by
    fin_cases i <;> rfl
  have hRows :
      (∀ j : Fin 4, ∃ i : Fin 3, j ∈ N i) ∧
        (∀ (c : Fin 3) (j j' : Fin 4), j ≠ j' →
          (∀ i : Fin 3, j ∈ N i ↔ i = c) →
          ¬ (∀ i : Fin 3, j' ∈ N i ↔ i = c)) := by
    simpa only [hRow] using completion_rows_certificate (N 0, N 1, N 2) hTable
  have hNonempty : ∀ j : Fin 4, ∃ i : Fin 3, f (r i) (s j) = true := by
    simpa only [hN] using hRows.1
  have hSingleton : ∀ (c : Fin 3) (j j' : Fin 4), j ≠ j' →
      (∀ i : Fin 3, f (r i) (s j) = true ↔ i = c) →
      ¬ (∀ i : Fin 3, f (r i) (s j') = true ↔ i = c) := by
    simpa only [hN] using hRows.2
  have hSymm (i j : Fin 7) : f i j = f j i := by
    by_cases hij : i = j
    · rw [hij]
    · have hiff : f i j = true ↔ f j i = true := by
        rw [hf i j hij, hf j i (Ne.symm hij)]
        constructor <;> intro hn e <;> exact hn e.symm
      cases h₁ : f i j <;> cases h₂ : f j i <;>
        first | rfl | simp [h₁, h₂] at hiff
  dsimp only
  intro hLink a b c j k l habc hjkl haj hbk hcl
  have hCols : j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    simpa [List.nodup_cons, not_or, and_assoc] using hjkl
  exact PaperFour.ArrayDoubleSymmetric.array_double_symmetric G t A r s f
    hSymm hr hs hrs hLink hNonempty hSingleton a b c j k habc hCols.1
    ((hN a j).2 haj) ((hN b k).2 hbk)
    ⟨l, Ne.symm hCols.2.1, Ne.symm hCols.2.2, (hN c l).2 hcl⟩

end PaperFour.BipartiteCompletionDoubleLinks

#print axioms PaperFour.BipartiteCompletionDoubleLinks.bipartite_completion_double_links
