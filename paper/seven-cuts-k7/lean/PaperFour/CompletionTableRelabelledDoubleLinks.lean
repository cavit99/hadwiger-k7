import PaperFour.ArrayDoubleSymmetric

namespace PaperFour.CompletionTableRelabelledDoubleLinks
open C21 C21.Graph Finset
open scoped Classical
theorem completion_table_relabelled_double_links : ∀ (G : Graph) (A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (f : Fin 7 → Fin 7 → Bool) (N : List (List (Fin 4))) (p : List (Fin 7)), Function.Injective t → (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → (N,p) ∈ ([([[0,1],[0,1,2,3],[0,1,2,3]],[4,5,2,3,0,1,6]), ([[0,1,2],[0,1,3],[0,1,2,3]],[4,5,2,3,0,1,6]), ([[0,1],[0,1,2],[0,1,2,3]],[4,5,3,2,0,1,6]), ([[0,1],[0,2,3],[0,1,2,3]],[5,2,3,4,0,1,6]), ([[0,1],[0,2],[0,1,2,3]],[5,3,4,2,0,1,6]), ([[0,1],[0,2,3],[1,2,3]],[0,3,4,5,1,2,6]), ([[0],[0,1,2,3],[0,1,2,3]],[5,2,3,4,0,1,6]), ([[0],[0,1,2],[0,1,2,3]],[5,3,4,2,0,1,6]), ([[0],[1,2,3],[0,1,2,3]],[2,3,4,5,0,1,6]), ([[0,1,2],[0,1,3],[0,2,3]],[4,3,2,1,0,5,6])] : List (List (List (Fin 4)) × List (Fin 7))) → let r := fun i : Fin 3 => p.getD (4 + i.val) 0; let s := fun j : Fin 4 => p.getD j.val 0; let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ (i : Fin 3) (j : Fin 4), f (r i) (s j) = true ↔ j ∈ N.getD i.val []) → (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → f i j = true → [a,b,c,d].any (f k) = false) → ∀ (a b c : Fin 3) (j k : Fin 4), [a,b,c].Nodup → j ≠ k → j ∈ N.getD a.val [] → k ∈ N.getD b.val [] → (∃ l : Fin 4, l ≠ j ∧ l ≠ k ∧ l ∈ N.getD c.val []) → linked (r a) (s j) (r b) (s k) := by
  intro G A t f N p _ hf htable
  let hit := fun (rows : List (List (Fin 4))) (i : Fin 3) (l : Fin 4) =>
    decide (l ∈ rows.getD i.val [])
  let support := fun (rows : List (List (Fin 4))) (l : Fin 4) =>
    [hit rows 0 l, hit rows 1 l, hit rows 2 l]
  let one := fun c : Fin 3 =>
    [decide ((0 : Fin 3) = c), decide ((1 : Fin 3) = c), decide ((2 : Fin 3) = c)]
  have hcert :
      (∀ i i' : Fin 3, p.getD (4 + i.val) 0 = p.getD (4 + i'.val) 0 → i = i') ∧
      (∀ j j' : Fin 4, p.getD j.val 0 = p.getD j'.val 0 → j = j') ∧
      (∀ (i : Fin 3) (j : Fin 4), p.getD (4 + i.val) 0 ≠ p.getD j.val 0) ∧
      (∀ l : Fin 4, hit N 0 l = true ∨ hit N 1 l = true ∨ hit N 2 l = true) ∧
      (∀ (c : Fin 3) (l l' : Fin 4), l ≠ l' →
        support N l = one c → support N l' ≠ one c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htable
    rcases htable with
      ⟨hN, hp⟩ | ⟨hN, hp⟩ | ⟨hN, hp⟩ | ⟨hN, hp⟩ | ⟨hN, hp⟩ |
      ⟨hN, hp⟩ | ⟨hN, hp⟩ | ⟨hN, hp⟩ | ⟨hN, hp⟩ | ⟨hN, hp⟩
    all_goals
      subst N
      subst p
      dsimp only [support, one, hit]
      decide
  obtain ⟨hr, hs, hrs, hhit, hsingle⟩ := hcert
  have hsym : ∀ i j : Fin 7, f i j = f j i := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · have hiff : f i j = true ↔ f j i = true := by
        rw [hf i j hij, hf j i (Ne.symm hij)]
        exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
      cases h₁ : f i j <;> cases h₂ : f j i <;>
        simp [h₁, h₂] at hiff ⊢
  intro r s linked hN hobs a b c j k habc hjk haj hbk hcl
  refine ArrayDoubleSymmetric.array_double_symmetric G t A r s f
    hsym hr hs hrs hobs ?_ ?_ a b c j k habc hjk ((hN a j).2 haj) ((hN b k).2 hbk) ?_
  · intro l
    have transfer (i : Fin 3) (hi : hit N i l = true) : f (r i) (s l) = true :=
      (hN i l).2 (of_decide_eq_true hi)
    rcases hhit l with h₀ | h₁ | h₂
    · exact ⟨0, transfer 0 h₀⟩
    · exact ⟨1, transfer 1 h₁⟩
    · exact ⟨2, transfer 2 h₂⟩
  · intro c l l' hne hl hl'
    have encode (m : Fin 4) (hm : ∀ i : Fin 3, f (r i) (s m) = true ↔ i = c) :
        support N m = one c := by
      have he (i : Fin 3) : hit N i m = decide (i = c) := by
        have hi := (hN i m).symm.trans (hm i)
        have hd : hit N i m = true ↔ decide (i = c) = true := by
          simpa only [hit, decide_eq_true_eq] using hi
        cases h₁ : hit N i m <;> cases h₂ : decide (i = c) <;>
          simp [h₁, h₂] at hd ⊢
      simp only [support, one, he 0, he 1, he 2]
    exact hsingle c l l' hne (encode l hl) (encode l' hl')
  · obtain ⟨l, hlj, hlk, hl⟩ := hcl
    exact ⟨l, hlj, hlk, (hN c l).2 hl⟩

end PaperFour.CompletionTableRelabelledDoubleLinks

#print axioms PaperFour.CompletionTableRelabelledDoubleLinks.completion_table_relabelled_double_links
