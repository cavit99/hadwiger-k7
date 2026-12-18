import PaperFour.BipartiteDoubleWitness

namespace PaperFour.ArrayDoubleSymmetric
open C21 C21.Graph Finset
open scoped Classical
theorem array_double_symmetric : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)) (r : Fin 3 → Fin 7) (s : Fin 4 → Fin 7) (f : Fin 7 → Fin 7 → Bool), (∀ i j, f i j = f j i) → Function.Injective r → Function.Injective s → (∀ i j, r i ≠ s j) → let N := fun (i : Fin 3) (j : Fin 4) => f (r i) (s j) = true; let linked := fun (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked a b c d → f i j = true → [a,b,c,d].any (f k) = false) → (∀ l, ∃ i, N i l) → (∀ c : Fin 3, ∀ l l' : Fin 4, l ≠ l' → (∀ i, N i l ↔ i = c) → ¬ (∀ i, N i l' ↔ i = c)) → ∀ (a b c : Fin 3) (j k : Fin 4), [a,b,c].Nodup → j ≠ k → N a j → N b k → (∃ l : Fin 4, l ≠ j ∧ l ≠ k ∧ N c l) → linked (r a) (s j) (r b) (s k) := by
  intro G t A r s f hsym hr hs hrs
  dsimp only
  intro hrestrict hcover hunique a b c j k habc hjk haj hbk hc
  let N : Fin 3 → Fin 4 → Prop := fun i l => f (r i) (s l) = true
  obtain ⟨l, m, hlj, hlk, hmj, hmk, hlm, hcl, hother⟩ :=
    PaperFour.BipartiteDoubleWitness.bipartite_double_witness
      N a b c j k habc hjk haj hbk hc hcover (hunique c)
  have hab : a ≠ b := by
    intro h
    exact (List.nodup_cons.mp habc).1 (by simp [h])
  have hac : a ≠ c := by
    intro h
    exact (List.nodup_cons.mp habc).1 (by simp [h])
  have hbc : b ≠ c := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp habc).2).1 (by simp [h])
  have hsr (i : Fin 4) (p : Fin 3) : s i ≠ r p := (hrs p i).symm
  have hnodup : [r a, s j, r b, s k, r c, s l, s m].Nodup := by
    simp [List.nodup_cons, List.mem_cons, not_or, hrs, hsr, hr.eq_iff, hs.eq_iff,
      hab, hac, hbc, hjk, hlj.symm, hlk.symm, hmj.symm, hmk.symm, hlm]
  apply Classical.byContradiction
  intro hfail
  have hnone := hrestrict (r a) (s j) (r b) (s k) (r c) (s l) (s m) hnodup hfail hcl
  rcases hother with ham | hbm
  · have hma : f (s m) (r a) = true := (hsym (s m) (r a)).trans ham
    simpa [List.any, hma] using hnone
  · have hmb : f (s m) (r b) = true := (hsym (s m) (r b)).trans hbm
    simpa [List.any, hmb] using hnone

end PaperFour.ArrayDoubleSymmetric

#print axioms PaperFour.ArrayDoubleSymmetric.array_double_symmetric
