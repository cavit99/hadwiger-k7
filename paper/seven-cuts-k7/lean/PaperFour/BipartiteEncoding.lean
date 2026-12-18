import PaperFour

namespace PaperFour.BipartiteEncoding
open C21 C21.Graph Finset
open scoped Classical
theorem bipartite_encoding : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)), ∀ N : Fin 3 → Finset (Fin 4), ((∀ i j : Fin 4, ¬ G.graph.Adj (t (Fin.castAdd 3 i)) (t (Fin.castAdd 3 j))) ∧ (∀ i j : Fin 3, ¬ G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.natAdd 4 j)))) → (∀ i : Fin 3, ∀ j : Fin 4, G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.castAdd 3 j)) ↔ j ∈ N i) → (let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; (∀ i j : Fin 4, ¬ f (Fin.castAdd 3 i) (Fin.castAdd 3 j)) ∧ (∀ i j : Fin 3, ¬ f (Fin.natAdd 4 i) (Fin.natAdd 4 j)) ∧ (∀ i : Fin 3, ∀ j : Fin 4, f (Fin.natAdd 4 i) (Fin.castAdd 3 j) ↔ j ∈ (if i = 0 then N 0 else if i = 1 then N 1 else N 2))) → let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j) := by
  intro G t E N hparts hAdj hEnc
  let f := fun x y : Fin 7 => (E.contains (x, y) || E.contains (y, x)) = true
  change
    (∀ i j : Fin 4, ¬ f (Fin.castAdd 3 i) (Fin.castAdd 3 j)) ∧
      (∀ i j : Fin 3, ¬ f (Fin.natAdd 4 i) (Fin.natAdd 4 j)) ∧
      (∀ i : Fin 3, ∀ j : Fin 4,
        f (Fin.natAdd 4 i) (Fin.castAdd 3 j) ↔
          j ∈ (if i = 0 then N 0 else if i = 1 then N 1 else N 2)) at hEnc
  obtain ⟨hGleft, hGright⟩ := hparts
  obtain ⟨hfleft, hfright, hfrows⟩ := hEnc
  have hrow (i : Fin 3) :
      (if i = 0 then N 0 else if i = 1 then N 1 else N 2) = N i := by
    fin_cases i <;> first | rfl | (norm_num [Fin.ext_iff] <;> rfl)
  have hcross (i : Fin 3) (j : Fin 4) :
      f (Fin.natAdd 4 i) (Fin.castAdd 3 j) ↔
        G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.castAdd 3 j)) := by
    have h := hfrows i j
    rw [hrow i] at h
    exact h.trans (hAdj i j).symm
  have hsym (x y : Fin 7) : f x y ↔ f y x := by
    simp only [f, Bool.or_comm]
  change ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j)
  intro i
  refine Fin.addCases
    (motive := fun x : Fin (4 + 3) => ∀ y : Fin 7, f x y ↔ G.graph.Adj (t x) (t y))
    ?_ ?_ i
  · intro a j
    refine Fin.addCases
      (motive := fun y : Fin (4 + 3) =>
        f (Fin.castAdd 3 a) y ↔ G.graph.Adj (t (Fin.castAdd 3 a)) (t y))
      ?_ ?_ j
    · intro b
      exact ⟨fun h => (hfleft a b h).elim, fun h => (hGleft a b h).elim⟩
    · intro b
      exact (hsym _ _).trans ((hcross b a).trans ⟨fun h => h.symm, fun h => h.symm⟩)
  · intro a j
    refine Fin.addCases
      (motive := fun y : Fin (4 + 3) =>
        f (Fin.natAdd 4 a) y ↔ G.graph.Adj (t (Fin.natAdd 4 a)) (t y))
      ?_ ?_ j
    · intro b
      exact hcross a b
    · intro b
      exact ⟨fun h => (hfright a b h).elim, fun h => (hGright a b h).elim⟩

end PaperFour.BipartiteEncoding

#print axioms PaperFour.BipartiteEncoding.bipartite_encoding
