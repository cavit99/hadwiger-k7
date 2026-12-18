import PaperFour

namespace PaperFour.PentagonEncoding
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_encoding : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)), ∀ (A B : Finset (Fin 5)) (e : Bool), (∀ i j : Fin 5, G.graph.Adj (t (Fin.castAdd 2 i)) (t (Fin.castAdd 2 j)) ↔ (i + 1 = j ∨ j + 1 = i)) → ((∀ i : Fin 5, (G.graph.Adj (t 5) (t (Fin.castAdd 2 i)) ↔ i ∈ A) ∧ (G.graph.Adj (t 6) (t (Fin.castAdd 2 i)) ↔ i ∈ B)) ∧ (G.graph.Adj (t 5) (t 6) ↔ e = true)) → (let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; (∀ i j : Fin 5, f (Fin.castAdd 2 i) (Fin.castAdd 2 j) ↔ (i + 1 = j ∨ j + 1 = i)) ∧ (∀ i : Fin 5, (f 5 (Fin.castAdd 2 i) ↔ i ∈ A) ∧ (f 6 (Fin.castAdd 2 i) ↔ i ∈ B)) ∧ (f 5 6 ↔ e = true) ∧ ¬ f 5 5 ∧ ¬ f 6 6) → let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j) := by
  intro G t E A B e hCycleG hG hE
  let f : Fin 7 → Fin 7 → Prop :=
    fun x y => (E.contains (x,y) || E.contains (y,x)) = true
  change
    (∀ i j : Fin 5, f (Fin.castAdd 2 i) (Fin.castAdd 2 j) ↔
      (i + 1 = j ∨ j + 1 = i)) ∧
    (∀ i : Fin 5, (f 5 (Fin.castAdd 2 i) ↔ i ∈ A) ∧
      (f 6 (Fin.castAdd 2 i) ↔ i ∈ B)) ∧
    (f 5 6 ↔ e = true) ∧ ¬ f 5 5 ∧ ¬ f 6 6 at hE
  change ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j)
  rcases hG with ⟨hNbrG, hEdgeG⟩
  rcases hE with ⟨hCycleE, hNbrE, hEdgeE, h55, h66⟩
  have h5 (a : Fin 5) : f 5 (Fin.castAdd 2 a) ↔
      G.graph.Adj (t 5) (t (Fin.castAdd 2 a)) :=
    (hNbrE a).1.trans (hNbrG a).1.symm
  have h6 (a : Fin 5) : f 6 (Fin.castAdd 2 a) ↔
      G.graph.Adj (t 6) (t (Fin.castAdd 2 a)) :=
    (hNbrE a).2.trans (hNbrG a).2.symm
  have h56 : f 5 6 ↔ G.graph.Adj (t 5) (t 6) :=
    hEdgeE.trans hEdgeG.symm
  have fSymm (i j : Fin 7) : f i j ↔ f j i := by
    simp only [f, Bool.or_comm]
  have flip {i j : Fin 7} (h : f i j ↔ G.graph.Adj (t i) (t j)) :
      f j i ↔ G.graph.Adj (t j) (t i) := by
    constructor
    · intro hj
      exact (h.mp ((fSymm j i).mp hj)).symm
    · intro hj
      exact (fSymm i j).mp (h.mpr hj.symm)
  have diag (i : Fin 7) (hi : ¬ f i i) : f i i ↔ G.graph.Adj (t i) (t i) := by
    have hn : ¬ G.graph.Adj (t i) (t i) := by
      first
      | exact G.graph.loopless.irrefl (t i)
      | exact G.graph.loopless.irrefl
      | simp
    exact ⟨fun h => (hi h).elim, fun h => (hn h).elim⟩
  have indexCases : ∀ i : Fin 7,
      (∃ a : Fin 5, i = Fin.castAdd 2 a) ∨ i = 5 ∨ i = 6 := by
    refine Fin.addCases (m := 5) (n := 2) ?_ ?_
    · intro a
      exact Or.inl ⟨a, rfl⟩
    · intro a
      fin_cases a
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  intro i j
  rcases indexCases i with ⟨a, ha⟩ | hi5 | hi6
  · rw [ha]
    rcases indexCases j with ⟨b, hb⟩ | hj5 | hj6
    · rw [hb]
      exact (hCycleE a b).trans (hCycleG a b).symm
    · rw [hj5]
      exact flip (h5 a)
    · rw [hj6]
      exact flip (h6 a)
  · rw [hi5]
    rcases indexCases j with ⟨b, hb⟩ | hj5 | hj6
    · rw [hb]
      exact h5 b
    · rw [hj5]
      exact diag 5 h55
    · rw [hj6]
      exact h56
  · rw [hi6]
    rcases indexCases j with ⟨b, hb⟩ | hj5 | hj6
    · rw [hb]
      exact h6 b
    · rw [hj5]
      exact flip h56
    · rw [hj6]
      exact diag 6 h66

end PaperFour.PentagonEncoding

#print axioms PaperFour.PentagonEncoding.pentagon_encoding
