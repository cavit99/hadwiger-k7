import PaperFour.PairFinish

namespace PaperFour.DenseFullSideStarPairMinor
open C21 C21.Graph Finset
open scoped Classical
theorem dense_full_side_star_pair_minor : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B : Finset (Fin G.n)) (s u v : Fin 7), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ A, G.graph.Adj (t i) x) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → u ≠ v → G.graph.Adj (t u) (t v) → let sees := fun i j : Fin 7 => i = s ∨ j = s ∨ G.graph.Adj (t i) (t j); (∀ i j : Fin 7, i ≠ j → i ≠ u → i ≠ v → j ≠ u → j ≠ v → sees i j) → (∀ i : Fin 7, i ≠ u → i ≠ v → sees i u ∨ sees i v) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G t A B s u v ht hAB hout hAconn hBconn hAcontact hBcontact huv huvAdj
  dsimp only
  intro hclique hpair
  let X : Fin 7 → Finset (Fin G.n) := fun i =>
    if i = s then insert (t s) A else {t i}
  have hmem (i : Fin 7) (x : Fin G.n) :
      x ∈ X i ↔ x = t i ∨ (i = s ∧ x ∈ A) := by
    by_cases hi : i = s
    · subst i
      simp [X]
    · simp [X, hi]
  have hroot (i : Fin 7) : t i ∈ X i :=
    (hmem i (t i)).2 (Or.inl rfl)
  have hdisj (i j : Fin 7) (hij : i ≠ j) : Disjoint (X i) (X j) := by
    apply Finset.disjoint_left.2
    intro x hxi hxj
    rcases (hmem i x).1 hxi with hxi' | ⟨his, hxA⟩
    · rcases (hmem j x).1 hxj with hxj' | ⟨_, hxA⟩
      · exact hij (ht (hxi'.symm.trans hxj'))
      · exact (hout i).1 (hxi' ▸ hxA)
    · rcases (hmem j x).1 hxj with hxj' | ⟨hjs, _⟩
      · exact (hout j).1 (hxj' ▸ hxA)
      · exact hij (his.trans hjs.symm)
  have hXB (i : Fin 7) : Disjoint (X i) B := by
    apply Finset.disjoint_left.2
    intro x hx hxB
    rcases (hmem i x).1 hx with hxt | ⟨_, hxA⟩
    · exact (hout i).2 (hxt ▸ hxB)
    · exact Finset.disjoint_left.1 hAB hxA hxB
  have hreach (i : Fin 7) (x : Fin G.n) (hx : x ∈ X i) :
      Within G.graph (fun z => z ∈ X i) (t i) x := by
    rcases (hmem i x).1 hx with hxt | ⟨his, hxA⟩
    · rw [hxt]
      exact Within.refl (hroot i)
    · subst i
      obtain ⟨a, ha, hsa⟩ := hAcontact s
      have hstep : Within G.graph (fun z => z ∈ X s) (t s) a :=
        Within.step (Within.refl (hroot s)) hsa ((hmem s a).2 (Or.inr ⟨rfl, ha⟩))
      exact hstep.trans ((hAconn a ha x hxA).mono
        (fun z hz => (hmem s z).2 (Or.inr ⟨rfl, hz⟩)))
  have hconn (i : Fin 7) (x : Fin G.n) (hx : x ∈ X i)
      (y : Fin G.n) (hy : y ∈ X i) : Within G.graph (fun z => z ∈ X i) x y :=
    (hreach i x hx).reverse.trans (hreach i y hy)
  have hcontact (i j : Fin 7) (h : i = s ∨ j = s ∨ G.graph.Adj (t i) (t j)) :
      ∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y := by
    rcases h with his | hjs | hadj
    · subst i
      obtain ⟨a, ha, hja⟩ := hAcontact j
      exact ⟨a, (hmem s a).2 (Or.inr ⟨rfl, ha⟩), t j, hroot j, hja.symm⟩
    · subst j
      obtain ⟨a, ha, hia⟩ := hAcontact i
      exact ⟨t i, hroot i, a, (hmem s a).2 (Or.inr ⟨rfl, ha⟩), hia⟩
    · exact ⟨t i, hroot i, t j, hroot j, hadj⟩
  refine PaperFour.PairFinish.pair_finish G t X B ht hroot hdisj hconn hXB
    hBconn hBcontact u v huv ⟨t u, hroot u, t v, hroot v, huvAdj⟩ ?_ ?_
  · intro i j hij hiu hiv hju hjv
    exact hcontact i j (hclique i j hij hiu hiv hju hjv)
  · intro i hiu hiv
    rcases hpair i hiu hiv with hi | hi
    · exact Or.inl (hcontact i u hi)
    · exact Or.inr (hcontact i v hi)

end PaperFour.DenseFullSideStarPairMinor

#print axioms PaperFour.DenseFullSideStarPairMinor.dense_full_side_star_pair_minor
