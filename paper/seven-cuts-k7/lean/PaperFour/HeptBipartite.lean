import PaperFour

namespace PaperFour.HeptBipartite
open C21 C21.Graph Finset
open scoped Classical
theorem hept_bipartite : ∀ (G : Graph) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) → let U := ([2,3,5,6] : List (Fin 7)).toFinset.image t; let D := ([0,1,4] : List (Fin 7)).toFinset.image t; D.card = 3 ∧ U.card = 4 ∧ Disjoint D U ∧ D ∪ U = univ.image t ∧ ∃ p : Fin G.n → Bool, ∀ x ∈ U, ∀ y ∈ U, G.graph.Adj x y → p x ≠ p y := by
  intro G t ht hcycle
  let I := ([2,3,5,6] : List (Fin 7)).toFinset
  let J := ([0,1,4] : List (Fin 7)).toFinset
  change (J.image t).card = 3 ∧ (I.image t).card = 4 ∧
    Disjoint (J.image t) (I.image t) ∧
    J.image t ∪ I.image t = univ.image t ∧
    ∃ p : Fin G.n → Bool,
      ∀ x ∈ I.image t, ∀ y ∈ I.image t, G.graph.Adj x y → p x ≠ p y
  have hJ : J.card = 3 := by
    dsimp only [J] <;> decide
  have hI : I.card = 4 := by
    dsimp only [I] <;> decide
  have hdis : Disjoint J I := by
    dsimp only [J, I] <;> decide
  have hcover : J ∪ I = univ := by
    dsimp only [J, I] <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.card_image_of_injective J ht] using hJ
  · simpa only [Finset.card_image_of_injective I ht] using hI
  · refine Finset.disjoint_left.mpr ?_
    intro x hxJ hxI
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxJ
    obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hxI
    have hij : i = j := ht (hix.trans hjx.symm)
    rw [← hij] at hj
    exact Finset.disjoint_left.mp hdis hi hj
  · rw [← Finset.image_union, hcover]
  · let c : Fin 7 → Bool := fun i => decide (i = 2 ∨ i = 3)
    have hclass : ∀ i j : Fin 7, i ∈ I → j ∈ I → c i = c j →
        i = j ∨ (i + 1 = j ∨ j + 1 = i) := by
      dsimp only [I, c] <;> decide
    let p : Fin G.n → Bool := fun x => decide (x = t 2 ∨ x = t 3)
    have hp (i : Fin 7) : p (t i) = c i := by
      have he : (t i = t 2 ∨ t i = t 3) ↔ (i = 2 ∨ i = 3) :=
        or_congr ht.eq_iff ht.eq_iff
      change decide (t i = t 2 ∨ t i = t 3) = decide (i = 2 ∨ i = 3)
      by_cases h : i = 2 ∨ i = 3
      · exact (decide_eq_true (he.mpr h)).trans (decide_eq_true h).symm
      · have hn : ¬ (t i = t 2 ∨ t i = t 3) := fun h' => h (he.mp h')
        exact (decide_eq_false_iff_not.mpr hn).trans
          (decide_eq_false_iff_not.mpr h).symm
    refine ⟨p, ?_⟩
    intro x hx y hy e hxy
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hy
    rw [← hix, ← hjy] at e hxy
    rw [hp i, hp j] at hxy
    rcases hclass i j hi hj hxy with hij | hc
    · rw [← hij] at e
      exact G.graph.loopless.irrefl _ e
    · have hn := (hcycle i j).mpr hc
      change t i ≠ t j ∧ ¬ G.graph.Adj (t i) (t j) at hn
      exact hn.2 e

end PaperFour.HeptBipartite

#print axioms PaperFour.HeptBipartite.hept_bipartite
