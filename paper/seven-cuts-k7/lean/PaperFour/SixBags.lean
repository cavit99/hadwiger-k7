import PaperFour

namespace PaperFour.SixBags
open C21 C21.Graph Finset
open scoped Classical
theorem six_bags : ∀ (G : Graph) (X : Finset (Fin G.n)) (t : Fin 6 → Fin G.n), Function.Injective t → (∀ x, x ∈ X ↔ ∃ i, t i = x) → (Xᶜ : Finset (Fin G.n)).Nonempty → (∀ u ∈ (Xᶜ), ∀ v ∈ (Xᶜ), Within G.graph (fun z => z ∈ (Xᶜ)) u v) → let M := fun i : Fin 7 => if h : i.val < 6 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else Xᶜ; (∀ i, (M i).Nonempty) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) := by
  classical
  intro G X t ht hX hne hconn
  let M := fun i : Fin 7 =>
    if h : i.val < 6 then ({t ⟨i.val, h⟩} : Finset (Fin G.n)) else Xᶜ
  change (∀ i, (M i).Nonempty) ∧
    (∀ i, ∀ u ∈ M i, ∀ v ∈ M i, Within G.graph (fun z => z ∈ M i) u v) ∧
    (∀ i j, i ≠ j → Disjoint (M i) (M j))
  have hroot (i : Fin 7) (hi : i.val < 6) :
      M i = {t ⟨i.val, hi⟩} := by
    simp only [M, dif_pos hi]
  have hextra (i : Fin 7) (hi : ¬ i.val < 6) : M i = Xᶜ := by
    simp only [M, dif_neg hi]
  have hdisj (a : Fin 6) :
      Disjoint ({t a} : Finset (Fin G.n)) Xᶜ := by
    refine Finset.disjoint_left.2 ?_
    intro x hs hc
    exact (Finset.mem_compl.mp hc) ((hX x).2 ⟨a, (Finset.mem_singleton.mp hs).symm⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < 6
    · rw [hroot i hi]
      exact ⟨t ⟨i.val, hi⟩, by simp⟩
    · rw [hextra i hi]
      exact hne
  · intro i
    by_cases hi : i.val < 6
    · rw [hroot i hi]
      intro u hu v hv
      have huv : u = v :=
        (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm
      rw [← huv]
      exact Within.refl hu
    · rw [hextra i hi]
      exact hconn
  · intro i j hij
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
    · rw [hroot i hi, hroot j hj]
      refine Finset.disjoint_left.2 ?_
      intro x hxi hxj
      have he : t ⟨i.val, hi⟩ = t ⟨j.val, hj⟩ :=
        (Finset.mem_singleton.mp hxi).symm.trans (Finset.mem_singleton.mp hxj)
      apply hij
      apply Fin.ext
      exact congrArg (fun k : Fin 6 => k.val) (ht he)
    · rw [hroot i hi, hextra j hj]
      exact hdisj ⟨i.val, hi⟩
    · rw [hextra i hi, hroot j hj]
      exact (hdisj ⟨j.val, hj⟩).symm
    · exfalso
      apply hij
      apply Fin.ext
      have hi7 := i.isLt
      have hj7 := j.isLt
      omega

end PaperFour.SixBags

#print axioms PaperFour.SixBags.six_bags
