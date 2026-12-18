import PaperFour

namespace PaperFour.HeptBags10
open C21 C21.Graph Finset
open scoped Classical
theorem hept_bags_10 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z : Finset (Fin G.n)), Function.Injective t → (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) → (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) → (Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i, t i ∉ Z)) → Disjoint X Y → Disjoint X Z → Disjoint Y Z → let B := fun i : Fin 10 => if h : i.val < 7 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else if i.val = 7 then X else if i.val = 8 then Y else Z; (∀ i, (B i).Nonempty) ∧ (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  classical
  intro G t X Y Z ht hX hY hZ hXY hXZ hYZ
  rcases hX with ⟨hXne, hXconn, hXt⟩
  rcases hY with ⟨hYne, hYconn, hYt⟩
  rcases hZ with ⟨hZne, hZconn, hZt⟩
  let B : Fin 10 → Finset (Fin G.n) := fun i =>
    if h : i.val < 7 then {t ⟨i.val, h⟩}
    else if i.val = 7 then X else if i.val = 8 then Y else Z
  change (∀ i, (B i).Nonempty) ∧
    (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j))
  have hsmall (i : Fin 10) (hi : i.val < 7) : B i = {t ⟨i.val, hi⟩} := by
    simp [B, hi]
  have hlarge (i : Fin 10) (hi : ¬ i.val < 7) :
      (i.val = 7 ∧ B i = X) ∨ (i.val = 8 ∧ B i = Y) ∨ (i.val = 9 ∧ B i = Z) := by
    by_cases h7 : i.val = 7
    · exact Or.inl ⟨h7, by simp [B, hi, h7]⟩
    · by_cases h8 : i.val = 8
      · exact Or.inr (Or.inl ⟨h8, by simp [B, hi, h7, h8]⟩)
      · have hib : i.val < 10 := i.isLt
        exact Or.inr (Or.inr ⟨by omega, by simp [B, hi, h7, h8]⟩)
  have hgood (i : Fin 10) :
      (B i).Nonempty ∧
        (∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) := by
    by_cases hi : i.val < 7
    · rw [hsmall i hi]
      refine ⟨⟨t ⟨i.val, hi⟩, by simp⟩, ?_⟩
      intro x hx y hy
      have hxy : x = y :=
        (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
      rw [hxy]
      exact Within.refl hy
    · rcases hlarge i hi with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩
      · rw [ei]
        exact ⟨hXne, hXconn⟩
      · rw [ei]
        exact ⟨hYne, hYconn⟩
      · rw [ei]
        exact ⟨hZne, hZconn⟩
  have havoid (i : Fin 10) (hi : ¬ i.val < 7) (a : Fin 7) : t a ∉ B i := by
    rcases hlarge i hi with ⟨_, ei⟩ | ⟨_, ei⟩ | ⟨_, ei⟩
    · rw [ei]
      exact hXt a
    · rw [ei]
      exact hYt a
    · rw [ei]
      exact hZt a
  have hordered (i j : Fin 10) (hij : i.val < j.val) : Disjoint (B i) (B j) := by
    by_cases hi : i.val < 7
    · by_cases hj : j.val < 7
      · rw [hsmall i hi, hsmall j hj]
        apply Finset.disjoint_left.mpr
        intro v hv hw
        have he : (⟨i.val, hi⟩ : Fin 7) = ⟨j.val, hj⟩ :=
          ht ((Finset.mem_singleton.mp hv).symm.trans (Finset.mem_singleton.mp hw))
        have heval : i.val = j.val := congrArg (fun a : Fin 7 => a.val) he
        omega
      · rw [hsmall i hi]
        apply Finset.disjoint_left.mpr
        intro v hv hw
        have he : v = t ⟨i.val, hi⟩ := Finset.mem_singleton.mp hv
        rw [he] at hw
        exact havoid j hj ⟨i.val, hi⟩ hw
    · have hj : ¬ j.val < 7 := by omega
      rcases hlarge i hi with ⟨hi7, ei⟩ | ⟨hi8, ei⟩ | ⟨hi9, ei⟩
      · rcases hlarge j hj with ⟨hj7, ej⟩ | ⟨hj8, ej⟩ | ⟨hj9, ej⟩
        · omega
        · rw [ei, ej]
          exact hXY
        · rw [ei, ej]
          exact hXZ
      · rcases hlarge j hj with ⟨hj7, ej⟩ | ⟨hj8, ej⟩ | ⟨hj9, ej⟩
        · omega
        · omega
        · rw [ei, ej]
          exact hYZ
      · rcases hlarge j hj with ⟨hj7, ej⟩ | ⟨hj8, ej⟩ | ⟨hj9, ej⟩ <;> omega
  refine ⟨fun i => (hgood i).1, fun i => (hgood i).2, ?_⟩
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact hordered i j h
  · exact (hordered j i h).symm

end PaperFour.HeptBags10

#print axioms PaperFour.HeptBags10.hept_bags_10
