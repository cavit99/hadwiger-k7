import PaperFour

namespace PaperFour.HeptBags11
open C21 C21.Graph Finset
open scoped Classical
theorem hept_bags_11 : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y Z W : Finset (Fin G.n)), Function.Injective t → (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) → (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) → (Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i, t i ∉ Z)) → (W.Nonempty ∧ (∀ u ∈ W, ∀ v ∈ W, Within G.graph (fun z => z ∈ W) u v) ∧ (∀ i, t i ∉ W)) → Disjoint X Y → Disjoint X Z → Disjoint X W → Disjoint Y Z → Disjoint Y W → Disjoint Z W → let B := fun i : Fin 11 => if h : i.val < 7 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else W; (∀ i, (B i).Nonempty) ∧ (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  intro G t X Y Z W ht hX hY hZ hW hXY hXZ hXW hYZ hYW hZW
  let B : Fin 11 → Finset (Fin G.n) := fun i =>
    if h : i.val < 7 then {t ⟨i.val, h⟩}
    else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else W
  change (∀ i, (B i).Nonempty) ∧
    (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j))
  have hterminal (i : Fin 11) (hi : i.val < 7) : B i = {t ⟨i.val, hi⟩} := by
    simp [B, hi]
  have htail (i : Fin 11) (hi : ¬ i.val < 7) :
      i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by
    have hib := i.isLt
    omega
  have hgoodTail (i : Fin 11) (hi : ¬ i.val < 7) :
      (B i).Nonempty ∧
        (∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) ∧
        (∀ k, t k ∉ B i) := by
    rcases htail i hi with e | e | e | e
    · simpa [B, e] using hX
    · simpa [B, e] using hY
    · simpa [B, e] using hZ
    · simpa [B, e] using hW
  have hgood (i : Fin 11) :
      (B i).Nonempty ∧
        (∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) := by
    by_cases hi : i.val < 7
    · rw [hterminal i hi]
      refine ⟨⟨t ⟨i.val, hi⟩, Finset.mem_singleton_self _⟩, ?_⟩
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact Within.refl (Finset.mem_singleton_self _)
    · exact ⟨(hgoodTail i hi).1, (hgoodTail i hi).2.1⟩
  have hordered (i j : Fin 11) (hij : i.val < j.val) :
      Disjoint (B i) (B j) := by
    by_cases hi : i.val < 7
    · rw [hterminal i hi]
      apply Finset.disjoint_left.mpr
      intro x hx hxj
      rw [Finset.mem_singleton.mp hx] at hxj
      by_cases hj : j.val < 7
      · rw [hterminal j hj] at hxj
        have he := ht (Finset.mem_singleton.mp hxj)
        have hv := congrArg (fun k : Fin 7 => k.val) he
        change i.val = j.val at hv
        omega
      · exact (hgoodTail j hj).2.2 ⟨i.val, hi⟩ hxj
    · have hj : ¬ j.val < 7 := by omega
      rcases htail i hi with ei | ei | ei | ei <;>
        rcases htail j hj with ej | ej | ej | ej <;>
        first
        | omega
        | simpa [B, ei, ej] using hXY
        | simpa [B, ei, ej] using hXZ
        | simpa [B, ei, ej] using hXW
        | simpa [B, ei, ej] using hYZ
        | simpa [B, ei, ej] using hYW
        | simpa [B, ei, ej] using hZW
  refine ⟨fun i => (hgood i).1, fun i => (hgood i).2, ?_⟩
  intro i j hij
  have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
  by_cases h : i.val < j.val
  · exact hordered i j h
  · exact (hordered j i (by omega)).symm

end PaperFour.HeptBags11

#print axioms PaperFour.HeptBags11.hept_bags_11
