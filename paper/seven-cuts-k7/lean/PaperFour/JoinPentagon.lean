import PaperFour

namespace PaperFour.JoinPentagon
open C21 C21.Graph Finset
open scoped Classical
theorem join_pentagon : ∀ (G : Graph) (T : Finset (Fin G.n)) (u v : Fin G.n) (z : Fin 5 → Fin G.n), Function.Injective z → u ≠ v → (∀ i, z i ≠ u ∧ z i ≠ v) → (∀ x, x ∈ T ↔ x = u ∨ x = v ∨ ∃ i, z i = x) → ∀ p : Fin 5 ≃ Fin 5, ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ (∀ i : Fin 5, t (Fin.castAdd 2 i) = z (p.symm i)) ∧ t 5 = u ∧ t 6 = v := by
  intro G T u v z hz huv hsep hT p
  let w : Fin 2 → Fin G.n := fun j => if j = 0 then u else v
  let t : Fin 7 → Fin G.n :=
    @Fin.addCases 5 2 (fun _ => Fin G.n) (fun i => z (p.symm i)) w
  have htL (i : Fin 5) : t (Fin.castAdd 2 i) = z (p.symm i) := by
    first
    | simp only [t, Fin.addCases_left]
    | simp only [t, Fin.addCases_castAdd]
    | simp [t, Fin.addCases, i.isLt]
  have htR (j : Fin 2) : t (Fin.natAdd 5 j) = w j := by
    first
    | simp only [t, Fin.addCases_right]
    | simp only [t, Fin.addCases_natAdd]
    | have hj : ¬ (Fin.natAdd 5 j).val < 5 := by
        change ¬ (5 + j.val < 5)
        omega
      simp [t, Fin.addCases, hj]
  have hcases (i : Fin 7) :
      (∃ a : Fin 5, i = Fin.castAdd 2 a) ∨
        (∃ b : Fin 2, i = Fin.natAdd 5 b) :=
    @Fin.addCases 5 2
      (fun k =>
        (∃ a : Fin 5, k = Fin.castAdd 2 a) ∨
          (∃ b : Fin 2, k = Fin.natAdd 5 b))
      (fun a => Or.inl ⟨a, rfl⟩)
      (fun b => Or.inr ⟨b, rfl⟩) i
  have hw : Function.Injective w := by
    intro i j h
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · have e : u = v := by simpa [w, hi, hj] using h
      exact (huv e).elim
    · have e : v = u := by simpa [w, hi, hj] using h
      exact (huv e.symm).elim
    · apply Fin.ext
      have hi0 : i.val ≠ 0 := fun e => hi (Fin.ext e)
      have hj0 : j.val ≠ 0 := fun e => hj (Fin.ext e)
      have hil := i.isLt
      have hjl := j.isLt
      omega
  have hmix (i : Fin 5) (j : Fin 2) : z (p.symm i) ≠ w j := by
    by_cases hj : j = 0
    · simpa [w, hj] using (hsep (p.symm i)).1
    · simpa [w, hj] using (hsep (p.symm i)).2
  have ht5 : t 5 = u := calc
    t 5 = w 0 := htR 0
    _ = u := by simp [w]
  have ht6 : t 6 = v := calc
    t 6 = w 1 := htR 1
    _ = v := by
      have h : (1 : Fin 2) ≠ 0 := by decide
      simp [w, h]
  refine ⟨t, ?_, ?_, htL, ht5, ht6⟩
  · intro i j h
    rcases hcases i with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases hcases j with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      rw [ha, hb] at h ⊢
    · rw [htL, htL] at h
      exact congrArg (fun a : Fin 5 => Fin.castAdd 2 a) (p.symm.injective (hz h))
    · rw [htL, htR] at h
      exact (hmix a b h).elim
    · rw [htR, htL] at h
      exact (hmix b a h.symm).elim
    · rw [htR, htR] at h
      exact congrArg (fun a : Fin 2 => Fin.natAdd 5 a) (hw h)
  · intro x
    rw [hT x]
    constructor
    · rintro (h | h | ⟨j, hj⟩)
      · exact ⟨5, ht5.trans h.symm⟩
      · exact ⟨6, ht6.trans h.symm⟩
      · exact ⟨Fin.castAdd 2 (p j), by
          simpa only [htL, Equiv.symm_apply_apply] using hj⟩
    · rintro ⟨i, hi⟩
      rcases hcases i with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Or.inr (Or.inr ⟨p.symm j, by simpa only [hj, htL] using hi⟩)
      · have e : w j = x := by simpa only [hj, htR] using hi
        by_cases h : j = 0
        · exact Or.inl (by simpa [w, h] using e.symm)
        · exact Or.inr (Or.inl (by simpa [w, h] using e.symm))

end PaperFour.JoinPentagon

#print axioms PaperFour.JoinPentagon.join_pentagon
