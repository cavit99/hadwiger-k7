module

public import Paper2.ExtLinkages.CylinderCertificates
public import Paper2.ExtLinkages.CylinderReduction

public section

namespace Paper2.ExtLinkages

open SimpleGraph

private def orderedReturns {t : ℕ} (f : Fin 2 ↪ Fin t) : Equiv.Perm (Fin 2) :=
  if f 0 < f 1 then Equiv.refl _ else Equiv.swap 0 1

private theorem orderedReturns_mono {t : ℕ} (f : Fin 2 ↪ Fin t) :
    StrictMono (fun i => f (orderedReturns f i)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ (_ < _)) h)
  have hne : f 0 ≠ f 1 := f.injective.ne (by decide)
  by_cases hlt : f 0 < f 1
  · simp [orderedReturns, hlt]
  · have hgt := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    simpa [orderedReturns, hlt] using hgt

private theorem perm_two (p : Equiv.Perm (Fin 2)) :
    p = Equiv.refl _ ∨ p = Equiv.swap 0 1 := by
  have hne := p.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have h (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases h (p 0) with h₀ | h₀ <;> rcases h (p 1) with h₁ | h₁
  · exact (hne (h₀.trans h₁.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
  · exact (hne (h₀.trans h₁.symm)).elim

/-- KNTW Lemma 4.1 on Paper 2's twelve-ring cylinder. -/
theorem kntwbdtw_4_1 : KNTWbdtw_4_1 := by
  intro t ht left right
  let p := (orderedReturns left).trans (orderedReturns right).symm
  let e : Fin 2 → Fin 2 → Fin t :=
    fun s i => if s = 0 then left (orderedReturns left i) else right (orderedReturns right i)
  have he (s : Fin 2) : StrictMono (e s) := by
    by_cases hs : s = 0 <;> simp only [e, hs, ite_true, ite_false] <;>
      exact orderedReturns_mono _
  let q : Fin 2 ↪ Fin 3 := p.toEmbedding.trans twoRails
  have certificate : IsMinor (clique 6) (linkedRingGrid 5 twoRails q) := by
    rcases perm_two p with hp | hp
    · have hq : q = twoRails := by
        apply Function.Embedding.ext
        intro i
        exact congrArg twoRails (Equiv.congr_fun hp i)
      exact hq ▸ straight_returns_certificate
    · have hq : q = swappedRails := by unfold q swappedRails; rw [hp]
      exact hq ▸ swapped_returns_certificate
  have hmodel : IsMinor (linkedRingGrid 5 twoRails q) (linkedRingGrid 11 left right) := by
    have hedge (k : Fin 2) : (linkedRingGrid 11 left right).Adj
        (toLex (capRing 11 0, e 0 k)) (toLex (capRing 11 1, e 1 (p k))) := by
      have hright : e 1 (p k) = right (orderedReturns left k) := by simp [e, p]
      rw [hright]
      refine Or.inr ⟨?_, orderedReturns left k, Or.inl ⟨rfl, rfl⟩⟩
      intro h
      have hz : (0 : ℕ) = 11 := congrArg (fun x => (ofLex x).1.val) h
      omega
    apply compress_cylinder (m := 2) (e := e) (by decide) (by omega) (fun _ _ h => Or.inl h) he
    intro z w h
    rcases h with hg | ⟨_, k, hz | hz⟩
    · exact Or.inl hg
    · exact Or.inr ⟨0, 1, k, p k, hz.1, hz.2, hedge k⟩
    · exact Or.inr ⟨1, 0, p k, k, hz.2, hz.1, (hedge k).symm⟩
  exact certificate.trans hmodel

end Paper2.ExtLinkages
