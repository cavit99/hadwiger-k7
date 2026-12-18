import PaperFour

namespace PaperFour.JoinShores
open C21 C21.Graph Finset
open scoped Classical
theorem join_shores : ∀ (G : Graph) (R C : Finset (Fin G.n)) (r : Fin 3 → Fin G.n) (c : Fin 4 → Fin G.n), Disjoint R C → Function.Injective r → Function.Injective c → (∀ x, x ∈ R ↔ ∃ i, r i = x) → (∀ x, x ∈ C ↔ ∃ i, c i = x) → ∀ (p : Fin 3 ≃ Fin 3) (q : Fin 4 ≃ Fin 4), ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ R ∪ C ↔ ∃ i, t i = x) ∧ (∀ j : Fin 4, t (Fin.castAdd 3 j) = c (q.symm j)) ∧ (∀ i : Fin 3, t (Fin.natAdd 4 i) = r (p i)) := by
  intro G R C r c hdis hr hc hR hC p q
  let t : Fin 7 → Fin G.n := fun a =>
    Fin.addCases (motive := fun _ : Fin (4 + 3) => Fin G.n)
      (fun j : Fin 4 => c (q.symm j)) (fun i : Fin 3 => r (p i)) a
  have htC (j : Fin 4) : t (Fin.castAdd 3 j) = c (q.symm j) := by
    simp [t]
  have htR (i : Fin 3) : t (Fin.natAdd 4 i) = r (p i) := by
    simp [t]
  have hsplit (a : Fin 7) :
      (∃ j : Fin 4, Fin.castAdd 3 j = a) ∨ (∃ i : Fin 3, Fin.natAdd 4 i = a) := by
    refine Fin.addCases (motive := fun a : Fin (4 + 3) =>
      (∃ j : Fin 4, Fin.castAdd 3 j = a) ∨ (∃ i : Fin 3, Fin.natAdd 4 i = a)) ?_ ?_ a
    · exact fun j => Or.inl ⟨j, rfl⟩
    · exact fun i => Or.inr ⟨i, rfl⟩
  have hsep (i : Fin 3) (j : Fin 4) : r i ≠ c j := by
    intro e
    exact Finset.disjoint_left.mp hdis
      ((hR (r i)).2 ⟨i, rfl⟩) ((hC (r i)).2 ⟨j, e.symm⟩)
  refine ⟨t, ?_, ?_, htC, htR⟩
  · intro a b hab
    rcases hsplit a with ⟨j, hj⟩ | ⟨i, hi⟩
    · rcases hsplit b with ⟨k, hk⟩ | ⟨l, hl⟩
      · rw [← hj, ← hk, htC j, htC k] at hab
        have e : j = k := q.symm.injective (hc hab)
        exact hj.symm.trans ((congrArg (Fin.castAdd 3) e).trans hk)
      · rw [← hj, ← hl, htC j, htR l] at hab
        exact (hsep (p l) (q.symm j) hab.symm).elim
    · rcases hsplit b with ⟨k, hk⟩ | ⟨l, hl⟩
      · rw [← hi, ← hk, htR i, htC k] at hab
        exact (hsep (p i) (q.symm k) hab).elim
      · rw [← hi, ← hl, htR i, htR l] at hab
        have e : i = l := p.injective (hr hab)
        exact hi.symm.trans ((congrArg (Fin.natAdd 4) e).trans hl)
  · intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxR | hxC
      · obtain ⟨i, hi⟩ := (hR x).1 hxR
        exact ⟨Fin.natAdd 4 (p.symm i), by rw [htR, p.apply_symm_apply, hi]⟩
      · obtain ⟨j, hj⟩ := (hC x).1 hxC
        exact ⟨Fin.castAdd 3 (q j), by rw [htC, q.symm_apply_apply, hj]⟩
    · rintro ⟨a, ha⟩
      apply Finset.mem_union.mpr
      rcases hsplit a with ⟨j, hj⟩ | ⟨i, hi⟩
      · rw [← hj, htC] at ha
        exact Or.inr ((hC x).2 ⟨q.symm j, ha⟩)
      · rw [← hi, htR] at ha
        exact Or.inl ((hR x).2 ⟨p i, ha⟩)

end PaperFour.JoinShores

#print axioms PaperFour.JoinShores.join_shores
