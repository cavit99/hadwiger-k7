module

public import Paper2.HighTangle.Society

@[expose] public section

namespace Paper2.HighTangle

open Set

/-- In a sufficiently long sequence of strictly nested receiver discs,
one entire closed band of the required width avoids the vertices of
all junctions. The selected band leaves spare cycles at both ends. -/
theorem receiver_junction_free_band {S : Type} [TopologicalSpace S]
    (p q : ℕ) (D : Fin (82 * (p + 2 * q + 15)) → Set S)
    (nest : ∀ i j, i < j → D i ⊆ interior (D j))
    (J : Set S) (hJ : J.Finite) (size : J.ncard ≤ 80) :
    ∃ i j : Fin (82 * (p + 2 * q + 15)),
      0 < i.val ∧ j.val + 1 < 82 * (p + 2 * q + 15) ∧
      j.val + 1 = i.val + (p + 2 * q + 10) ∧ Disjoint (D j \ interior (D i)) J := by
  classical
  let d := p + 2 * q + 15
  have hd : 15 ≤ d := by dsimp [d]; omega
  let i (k : Fin 81) : Fin (82 * d) := ⟨k.val * d + 2, by
    have hn := Nat.mul_le_mul_right d (show k.val ≤ 80 from Nat.le_of_lt_succ k.isLt)
    omega⟩
  let j (k : Fin 81) : Fin (82 * d) := ⟨k.val * d + (d - 4), by
    have hn := Nat.mul_le_mul_right d (show k.val ≤ 80 from Nat.le_of_lt_succ k.isLt)
    omega⟩
  let B (k : Fin 81) := D (j k) \ interior (D (i k))
  have hsep {a b : Fin 81} (h : a < b) : j a < i b := by
    have hh : a.val + 1 ≤ b.val := h
    have hn := Nat.mul_le_mul_right d hh
    rw [Nat.add_mul, Nat.one_mul] at hn
    change a.val * d + (d - 4) < b.val * d + 2
    omega
  have apart : Pairwise fun a b => Disjoint (B a) (B b) := by
    have h {a b : Fin 81} (hab : a < b) : Disjoint (B a) (B b) :=
      disjoint_left.2 fun _ ha hb => hb.2 (nest _ _ (hsep hab) ha.1)
    intro a b hne
    exact (lt_or_gt_of_ne hne).elim h (fun hab => (h hab).symm)
  have avoid : ∃ k : Fin 81, Disjoint (B k) J := by
    by_contra h
    have each (k : Fin 81) : ∃ z, z ∈ B k ∧ z ∈ J :=
      not_disjoint_iff.1 (fun hk => h ⟨k, hk⟩)
    choose x hx using each
    have inj : InjOn x univ := by
      intro k _ l _ eq
      by_contra ne
      exact disjoint_left.1 (apart ne) (hx k).1 (eq.symm ▸ (hx l).1)
    have bound := ncard_le_ncard_of_injOn x (s := univ) (t := J)
      (fun k _ => (hx k).2) inj hJ
    simp at bound
    omega
  obtain ⟨k, hk⟩ := avoid
  refine ⟨i k, j k, ?_, ?_, ?_, hk⟩
  · change 0 < k.val * d + 2
    omega
  · change k.val * d + (d - 4) + 1 < 82 * d
    have hn := Nat.mul_le_mul_right d (show k.val ≤ 80 from Nat.le_of_lt_succ k.isLt)
    omega
  · change k.val * d + (d - 4) + 1 = k.val * d + 2 + (p + 2 * q + 10)
    dsimp [d]
    omega

end Paper2.HighTangle
