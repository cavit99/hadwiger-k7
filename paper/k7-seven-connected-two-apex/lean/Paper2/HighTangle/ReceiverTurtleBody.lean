module

public import Paper2.HighTangle.ReceiverTurtle
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section7

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

/-- The body of a registered turtle is either two disjoint paths or a
path with one arm attached. In the latter case both body ends can still
be reached through paths from the first allowed start. -/
theorem receiver_turtle_body_disjoint_or_retained_fork (S : Society V E)
    (u v : Fin 3 → V) (P : Fin 2 → Graph V E) (L : Graph V E) (Z : Set V)
    (a b : Fin 2 → V) (Q : Fin 2 → Graph V E)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP₀ : IsBump S (P 0) (u 0) (v 0)) (hP₁ : IsBump S (P 1) (u 1) (v 1))
    (hends : ∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hd : b 0 ≠ b 1)
    (hQ : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
      Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar)) :
    Disjoint V(Q 0) V(Q 1) ∨
    ∃ (c : V) (R T : Graph V E), R ≤ Q 1 ∧ IsGraphPathWithEnds S.G R c (b 1) ∧
      V(Q 0) ∩ V(R) = {c} ∧ T ≤ subgraphUnion S.G (Q 0) R ∧ IsGraphPathWithEnds S.G T (a 0) (b 1) ∧
      Disjoint (V(T) \ {a 0, b 1}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar) ∧
      c ≠ b 0 ∧ Disjoint (V(R) \ {c, b 1}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar) := by
  classical
  by_cases h : Disjoint V(Q 0) V(Q 1)
  · exact Or.inl h
  refine Or.inr ?_
  let feet := [u 0, u 1, v 0, v 1, u 2, v 2]
  have foot (k : ℕ) (hk : k < 4) :
      feet[k]'(show k < feet.length by simpa [feet] using hk.trans (by decide : 4 < 6)) ∈
        S.Ω.interval (v 2) (u 2) := by
    have h₄ : 4 < feet.length := by simp [feet]
    have h₅ : 5 < feet.length := by simp [feet]
    have hk' : k < feet.length := hk.trans h₄
    let rank (j : ℕ) := if j = 0 then k else j + 3
    have hThree : S.Ω.IsClockwise3 feet[k] (u 2) (v 2) := by
      apply order.of_isBoundedSubseq (lo := 0) (hi := 6)
      refine ⟨Nat.zero_le _, rank, ?_, ?_⟩
      · intro j hj
        change j < 3 at hj
        interval_cases j
        · exact ⟨hk', Nat.zero_le _, hk.trans (by decide : 4 < 6), rfl⟩
        · exact ⟨h₄, Nat.zero_le _, by simp [rank], rfl⟩
        · exact ⟨h₅, Nat.zero_le _, by simp [rank], rfl⟩
      · intro i j hij hj
        change j < 3 at hj
        have hi := hij.trans hj
        interval_cases i <;> interval_cases j <;> simp_all [rank]
        all_goals omega
    have he := S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate hThree)
    obtain ⟨hne, _, hne', _, hx, _, _⟩ := S.Ω.isClockwise3_iff.1 he
    exact ⟨⟨hx, fun e => e.elim hne.symm hne'⟩, he⟩
  have endOutside : b 0 ∉ S.Ω.interval (u 2) (v 2) := by
    intro hb
    have hbΩ := S.Ω.interval_subset_bar _ _ hb
    rcases (hends 0).1 with (h | h) | h
    · rcases hP₀.2 ⟨h, hbΩ⟩ with e | e
      · exact Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (u 2) (v 2)) hb (e.symm ▸ foot 0 (by decide))
      · exact Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (u 2) (v 2)) hb (e.symm ▸ foot 2 (by decide))
    · rcases hP₁.2 ⟨h, hbΩ⟩ with e | e
      · exact Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (u 2) (v 2)) hb (e.symm ▸ foot 1 (by decide))
      · exact Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (u 2) (v 2)) hb (e.symm ▸ foot 3 (by decide))
    · exact h.elim (fun e => (hends 0).2 (e.elim Or.inr Or.inl))
        (Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (u 2) (v 2)) hb)
  let F := V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar
  have hbF : b 0 ∈ F := by
    rcases (hends 0).1 with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr ((S.Ω.interval_subset_bar _ _) (h.resolve_left (fun e => (hends 0).2 (e.elim Or.inr Or.inl))))
  have hcF : a 1 ∈ F := Or.inr ((S.Ω.interval_subset_bar _ _) (hQ 1).1.1)
  have hne : b 0 ≠ a 1 := fun e => endOutside (e.symm ▸ (hQ 1).1.1)
  exact receiver_prune_intersecting_turtle_body_arm (hQ 0).2.1 (hQ 1).2.1
    (Set.not_disjoint_iff_nonempty_inter.1 h) F hbF hcF hne hd (hQ 0).2.2 (hQ 1).2.2

/-- The retained body paths either have separate starts or share the
first start through their single fork. -/
theorem receiver_turtle_body_disjoint_or_fork (S : Society V E)
    (u v : Fin 3 → V) (P : Fin 2 → Graph V E) (L : Graph V E) (Z : Set V)
    (a b : Fin 2 → V) (Q : Fin 2 → Graph V E)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP₀ : IsBump S (P 0) (u 0) (v 0)) (hP₁ : IsBump S (P 1) (u 1) (v 1))
    (hends : ∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hd : b 0 ≠ b 1)
    (hQ : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
      Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar)) :
    Disjoint V(Q 0) V(Q 1) ∨
    ∃ (c : V) (R T : Graph V E), R ≤ Q 1 ∧ IsGraphPathWithEnds S.G R c (b 1) ∧
      V(Q 0) ∩ V(R) = {c} ∧ T ≤ subgraphUnion S.G (Q 0) R ∧ IsGraphPathWithEnds S.G T (a 0) (b 1) ∧
      Disjoint (V(T) \ {a 0, b 1}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar) := by
  rcases receiver_turtle_body_disjoint_or_retained_fork S u v P L Z a b Q order hP₀ hP₁ hends hd hQ with
    h | ⟨c, R, T, sub, path, inter, cover, reaches, avoid, _, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, R, T, sub, path, inter, cover, reaches, avoid⟩

end Paper2.HighTangle
