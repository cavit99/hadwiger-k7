module

public import Paper2.HighTangle.ReceiverDoublecrossPaths
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section7

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor GraphMinor.GM09 Graph

variable {V E : Type}

private theorem clockwise_three_at_indices {Ω : CyclicPerm V} {L : List V}
    (hL : Ω.IsClockwiseSeq L) (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    Ω.IsClockwise3 (L[i]'(hij.trans (hjk.trans hk))) (L[j]'(hjk.trans hk)) L[k] := by
  let f (x : ℕ) := if x = 0 then i else if x = 1 then j else k
  apply hL.of_isBoundedSubseq (lo := 0) (hi := L.length)
  refine ⟨Nat.zero_le _, f, ?_, ?_⟩
  · intro x hx
    change x < 3 at hx
    interval_cases x
    · exact ⟨hij.trans (hjk.trans hk), Nat.zero_le _, hij.trans (hjk.trans hk), rfl⟩
    · exact ⟨hjk.trans hk, Nat.zero_le _, hjk.trans hk, rfl⟩
    · exact ⟨hk, Nat.zero_le _, hk, rfl⟩
  · intro x y hxy hy
    change y < 3 at hy
    have hx : x < 3 := hxy.trans hy
    have hik : i < k := hij.trans hjk
    interval_cases x <;> interval_cases y <;> simp_all [f]

private theorem mem_interval_of_clockwise_three {Ω : CyclicPerm V} {a x b : V}
    (h : Ω.IsClockwise3 a x b) : x ∈ Ω.interval a b := by
  obtain ⟨e₁, _, e₂, _, hx, _, _⟩ := Ω.isClockwise3_iff.1 h
  exact ⟨⟨hx, fun he => he.elim e₁.symm e₂⟩, h⟩

/-- For a clockwise doublecross, the connector has distinct ends. Its
first end can hit only the first bump, and its last only the third.
This leaves the connector attached to distinct trees when both ends
meet a bump. -/
theorem receiver_clockwise_doublecross_contacts (S : Society V E) (u v : Fin 4 → V)
    (P : Fin 4 → Graph V E) (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (a b : V)
    (ha : a ∈ ((P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 3) (u 1)) \ {u 1, v 0, v 3})
    (hb : b ∈ ((P 2).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 3)) \ {v 1, v 2, u 3}) :
    a ≠ b ∧ (∀ i, a ∈ (P i).vertexSet → i = 0) ∧ (∀ i, b ∈ (P i).vertexSet → i = 2) := by
  let L := [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3]
  have tri (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < L.length) :=
    clockwise_three_at_indices order i j k hij hjk hk
  have leftOut (i : ℕ) (h₁ : 1 < i) (h₂ : i < 7) :
      L[i]'(h₂.trans (show 7 < L.length by simp [L])) ∉ S.Ω.interval (v 3) (u 1) := by
    have h := mem_interval_of_clockwise_three (tri 1 i 7 h₁ h₂ (by simp [L]))
    exact fun hi => Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (u 1) (v 3)) h hi
  have rightOutEarly (i : ℕ) (hi : i < 3) :
      L[i]'(hi.trans (show 3 < L.length by simp [L])) ∉ S.Ω.interval (v 1) (u 3) := by
    have h := tri i 3 5 hi (by decide) (by simp [L])
    have h' := mem_interval_of_clockwise_three (S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate h))
    exact fun hi => Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (u 3) (v 1)) h' hi
  have rightOutLate (i : ℕ) (hi : 5 < i) (h₁ : i < L.length) :
      L[i] ∉ S.Ω.interval (v 1) (u 3) := by
    have h := mem_interval_of_clockwise_three (S.Ω.isClockwise3_rotate (tri 3 5 i (by decide) hi h₁))
    exact fun hx => Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (u 3) (v 1)) h hx
  have ia : a ∈ (P 0).vertexSet ∨ a ∈ S.Ω.interval (v 3) (u 1) := by
    rcases ha.1 with h | h
    · exact Or.inl h
    · rcases h with (rfl | rfl) | h
      · exact (ha.2 (Or.inr (Or.inr rfl))).elim
      · exact (ha.2 (Or.inl rfl)).elim
      · exact Or.inr h
  have ib : b ∈ (P 2).vertexSet ∨ b ∈ S.Ω.interval (v 1) (u 3) := by
    rcases hb.1 with h | h
    · exact Or.inl h
    · rcases h with (rfl | rfl) | h
      · exact (hb.2 (Or.inl rfl)).elim
      · exact (hb.2 (Or.inr (Or.inr rfl))).elim
      · exact Or.inr h
  have la (i : Fin 4) (h : a ∈ (P i).vertexSet) : i = 0 := by
    by_contra hn
    rcases ia with ha | ha'
    · exact Set.disjoint_left.1 (apart hn) h ha
    have atEnd := (hP i).2 ⟨h, (S.Ω.interval_subset_bar _ _) ha'⟩
    fin_cases i
    · exact hn rfl
    · rcases atEnd with e | e
      · exact ha.2 (Or.inl e)
      · exact leftOut 3 (by decide) (by decide) (e ▸ ha')
    · rcases atEnd with e | e
      · exact leftOut 4 (by decide) (by decide) (e ▸ ha')
      · exact leftOut 6 (by decide) (by decide) (e ▸ ha')
    · rcases atEnd with e | e
      · exact leftOut 5 (by decide) (by decide) (e ▸ ha')
      · exact ha.2 (Or.inr (Or.inr e))
  have lb (i : Fin 4) (h : b ∈ (P i).vertexSet) : i = 2 := by
    by_contra hn
    rcases ib with hb | hb'
    · exact Set.disjoint_left.1 (apart hn) h hb
    have atEnd := (hP i).2 ⟨h, (S.Ω.interval_subset_bar _ _) hb'⟩
    fin_cases i
    · rcases atEnd with e | e
      · exact rightOutEarly 0 (by decide) (e ▸ hb')
      · exact rightOutEarly 2 (by decide) (e ▸ hb')
    · rcases atEnd with e | e
      · exact rightOutEarly 1 (by decide) (e ▸ hb')
      · exact hb.2 (Or.inl e)
    · exact hn rfl
    · rcases atEnd with e | e
      · exact hb.2 (Or.inr (Or.inr e))
      · exact rightOutLate 7 (by decide) (by simp [L]) (e ▸ hb')
  refine ⟨?_, la, lb⟩
  intro he
  rcases ia with ha | ha'
  · exact (by decide : (0 : Fin 4) ≠ 2) (lb 0 (he ▸ ha))
  rcases ib with hb | hb'
  · exact (by decide : (2 : Fin 4) ≠ 0) (la 2 (he.symm ▸ hb))
  have h₁ := mem_interval_of_clockwise_three (S.Ω.isClockwise3_rotate
    (S.Ω.isClockwise3_rotate (tri 1 3 7 (by decide) (by decide) (by simp [L]))))
  have h₂ := mem_interval_of_clockwise_three (tri 3 5 7 (by decide) (by decide) (by simp [L]))
  exact Set.disjoint_left.1 (S.Ω.disjoint_interval_swap (v 3) (v 1))
    (S.Ω.interval_subset_interval_left h₁ (he ▸ ha')) (S.Ω.interval_subset_interval_left h₂ hb')

end Paper2.HighTangle
