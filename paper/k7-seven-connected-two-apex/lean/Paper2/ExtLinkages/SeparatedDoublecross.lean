module

public import Paper2.ExtLinkages.CrossedPaths
public import Paper2.ExtLinkages.LargeSociety
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section10e
import Mathlib.Data.List.FinRange

/-! The oriented separated doublecross when the connector misses the four bumps. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09

private theorem insert_around {V : Type} {Ω : CyclicPerm V} {p x q a : V} {L R : List V}
    (h : Ω.IsClockwiseSeq (L ++ [p, x, q] ++ R))
    (ha : a ∈ Ω.interval p q) (hn : a ≠ x) :
    ∃ after : Bool, Ω.IsClockwiseSeq
      (L ++ [p] ++ (if after then [x, a] else [a, x]) ++ [q] ++ R) := by
  have hs : ([p, x, q] : List V).Sublist (L ++ [p, x, q] ++ R) :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have hpxq := h.sublist hs
  have hx : x ∈ Ω.interval p q :=
    Ω.mem_interval_of_lt hpxq (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
  rw [Ω.interval_eq_union_of_mem hx] at ha
  rcases ha with (ha | ha) | ha
  · exact ⟨false, by
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        using insert_in_clockwise_gap (L := L) (R := q :: R)
          (show Ω.IsClockwiseSeq (L ++ p :: x :: q :: R) from by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using h) ha⟩
  · exact (hn ha).elim
  · exact ⟨true, by
      simpa only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        using insert_in_clockwise_gap (L := L ++ [p]) (R := R)
          (show Ω.IsClockwiseSeq ((L ++ [p]) ++ x :: q :: R) from by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using h) ha⟩

private theorem clockwise_doublecross_slots {V : Type} {Ω : CyclicPerm V}
    {u v : Fin 4 → V} {a b : V}
    (h : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (ha : a ∈ Ω.interval (v 3) (u 1)) (hb : b ∈ Ω.interval (v 1) (u 3))
    (hna : a ≠ u 0) (hnb : b ≠ u 2) :
    ∃ first second : Bool, Ω.IsClockwiseSeq (List.ofFn
      (![if first then u 0 else a, if first then a else u 0, u 1, v 0, v 1,
        if second then u 2 else b, if second then b else u 2, u 3, v 2, v 3] : Fin 10 → V)) := by
  have hrot : Ω.IsClockwiseSeq [v 3, u 0, u 1, v 0, v 1, u 2, u 3, v 2] :=
    (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, u 2, u 3, v 2] ++ [v 3]) from h).append_comm
  obtain ⟨first, hfirst⟩ := insert_around (L := []) (R := [v 0, v 1, u 2, u 3, v 2])
    hrot ha hna
  let A := if first then [u 0, a] else [a, u 0]
  have hin : Ω.IsClockwiseSeq (([v 3] ++ A ++ [u 1, v 0]) ++ [v 1, u 2, u 3] ++ [v 2]) := by
    simpa only [A, List.append_assoc, List.cons_append, List.nil_append] using hfirst
  obtain ⟨second, hsecond⟩ := insert_around hin hb hnb
  let B := if second then [u 2, b] else [b, u 2]
  have horder : Ω.IsClockwiseSeq
      ([v 3] ++ (A ++ [u 1, v 0, v 1] ++ B ++ [u 3, v 2])) := by
    simpa only [A, B, List.append_assoc, List.cons_append, List.nil_append] using hsecond
  refine ⟨first, second, ?_⟩
  cases first <;> cases second <;> exact horder.append_comm

/-- The orientation-consistent separated doublecross forces a minor
when its connector is disjoint from the four bumps. -/
theorem separated_doublecross_disjoint_connector_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (Ω : CyclicPerm V) (u v : Fin 4 → V) (P : Fin 4 → Graph V (Sym2 V))
        (Q : Graph V (Sym2 V)) (a b : V),
        (Ω = S.Ω ∨ Ω = S.Ω.reverse) ∧
        Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] ∧
        (∀ i, IsBump S (P i) (u i) (v i)) ∧
        (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧
        IsGraphPathWithEnds S.G Q a b ∧
        a ∈ (V(P 0) ∪ closedSocietyInterval Ω (v 3) (u 1)) \ {u 1, v 0, v 3} ∧
        b ∈ (V(P 2) ∪ closedSocietyInterval Ω (v 1) (u 3)) \ {v 1, v 2, u 3} ∧
        Disjoint V(Q) (⋃ i, V(P i))) → IsMinor (clique 6) G := by
  obtain ⟨L, hL, hm⟩ := gap_doublecross_minor_of_deep_nest
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hQP⟩
  have hQd (i : Fin 4) : Disjoint V(Q) V(P i) :=
    hQP.mono_right (subset_iUnion (fun j => V(P j)) i)
  have ha' : a ∈ Ω.interval (v 3) (u 1) := by
    rcases ha.1 with hp | ((rfl | rfl) | hi)
    · exact (Set.disjoint_left.mp (hQd 0) hQ.left_mem hp).elim
    · exact (ha.2 (Or.inr (Or.inr rfl))).elim
    · exact (ha.2 (Or.inl rfl)).elim
    · exact hi
  have hb' : b ∈ Ω.interval (v 1) (u 3) := by
    rcases hb.1 with hp | ((rfl | rfl) | hi)
    · exact (Set.disjoint_left.mp (hQd 2) hQ.right_mem hp).elim
    · exact (hb.2 (Or.inl rfl)).elim
    · exact (hb.2 (Or.inr (Or.inr rfl))).elim
    · exact hi
  have hna : a ≠ u 0 := fun he => Set.disjoint_left.mp (hQd 0) hQ.left_mem
    (he.symm ▸ (hP 0).1.1.left_mem)
  have hnb : b ≠ u 2 := fun he => Set.disjoint_left.mp (hQd 2) hQ.right_mem
    (he.symm ▸ (hP 2).1.1.left_mem)
  obtain ⟨first, second, horder⟩ := clockwise_doublecross_slots hcw ha' hb' hna hnb
  let t : Fin 10 → V := ![if first then u 0 else a, if first then a else u 0, u 1, v 0, v 1,
    if second then u 2 else b, if second then b else u 2, u 3, v 2, v 3]
  let F : Fin 5 → Graph V (Sym2 V) := ![P 0, P 1, P 2, P 3, Q]
  have hbar : Ω.bar = S.Ω.bar := by rcases hΩ with rfl | rfl <;> rfl
  have hab : a ≠ b := by
    have hi := (List.nodup_ofFn.mp horder.1).ne
      (show gapDoublecrossLeft first second 4 ≠ gapDoublecrossRight second 4 from by
        cases first <;> cases second <;> decide)
    change t (gapDoublecrossLeft first second 4) ≠ t (gapDoublecrossRight second 4) at hi
    cases first <;> cases second <;> exact hi
  have hends : S.IsOmegaPathWithEnds Q a b :=
    ⟨hQ, hab, hbar ▸ ha'.1.1, hbar ▸ hb'.1.1⟩
  refine hm first second Ω t F hs hSG hcomp hn hΩ horder ?_ ?_
  · intro i
    fin_cases i <;> cases first <;> cases second <;> first | exact (hP _).1 | exact hends
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hd (by decide) |
        exact hQd _ | exact (hQd _).symm

end Paper2.ExtLinkages
