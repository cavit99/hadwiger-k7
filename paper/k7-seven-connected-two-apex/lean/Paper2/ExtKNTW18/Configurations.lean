module

public import Paper2.ExtKNTW18.Truncations
public import Paper2.ExtLinkages.BoundaryConfigurations
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09

variable {V E : Type} {S : Society V E}

/-- The three clean crossed paths are bumps in the paper interface. -/
theorem hasThreeCrossedPaths_of_clean (h : ExtLinkages.ThreeCrossedPaths S) :
    HasThreeCrossedPaths S := by
  obtain ⟨t, P, hcw, hP, hdis⟩ := h
  refine ⟨![t 0, t 1, t 2], ![t 3, t 4, t 5], P, ?_, ?_, hdis⟩
  · convert hcw using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  · intro i
    fin_cases i <;> exact ⟨(hP _).1, (hP _).2.subset⟩

/-- The connector of the clean doublecross lies in the two open gaps of the
separated doublecross. The four crossing paths keep their original feet. -/
theorem hasSeparatedDoublecross_of_open (h : ExtLinkages.OpenSeparatedDoublecross S) :
    HasSeparatedDoublecross S := by
  obtain ⟨t, P, hcw, hP, hdis⟩ := h
  have hinj : Function.Injective t := List.nodup_ofFn.mp hcw.1
  have hne {i j : Fin 10} (hij : i ≠ j) : t i ≠ t j := hinj.ne hij
  have hclock : S.Ω.IsClockwiseSeq [t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9] := by
    convert hcw using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have ha : S.Ω.IsClockwise3 (t 8) (t 9) (t 1) :=
    S.Ω.isClockwise3_rotate (hclock.sublist (M := [t 1, t 8, t 9]) (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hb : S.Ω.IsClockwise3 (t 3) (t 4) (t 6) := hclock.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  refine ⟨S.Ω, ![t 0, t 1, t 5, t 6], ![t 2, t 3, t 7, t 8], fun i => P i.castSucc, P 4, t 9, t 4,
    Or.inl rfl, hclock.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil), ?_, ?_, (hP 4).1.1, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact ⟨(hP _).1, (hP _).2.subset⟩
  · intro i j hij
    exact hdis (fun he => hij (Fin.ext (congrArg (fun x : Fin 5 => x.val) he)))
  · refine ⟨Or.inr (Or.inr ⟨⟨ha.2.1 _ (by simp), by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hne (by decide), hne (by decide)⟩⟩, ha⟩), ?_⟩
    change t 9 ∉ ({t 1, t 2, t 8} : Set V)
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using
      And.intro (hne (by decide : (9 : Fin 10) ≠ 1))
        (And.intro (hne (by decide : (9 : Fin 10) ≠ 2)) (hne (by decide : (9 : Fin 10) ≠ 8)))
  · refine ⟨Or.inr (Or.inr ⟨⟨hb.2.1 _ (by simp), by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hne (by decide), hne (by decide)⟩⟩, hb⟩), ?_⟩
    change t 4 ∉ ({t 3, t 7, t 6} : Set V)
    simpa only [mem_insert_iff, mem_singleton_iff, not_or] using
      And.intro (hne (by decide : (4 : Fin 10) ≠ 3))
        (And.intro (hne (by decide : (4 : Fin 10) ≠ 7)) (hne (by decide : (4 : Fin 10) ≠ 6)))
  · rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    have hi4 : i.castSucc ≠ (4 : Fin 5) := fun he => by
      have hv := congrArg (fun x : Fin 5 => x.val) he
      have hi := i.isLt
      change i.val = 4 at hv
      omega
    exact Set.disjoint_left.mp (hdis hi4.symm) hx.1 hi

/-- At depth at least 25 the crossed-path and doublecross cases give the
claimed nested planar truncation directly. The other two branches are the
clean leap and a truncation of depth at most 79. -/
theorem nested_obstruction_or_leap_or_bounded_depth {s : ℕ}
    (hs : 25 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 6) :
    (∃ U N, IsPlanarTruncation S U N ∧ IsNestedSociety U s ∧ HasSocietyObstruction U) ∨
      ExtLinkages.LeapOfFive S ∨
      ∃ U N, IsPlanarTruncation S U N ∧ U.HasLinearDecompositionOfDepthLE 79 := by
  obtain ⟨U, N, hcomp, hr, hb⟩ := (hn.mono hs).exists_composition
  have hc4 : S.IsKConnected 4 := fun j hj => hc j (by omega)
  have finish (h : HasSocietyObstruction S) :
      ∃ U N, IsPlanarTruncation S U N ∧ IsNestedSociety U s ∧ HasSocietyObstruction U := by
    obtain ⟨N₀, ht⟩ := hn.refl_truncation
    exact ⟨S, N₀, ht, hn, h⟩
  rcases ExtLinkages.clean_configurations_or_truncation hc4 hcomp hr hb with h | h | h | h
  · exact Or.inl (finish (Or.inr (Or.inl (hasThreeCrossedPaths_of_clean h))))
  · exact Or.inr (Or.inl h)
  · exact Or.inl (finish (Or.inr (Or.inr (Or.inr (hasSeparatedDoublecross_of_open h)))))
  · obtain ⟨U', N', hc', hr', hd⟩ := h
    exact Or.inr (Or.inr ⟨U', N', isPlanarTruncation_of_composition hc' hr', hd⟩)

end Paper2.ExtKNTW18
