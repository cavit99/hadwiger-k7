module

public import Paper2.HighTangle.Society
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.Section7

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor GraphMinor.GM09 Graph

variable {V E : Type}

/-- The exceptional common foot in a gridlet can be removed from the
cyclic boundary. The two bumps at that foot then concatenate, leaving
three disjoint crossed bumps in the same underlying graph. -/
theorem shared_gridlet_yields_crossed_paths (S : Society V E)
    (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (shared : v 1 = u 3)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, v 0, v 3, v 2])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (overlap : ∀ i j, i ≠ j → ∀ w ∈ (P i).vertexSet ∩ (P j).vertexSet,
      w = v 1 ∧ w = u 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) :
    ∃ U : Society V E, U.G = S.G ∧ S.Ω.IsRestriction ({v 1}ᶜ) U.Ω ∧
      HasThreeCrossedPaths U := by
  classical
  obtain ⟨Ω', hΩ'⟩ := S.Ω.exists_isRestriction ({v 1}ᶜ)
  let U : Society V E := ⟨S.G, Ω', S.finite_V, S.finite_E, hΩ'.bar_subset.trans S.bar_subset⟩
  let L := [u 0, u 1, u 2, v 0, v 3, v 2]
  have hcyc : S.Ω.IsClockwiseSeq L := by
    apply order.of_isBoundedSubseq (lo := 0) (hi := 7)
    refine ⟨Nat.zero_le _, fun i => if i < 3 then i else i + 1, ?_, ?_⟩
    · intro i hi
      change i < 6 at hi
      interval_cases i <;> refine ⟨by simp, Nat.zero_le _, by simp, rfl⟩
    · intro i j hij _
      change (if i < 3 then i else i + 1) < (if j < 3 then j else j + 1)
      split_ifs <;> omega
  have hsplit := List.nodup_append'.1 (show ([u 0, u 1, u 2] ++ [v 1, v 0, v 3, v 2]).Nodup from order.1)
  have hnot : v 1 ∉ L := by
    intro h
    have hc : v 1 ∈ [u 0, u 1, u 2] ∨ v 1 ∈ [v 0, v 3, v 2] := List.mem_append.1 h
    exact hc.elim (fun h => hsplit.2.2 h (List.mem_cons_self ..))
      (List.nodup_cons.1 hsplit.2.1).1
  have hL : {w | w ∈ L} ⊆ Ω'.bar := by
    intro w hw
    rw [hΩ'.1]
    exact ⟨hcyc.2.1 w hw, fun e => hnot (e ▸ hw)⟩
  have horder : U.Ω.IsClockwiseSeq L := hΩ'.isClockwiseSeq_iff.2 ⟨hL, hcyc⟩
  have path₃ : IsGraphPathWithEnds S.G (P 3) (v 1) (v 3) :=
    shared.symm ▸ (hP 3).1.1
  have hpath₁ := (hP 1).1.1
  have hmeet : (P 1).vertexSet ∩ (P 3).vertexSet = {v 1} := by
    ext x
    constructor
    · intro hx
      exact mem_singleton_iff.2 (overlap 1 3 (by decide) x hx).1
    · rintro rfl
      exact ⟨hpath₁.right_mem, path₃.left_mem⟩
  let M := subgraphUnion S.G (P 1) (P 3)
  have hM : IsGraphPathWithEnds S.G M (u 1) (v 3) := hpath₁.subgraphUnion path₃ hmeet
  have hMsub : M.vertexSet ⊆ (P 1).vertexSet ∪ (P 3).vertexSet := Subset.rfl
  let u' : Fin 3 → V := ![u 0, u 1, u 2]
  let v' : Fin 3 → V := ![v 0, v 3, v 2]
  let P' : Fin 3 → Graph V E := ![P 0, M, P 2]
  have hu (i : Fin 3) : u' i ∈ Ω'.bar := by fin_cases i <;> exact hL (by simp [L, u'])
  have hv (i : Fin 3) : v' i ∈ Ω'.bar := by fin_cases i <;> exact hL (by simp [L, v'])
  have inherit {D : Graph V E} {x y : V} (h : IsBump S D x y) (hx : x ∈ Ω'.bar) (hy : y ∈ Ω'.bar) :
      IsBump U D x y :=
    ⟨⟨h.1.1, h.1.2.1, hx, hy⟩, fun _ hw => h.2 ⟨hw.1, hΩ'.bar_subset hw.2⟩⟩
  have hm : IsBump U M (u 1) (v 3) := by
    have hpair : [u 1, v 3].Sublist L :=
      .cons _ (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ (.cons _ .slnil)))))
    have hne : u 1 ≠ v 3 := fun e => (List.nodup_cons.1 (hcyc.1.sublist hpair)).1
      (List.mem_singleton.2 e)
    refine ⟨⟨hM, hne, hu 1, hv 1⟩, ?_⟩
    rintro w ⟨hwM, hwΩ⟩
    have hwΩ' := hΩ'.bar_subset hwΩ
    have hn : w ≠ v 1 := by
      have h : w ∈ S.Ω.bar ∩ ({v 1}ᶜ) := hΩ'.1 ▸ hwΩ
      exact h.2
    rcases hMsub hwM with h | h
    · exact ((hP 1).2 ⟨h, hwΩ'⟩).elim Or.inl (fun e => (hn e).elim)
    · exact ((hP 3).2 ⟨h, hwΩ'⟩).elim (fun e => (hn (e.trans shared.symm)).elim) Or.inr
  have apart {i j : Fin 4} (hne : i ≠ j) (valid : ¬ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) :
      Disjoint (P i).vertexSet (P j).vertexSet :=
    disjoint_left.2 fun w hw hw' => valid (overlap i j hne w ⟨hw, hw'⟩).2.2
  have hd₀ : Disjoint (P' 0).vertexSet (P' 1).vertexSet :=
    ((apart (by decide : (0 : Fin 4) ≠ 1) (by decide)).union_right
      (apart (by decide : (0 : Fin 4) ≠ 3) (by decide))).mono_right hMsub
  have hd₁ : Disjoint (P' 0).vertexSet (P' 2).vertexSet :=
    apart (by decide : (0 : Fin 4) ≠ 2) (by decide)
  have hd₂ : Disjoint (P' 1).vertexSet (P' 2).vertexSet :=
    ((apart (by decide : (1 : Fin 4) ≠ 2) (by decide)).union_left
      (apart (by decide : (3 : Fin 4) ≠ 2) (by decide))).mono_left hMsub
  refine ⟨U, rfl, hΩ', u', v', P', horder, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact inherit (hP 0) (hu 0) (hv 0)
    · exact hm
    · exact inherit (hP 2) (hu 2) (hv 2)
  · intro i j h
    fin_cases i <;> fin_cases j
    all_goals
      first
      | contradiction
      | exact hd₀
      | exact hd₀.symm
      | exact hd₁
      | exact hd₁.symm
      | exact hd₂
      | exact hd₂.symm

end Paper2.HighTangle
