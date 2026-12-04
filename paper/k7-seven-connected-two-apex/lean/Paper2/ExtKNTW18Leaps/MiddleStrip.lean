module

public import Paper2.ExtKNTW18Leaps.RegionLocalization
public import Paper2.ExtKNTW18Leaps.DiverseLinkage
import Paper2.ExtKNTW18Leaps.ExposureContacts
import GraphMinor.GM09.Section7
import GraphMinor.GM14.AnnulusRural

@[expose] public section

open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18
namespace Paper2.ExtKNTW18Leaps

variable {V E : Type} {S : Society V E} {k : ℕ}

private theorem opposite_bump {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _).subset⟩

private theorem Leap.gridlet_of_cross_with_three_feet_on_one_side (L : Leap S k)
    {i : Fin (k + 1)} (hi : i ≠ 0) {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hPi : Disjoint V(P) V(L.path i)) (hQi : Disjoint V(Q) V(L.path i))
    (ho : S.Ω.IsClockwiseSeq [L.left 0,L.left i,a,b,c,L.right 0,d,L.right i]) :
    HasGridlet S := by
  have he : S.Ω.IsClockwiseSeq [d,L.right i,L.left 0,L.left i,a,b,c,L.right 0] :=
    ho.append_comm (L₂ := [d,L.right i])
  refine ⟨![d,L.right i,L.left 0,a], ![b,L.left i,L.right 0,c], ![Q,L.path i,L.path 0,P],
    Or.inl he, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact opposite_bump hQ
    · exact opposite_bump (L.bump i)
    · exact L.bump 0
    · exact hP
  · intro j l hne w hW
    have disj : Disjoint V((![Q,L.path i,L.path 0,P] : Fin 4 → Graph V E) j)
        V((![Q,L.path i,L.path 0,P] : Fin 4 → Graph V E) l) := by
      fin_cases j <;> fin_cases l
      all_goals first
        | exact (hne rfl).elim
        | exact hPQ | exact hPQ.symm
        | exact hP₀ | exact hP₀.symm
        | exact hQ₀ | exact hQ₀.symm
        | exact hPi | exact hPi.symm
        | exact hQi | exact hQi.symm
        | exact L.disjoint hi | exact L.disjoint hi.symm
    exact (Set.disjoint_left.mp disj hW.1 hW.2).elim

private theorem Leap.separated_doublecross_of_cross_after_two_bumps (L : Leap S k)
    {i j : Fin (k + 1)} (hi : i ≠ 0) (hj : j ≠ 0) (hji : j ≠ i)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hPi : Disjoint V(P) V(L.path i)) (hQi : Disjoint V(Q) V(L.path i))
    (hPj : Disjoint V(P) V(L.path j)) (hQj : Disjoint V(Q) V(L.path j))
    (ho : S.Ω.IsClockwiseSeq [L.left 0,L.left i,L.left j,a,b,c,d,L.right 0,L.right j,L.right i]) :
    HasSeparatedDoublecross S := by
  have hf : S.Ω.IsClockwiseSeq [L.left 0,L.left i,a,b,c,d,L.right 0,L.right i] := ho.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have he : S.Ω.IsClockwiseSeq [a,b,c,d,L.right 0,L.right i,L.left 0,L.left i] :=
    hf.append_comm (L₁ := [L.left 0,L.left i])
  have hx : L.left j ∈ S.Ω.interval (L.left i) b :=
    S.Ω.mem_interval_of_lt ho (i₁ := 1) (i₂ := 2) (i₃ := 4) (by decide) (by decide) (by simp)
  have hy : L.right j ∈ S.Ω.interval d (L.right i) :=
    S.Ω.mem_interval_of_lt ho (i₁ := 6) (i₂ := 8) (i₃ := 9) (by decide) (by decide) (by simp)
  exact separated_doublecross_of_free_connector (Or.inl rfl) he hP hQ
    (opposite_bump (L.bump 0)) (opposite_bump (L.bump i)) hPQ hP₀ hPi hQ₀ hQi (L.disjoint hi.symm)
    (L.bump j).1.1
    ⟨Or.inr (Or.inr hx), fun e => e.elim (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ hx))
      (fun e => e.elim
        (fun e => Set.disjoint_left.mp hPj hP.1.1.right_mem (e ▸ (L.bump j).1.1.left_mem))
        (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ hx)))⟩
    ⟨Or.inr (Or.inr hy), fun e => e.elim (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ hy))
      (fun e => e.elim
        (fun e => Set.disjoint_left.mp (L.disjoint hj) (L.bump j).1.1.right_mem
          (e.symm ▸ (L.bump 0).1.1.left_mem))
        (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ hy)))⟩
    (hPj.symm.mono_left sdiff_subset) (hQj.symm.mono_left sdiff_subset)
    ((L.disjoint hj).mono_left sdiff_subset) ((L.disjoint hji).mono_left sdiff_subset)


/-- The inside comparator gives the same gridlet on the opposite side
of the four feet. -/
private theorem Leap.gridlet_of_cross_before_inside_bump (L : Leap S k)
    {i : Fin (k + 1)} (hi : i ≠ 0) {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hPi : Disjoint V(P) V(L.path i)) (hQi : Disjoint V(Q) V(L.path i))
    (ho : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,L.left i,L.right 0,L.right i,d]) :
    HasGridlet S := by
  refine ⟨![L.left 0,a,b,L.left i], ![L.right 0,c,d,L.right i], ![L.path 0,P,Q,L.path i],
    Or.inl ho, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact L.bump 0
    · exact hP
    · exact hQ
    · exact L.bump i
  · intro j l hne w hW
    have disj : Disjoint V((![L.path 0,P,Q,L.path i] : Fin 4 → Graph V E) j)
        V((![L.path 0,P,Q,L.path i] : Fin 4 → Graph V E) l) := by
      fin_cases j <;> fin_cases l
      all_goals first
        | exact (hne rfl).elim
        | exact hPQ | exact hPQ.symm
        | exact hP₀ | exact hP₀.symm
        | exact hQ₀ | exact hQ₀.symm
        | exact hPi | exact hPi.symm
        | exact hQi | exact hQi.symm
        | exact L.disjoint hi | exact L.disjoint hi.symm
    exact (Set.disjoint_left.mp disj hW.1 hW.2).elim

private theorem Leap.separated_doublecross_of_cross_before_two_bumps (L : Leap S k)
    {i j : Fin (k + 1)} (hi : i ≠ 0) (hj : j ≠ 0) (hji : j ≠ i)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hPi : Disjoint V(P) V(L.path i)) (hQi : Disjoint V(Q) V(L.path i))
    (hPj : Disjoint V(P) V(L.path j)) (hQj : Disjoint V(Q) V(L.path j))
    (ho : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,d,L.left j,L.left i,L.right 0,L.right i,L.right j]) :
    HasSeparatedDoublecross S := by
  have hf : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,d,L.left i,L.right 0,L.right i] := ho.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have he : S.Ω.reverse.IsClockwiseSeq [d,c,b,a,L.left 0,L.right i,L.right 0,L.left i] := by
    have h := clockwise_reverse _ hf
    exact h.append_comm (L₁ := [L.right i,L.right 0,L.left i])
  have hreverse (x y : V) : S.Ω.reverse.interval x y = S.Ω.interval y x :=
    GraphMinor.GM14.interval_reverse S.Ω x y
  have hx : L.left j ∈ S.Ω.reverse.interval (L.left i) c := by
    rw [hreverse]
    exact S.Ω.mem_interval_of_lt ho (i₁ := 3) (i₂ := 5) (i₃ := 6) (by decide) (by decide) (by simp)
  have hy : L.right j ∈ S.Ω.reverse.interval a (L.right i) := by
    rw [hreverse]
    exact S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt ho
      (i₁ := 1) (i₂ := 8) (i₃ := 9) (by decide) (by decide) (by simp))
  exact separated_doublecross_of_free_connector (Or.inr rfl) he (opposite_bump hQ) (opposite_bump hP)
    (L.bump 0) (opposite_bump (L.bump i)) hPQ.symm hQ₀ hQi hP₀ hPi (L.disjoint hi.symm)
    (L.bump j).1.1
    ⟨Or.inr (Or.inr hx), fun e => e.elim (fun e => S.Ω.reverse.not_mem_interval_right _ _ (e ▸ hx))
      (fun e => e.elim
        (fun e => Set.disjoint_left.mp hQj hQ.1.1.left_mem (e ▸ (L.bump j).1.1.left_mem))
        (fun e => S.Ω.reverse.not_mem_interval_left _ _ (e ▸ hx)))⟩
    ⟨Or.inr (Or.inr hy), fun e => e.elim (fun e => S.Ω.reverse.not_mem_interval_left _ _ (e ▸ hy))
      (fun e => e.elim
        (fun e => Set.disjoint_left.mp (L.disjoint hj) (L.bump j).1.1.right_mem
          (e.symm ▸ (L.bump 0).1.1.right_mem))
        (fun e => S.Ω.reverse.not_mem_interval_right _ _ (e ▸ hy)))⟩
    (hQj.symm.mono_left sdiff_subset) (hPj.symm.mono_left sdiff_subset)
    ((L.disjoint hj).mono_left sdiff_subset) ((L.disjoint hji).mono_left sdiff_subset)


private def strictMiddleOrder (L : Leap S 4) (i : Fin 3) (U W : List V) : List V :=
  if i.val = 0 then [L.left 0,L.left 1] ++ U ++
    [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2] ++ W ++ [L.right 1]
  else if i.val = 1 then [L.left 0,L.left 1,L.left 2] ++ U ++
    [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3] ++ W ++ [L.right 2,L.right 1]
  else [L.left 0,L.left 1,L.left 2,L.left 3] ++ U ++
    [L.left 4,L.right 0,L.right 4] ++ W ++ [L.right 3,L.right 2,L.right 1]

private theorem strictMiddleOrder_sublist (L : Leap S 4) (i : Fin 3) {U W : List V} :
    [L.left 0,L.left 1] ++ U ++ [L.right 0] ++ W ++ [L.right 1] <+ strictMiddleOrder L i U W := by
  have step {A B C : List V} (hA : [L.left 0,L.left 1] <+ A) (hB : [L.right 0] <+ B)
      (hC : [L.right 1] <+ C) :
      [L.left 0,L.left 1] ++ U ++ [L.right 0] ++ W ++ [L.right 1] <+ A ++ U ++ B ++ W ++ C :=
    ((((hA.append (List.Sublist.refl U)).append hB).append (List.Sublist.refl W)).append hC)
  fin_cases i
  · exact step (A := [L.left 0,L.left 1])
      (B := [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2])
      (C := [L.right 1]) (by simp) (by simp) (by simp)
  · exact step (A := [L.left 0,L.left 1,L.left 2])
      (B := [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3])
      (C := [L.right 2,L.right 1]) (by simp) (by simp) (by simp)
  · exact step (A := [L.left 0,L.left 1,L.left 2,L.left 3])
      (B := [L.left 4,L.right 0,L.right 4]) (C := [L.right 3,L.right 2,L.right 1])
      (by simp) (by simp) (by simp)

private theorem Leap.obstruction_of_strict_middle_cross_upper_orientation (L : Leap S 4)
    (i : Fin 3) {U W : List V} {P Q : Graph V E} {a b c d : V}
    (he : [a,b,c,d] = U ++ W) (hU : U ≠ [])
    (ho : S.Ω.IsClockwiseSeq (strictMiddleOrder L i U W))
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPdis : ∀ j, Disjoint V(P) V(L.path j)) (hQdis : ∀ j, Disjoint V(Q) V(L.path j)) :
    HasSocietyObstruction S := by
  have hseq := ho.sublist (strictMiddleOrder_sublist L i (U := U) (W := W))
  rcases U with _ | ⟨u₁, U⟩
  · exact (hU rfl).elim
  rcases U with _ | ⟨u₂, U⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj (by simpa only [List.cons_append, List.nil_append] using he)
    have order : S.Ω.IsClockwiseSeq [L.flip.left 0,b,c,d,L.flip.left 4,L.flip.right 0,L.flip.right 4,a] :=
      (show S.Ω.IsClockwiseSeq ([L.left 0,L.left 1,a] ++ [L.right 0,b,c,d,L.right 1]) from hseq).append_comm
    exact Or.inr (Or.inr (Or.inl (L.flip.gridlet_of_cross_before_inside_bump (i := 4) (by decide)
      hQ (opposite_bump hP) hPQ.symm (hQdis 0) (hPdis 0) (hQdis 1) (hPdis 1) order)))
  rcases U with _ | ⟨u₃, U⟩
  · have he' : a = u₁ ∧ b = u₂ ∧ [c,d] = W := by simpa only [List.cons_append, List.nil_append, List.cons.injEq] using he
    rcases he' with ⟨rfl,rfl,rfl⟩
    have order : S.Ω.IsClockwiseSeq [L.left 0,a,b,L.right 0,c,d] := hseq.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    refine Or.inr (Or.inl ⟨![L.left 0,a,b], ![L.right 0,c,d], ![L.path 0,P,Q], order, ?_, ?_⟩)
    · intro j
      fin_cases j
      · exact L.bump 0
      · exact hP
      · exact hQ
    · intro j l hjl
      fin_cases j <;> fin_cases l
      all_goals first
        | exact (hjl rfl).elim
        | exact hPQ | exact hPQ.symm
        | exact hPdis 0 | exact (hPdis 0).symm
        | exact hQdis 0 | exact (hQdis 0).symm
  rcases U with _ | ⟨u₄, U⟩
  · have he' : a = u₁ ∧ b = u₂ ∧ c = u₃ ∧ [d] = W := by
      simpa only [List.cons_append, List.nil_append, List.cons.injEq] using he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he'
    exact Or.inr (Or.inr (Or.inl (L.gridlet_of_cross_with_three_feet_on_one_side (by decide)
      hP hQ hPQ (hPdis 0) (hQdis 0) (hPdis 1) (hQdis 1) hseq)))
  · simp only [List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := he
    have before {j l : Fin 5} (hj : j ≠ 0) (hl : l ≠ 0) (hjl : j ≠ l)
        (h : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,d,L.left j,L.left l,L.right 0,L.right l,L.right j]) :
        HasSocietyObstruction S := Or.inr (Or.inr (Or.inr
      (L.separated_doublecross_of_cross_before_two_bumps hl hj hjl hP hQ hPQ (hPdis 0) (hQdis 0)
        (hPdis l) (hQdis l) (hPdis j) (hQdis j) h)))
    have after {j l : Fin 5} (hj : j ≠ 0) (hl : l ≠ 0) (hjl : j ≠ l)
        (h : S.Ω.IsClockwiseSeq [L.left 0,L.left l,L.left j,a,b,c,d,L.right 0,L.right j,L.right l]) :
        HasSocietyObstruction S := Or.inr (Or.inr (Or.inr
      (L.separated_doublecross_of_cross_after_two_bumps hl hj hjl hP hQ hPQ (hPdis 0) (hQdis 0)
        (hPdis l) (hQdis l) (hPdis j) (hQdis j) h)))
    fin_cases i
    · apply before (j := 3) (l := 4) (by decide) (by decide) (by decide)
      exact ho.sublist (by
        simp [strictMiddleOrder])
    · apply before (j := 3) (l := 4) (by decide) (by decide) (by decide)
      exact ho.sublist (by
        simp [strictMiddleOrder])
    · apply after (j := 2) (l := 1) (by decide) (by decide) (by decide)
      exact ho.sublist (by
        simp [strictMiddleOrder] ;
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)

private theorem Leap.obstruction_of_strict_middle_cross (L : Leap S 4) (i : Fin 3)
    {U W : List V} {P Q : Graph V E} {a b c d : V}
    (he : [a,b,c,d] = U ++ W)
    (ho : S.Ω.IsClockwiseSeq (strictMiddleOrder L i U W))
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPdis : ∀ j, Disjoint V(P) V(L.path j)) (hQdis : ∀ j, Disjoint V(Q) V(L.path j)) :
    HasSocietyObstruction S := by
  by_cases hU : U = []
  · subst U
    have hw : W = [a,b,c,d] := he.symm
    subst W
    have hPdis' (j : Fin 5) : Disjoint V(P) V(L.flip.path j) := hPdis (Leap.mirror j)
    have hQdis' (j : Fin 5) : Disjoint V(Q) V(L.flip.path j) := hQdis (Leap.mirror j)
    fin_cases i
    · have horder : S.Ω.IsClockwiseSeq (strictMiddleOrder L.flip 2 [a,b,c,d] []) :=
        ho.append_comm (L₁ := [L.left 0,L.left 1,L.left 2,L.left 3,L.left 4])
      exact L.flip.obstruction_of_strict_middle_cross_upper_orientation 2 rfl (by simp)
        horder hP hQ hPQ hPdis' hQdis'
    · have horder : S.Ω.IsClockwiseSeq (strictMiddleOrder L.flip 1 [a,b,c,d] []) :=
        ho.append_comm (L₁ := [L.left 0,L.left 1,L.left 2,L.left 3,L.left 4])
      exact L.flip.obstruction_of_strict_middle_cross_upper_orientation 1 rfl (by simp)
        horder hP hQ hPQ hPdis' hQdis'
    · have horder : S.Ω.IsClockwiseSeq (strictMiddleOrder L.flip 0 [a,b,c,d] []) :=
        ho.append_comm (L₁ := [L.left 0,L.left 1,L.left 2,L.left 3,L.left 4])
      exact L.flip.obstruction_of_strict_middle_cross_upper_orientation 0 rfl (by simp)
        horder hP hQ hPQ hPdis' hQdis'
  · exact L.obstruction_of_strict_middle_cross_upper_orientation i he hU ho hP hQ hPQ hPdis hQdis

private theorem Leap.obstruction_of_strict_middle_cross_lower_first (L : Leap S 4) (i : Fin 3)
    {U W : List V} {P Q : Graph V E} {a b c d : V}
    (he : [a,b,c,d] = W ++ U)
    (ho : S.Ω.IsClockwiseSeq (strictMiddleOrder L i U W))
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPdis : ∀ j, Disjoint V(P) V(L.path j)) (hQdis : ∀ j, Disjoint V(Q) V(L.path j)) :
    HasSocietyObstruction S := by
  rcases W with _ | ⟨v₁,W⟩
  · exact L.obstruction_of_strict_middle_cross i (by simpa only [List.nil_append, List.append_nil] using he) ho hP hQ hPQ hPdis hQdis
  rcases W with _ | ⟨v₂,W⟩
  · have he' : a = v₁ ∧ [b,c,d] = U := List.cons.inj (by simpa only [List.cons_append, List.nil_append] using he)
    rcases he' with ⟨rfl,rfl⟩
    exact L.obstruction_of_strict_middle_cross i rfl ho hQ (opposite_bump hP) hPQ.symm hQdis hPdis
  rcases W with _ | ⟨v₃,W⟩
  · have he' : a = v₁ ∧ b = v₂ ∧ [c,d] = U := by simpa only [List.cons_append,List.nil_append,List.cons.injEq] using he
    rcases he' with ⟨rfl,rfl,rfl⟩
    exact L.obstruction_of_strict_middle_cross i rfl ho (opposite_bump hP) (opposite_bump hQ) hPQ hPdis hQdis
  rcases W with _ | ⟨v₄,W⟩
  · have he' : a = v₁ ∧ b = v₂ ∧ c = v₃ ∧ [d] = U := by
      simpa only [List.cons_append,List.nil_append,List.cons.injEq] using he
    rcases he' with ⟨rfl,rfl,rfl,rfl⟩
    exact L.obstruction_of_strict_middle_cross i rfl ho (opposite_bump hQ) hP hPQ.symm hQdis hPdis
  · simp only [List.cons_append,List.cons.injEq,List.nil_eq,List.append_eq_nil_iff] at he
    rcases he with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact L.obstruction_of_strict_middle_cross i rfl ho hP hQ hPQ hPdis hQdis


def middleRimLeft (i : Fin 3) : Fin 5 := ⟨i.val + 1, by have := i.isLt; omega⟩

def middleRimRight (i : Fin 3) : Fin 5 := ⟨i.val + 2, by have := i.isLt; omega⟩

noncomputable def strictMiddleUpper (L : Leap S 4) (i : Fin 3) : List V :=
  S.Ω.intervalList (L.bump (middleRimLeft i)).1.2.2.1 (L.bump (middleRimRight i)).1.2.2.1

noncomputable def strictMiddleLower (L : Leap S 4) (i : Fin 3) : List V :=
  S.Ω.intervalList (L.bump (middleRimRight i)).1.2.2.2 (L.bump (middleRimLeft i)).1.2.2.2

private theorem strictMiddleOrder_clockwise (L : Leap S 4) (i : Fin 3) {U W : List V}
    (hU : U <+ strictMiddleUpper L i) (hW : W <+ strictMiddleLower L i) :
    S.Ω.IsClockwiseSeq (strictMiddleOrder L i U W) := by
  have base : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2,L.right 1] := L.clockwise
  fin_cases i
  · have h₁ := clockwise_refine_interval_between S.Ω (A := [L.left 0]) (B := [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2,L.right 1])
      (L.bump 1).1.2.2.1 (L.bump 2).1.2.2.1 base
    have h₂ : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1] ++ U ++ [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2,L.right 1]) := by
      apply h₁.sublist
      simpa [strictMiddleUpper, middleRimLeft, middleRimRight, List.append_assoc] using
        (((List.Sublist.refl [L.left 0]).append (List.Sublist.refl [L.left 1])).append hU).append
        ((List.Sublist.refl [L.left 2]).append (List.Sublist.refl [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2,L.right 1]))
    have h₃ := clockwise_refine_interval_between S.Ω (A := ([L.left 0,L.left 1] ++ U ++ [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3])) (B := [])
      (L.bump 2).1.2.2.2 (L.bump 1).1.2.2.2 (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₂)
    apply h₃.sublist
    simpa [strictMiddleOrder, strictMiddleLower, middleRimLeft, middleRimRight, List.append_assoc] using
      (((List.Sublist.refl ([L.left 0,L.left 1] ++ U ++ [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3])).append (List.Sublist.refl [L.right 2])).append hW).append
      ((List.Sublist.refl [L.right 1]).append (List.Sublist.refl []))
  · have h₁ := clockwise_refine_interval_between S.Ω (A := [L.left 0,L.left 1]) (B := [L.left 4,L.right 0,L.right 4,L.right 3,L.right 2,L.right 1])
      (L.bump 2).1.2.2.1 (L.bump 3).1.2.2.1 base
    have h₂ : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1,L.left 2] ++ U ++ [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2,L.right 1]) := by
      apply h₁.sublist
      simpa [strictMiddleUpper, middleRimLeft, middleRimRight, List.append_assoc] using
        (((List.Sublist.refl [L.left 0,L.left 1]).append (List.Sublist.refl [L.left 2])).append hU).append
        ((List.Sublist.refl [L.left 3]).append (List.Sublist.refl [L.left 4,L.right 0,L.right 4,L.right 3,L.right 2,L.right 1]))
    have h₃ := clockwise_refine_interval_between S.Ω (A := ([L.left 0,L.left 1,L.left 2] ++ U ++ [L.left 3,L.left 4,L.right 0,L.right 4])) (B := [L.right 1])
      (L.bump 3).1.2.2.2 (L.bump 2).1.2.2.2 (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₂)
    apply h₃.sublist
    simpa [strictMiddleOrder, strictMiddleLower, middleRimLeft, middleRimRight, List.append_assoc] using
      (((List.Sublist.refl ([L.left 0,L.left 1,L.left 2] ++ U ++ [L.left 3,L.left 4,L.right 0,L.right 4])).append (List.Sublist.refl [L.right 3])).append hW).append
      ((List.Sublist.refl [L.right 2]).append (List.Sublist.refl [L.right 1]))
  · have h₁ := clockwise_refine_interval_between S.Ω (A := [L.left 0,L.left 1,L.left 2]) (B := [L.right 0,L.right 4,L.right 3,L.right 2,L.right 1])
      (L.bump 3).1.2.2.1 (L.bump 4).1.2.2.1 base
    have h₂ : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1,L.left 2,L.left 3] ++ U ++ [L.left 4,L.right 0,L.right 4,L.right 3,L.right 2,L.right 1]) := by
      apply h₁.sublist
      simpa [strictMiddleUpper, middleRimLeft, middleRimRight, List.append_assoc] using
        (((List.Sublist.refl [L.left 0,L.left 1,L.left 2]).append (List.Sublist.refl [L.left 3])).append hU).append
        ((List.Sublist.refl [L.left 4]).append (List.Sublist.refl [L.right 0,L.right 4,L.right 3,L.right 2,L.right 1]))
    have h₃ := clockwise_refine_interval_between S.Ω (A := ([L.left 0,L.left 1,L.left 2,L.left 3] ++ U ++ [L.left 4,L.right 0])) (B := [L.right 2,L.right 1])
      (L.bump 4).1.2.2.2 (L.bump 3).1.2.2.2 (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h₂)
    apply h₃.sublist
    simpa [strictMiddleOrder, strictMiddleLower, middleRimLeft, middleRimRight, List.append_assoc] using
      (((List.Sublist.refl ([L.left 0,L.left 1,L.left 2,L.left 3] ++ U ++ [L.left 4,L.right 0])).append (List.Sublist.refl [L.right 4])).append hW).append
      ((List.Sublist.refl [L.right 3]).append (List.Sublist.refl [L.right 2,L.right 1]))

/-- Disjoint bumps alternating on the two open arcs of a middle
strip give a society obstruction if they avoid the leap. -/
theorem Leap.obstruction_of_strict_middle_cross_of_bumps (L : Leap S 4) (i : Fin 3)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPdis : ∀ j, Disjoint V(P) V(L.path j)) (hQdis : ∀ j, Disjoint V(Q) V(L.path j))
    (ho : [a,b,c,d].Sublist (strictMiddleLower L i ++ strictMiddleUpper L i)) :
    HasSocietyObstruction S := by
  obtain ⟨W,U,he,hW,hU⟩ := List.sublist_append_iff.mp ho
  exact L.obstruction_of_strict_middle_cross_lower_first i he (strictMiddleOrder_clockwise L i hU hW)
    hP hQ hPQ hPdis hQdis

/-- A cross in the rim order of a middle strip of a length-four leap
gives an obstruction if both paths avoid all five bumps. The two
boundary arcs may contain any distribution of the four ends. -/
theorem Leap.obstruction_of_strict_middle_strip_cross (L : Leap S 4) (i : Fin 3)
    (C : RimCross S.G (stripOrbitBetween (fun j : Fin 4 => L.bump j.succ) i.castSucc i.succ))
    (hRim : (stripOrbitBetween (fun j : Fin 4 => L.bump j.succ) i.castSucc i.succ).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆
      {x | x ∈ stripOrbitBetween (fun j : Fin 4 => L.bump j.succ) i.castSucc i.succ})
    (hPdis : ∀ j, Disjoint V(C.P) V(L.path j)) (hQdis : ∀ j, Disjoint V(C.Q) V(L.path j)) :
    HasSocietyObstruction S := by
  classical
  let A := (pathWalkTS (L.bump (middleRimRight i)).1.1.symm).support
  let B := (pathWalkTS (L.bump (middleRimLeft i)).1.1).support
  let U := strictMiddleUpper L i
  let W := strictMiddleLower L i
  have hS : [C.a,C.b,C.c,C.d] <+ A ++ W ++ B ++ U := C.ordered
  have hA : {x | x ∈ A} = V(L.path (middleRimRight i)) := (vertexSet_eq_support_pathWalkTS _).symm
  have hB : {x | x ∈ B} = V(L.path (middleRimLeft i)) := (vertexSet_eq_support_pathWalkTS _).symm
  let keep : V → Bool := fun x => decide (x ∉ A ∧ x ∉ B)
  have hfilterP {x : V} (hx : x ∈ V(C.P)) : keep x = true := by
    simp only [keep, decide_eq_true_eq]
    exact ⟨fun h => Set.disjoint_left.mp (hPdis _) hx (hA ▸ (show x ∈ {z | z ∈ A} from h)),
      fun h => Set.disjoint_left.mp (hPdis _) hx (hB ▸ (show x ∈ {z | z ∈ B} from h))⟩
  have hfilterQ {x : V} (hx : x ∈ V(C.Q)) : keep x = true := by
    simp only [keep, decide_eq_true_eq]
    exact ⟨fun h => Set.disjoint_left.mp (hQdis _) hx (hA ▸ (show x ∈ {z | z ∈ A} from h)),
      fun h => Set.disjoint_left.mp (hQdis _) hx (hB ▸ (show x ∈ {z | z ∈ B} from h))⟩
  have hf : [C.a,C.b,C.c,C.d].filter keep = [C.a,C.b,C.c,C.d] := by
    simp only [List.filter_cons, hfilterP C.pathP.left_mem, hfilterP C.pathP.right_mem,
      hfilterQ C.pathQ.left_mem, hfilterQ C.pathQ.right_mem, List.filter_nil, ↓reduceIte]
  have hfA : A.filter keep = [] := List.filter_eq_nil_iff.mpr fun x h h' =>
    (of_decide_eq_true h').1 h
  have hfB : B.filter keep = [] := List.filter_eq_nil_iff.mpr fun x h h' =>
    (of_decide_eq_true h').2 h
  have ho := hS.filter keep
  rw [hf] at ho
  simp only [List.filter_append,hfA,hfB,List.nil_append,List.append_nil] at ho
  obtain ⟨W',U',he,hW,hU⟩ := List.sublist_append_iff.mp
    (ho.trans ((List.filter_sublist (l := W)).append (List.filter_sublist (l := U))))
  have hnot : middleRimLeft i ≠ middleRimRight i := fun e => by
    have h := congrArg Fin.val e
    change i.val + 1 = i.val + 2 at h
    omega
  have hl : L.left (middleRimLeft i) ≠ L.left (middleRimRight i) := fun e =>
    Set.disjoint_left.mp (L.disjoint hnot) (L.bump (middleRimLeft i)).1.1.left_mem
      (by change L.left (middleRimLeft i) ∈ V(L.path (middleRimRight i)); rw [e]; exact (L.bump (middleRimRight i)).1.1.left_mem)
  have hr : L.right (middleRimRight i) ≠ L.right (middleRimLeft i) := fun e =>
    Set.disjoint_left.mp (L.disjoint hnot.symm) (L.bump (middleRimRight i)).1.1.right_mem
      (by change L.right (middleRimRight i) ∈ V(L.path (middleRimLeft i)); rw [e]; exact (L.bump (middleRimLeft i)).1.1.right_mem)
  have hexterior {x : V} (hx : x ∈ [C.a,C.b,C.c,C.d]) : x ∈ S.Ω.bar := by
    rw [he] at hx
    rcases List.mem_append.mp hx with h | h
    · exact ((S.Ω.mem_intervalList_iff _ _ hr _).mp (hW.subset h)).1.1
    · exact ((S.Ω.mem_intervalList_iff _ _ hl _).mp (hU.subset h)).1.1
  have hnd : [C.a,C.b,C.c,C.d].Nodup := hRim.sublist hS
  have hP : IsBump S C.P C.a C.c :=
    ⟨⟨C.pathP, fun e => (List.nodup_cons.mp hnd).1 (by simp [e]),
      hexterior (by simp), hexterior (by simp)⟩,
      fun _ h => C.cleanP ⟨h.1,hbar ⟨Or.inl h.1,h.2⟩⟩⟩
  have hQ : IsBump S C.Q C.b C.d :=
    ⟨⟨C.pathQ, fun e => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [e]),
      hexterior (by simp), hexterior (by simp)⟩,
      fun _ h => C.cleanQ ⟨h.1,hbar ⟨Or.inr h.1,h.2⟩⟩⟩
  exact L.obstruction_of_strict_middle_cross_lower_first i he (strictMiddleOrder_clockwise L i hU hW)
    hP hQ C.disjoint hPdis hQdis


/-- Every vertex on an open boundary arc of a middle strip is inside
the first ordinary bump and outside the last. -/
theorem strictMiddleArc_foot_sides (L : Leap S 4) (i : Fin 3) {x : V}
    (h : x ∈ strictMiddleUpper L i ∨ x ∈ strictMiddleLower L i) :
    x ∈ S.Ω.interval (L.left 1) (L.right 1) ∧
      x ∈ S.Ω.interval (L.right (Fin.last 4)) (L.left (Fin.last 4)) := by
  have result
      (h₁ : S.Ω.IsClockwiseSeq [L.left 1,x,L.right 1])
      (h₂ : S.Ω.IsClockwiseSeq [L.right (Fin.last 4),x,L.left (Fin.last 4)]) :
      x ∈ S.Ω.interval (L.left 1) (L.right 1) ∧
        x ∈ S.Ω.interval (L.right (Fin.last 4)) (L.left (Fin.last 4)) :=
    ⟨S.Ω.mem_interval_of_lt h₁ (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp),
      S.Ω.mem_interval_of_lt h₂ (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)⟩
  rcases h with hx | hx
  · have h := strictMiddleOrder_clockwise L i (List.singleton_sublist.mpr hx) (List.nil_sublist _)
    fin_cases i
    all_goals
      apply result
      · exact h.sublist (by
          simp [strictMiddleOrder];
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      · have he : S.Ω.IsClockwiseSeq [x,L.left (Fin.last 4),L.right (Fin.last 4)] := h.sublist (by
          simp [strictMiddleOrder];
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
        exact he.append_comm (L₂ := [L.right (Fin.last 4)])
  · have h := strictMiddleOrder_clockwise L i (List.nil_sublist _) (List.singleton_sublist.mpr hx)
    fin_cases i
    all_goals
      apply result
      · exact h.sublist (by
          simp [strictMiddleOrder];
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
      · have he : S.Ω.IsClockwiseSeq [L.left (Fin.last 4),L.right (Fin.last 4),x] := h.sublist (by
          simp [strictMiddleOrder];
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
        exact he.append_comm (L₁ := [L.left (Fin.last 4)])

/-- A foot of a middle-strip cross avoiding its two bordering bumps is
strictly inside the first ordinary bump and strictly outside the last. -/
theorem RimCross.strict_middle_foot_sides (L : Leap S 4) (i : Fin 3)
    {G : Graph V E}
    (C : RimCross G (stripOrbitBetween (fun j : Fin 4 => L.bump j.succ) i.castSucc i.succ))
    (hPdis : ∀ j, j ≠ 0 → Disjoint V(C.P) V(L.path j))
    (hQdis : ∀ j, j ≠ 0 → Disjoint V(C.Q) V(L.path j)) {x : V}
    (hx : x ∈ [C.a,C.b,C.c,C.d]) :
    x ∈ S.Ω.interval (L.left 1) (L.right 1) ∧
      x ∈ S.Ω.interval (L.right (Fin.last 4)) (L.left (Fin.last 4)) := by
  have hP : x ∈ V(C.P) ∨ x ∈ V(C.Q) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl C.pathP.left_mem
    · exact Or.inr C.pathQ.left_mem
    · exact Or.inl C.pathP.right_mem
    · exact Or.inr C.pathQ.right_mem
  have notBump (j : Fin 5) (hj : j ≠ 0) : x ∉ V(L.path j) :=
    hP.elim (fun h => Set.disjoint_left.mp (hPdis j hj) h) (fun h => Set.disjoint_left.mp (hQdis j hj) h)
  have hs := C.ordered.subset hx
  change x ∈ (pathWalkTS (L.bump (middleRimRight i)).1.1.symm).support ++ strictMiddleLower L i ++
    (pathWalkTS (L.bump (middleRimLeft i)).1.1).support ++ strictMiddleUpper L i at hs
  simp only [List.mem_append] at hs
  apply strictMiddleArc_foot_sides L i
  rcases hs with ((hx | hx) | hx) | hx
  · exact (notBump (middleRimRight i) (by intro e; have h := congrArg Fin.val e; change i.val + 2 = 0 at h; omega)
      ((vertexSet_eq_support_pathWalkTS _).symm ▸ (show x ∈ {w | w ∈ _} from hx))).elim
  · exact Or.inr hx
  · exact (notBump (middleRimLeft i) (by intro e; have h := congrArg Fin.val e; change i.val + 1 = 0 at h; omega)
      ((vertexSet_eq_support_pathWalkTS _).symm ▸ (show x ∈ {w | w ∈ _} from hx))).elim
  · exact Or.inl hx

end Paper2.ExtKNTW18Leaps
