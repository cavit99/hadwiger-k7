module

public import Paper2.ExtKNTW18Leaps.TriangleCrossElimination
public import Paper2.ExtKNTW18Leaps.VertexMiddleCross
import Paper2.ExtKNTW18Leaps.TriangleTunnel
import GraphMinor.GM14.AnnulusRural

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem discard_last_of_sublist_snoc {A : List V} {a b c d z : V}
    (h : [a,b,c,d] <+ A ++ [z]) : [a,b,c] <+ A := by
  obtain ⟨X,Y,he,hX,hY⟩ := List.sublist_append_iff.mp h
  have hlen : Y.length ≤ 1 := hY.length_le
  rcases Y with _ | ⟨w,Y⟩
  · rw [List.append_nil] at he
    rw [← he] at hX
    exact (List.prefix_append [a,b,c] [d]).sublist.trans hX
  · have hy : Y = [] := List.length_eq_zero_iff.mp (by change Y.length + 1 ≤ 1 at hlen; omega)
    subst Y
    have ex : [a,b,c] = X := by simpa using congrArg List.dropLast he
    exact ex.symm ▸ hX

/-- If all four feet of a central strip cross lie on its upper arc,
the inner unused bump crosses the leap's crossing bump. The third
ordinary bump connects these pairs, trimmed at the first cross contact. -/
theorem Leap.separated_doublecross_of_central_upper_cross (L : Leap S 4)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₀ : Disjoint V(P) V(L.path 0)) (hQ₀ : Disjoint V(Q) V(L.path 0))
    (hP₄ : Disjoint V(P) V(L.path 4)) (hQ₄ : Disjoint V(Q) V(L.path 4))
    (hP₃ : IsCoterminalOn (L.path 3) P (L.left 3) (L.right 3) a c)
    (hFeet : [a,b,c,d] <+
      [L.left 2] ++ S.Ω.intervalList (L.bump 2).1.2.2.1 (L.bump 3).1.2.2.1 ++ [L.left 3])
    (horder : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,d,L.left 4,L.right 0,L.right 4,L.right 3]) :
    HasSeparatedDoublecross S := by
  let I := S.Ω.intervalList (L.bump 2).1.2.2.1 (L.bump 3).1.2.2.1
  have hfeet := discard_last_of_sublist_snoc hFeet
  have h123 := L.ordinary_nested_feet (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) < 3)
  have h23 : L.left 2 ≠ L.left 3 := by
    intro e
    have hh := h123.1
    simp [e] at hh
  have h3in : L.left 3 ∈ S.Ω.interval (L.left 2) (L.left 4) :=
    S.Ω.mem_interval_of_lt (clockwise_map_of_increasing L.clockwise
      (I := [leapLeft (2 : Fin 5), leapLeft 3, leapLeft 4]) (by decide))
      (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
  have hbefore {z : V} (hz : z ∈ [a,b,c]) : L.left 3 ∈ S.Ω.interval z (L.left 4) := by
    rcases List.mem_append.mp (hfeet.subset hz) with hh | hh
    · exact (List.mem_singleton.mp hh).symm ▸ h3in
    · exact S.Ω.mem_interval_right_of_mem_interval_left h3in
        ((S.Ω.mem_intervalList_iff _ _ h23 _).mp hh)
  have hNo₃ {z : V} (hz : z ∈ [a,b,c]) (hzb : z ∈ S.Ω.bar) : z ∉ V(L.path 3) := by
    intro h
    rcases (L.bump 3).2 ⟨h,hzb⟩ with he | he
    · exact (hbefore hz).1.2 (Or.inl he.symm)
    · have h₃ : [a,b,c,d,L.right 3].Nodup := horder.1.sublist (by simp)
      have hh : z ∈ ({L.right 3} : Set V) := he
      exact (List.nodup_append.mp (show ([a,b,c,d] ++ [L.right 3]).Nodup from h₃)).2.2
        z (List.mem_append_left [d] hz) _ (by simp) hh
  have ha₃ := hNo₃ (z := a) (by simp) hP.1.2.2.1
  have hb₃ := hNo₃ (z := b) (by simp) hQ.1.2.2.1
  have hc₃ := hNo₃ (z := c) (by simp) hP.1.2.2.2
  have hP3 : Disjoint V(P) V(L.path 3) := by
    rcases hP₃ with h | ⟨J,p,q,hJ,_,hq,_,_⟩
    · exact h
    · rcases hq with rfl | rfl
      · exact (ha₃ (hJ.le.vertexSet_mono hJ.right_mem)).elim
      · exact (hc₃ (hJ.le.vertexSet_mono hJ.right_mem)).elim
  obtain ⟨K,x,hK,hK3,hx,hKQ⟩ :=
    truncate_connector_at_first_contact (X := V(Q)) (L.bump 3).1.1
  have hx₃ := hK3.vertexSet_mono hK.left_mem
  have hrev : S.Ω.reverse.IsClockwiseSeq [d,c,b,a,L.left 0,L.right 4,L.right 0,L.left 4] := by
    have hr := clockwise_reverse S.Ω (horder.sublist (List.prefix_append
      [L.left 0,a,b,c,d,L.left 4,L.right 0,L.right 4] [L.right 3]).sublist)
    change S.Ω.reverse.IsClockwiseSeq
      ([L.right 4,L.right 0,L.left 4] ++ [d,c,b,a,L.left 0]) at hr
    exact hr.append_comm
  have hreverse (x y : V) : S.Ω.reverse.interval x y = S.Ω.interval y x :=
    GraphMinor.GM14.interval_reverse S.Ω x y
  have hxAllowed : x ∈ (V(Q) ∪ closedSocietyInterval S.Ω.reverse (L.left 4) c) \
      {c,b,L.left 4} := by
    constructor
    · rcases hx with rfl | h
      · exact Or.inr (Or.inr (by rw [hreverse]; exact hbefore (by simp)))
      · exact Or.inl h
    · rintro (rfl | rfl | rfl)
      · exact hc₃ hx₃
      · exact hb₃ hx₃
      · exact disjoint_left.mp (L.disjoint (by decide : (4 : Fin 5) ≠ 3))
          (L.bump 4).1.1.left_mem hx₃
  have hv3 : L.right 3 ∈ S.Ω.interval (L.right 4) a := by
    have ho : S.Ω.IsClockwiseSeq [L.right 4,L.right 3,L.left 0,a,b,c,d,L.left 4,L.right 0] :=
      (show S.Ω.IsClockwiseSeq (([L.left 0,a,b,c,d,L.left 4,L.right 0]) ++ [L.right 4,L.right 3])
        from horder).append_comm
    exact S.Ω.mem_interval_of_lt ho (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hyAllowed : L.right 3 ∈ (V(L.path 0) ∪ closedSocietyInterval S.Ω.reverse a (L.right 4)) \
      {a,L.right 0,L.right 4} := by
    refine ⟨Or.inr (Or.inr (by rw [hreverse]; exact hv3)),?_⟩
    rintro (h | h | h)
    · exact hv3.1.2 (Or.inr h)
    · have h0 : L.right 3 ∈ V(L.path 0) := h.symm ▸ (L.bump 0).1.1.right_mem
      exact Set.disjoint_left.mp (L.disjoint (by decide : (3 : Fin 5) ≠ 0)) (L.bump 3).1.1.right_mem h0
    · exact hv3.1.2 (Or.inl h)
  have rev {R : Graph V E} {u v : V} (h : IsBump S R u v) : IsBump S R v u :=
    ⟨Society.IsOmegaPathWithEnds.symm S h.1,h.2.trans (pair_comm _ _).subset⟩
  exact separated_doublecross_of_free_connector (Or.inr rfl) hrev (rev hQ) (rev hP)
    (L.bump 0) (rev (L.bump 4)) hPQ.symm hQ₀ hQ₄ hP₀ hP₄ (L.disjoint (by decide))
    hK hxAllowed hyAllowed
    (disjoint_left.mpr fun _ hz h => hz.2 (Or.inl (hKQ ⟨hz.1,h⟩)))
    (hP3.symm.mono_left (sdiff_subset.trans hK3.vertexSet_mono))
    ((L.disjoint (by decide : (3 : Fin 5) ≠ 0)).mono_left (sdiff_subset.trans hK3.vertexSet_mono))
    ((L.disjoint (by decide : (3 : Fin 5) ≠ 4)).mono_left (sdiff_subset.trans hK3.vertexSet_mono))

private theorem Leap.obstruction_of_middle_upper_cross (L : Leap S 4)
    {r s : Fin 5} (hr : 1 ≤ r) (hs : s.val = r.val + 1)
    {P Q : Graph V E} {a b c d : V} {U W : List V}
    (he : [a,b,c,d] = U ++ W) (hlen : 2 ≤ U.length)
    (hU : U <+ [L.left r] ++ S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 ++ [L.left s])
    (hW : W <+ [L.right s] ++ S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++ [L.right r])
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPo : ∀ i, i ≠ r → i ≠ s → Disjoint V(P) V(L.path i))
    (hQo : ∀ i, i ≠ r → i ≠ s → Disjoint V(Q) V(L.path i))
    (hPco : ∀ i, i ≠ 0 → IsCoterminalOn (L.path i) P (L.left i) (L.right i) a c) :
    HasSocietyObstruction S := by
  have hr₀ := (lt_of_lt_of_le (by decide : (0 : Fin 5) < 1) hr).ne
  have hs₀ : (0 : Fin 5) ≠ s := by
    intro e
    have h := congrArg Fin.val e
    change 0 = s.val at h
    omega
  have hP₀ := hPo 0 hr₀ hs₀
  have hQ₀ := hQo 0 hr₀ hs₀
  have base : S.Ω.IsClockwiseSeq
      [L.left 0,L.left 1,L.left 2,L.left 3,L.left 4,L.right 0,
          L.right 4,L.right 3,L.right 2,L.right 1] := L.clockwise
  have refine_arcs {A B C : List V}
      (h : S.Ω.IsClockwiseSeq (A ++ [L.left r,L.left s] ++ B ++ [L.right s,L.right r] ++ C)) :
      S.Ω.IsClockwiseSeq (A ++ U ++ B ++ W ++ C) :=
    clockwise_refine_middle_closed_arcs S.Ω (L.bump r).1.2.2.1 (L.bump s).1.2.2.1
      (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 h hU hW
  have distributions : (U = [a,b] ∧ W = [c,d]) ∨ (U = [a,b,c] ∧ W = [d]) ∨
      (U = [a,b,c,d] ∧ W = []) := by
    rcases U with _ | ⟨a',U⟩
    · simp at hlen
    rcases U with _ | ⟨b',U⟩
    · simp at hlen
    rcases U with _ | ⟨c',U⟩
    · simp only [List.cons_append,List.nil_append,List.cons.injEq] at he
      exact Or.inl ⟨by simp [he.1,he.2.1],he.2.2.symm⟩
    rcases U with _ | ⟨d',U⟩
    · simp only [List.cons_append,List.nil_append,List.cons.injEq] at he
      exact Or.inr (Or.inl ⟨by simp [he.1,he.2.1,he.2.2.1],he.2.2.2.symm⟩)
    · simp only [List.cons_append,List.cons.injEq,List.nil_eq,List.append_eq_nil_iff] at he
      exact Or.inr (Or.inr ⟨by simp [he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1],he.2.2.2.2.2⟩)
  have hthree (h : S.Ω.IsClockwiseSeq [L.left 0,a,b,L.right 0,c,d]) : HasSocietyObstruction S := by
    refine Or.inr (Or.inl ⟨![L.left 0,a,b],![L.right 0,c,d],![L.path 0,P,Q],h,?_,?_⟩)
    · intro i
      fin_cases i <;> first | exact L.bump 0 | exact hP | exact hQ
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim | exact hPQ | exact hPQ.symm
        | exact hP₀ | exact hQ₀ | exact hP₀.symm | exact hQ₀.symm
  fin_cases r
  · exact (by decide : ¬(1 : Fin 5) ≤ 0) hr |>.elim
  · have es : s = 2 := Fin.ext hs
    subst s
    have h := refine_arcs (A := [L.left 0]) (C := []) (B :=
      [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3]) base
    rcases distributions with ⟨eU,eW⟩ | ⟨eU,eW⟩ | ⟨eU,eW⟩
    · exact hthree ((by simpa [eU,eW] using h :
      S.Ω.IsClockwiseSeq [L.left 0,a,b,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,c,d]).sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    · have ho : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,L.left 3,L.right 0,L.right 3,d] := by
        apply (show S.Ω.IsClockwiseSeq [L.left 0,a,b,c,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,d]
          from by simpa [eU,eW] using h).sublist
        simp
      exact Or.inr (Or.inr (Or.inl (L.gridlet_of_cross_before_inside_bump (by decide) hP hQ hPQ hP₀ hQ₀
        (hPo 3 (by decide) (by decide)) (hQo 3 (by decide) (by decide)) ho)))
    · have ho : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,d,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3] := by
        simpa [eU,eW] using h
      exact Or.inr (Or.inr (Or.inr (L.separated_doublecross_of_cross_before_two_bumps
        (i := 4) (j := 3) (by decide) (by decide) (by decide) hP hQ hPQ hP₀ hQ₀
        (hPo 4 (by decide) (by decide)) (hQo 4 (by decide) (by decide))
        (hPo 3 (by decide) (by decide)) (hQo 3 (by decide) (by decide)) ho)))
  · have es : s = 3 := Fin.ext hs
    subst s
    have h := refine_arcs (A := [L.left 0,L.left 1]) (C := [L.right 1])
      (B := [L.left 4,L.right 0,L.right 4]) base
    rcases distributions with ⟨eU,eW⟩ | ⟨eU,eW⟩ | ⟨eU,eW⟩
    · exact hthree ((by simpa [eU,eW] using h :
      S.Ω.IsClockwiseSeq [L.left 0,L.left 1,a,b,L.left 4,L.right 0,L.right 4,c,d,L.right 1]).sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    · have ho : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,a,b,c,L.right 0,d,L.right 1] := by
        apply (show S.Ω.IsClockwiseSeq [L.left 0,L.left 1,a,b,c,L.left 4,L.right 0,L.right 4,d,L.right 1]
          from by simpa [eU,eW] using h).sublist
        simp
      exact Or.inr (Or.inr (Or.inl (L.gridlet_of_cross_with_three_feet_on_one_side (by decide) hP hQ hPQ hP₀ hQ₀
        (hPo 1 (by decide) (by decide)) (hQo 1 (by decide) (by decide)) ho)))
    · have ho : S.Ω.IsClockwiseSeq [L.left 0,a,b,c,d,L.left 4,L.right 0,L.right 4,L.right 3] := by
        have hf := clockwise_refine_middle_closed_arcs S.Ω (A := [L.left 0,L.left 1])
          (B := [L.left 4,L.right 0,L.right 4]) (C := [L.right 1])
          (L.bump 2).1.2.2.1 (L.bump 3).1.2.2.1 (L.bump 3).1.2.2.2 (L.bump 2).1.2.2.2
          base hU (W := [L.right 3]) (by simp)
        exact (show S.Ω.IsClockwiseSeq
          [L.left 0,L.left 1,a,b,c,d,L.left 4,L.right 0,L.right 4,L.right 3,L.right 1]
          from by simpa [eU] using hf).sublist (by simp)
      exact Or.inr (Or.inr (Or.inr (L.separated_doublecross_of_central_upper_cross
        hP hQ hPQ hP₀ hQ₀ (hPo 4 (by decide) (by decide)) (hQo 4 (by decide) (by decide))
        (hPco 3 (by decide)) (eU ▸ hU) ho)))
  · have es : s = 4 := Fin.ext hs
    subst s
    have h := refine_arcs (A := [L.left 0,L.left 1,L.left 2]) (C := [L.right 2,L.right 1])
      (B := [L.right 0]) base
    rcases distributions with ⟨eU,eW⟩ | ⟨eU,eW⟩ | ⟨eU,eW⟩
    · exact hthree ((by simpa [eU,eW] using h :
      S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left 2,a,b,L.right 0,c,d,L.right 2,L.right 1]).sublist (by simp))
    · have ho : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,a,b,c,L.right 0,d,L.right 1] := by
        apply (show S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left 2,a,b,c,L.right 0,d,L.right 2,L.right 1]
          from by simpa [eU,eW] using h).sublist
        simp
      exact Or.inr (Or.inr (Or.inl (L.gridlet_of_cross_with_three_feet_on_one_side (by decide) hP hQ hPQ hP₀ hQ₀
        (hPo 1 (by decide) (by decide)) (hQo 1 (by decide) (by decide)) ho)))
    · have ho : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left 2,a,b,c,d,L.right 0,L.right 2,L.right 1] := by
        simpa [eU,eW] using h
      exact Or.inr (Or.inr (Or.inr (L.separated_doublecross_of_cross_after_two_bumps
        (i := 1) (j := 2) (by decide) (by decide) (by decide) hP hQ hPQ hP₀ hQ₀
        (hPo 1 (by decide) (by decide)) (hQo 1 (by decide) (by decide))
        (hPo 2 (by decide) (by decide)) (hQo 2 (by decide) (by decide)) ho)))
  · have h := s.isLt
    change s.val = 4 + 1 at hs
    omega

/-- A low-contact middle cross of a length-four leap yields an
obstruction once its arms avoid the crossing bump. -/
theorem Leap.obstruction_of_coterminal_middle_cross_four (L : Leap S 4)
    {r s : Fin 5} (hr : 1 ≤ r) (hs : s.val = r.val + 1)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPo : ∀ i, i ≠ r → i ≠ s → Disjoint V(P) V(L.path i))
    (hQo : ∀ i, i ≠ r → i ≠ s → Disjoint V(Q) V(L.path i))
    (hPco : ∀ i, i ≠ 0 → IsCoterminalOn (L.path i) P (L.left i) (L.right i) a c)
    (hQco : ∀ i, i ≠ 0 → IsCoterminalOn (L.path i) Q (L.left i) (L.right i) b d)
    (hfeet : [a,b,c,d] <+
      ([L.right s] ++ S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++ [L.right r]) ++
      ([L.left r] ++ S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 ++ [L.left s])) :
    HasSocietyObstruction S := by
  obtain ⟨W,U,he,hW,hU⟩ := List.sublist_append_iff.mp hfeet
  have hsum : 4 = W.length + U.length := by
    simpa only [List.length_cons,List.length_nil,List.length_append] using congrArg List.length he
  by_cases hl : 2 ≤ U.length
  · have rev {R : Graph V E} {u v : V} (h : IsBump S R u v) : IsBump S R v u :=
      ⟨Society.IsOmegaPathWithEnds.symm S h.1,h.2.trans (pair_comm _ _).subset⟩
    have close {P Q : Graph V E} {a b c d : V}
        (he' : [a,b,c,d] = U ++ W) (hP : IsBump S P a c) (hQ : IsBump S Q b d)
        (hPQ : Disjoint V(P) V(Q))
        (hPo : ∀ i, i ≠ r → i ≠ s → Disjoint V(P) V(L.path i))
        (hQo : ∀ i, i ≠ r → i ≠ s → Disjoint V(Q) V(L.path i))
        (hPco : ∀ i, i ≠ 0 → IsCoterminalOn (L.path i) P (L.left i) (L.right i) a c) :
        HasSocietyObstruction S :=
      L.obstruction_of_middle_upper_cross hr hs he' hl hU hW hP hQ hPQ hPo hQo hPco
    rcases W with _ | ⟨w,W⟩
    · exact close (by simpa using he) hP hQ hPQ hPo hQo hPco
    rcases W with _ | ⟨w',W⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj (by simpa only [List.cons_append,List.nil_append] using he)
      exact close rfl hQ (rev hP) hPQ.symm hQo hPo hQco
    · have hNil : W = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hsum; omega)
      subst W
      have hh : a = w ∧ b = w' ∧ [c,d] = U := by
        simpa only [List.cons_append,List.nil_append,List.cons.injEq] using he
      rcases hh with ⟨rfl,rfl,rfl⟩
      exact close rfl (rev hP) (rev hQ) hPQ hPo hQo (fun i hi => coterminal_swap (hPco i hi))
  have hw : 2 ≤ W.length := by omega
  have hlFlip (i : Fin 5) : L.flip.left i = L.right (Leap.mirror i) :=
    congrArg L.feet (Leap.oppositeFoot_left i)
  have hrFlip (i : Fin 5) : L.flip.right i = L.left (Leap.mirror i) :=
    congrArg L.feet (Leap.oppositeFoot_right i)
  have close_flip {r' s' : Fin 5} (hr' : 1 ≤ r') (hs' : s'.val = r'.val + 1)
      (hR : Leap.mirror r' = s) (hS : Leap.mirror s' = r)
      (hU' : W <+ [L.flip.left r'] ++
        S.Ω.intervalList (L.flip.bump r').1.2.2.1 (L.flip.bump s').1.2.2.1 ++ [L.flip.left s'])
      (hW' : U <+ [L.flip.right s'] ++
        S.Ω.intervalList (L.flip.bump s').1.2.2.2 (L.flip.bump r').1.2.2.2 ++ [L.flip.right r']) :
      HasSocietyObstruction S := by
    apply L.flip.obstruction_of_middle_upper_cross hr' hs' he hw hU' hW' hP hQ hPQ
    · intro i hi hj
      exact hPo _ (hS ▸ Leap.mirror_injective.ne hj) (hR ▸ Leap.mirror_injective.ne hi)
    · intro i hi hj
      exact hQo _ (hS ▸ Leap.mirror_injective.ne hj) (hR ▸ Leap.mirror_injective.ne hi)
    · intro i hi
      have hh := hPco (Leap.mirror i) ((show Leap.mirror (0 : Fin 5) = 0 from rfl) ▸ Leap.mirror_injective.ne hi)
      rw [hlFlip,hrFlip]
      rcases hh with h | ⟨J,p,q,hJ,hq,hq',hJP,hJV⟩
      · exact Or.inl h
      · exact Or.inr ⟨J,p,q,hJ,hq.symm,hq',hJP,hJV⟩
  fin_cases r
  · exact (by decide : ¬(1 : Fin 5) ≤ 0) hr |>.elim
  · have es : s = 2 := Fin.ext hs
    subst s
    exact close_flip (r' := 3) (s' := 4) (by decide) rfl rfl rfl hW hU
  · have es : s = 3 := Fin.ext hs
    subst s
    exact close_flip (r' := 2) (s' := 3) (by decide) rfl rfl rfl hW hU
  · have es : s = 4 := Fin.ext hs
    subst s
    exact close_flip (r' := 1) (s' := 2) (by decide) rfl rfl rfl hW hU
  · have h := s.isLt
    change s.val = 4 + 1 at hs
    omega

/-- Triangle-edge deletion excludes every middle strip cross with at
most two contacts on each bordering bump. The compression takes place
in the triangle-deleted graph. -/
theorem Leap.CircuitFrame.Arcs.no_small_triangle_deleted_middle_cross
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {U : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    {r s : Fin 5} (hr : 1 ≤ r) (hrs : s.val = r.val + 1)
    (C : RimCross U.G ((pathWalkTS (L.bump s).1.1.symm).support ++
        S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++
        (pathWalkTS (L.bump r).1.1).support ++
        S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1))
    (hN : ((pathWalkTS (L.bump s).1.1.symm).support ++
        S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++
        (pathWalkTS (L.bump r).1.1).support ++
        S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x |
      x ∈ (pathWalkTS (L.bump s).1.1.symm).support ++
        S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++
        (pathWalkTS (L.bump r).1.1).support ++
        S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1})
    (hPo : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(C.P) V(L.path i))
    (hQo : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(C.Q) V(L.path i))
    (hcr : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path r)).ncard ≤ 2)
    (hcs : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path s)).ncard ≤ 2) : False := by
  have hlt : r < s := by change r.val < s.val; omega
  have hr₀ := ((by decide : (0 : Fin 5) < 1).trans_le hr).ne'
  have hs₀ := ((by decide : (0 : Fin 5) < 1).trans_le (hr.trans hlt.le)).ne'
  let I := S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2
  let J := S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1
  have leU : U.G ≤ S.G := hG.symm ▸ deleteEdges_le
  have bumpU {i : Fin 5} (hi : i ≠ 0) : IsBump U (L.path i) (L.left i) (L.right i) :=
    ⟨⟨(L.bump i).1.1.of_le (hG.symm ▸ A.ordinary_bump_le_triangle_deleted hC hs hL hi),
      (L.bump i).1.2.1,hΩ.symm ▸ (L.bump i).1.2.2.1,hΩ.symm ▸ (L.bump i).1.2.2.2⟩,
      hΩ.symm ▸ (L.bump i).2⟩
  have bumpS {P : Graph V E} {u v : V} (h : IsBump U P u v) : IsBump S P u v :=
    ⟨⟨h.1.1.mono leU,h.1.2.1,hΩ ▸ h.1.2.2.1,hΩ ▸ h.1.2.2.2⟩,hΩ ▸ h.2⟩
  have rev_bump {T : Society V E} {P : Graph V E} {u v : V} (h : IsBump T P u v) : IsBump T P v u :=
    ⟨Society.IsOmegaPathWithEnds.symm T h.1,h.2.trans (pair_comm _ _).subset⟩
  have hRing : S.Ω.IsClockwiseSeq ([L.left s,L.right s] ++ I ++ [L.right r,L.left r] ++ J) := by
    have hh := clockwise_refine_middle_closed_arcs S.Ω (A := []) (B := []) (C := [])
      (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 (L.bump s).1.2.2.2 (L.bump r).1.2.2.2
      (L.ordinary_nested_feet hr₀ hlt) (List.Sublist.refl ([L.left r] ++ J ++ [L.left s]))
      (List.Sublist.refl ([L.right s] ++ I ++ [L.right r]))
    have hh' : S.Ω.IsClockwiseSeq (([L.left r] ++ J) ++ ([L.left s,L.right s] ++ I ++ [L.right r])) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hh
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh'.append_comm
  obtain ⟨D,hDP,hDQ,hDc,hDPs,hDQs,hDPr,hDQr,hDV⟩ :=
    RimCross.lift_across_two_borders (bumpU hs₀) (rev_bump (bumpU hr₀))
      (pathWalkTS (L.bump s).1.1.symm) (pathWalkTS (L.bump r).1.1)
      (isSimple_pathWalkTS _) (isSimple_pathWalkTS _) (vertexSet_eq_support_pathWalkTS _)
      (vertexSet_eq_support_pathWalkTS _) (L.disjoint hlt.ne') hN C
      (hΩ.symm ▸ hbar) hcs hcr (hΩ.symm ▸ hRing)
  have hDord {R : Graph V E} (hR : V(R) ⊆ V(D.P) ∪ V(D.Q))
      (i : Fin 5) (hi : i ≠ 0) (hir : i ≠ r) (his : i ≠ s) :
      Disjoint V(R) V(L.path i) := by
    apply ((((hPo i hi hir his).union_left (hQo i hi hir his)).union_left
      (L.disjoint his.symm)).union_left (L.disjoint hir.symm)).mono_left
    exact hR.trans hDV
  have switch {P H : Graph V E} {a b c d : V}
      (h : IsCoterminalOn H P a b c d) : IsCoterminalOn H P b a c d := by
    rcases h with h | ⟨K,p,q,hK,hq,hq',hKP,hKV⟩
    · exact Or.inl h
    · exact Or.inr ⟨K,p,q,hK,hq.symm,hq',hKP,hKV⟩
  have finish {P Q : Graph V E} {a b c d : V}
      (hP : IsBump U P a c) (hQ : IsBump U Q b d) (hPQ : Disjoint V(P) V(Q))
      (hPord : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(P) V(L.path i))
      (hQord : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(Q) V(L.path i))
      (hPr : IsCoterminalOn (L.path r) P (L.left r) (L.right r) a c)
      (hPs : IsCoterminalOn (L.path s) P (L.left s) (L.right s) a c)
      (hQr : IsCoterminalOn (L.path r) Q (L.left r) (L.right r) b d)
      (hQs : IsCoterminalOn (L.path s) Q (L.left s) (L.right s) b d)
      (hOrd : S.Ω.IsClockwiseSeq [a,b,c,d])
      (ho : [a,b,c,d] <+ ([L.right s] ++ I ++ [L.right r]) ++ ([L.left r] ++ J ++ [L.left s])) :
      False := by
    have cot {P : Graph V E} {a b : V}
        (hPo : ∀ i, i ≠ 0 → i ≠ r → i ≠ s → Disjoint V(P) V(L.path i))
        (hPr : IsCoterminalOn (L.path r) P (L.left r) (L.right r) a b)
        (hPs : IsCoterminalOn (L.path s) P (L.left s) (L.right s) a b)
        (i : Fin 5) (hi : i ≠ 0) : IsCoterminalOn (L.path i) P (L.left i) (L.right i) a b := by
      rcases eq_or_ne i r with rfl | hir
      · exact hPr
      rcases eq_or_ne i s with rfl | his
      · exact hPs
      exact Or.inl (hPo i hi hir his)
    have feet {x : V} (hx : x ∈ ({a,b,c,d} : Set V)) :
        x ∈ closedSocietyInterval S.Ω (L.left 1) (L.right 1) ∧
          x ∈ closedSocietyInterval S.Ω (L.right 4) (L.left 4) :=
      L.middle_closed_arcs_in_extreme_sides (by decide) hr hlt
        (ho.subset (by rcases hx with rfl | rfl | rfl | rfl <;> simp))
    have cotP := cot hPord hPr hPs
    have cotQ := cot hQord hQr hQs
    have across₁ := coterminal_cross_access_in_closed_side (L.bump 1) (bumpS hP) (bumpS hQ)
      (cotP 1 (by decide)) (cotQ 1 (by decide)) hOrd (fun _ h => (feet h).1)
    have across₄ := coterminal_cross_access_in_closed_side (rev_bump (L.bump 4)) (bumpS hP) (bumpS hQ)
      (switch (cotP 4 (by decide))) (switch (cotQ 4 (by decide))) hOrd (fun _ h => (feet h).2)
    have noexp : ∀ R x z, R ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath R x z :=
      fun R x z hR => A.no_exposure_after_triangle_deletion (by decide) hC hs hL hno (hnd L) hR
    have avoid {T : Graph V E} (hT : T ∈ ({P,Q} : Set (Graph V E))) (hTU : T ≤ U.G) :
        Disjoint V(T) V(L.path 0) := by
      refine Set.disjoint_left.mpr fun x hx hx₀ => ?_
      rcases (show x ∈ V(F.spoke 0) ∪ V(F.spoke 1) from triangle_crossing_cover A hC hL ▸ hx₀)
        with hxL | hxR
      · obtain ⟨z,R,hz,hRT,hR,hR₁⟩ := across₁ T hT x hx
          (Set.disjoint_left.mp (L.disjoint (by decide : (0 : Fin 5) ≠ 1)) hx₀)
        exact A.no_triangle_deleted_path_across_ordinary_bump (by decide) hC hs hL hnd hno noexp
          (by decide : (1 : Fin 5) ≠ 0) (hG ▸ hR.of_le (hRT.trans hTU)) hR₁ (Or.inl hxL) (Or.inr hz)
      · obtain ⟨z,R,hz,hRT,hR,hR₄⟩ := across₄ T hT x hx
          (Set.disjoint_left.mp (L.disjoint (by decide : (0 : Fin 5) ≠ 4)) hx₀)
        exact A.no_triangle_deleted_path_across_ordinary_bump (by decide) hC hs hL hnd hno noexp
          (by decide : (4 : Fin 5) ≠ 0) (hG ▸ hR.symm.of_le (hRT.trans hTU)) hR₄ (Or.inr hz) (Or.inl hxR)
    have hP₀ := avoid (Or.inl rfl) hP.1.1.le
    have hQ₀ := avoid (Or.inr rfl) hQ.1.1.le
    exact hno (L.obstruction_of_coterminal_middle_cross_four hr hrs (bumpS hP) (bumpS hQ) hPQ
      (fun i hr hs => if h : i = 0 then h.symm ▸ hP₀ else hPord i h hr hs)
      (fun i hr hs => if h : i = 0 then h.symm ▸ hQ₀ else hQord i h hr hs) cotP cotQ ho)
  let K := ([L.right s] ++ I ++ [L.right r]) ++ ([L.left r] ++ J)
  have hDorder : [D.a,D.b,D.c,D.d] <+ L.left s :: K := by
    simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using D.ordered
  have hK : K ++ [L.left s] = ([L.right s] ++ I ++ [L.right r]) ++ ([L.left r] ++ J ++ [L.left s]) := by
    simp only [K,List.append_assoc]
  have hDcS : S.Ω.IsClockwiseSeq [D.a,D.b,D.c,D.d] :=
    Eq.mp (congrArg (fun Ω : CyclicPerm V => Ω.IsClockwiseSeq [D.a,D.b,D.c,D.d]) hΩ) hDc
  rcases List.sublist_cons_iff.mp hDorder with ho | ⟨T,he,ho⟩
  · exact finish hDP hDQ D.disjoint (hDord subset_union_left) (hDord subset_union_right)
      (switch hDPr) hDPs (switch hDQr) hDQs hDcS (hK ▸ ho.trans (List.prefix_append _ _).sublist)
  · obtain ⟨haa,rfl⟩ := List.cons.inj he
    have ho' : [D.b,D.c,D.d,D.a] <+ K ++ [L.left s] :=
      haa.symm ▸ ho.append (List.Sublist.refl [L.left s])
    exact finish hDQ (rev_bump hDP) D.disjoint.symm (hDord subset_union_right) (hDord subset_union_left)
      (switch hDQr) hDQs (coterminal_swap (switch hDPr)) (coterminal_swap hDPs)
      (hDcS.append_comm (L₁ := [D.a])) (hK ▸ ho')

end Paper2.ExtKNTW18Leaps
