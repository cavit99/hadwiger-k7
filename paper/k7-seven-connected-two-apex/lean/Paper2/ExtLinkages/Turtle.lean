module

public import Paper2.ExtLinkages.CrossedPaths
public import Paper2.ExtLinkages.LargeSociety
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section10e

/-! A turtle whose disjoint body paths land on different legs can
produce three crossed paths by following portions of those legs. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09

private theorem different_leg_attachments_give_three_crossings {V E : Type}
    {S : Society V E} {u v : Fin 3 → V} {a b : Fin 2 → V}
    {P Q : Fin 2 → Graph V E} {K : Graph V E}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (hK : IsGraphPathWithEnds S.G K (u 2) (v 2))
    (hPd : Disjoint V(P 0) V(P 1)) (hPK : ∀ i, Disjoint V(P i) V(K))
    (ha : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2)) (ha01 : a 0 ≠ a 1)
    (haK : ∀ i, a i ∉ V(K))
    (hb : ∀ i, b i ∈ V(P i))
    (hQ : ∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i))
    (hQd : Disjoint V(Q 0) V(Q 1))
    (hQi : ∀ i, Disjoint (V(Q i) \ {a i, b i}) ((⋃ j, V(P j)) ∪ V(K))) :
    ∃ (x y : Fin 3 → V) (F : Fin 3 → Graph V E),
      S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 0, y 1, y 2] ∧
      (∀ i, IsGraphPathWithEnds S.G (F i) (x i) (y i)) ∧
      Pairwise fun i j => Disjoint V(F i) V(F j) := by
  have hcw' (i : Fin 2) : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a i, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw (ha i)
  have hna (i : Fin 2) :
      a i ≠ u 0 ∧ a i ≠ u 1 ∧ a i ≠ v 0 ∧ a i ≠ v 1 := by
    have h := (hcw' i).1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or, and_true] at h
    exact ⟨Ne.symm h.1.2.2.2.2.1, Ne.symm h.2.1.2.2.2.1, Ne.symm h.2.2.1.2.2.1,
      Ne.symm h.2.2.2.1.2.1⟩
  have haP (i j : Fin 2) : a i ∉ V(P j) := by
    intro h
    have hm := (hP j).2 ⟨h, (ha i).1.1⟩
    fin_cases j
    · exact hm.elim (hna i).1 (hna i).2.2.1
    · exact hm.elim (hna i).2.1 (hna i).2.2.2
  have hshare (i : Fin 2) : V(Q i) ∩ V(P i) = {b i} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨(hQ i).right_mem, hb i⟩)
    rintro z ⟨hzQ, hzP⟩
    by_contra h
    exact Set.disjoint_left.mp (hQi i) ⟨hzQ, by
      rintro (rfl | he)
      · exact haP i i hzP
      · exact h he⟩ (Or.inl (mem_iUnion.mpr ⟨i, hzP⟩))
  have hQother {i j : Fin 2} (hne : i ≠ j) : Disjoint V(Q i) V(P j) := by
    refine Set.disjoint_left.mpr (fun z hzQ hzP => ?_)
    apply Set.disjoint_left.mp (hQi i) _ (Or.inl (mem_iUnion.mpr ⟨j, hzP⟩))
    refine ⟨hzQ, ?_⟩
    rintro (rfl | rfl)
    · exact haP i j hzP
    · have hd : Disjoint V(P i) V(P j) := by
        fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim | exact hPd | exact hPd.symm
      exact Set.disjoint_left.mp hd (hb i) hzP
  have hQK (i : Fin 2) : Disjoint V(Q i) V(K) := by
    refine Set.disjoint_left.mpr (fun z hzQ hzK => ?_)
    apply Set.disjoint_left.mp (hQi i) _ (Or.inr hzK)
    refine ⟨hzQ, ?_⟩
    rintro (rfl | rfl)
    · exact haK i hzK
    · exact Set.disjoint_left.mp (hPK i) (hb i) hzK
  have hext (i : Fin 2) {e : V} (he : e ∈ V(P i)) :
      ∃ A, IsGraphPathWithEnds S.G A e (a i) ∧ V(A) ⊆ V(Q i) ∪ V(P i) := by
    obtain ⟨R, hRP, _, hR⟩ := (hP i).1.1.exists_subpath he (hb i)
    have hRQ : V(R) ∩ V(Q i) = {b i} := by
      refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hR.right_mem, (hQ i).right_mem⟩)
      rintro z ⟨hzR, hzQ⟩
      exact (hshare i).subset ⟨hzQ, hRP.vertexSet_mono hzR⟩
    refine ⟨subgraphUnion S.G R (Q i), hR.subgraphUnion (hQ i).symm hRQ, ?_⟩
    rw [vertexSet_subgraphUnion, union_comm V(R)]
    exact union_subset_union_right _ hRP.vertexSet_mono
  have hnew {A B : Graph V E} (hA : V(A) ⊆ V(Q 0) ∪ V(P 0)) (hB : V(B) ⊆ V(Q 1) ∪ V(P 1)) :
      Disjoint V(A) V(B) ∧ Disjoint V(A) V(K) ∧ Disjoint V(B) V(K) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨hQd, hQother (by decide : (0 : Fin 2) ≠ 1)⟩,
          disjoint_union_right.mpr ⟨(hQother (by decide : (1 : Fin 2) ≠ 0)).symm, hPd⟩⟩).mono hA hB
    · exact (disjoint_union_left.mpr ⟨hQK 0, hPK 0⟩).mono_left hA
    · exact (disjoint_union_left.mpr ⟨hQK 1, hPK 1⟩).mono_left hB
  have hpack {e f p q : V} {A B : Graph V E}
      (horder : S.Ω.IsClockwiseSeq [e, f, u 2, p, q, v 2])
      (hA : IsGraphPathWithEnds S.G A e p) (hB : IsGraphPathWithEnds S.G B f q)
      (hAB : Disjoint V(A) V(B)) (hAK : Disjoint V(A) V(K)) (hBK : Disjoint V(B) V(K)) :
      ∃ (x y : Fin 3 → V) (F : Fin 3 → Graph V E),
        S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 0, y 1, y 2] ∧
        (∀ i, IsGraphPathWithEnds S.G (F i) (x i) (y i)) ∧
        Pairwise fun i j => Disjoint V(F i) V(F j) := by
    refine ⟨![e, f, u 2], ![p, q, v 2], ![A, B, K], horder, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hA
      · exact hB
      · exact hK
    · intro i j hne
      fin_cases i <;> fin_cases j <;>
        first | exact (hne rfl).elim | exact hAB | exact hAB.symm | exact hAK | exact hAK.symm |
          exact hBK | exact hBK.symm
  have ha1 := ha 1
  rw [S.Ω.interval_eq_union_of_mem (ha 0)] at ha1
  rcases ha1 with (ha1 | he) | ha1
  · have hc : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a 1, a 0, v 2] :=
      insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := [v 2]) (hcw' 0) ha1
    have horder : S.Ω.IsClockwiseSeq [u 1, v 0, u 2, a 1, a 0, v 2] := hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    obtain ⟨A, hA, hAV⟩ := hext 0 (hP 0).1.1.right_mem
    obtain ⟨B, hB, hBV⟩ := hext 1 (hP 1).1.1.left_mem
    obtain ⟨hAB, hAK, hBK⟩ := hnew hAV hBV
    exact hpack horder hB hA hAB.symm hBK hAK
  · exact (ha01.symm he).elim
  · have hc : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a 0, a 1, v 2] :=
      insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1, u 2]) (R := []) (hcw' 0) ha1
    have horder : S.Ω.IsClockwiseSeq [u 0, u 1, u 2, a 0, a 1, v 2] := hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    obtain ⟨A, hA, hAV⟩ := hext 0 (hP 0).1.1.left_mem
    obtain ⟨B, hB, hBV⟩ := hext 1 (hP 1).1.1.left_mem
    obtain ⟨hAB, hAK, hBK⟩ := hnew hAV hBV
    exact hpack horder hA hB hAB hAK hBK

/-- A sufficiently deep nest contains the minor if the turtle's neck is
a path and its two disjoint body paths reach different legs. -/
theorem turtle_different_legs_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∃ (u v : Fin 3 → V) (a b : Fin 2 → V) (P Q : Fin 2 → Graph V (Sym2 V))
        (K : Graph V (Sym2 V)) (Z : Set V),
        S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] ∧
        (∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc)) ∧
        IsTurtleNeck S (u 2) (v 2) K Z ∧ IsGraphPathWithEnds S.G K (u 2) (v 2) ∧
        Disjoint V(P 0) V(P 1) ∧ (∀ i, Disjoint V(P i) V(K)) ∧
        (∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z) ∧
        (∀ i, b i ∈ V(P i)) ∧ (∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i)) ∧
        Disjoint V(Q 0) V(Q 1) ∧
        (∀ i, Disjoint (V(Q i) \ {a i, b i}) ((⋃ j, V(P j)) ∪ V(K)))) →
      IsMinor (clique 6) G := by
  obtain ⟨L, hL, hm⟩ := three_crossed_paths_minor_of_deep_nest
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn
    ⟨u, v, a, b, P, Q, K, Z, hcw, hP, hneck, hK, hPd, hPK, ha, hb, hQ, hQd, hQi⟩
  have ha01 : a 0 ≠ a 1 := fun he =>
    Set.disjoint_left.mp hQd (hQ 0).left_mem (he ▸ (hQ 1).left_mem)
  have haK (i : Fin 2) : a i ∉ V(K) := by
    intro h
    rcases hneck with ⟨hk, _⟩ | ⟨x, y, R, T, _, _, hR, hT, _, hKRT, hZ⟩
    · exact (ha i).1.1.2 (hk.2 ⟨h, (ha i).1.1.1⟩)
    · have hxZ : x ∈ Z := by
        rw [hZ]
        by_cases he : x = y
        · simp [he]
        · rw [ite_eq_right he]
          split <;> simp [closedSocietyInterval]
      have hyZ : y ∈ Z := by
        rw [hZ]
        by_cases he : x = y
        · simp [he]
        · rw [ite_eq_right he]
          split <;> simp [closedSocietyInterval]
      rw [hKRT, vertexSet_subgraphUnion] at h
      rcases h with hr | ht
      · rcases hR.2 ⟨hr, (ha i).1.1.1⟩ with he | he
        · exact (ha i).1.1.2 (Or.inl he)
        · exact (ha i).2 (he.symm ▸ hxZ)
      · rcases hT.2 ⟨ht, (ha i).1.1.1⟩ with he | he
        · exact (ha i).1.1.2 (Or.inr he)
        · exact (ha i).2 (he.symm ▸ hyZ)
  obtain ⟨x, y, F, horder, hF, hd⟩ :=
    different_leg_attachments_give_three_crossings hcw hP hK hPd hPK
      (fun i => (ha i).1) ha01 haK hb hQ hQd hQi
  have hstep : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hcross := three_crossings_of_clockwise horder
  exact hm x y hs hSG hcomp hn
    (fun i => hcomp.2.1.symm ▸ horder.2.1 (x i) (by fin_cases i <;> simp))
    (fun i => hcomp.2.1.symm ▸ horder.2.1 (y i) (by fin_cases i <;> simp))
    (fun i => (hcross i (i + 1) (hstep i)).ne_ends.1)
    (hcomp.2.1.symm ▸ hcross) ⟨F, hF, hd⟩

end Paper2.ExtLinkages
