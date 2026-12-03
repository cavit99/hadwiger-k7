module

public import Paper2.ExtLinkages.CrossedPaths
public import Paper2.ExtLinkages.LargeSociety
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section10e

/-! Reduce intersecting turtle body paths to a fork. When the bodies
are disjoint and reach different legs, portions of those legs supply
three crossed paths. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09

private theorem turtle_start_avoids_legs_and_far_interval {V E : Type}
    {S : Society V E} {u v : Fin 3 → V} {P : Fin 2 → Graph V E} {a : V}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (ha : a ∈ S.Ω.interval (u 2) (v 2)) :
    a ∉ V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2) := by
  have hcw' : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, a, v 2] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := []) hcw ha
  have h := hcw'.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or, and_true] at h
  rintro ((hp | hp) | ((he | he) | hi))
  · rcases (hP 0).2 ⟨hp, ha.1.1⟩ with he | he
    · exact h.1.2.2.2.2.1 he.symm
    · exact h.2.2.1.2.2.1 he.symm
  · rcases (hP 1).2 ⟨hp, ha.1.1⟩ with he | he
    · exact h.2.1.2.2.2.1 he.symm
    · exact h.2.2.2.1.2.1 he.symm
  · exact ha.1.2 (Or.inr he)
  · exact ha.1.2 (Or.inl he)
  · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap (u 2) (v 2)) ha hi

/-- Intersecting turtle body paths can be shortened to three arms with
one common end. The arm to the surviving start may consist of that vertex
alone. The two original attachments and their positions are preserved. -/
theorem turtle_body_fork_of_intersection {V E : Type}
    {S : Society V E} {u v : Fin 3 → V} {P Q : Fin 2 → Graph V E} {a b : Fin 2 → V}
    {K : Graph V E}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (ha : ∀ i, a i ∈ S.Ω.interval (u 2) (v 2))
    (hb : ∀ i, b i ∈ V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2))
    (hbne : b 0 ≠ b 1) (hQ : ∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i))
    (hQi : ∀ i, Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar))
    (hm : (V(Q 0) ∩ V(Q 1)).Nonempty) :
    ∃ (w : V) (A B C : Graph V E), A ≤ Q 1 ∧ B ≤ Q 0 ∧ C ≤ Q 1 ∧
      IsGraphPathWithEnds S.G A w (a 1) ∧ IsGraphPathWithEnds S.G B w (b 0) ∧
      IsGraphPathWithEnds S.G C w (b 1) ∧ w ≠ b 0 ∧ w ≠ b 1 ∧
      V(A) ∩ V(B) = {w} ∧ V(A) ∩ V(C) = {w} ∧ V(B) ∩ V(C) = {w} := by
  have hbn (i : Fin 2) : b i ∈ V(P 0) ∪ V(P 1) ∪ V(K) ∪ S.Ω.bar := by
    rcases hb i with hp | ((he | he) | hi)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr (he.symm ▸ hcw.2.1 _ (by simp))
    · exact Or.inr (he.symm ▸ hcw.2.1 _ (by simp))
    · exact Or.inr hi.1.1
  have hbQ {i j : Fin 2} (hne : b i ≠ b j) : b i ∉ V(Q j) := by
    intro h
    refine Set.disjoint_left.mp (hQi j) ⟨h, ?_⟩ (hbn i)
    rintro (he | he)
    · exact turtle_start_avoids_legs_and_far_interval hcw hP (ha j) (he ▸ hb i)
    · exact hne he
  obtain ⟨w, hw, B, _, hBQ, _, hB, _, _, _, _, hBi⟩ :=
    (hQ 0).symm.exists_first_split_at_mem hm
  obtain ⟨A, C, hAQ, hCQ, hA, hC, _, hAC, _⟩ := (hQ 1).exists_split_at hw.2
  have h₀ : w ≠ b 0 := fun he => hbQ hbne (he ▸ hw.2)
  have h₁ : w ≠ b 1 := fun he => hbQ hbne.symm (he ▸ hw.1)
  have hBmeet {D : Graph V E} (hle : D ≤ Q 1) (hD : w ∈ V(D)) : V(B) ∩ V(D) = {w} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hB.right_mem, hD⟩)
    rintro z ⟨hzB, hzD⟩
    by_contra hn
    exact Set.disjoint_left.mp hBi ⟨hzB, hn⟩ (hle.vertexSet_mono hzD)
  exact ⟨w, A, B, C, hAQ, hBQ, hCQ, hA.symm.mono (hQ 1).le,
    hB.symm.mono (hQ 0).le, hC.mono (hQ 1).le, h₀, h₁,
    inter_comm V(A) V(B) ▸ hBmeet hAQ hA.right_mem, hAC, hBmeet hCQ hC.left_mem⟩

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
  have haP (i j : Fin 2) : a i ∉ V(P j) := by
    intro h
    apply turtle_start_avoids_legs_and_far_interval hcw hP (ha i)
    left
    fin_cases j
    · exact Or.inl h
    · exact Or.inr h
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


open Classical in
/-- A neck is either reducible to a path without excluding further
body starts, or consists of two disjoint bumps with distinct internal
toes in the neck interval. -/
theorem turtle_neck_path_or_disjoint_split {V E : Type} {S : Society V E}
    {u v : V} {L : Graph V E} {Z : Set V} (huv : u ≠ v) (h : IsTurtleNeck S u v L Z) :
    (∃ K ≤ L, ∃ W ⊆ Z, IsTurtleNeck S u v K W ∧ IsGraphPathWithEnds S.G K u v) ∨
    (∃ (x y : V) (P Q : Graph V E),
      x ∈ S.Ω.interval u v ∧ y ∈ S.Ω.interval u v ∧ x ≠ y ∧
      IsBump S P u x ∧ IsBump S Q v y ∧ Disjoint V(P) V(Q) ∧
      L = subgraphUnion S.G P Q ∧
      Z = (if S.Ω.IsClockwise3 u x y then closedSocietyInterval S.Ω x y
        else closedSocietyInterval S.Ω y x)) := by
  classical
  rcases h with ⟨hL, rfl⟩ | ⟨x, y, P, Q, hx, hy, hP, hQ, hPQ, rfl, hZ⟩
  · exact Or.inl ⟨L, le_rfl, ∅, Subset.rfl, Or.inl ⟨hL, rfl⟩, hL.1.1⟩
  · have hux : u ≠ x := hP.1.2.1
    have hvy : v ≠ y := hQ.1.2.1
    by_cases hxv : x = v
    · subst x
      exact Or.inl ⟨P, le_subgraphUnion_left hP.1.1.le hQ.1.1.le, ∅, empty_subset _,
        Or.inl ⟨hP, rfl⟩, hP.1.1⟩
    by_cases hyu : y = u
    · subst y
      have hQ' : IsBump S Q u v :=
        ⟨⟨hQ.1.1.symm, hvy.symm, hQ.1.2.2.2, hQ.1.2.2.1⟩, pair_comm v u ▸ hQ.2⟩
      exact Or.inl ⟨Q, le_subgraphUnion_right hP.1.1.le hQ.1.1.le, ∅, empty_subset _,
        Or.inl ⟨hQ', rfl⟩, hQ'.1.1⟩
    by_cases hxy : x = y
    · subst y
      have hi : V(P) ∩ V(Q) = {x} := by
        refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hP.1.1.right_mem, hQ.1.1.right_mem⟩)
        intro a ha
        rcases hPQ ha with ⟨he | he, hf | hf⟩
        · exact (huv (he.symm.trans hf)).elim
        · exact hf
        · exact he
        · exact he
      exact Or.inl ⟨_, le_rfl, Z, Subset.rfl, Or.inr ⟨x, x, P, Q, hx, hy, hP, hQ, hPQ, rfl, hZ⟩,
        hP.1.1.subgraphUnion hQ.1.1.symm hi⟩
    have hxi : x ∈ S.Ω.interval u v := by
      rcases hx with (he | he) | hi
      · exact (hux he.symm).elim
      · exact (hxv he).elim
      · exact hi
    have hyi : y ∈ S.Ω.interval u v := by
      rcases hy with (he | he) | hi
      · exact (hyu he).elim
      · exact (hvy he.symm).elim
      · exact hi
    refine Or.inr ⟨x, y, P, Q, hxi, hyi, hxy, hP, hQ, Set.disjoint_left.mpr ?_, rfl, ?_⟩
    · intro a ha hb
      rcases hPQ ⟨ha, hb⟩ with ⟨he | he, hf | hf⟩
      · exact huv (he.symm.trans hf)
      · exact hyu (hf.symm.trans he)
      · exact hxv (he.symm.trans hf)
      · exact hxy (he.symm.trans hf)
    · simpa only [hxy, hux.symm, hvy.symm, false_or, or_false, ↓reduceIte] using hZ

end Paper2.ExtLinkages
