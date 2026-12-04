module

public import Paper2.ExtLinkages.TurtleForkTemplate
public import Paper2.ExtLinkages.TurtleForkExtraction
public import Paper2.ExtLinkages.BufferedFork

/-! Reduce a turtle to disjoint bodies, a matching obstruction, a
separated doublecross, or the trimmed opposite-leg fork. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

/-- A subdivision with its leaf indices in clockwise order. -/
def HasClockwiseTarget {V E : Type} (S : Society V E) {m j r : ℕ}
    (J : TargetTemplate (m + j) r) : Prop :=
  ∃ c : Fin (m + j) → V, S.Ω.IsClockwiseSeq (List.ofFn fun i : Fin m => c (i.castAdd j)) ∧
    J.Placement c c ∧ Nonempty (SubdivisionPaths S.G c J.a J.b)

private theorem middle_attachment_minor_obstruction {V E : Type} {S : Society V E}
    {L₀ L₁ K A B : Graph V E} {u₀ u₁ v₀ v₁ n₀ a n₁ w b : V}
    (hcw : S.Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, n₀, a, n₁])
    (hb : b ∈ S.Ω.interval u₀ u₁ ∨ b ∈ S.Ω.interval u₁ v₀ ∨ b ∈ S.Ω.interval v₀ v₁)
    (hL₀ : IsBump S L₀ u₀ v₀) (hL₁ : IsBump S L₁ u₁ v₁) (hK : IsBump S K n₀ n₁)
    (hA : IsGraphPathWithEnds S.G A w a) (hB : IsGraphPathWithEnds S.G B w b)
    (hAB : V(A) ∩ V(B) = {w})
    (hab : V(A) ∩ S.Ω.bar ⊆ {a}) (hbb : V(B) ∩ S.Ω.bar ⊆ {w, b})
    (hd : Disjoint V(L₀) V(L₁)) (h₀K : Disjoint V(L₀) V(K)) (h₁K : Disjoint V(L₁) V(K))
    (hA₀ : Disjoint V(A) V(L₀)) (hA₁ : Disjoint V(A) V(L₁)) (hAK : Disjoint V(A) V(K))
    (hB₀ : Disjoint V(B) V(L₀)) (hB₁ : Disjoint V(B) V(L₁)) (hBK : Disjoint V(B) V(K)) :
    HasThreeCrossedPaths S ∨ HasGridlet S := by
  have hbbar : b ∈ S.Ω.bar := hb.elim (fun h => h.1.1) (fun h => h.elim (fun h => h.1.1) (fun h => h.1.1))
  have hba : b ≠ a := by
    intro h
    rcases hb with h' | h' | h'
    · have hc := insert_in_clockwise_gap (L := []) (R := [v₀, v₁, n₀, a, n₁]) hcw h'
      subst b
      have hd := hc.1
      simp at hd
    · have hc := insert_in_clockwise_gap (L := [u₀]) (R := [v₁, n₀, a, n₁]) hcw h'
      subst b
      have hd := hc.1
      simp at hd
    · have hc := insert_in_clockwise_gap (L := [u₀, u₁]) (R := [n₀, a, n₁]) hcw h'
      subst b
      have hd := hc.1
      simp at hd
  let Q := subgraphUnion S.G B A
  have hQ := hB.symm.subgraphUnion hA (inter_comm V(B) V(A) ▸ hAB)
  have hQV : V(Q) = V(B) ∪ V(A) := vertexSet_subgraphUnion _ _ _
  have hq : IsBump S Q b a := by
    refine ⟨⟨hQ, hba, hbbar, hcw.2.1 _ (by simp)⟩, ?_⟩
    rw [hQV]
    rintro z ⟨hz | hz, hzb⟩
    · rcases hbb ⟨hz, hzb⟩ with h | h
      · exact Or.inr (hab ⟨h ▸ hA.left_mem, hzb⟩)
      · exact Or.inl h
    · exact Or.inr (hab ⟨hz, hzb⟩)
  exact turtle_fork_middle_attachment_obstruction hcw hb hL₀ hL₁ hK hq hd h₀K h₁K
    (hQV.symm ▸ disjoint_union_left.mpr ⟨hB₀, hA₀⟩).symm
    (hQV.symm ▸ disjoint_union_left.mpr ⟨hB₁, hA₁⟩).symm
    (hQV.symm ▸ disjoint_union_left.mpr ⟨hBK, hAK⟩).symm

/-- The cyclic orders of the trimmed turtle forks exhaust the
intersecting-body cases, including two-legged necks. -/
theorem turtle_clockwise_target_cases {V E : Type} {S : Society V E} (h : HasTurtle S) :
    HasDisjointBodyTurtle S ∨ (HasThreeCrossedPaths S ∨ HasGridlet S) ∨
      (HasJoinedBumpSeparatedDoublecross S ∨ HasMixedOuterGapSeparatedDoublecross S) ∨
      HasClockwiseTarget (m := 7) (j := 3) S oppositeLegForkTemplate := by
  classical
  obtain ⟨u, v, P, K, Z, a, b, Q, hcw, hP₀, hP₁, hK, hd, hd₀, hd₁, hbn, hb, hbl, hbr, hQ⟩ := h
  by_cases hdis : Disjoint V(Q 0) V(Q 1)
  · exact Or.inl ⟨u, v, P, K, Z, a, b, Q, hcw, hP₀, hP₁, hK, hd, hd₀, hd₁, hbn, hb, hbl, hbr, hQ, hdis⟩
  have hmeet : (V(Q 0) ∩ V(Q 1)).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hdis
  have hP : ∀ i : Fin 2, IsBump S (P i) (u i.castSucc) (v i.castSucc) := by
    intro i
    fin_cases i <;> assumption
  obtain ⟨l, r, R, W, w, A, B, C, hc, hP', _, hR, hRK, ha', hb', hbl', hbr', hAQ, hBQ, hCQ,
    hA, hB, hC, _, hw, hAB, hAC, hBC⟩ :=
    turtle_fork_with_path_neck_of_intersection hcw hP hK hb hbl hbr hbn
      (fun i => (hQ i).1) (fun i => (hQ i).2.1) (fun i => (hQ i).2.2) hmeet
  have hc' : S.Ω.IsClockwiseSeq [l 0, l 1, r 0, r 1, l 2, a 1, r 2] :=
    insert_in_clockwise_gap (L := [l 0, l 1, r 0, r 1]) (R := []) hc ha'.1
  have hd₀' := hd₀.mono_right hRK.vertexSet_mono
  have hd₁' := hd₁.mono_right hRK.vertexSet_mono
  obtain ⟨hAbar, hBbar, hCbar, hA₀, hA₁, hAR, hB₀, hB₁, hBR, hC₀, hC₁, hCR⟩ :=
    turtle_trimmed_arms_attachments hc' (hP' 0) (hP' 1) hR hRK hd₀' hd₁'
      (fun i => (hQ i).1.1.1.1) hb' (fun i => (hQ i).2.1) (fun i => (hQ i).2.2)
      hA hB hC hAQ hBQ hCQ hw hAC
  have on_leg {X L : Graph V E} {b' : V} (he : V(X) ∩ V(L) ⊆ {b'})
      (hx : b' ∈ V(X)) (hl : b' ∈ V(L)) : V(X) ∩ V(L) = {b'} :=
    subset_antisymm he (singleton_subset_iff.mpr ⟨hx, hl⟩)
  have off_leg {X L : Graph V E} {b' : V} (he : V(X) ∩ V(L) ⊆ {b'})
      (hl : b' ∉ V(L)) : Disjoint V(X) V(L) :=
    disjoint_left.mpr fun _ hx hx' => hl ((mem_singleton_iff.mp (he ⟨hx, hx'⟩)) ▸ hx')
  have rotation {d : V} (hh : d ∈ S.Ω.interval (r 2) (l 0)) :
      S.Ω.IsClockwiseSeq [d, l 0, l 1, r 0, r 1, l 2, a 1, r 2] := by
    have hrot : S.Ω.IsClockwiseSeq ([r 2] ++ [l 0, l 1, r 0, r 1, l 2, a 1]) :=
      (show S.Ω.IsClockwiseSeq ([l 0, l 1, r 0, r 1, l 2, a 1] ++ [r 2]) from hc').append_comm
    have hnew := insert_in_clockwise_gap (L := []) (R := [l 1, r 0, r 1, l 2, a 1]) hrot hh
    exact (show S.Ω.IsClockwiseSeq ([r 2] ++ [d, l 0, l 1, r 0, r 1, l 2, a 1]) from hnew).append_comm
  rcases turtle_fork_far_end_placement hc hP' hb' hbl' hbr' with ⟨i, hi, hgap⟩ | ⟨i, k, hik, hi, hk⟩
  · right
    left
    fin_cases i
    · exact middle_attachment_minor_obstruction hc' hgap (hP' 0) (hP' 1) hR hA hB hAB hAbar hBbar
        hd hd₀' hd₁' hA₀ hA₁ hAR (off_leg hB₀ (hi 0)) (off_leg hB₁ (hi 1)) hBR
    · exact middle_attachment_minor_obstruction hc' hgap (hP' 0) (hP' 1) hR hA hC hAC hAbar hCbar
        hd hd₀' hd₁' hA₀ hA₁ hAR (off_leg hC₀ (hi 0)) (off_leg hC₁ (hi 1)) hCR
  · right
    right
    let X (i : Fin 2) : Graph V E := ![B, C] i
    have hX (i : Fin 2) : IsGraphPathWithEnds S.G (X i) w (b i) := by
      fin_cases i <;> assumption
    have hAX (i : Fin 2) : V(A) ∩ V(X i) = {w} := by fin_cases i <;> assumption
    have hXX : V(X i) ∩ V(X k) = {w} := by
      fin_cases i <;> fin_cases k
      · exact (hik rfl).elim
      · exact hBC
      · exact inter_comm V(C) V(B) ▸ hBC
      · exact (hik rfl).elim
    have hX₀ (i : Fin 2) : V(X i) ∩ V(P 0) ⊆ {b i} := by fin_cases i <;> assumption
    have hX₁ (i : Fin 2) : V(X i) ∩ V(P 1) ⊆ {b i} := by fin_cases i <;> assumption
    have hXR (i : Fin 2) : Disjoint V(X i) V(R) := by fin_cases i <;> assumption
    have hXbar (i : Fin 2) : V(X i) ∩ S.Ω.bar ⊆ {w, b i} := by fin_cases i <;> assumption
    have hXi {i k : Fin 2} (hi : V(X i) ∩ V(X k) = {w}) :
        Disjoint (V(X i) \ {b i, w}) (V(P 0) ∪ V(P 1) ∪ V(R) ∪ (V(A) ∪ V(X k))) := by
      refine disjoint_left.mpr ?_
      rintro z ⟨hz, hne⟩ (((h | h) | h) | (h | h))
      · exact hne (Or.inl (hX₀ i ⟨hz, h⟩))
      · exact hne (Or.inl (hX₁ i ⟨hz, h⟩))
      · exact disjoint_left.mp (hXR i) hz h
      · exact hne (Or.inr (hAX i ▸ (show z ∈ V(A) ∩ V(X i) from ⟨h, hz⟩)))
      · exact hne (Or.inr (hi ▸ (show z ∈ V(X i) ∩ V(X k) from ⟨hz, h⟩)))
    have right_free (hk : b k ∈ S.Ω.interval (r 1) (l 2))
        (hkoff : ∀ e, b k ∉ V(P e)) (hi : b i ∈ V(P 0) ∨ b i ∈ S.Ω.interval (r 2) (l 0)) :
        HasJoinedBumpSeparatedDoublecross S ∨ HasMixedOuterGapSeparatedDoublecross S := by
      have ho : S.Ω.IsClockwiseSeq [l 0, l 1, r 0, r 1, b k, l 2, a 1, r 2] :=
        insert_in_clockwise_gap (L := [l 0, l 1, r 0]) (R := [a 1, r 2]) hc' hk
      exact buffered_fork_doublecross_cases (Or.inl rfl) ho (hP' 0) (hP' 1) hR hA (hX k) (hX i).symm
        (hAX k) hAbar (hXbar k) hi hd hd₀' hd₁'
        (disjoint_union_right.mpr ⟨hA₀.symm, (off_leg (hX₀ k) (hkoff 0)).symm⟩)
        (disjoint_union_right.mpr ⟨hA₁.symm, (off_leg (hX₁ k) (hkoff 1)).symm⟩)
        (disjoint_union_right.mpr ⟨hAR.symm, (hXR k).symm⟩) (hXi hXX)
    rcases hi with hi | ⟨hoff, hi⟩ <;> rcases hk with hk | ⟨koff, hk⟩
    · right
      let c := oppositeLegForkVertices (l 0) (l 1) (r 0) (r 1) (l 2) (a 1) (r 2) (b i) (b k) w
      exact ⟨c, hc', opposite_leg_fork_template_of_witness hc' (hP' 0) (hP' 1) hR hA (hX i) (hX k)
        (hAX i) (hAX k) hXX hd hd₀' hd₁' hA₀ hA₁ hAR
        (on_leg (hX₀ i) (hX i).right_mem hi)
        (off_leg (hX₁ i) (fun h => disjoint_left.mp hd hi h)) (hXR i)
        (off_leg (hX₀ k) (fun h => disjoint_left.mp hd h hk))
        (on_leg (hX₁ k) (hX k).right_mem hk) (hXR k)⟩
    · exact Or.inl (right_free hk koff (Or.inl hi))
    · exact Or.inl (buffered_fork_doublecross_cases_reversed (rotation hi) (hP' 0) (hP' 1) hR
        hA (hX i) (hX k).symm (hAX i) hAbar (hXbar i) (Or.inl hk) hd hd₀' hd₁'
        (disjoint_union_right.mpr ⟨hA₀.symm, (off_leg (hX₀ i) (hoff 0)).symm⟩)
        (disjoint_union_right.mpr ⟨hA₁.symm, (off_leg (hX₁ i) (hoff 1)).symm⟩)
        (disjoint_union_right.mpr ⟨hAR.symm, (hXR i).symm⟩)
        (hXi (inter_comm V(X k) V(X i) ▸ hXX)))
    · exact Or.inl (right_free hk koff (Or.inr hi))

end Paper2.ExtLinkages
