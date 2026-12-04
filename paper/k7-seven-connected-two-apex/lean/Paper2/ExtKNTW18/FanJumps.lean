module

public import Paper2.ExtKNTW18.Fans
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09

variable {V E : Type} {S : Society V E}

local macro "jump_sublist" : tactic =>
  `(tactic| repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
    exact List.Sublist.slnil)

private theorem leg_of_interior_arms {P Q : Graph V E} {x a b : V}
    (hP : IsGraphPathWithEnds S.G P x a) (hQ : IsGraphPathWithEnds S.G Q x b)
    (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (hab : a ≠ b) (hx : x ∉ S.Ω.bar)
    (hbarP : V(P) ∩ S.Ω.bar ⊆ {x, a}) (hbarQ : V(Q) ∩ S.Ω.bar ⊆ {x, b})
    (hinter : V(P) ∩ V(Q) = {x}) : IsBump S (subgraphUnion S.G P Q) a b := by
  refine ⟨⟨hP.symm.subgraphUnion hQ hinter, hab, ha, hb⟩, ?_⟩
  rw [vertexSet_subgraphUnion]
  rintro w ⟨hw | hw, hwb⟩
  · exact Or.inl ((hbarP ⟨hw, hwb⟩).resolve_left (fun he => hx (he ▸ hwb)))
  · exact Or.inr ((hbarQ ⟨hw, hwb⟩).resolve_left (fun he => hx (he ▸ hwb)))

private theorem turtle_of_fan_legs_and_neck {x y : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    {L R T : Graph V E} {a b s t : V} {Z : Set V}
    (horder : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, a, b])
    (hneck : IsTurtleNeck S a b L Z)
    (hdis : Disjoint V(L) (⋃ i, V(P i) ∪ V(Q i)))
    (hs : s ∈ S.Ω.interval a b \ Z) (ht : t ∈ S.Ω.interval a b \ Z)
    (hR : IsGraphPathWithEnds S.G R s x) (hT : IsGraphPathWithEnds S.G T t y)
    (hRdis : Disjoint (V(R) \ {s, x}) ((⋃ i, V(P i) ∪ V(Q i)) ∪ V(L) ∪ S.Ω.bar))
    (hTdis : Disjoint (V(T) \ {t, y}) ((⋃ i, V(P i) ∪ V(Q i)) ∪ V(L) ∪ S.Ω.bar)) :
    HasTurtle S := by
  let A := subgraphUnion S.G (P 0) (P 2)
  let B := subgraphUnion S.G (Q 1) (Q 3)
  have hu : u 0 ≠ u 2 := (S.Ω.isClockwise3_iff.mp
    (show S.Ω.IsClockwise3 (u 0) (v 1) (u 2) from horder.sublist (by jump_sublist))).2.1
  have hv : v 1 ≠ v 3 := (S.Ω.isClockwise3_iff.mp
    (show S.Ω.IsClockwise3 (v 1) (u 2) (v 3) from horder.sublist (by jump_sublist))).2.1
  have hA : IsBump S A (u 0) (u 2) :=
    leg_of_interior_arms (h.2.2.1 0).1 (h.2.2.1 2).1 (horder.2.1 _ (by simp))
      (horder.2.1 _ (by simp)) hu hx (h.2.2.1 0).2.2.2.2.1 (h.2.2.1 2).2.2.2.2.1
      (fan_arms_intersect_at_hub h (by decide)).1
  have hB : IsBump S B (v 1) (v 3) :=
    leg_of_interior_arms (h.2.2.1 1).2.1 (h.2.2.1 3).2.1 (horder.2.1 _ (by simp))
      (horder.2.1 _ (by simp)) hv hy (h.2.2.1 1).2.2.2.2.2.1 (h.2.2.1 3).2.2.2.2.2.1
      (fan_arms_intersect_at_hub h (by decide)).2
  have hAV : V(A) = V(P 0) ∪ V(P 2) := vertexSet_subgraphUnion _ _ _
  have hBV : V(B) = V(Q 1) ∪ V(Q 3) := vertexSet_subgraphUnion _ _ _
  have hAB : Disjoint V(A) V(B) := by
    rw [hAV, hBV, disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨fan_arms_disjoint h (by decide), fan_arms_disjoint h (by decide)⟩,
      ⟨fan_arms_disjoint h (by decide), fan_arms_disjoint h (by decide)⟩⟩
  let W := ⋃ i, V(P i) ∪ V(Q i)
  have ha (i : Fin 4) : V(P i) ⊆ W :=
    subset_union_left.trans (subset_iUnion (fun j => V(P j) ∪ V(Q j)) i)
  have hb (i : Fin 4) : V(Q i) ⊆ W :=
    subset_union_right.trans (subset_iUnion (fun j => V(P j) ∪ V(Q j)) i)
  have hAW : V(A) ⊆ W := hAV.symm ▸ union_subset (ha 0) (ha 2)
  have hBW : V(B) ⊆ W := hBV.symm ▸ union_subset (hb 1) (hb 3)
  have hxA : x ∈ V(A) := hAV.symm ▸ (Or.inl (h.2.2.1 0).1.left_mem : x ∈ V(P 0) ∪ V(P 2))
  have hyB : y ∈ V(B) := hBV.symm ▸ (Or.inl (h.2.2.1 1).2.1.left_mem : y ∈ V(Q 1) ∪ V(Q 3))
  have hne {w z : V} (hw : w ∈ S.Ω.bar) (hz : z ∈ S.Ω.bar) :
      closedSocietyInterval S.Ω w z ⊆ S.Ω.bar :=
    union_subset (pair_subset hw hz) (S.Ω.interval_subset_bar _ _)
  have hap : a ∈ S.Ω.bar := horder.2.1 _ (by simp)
  have hbp : b ∈ S.Ω.bar := horder.2.1 _ (by simp)
  have hsmall : V(A) ∪ V(B) ∪ V(L) ∪ S.Ω.bar ⊆ W ∪ V(L) ∪ S.Ω.bar :=
    union_subset_union (union_subset_union (union_subset hAW hBW) Subset.rfl) Subset.rfl
  refine ⟨![u 0, v 1, a], ![u 2, v 3, b], ![A, B], L, Z, ![s, t], ![x, y], ![R, T],
    horder, hA, hB, hneck, hAB, hdis.symm.mono_left hAW, hdis.symm.mono_left hBW, h.1, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change x ∈ (V(A) ∪ V(B) ∪ closedSocietyInterval S.Ω b a) \ {a, b}
      exact ⟨Or.inl (Or.inl hxA), fun he => he.elim (fun he => hx (he.symm ▸ hap)) (fun he => hx (he.symm ▸ hbp))⟩
    · change y ∈ (V(A) ∪ V(B) ∪ closedSocietyInterval S.Ω b a) \ {a, b}
      exact ⟨Or.inl (Or.inr hyB), fun he => he.elim (fun he => hy (he.symm ▸ hap)) (fun he => hy (he.symm ▸ hbp))⟩
  · intro he
    exact (he (show y ∈ ({x, y} : Set V) from Or.inr rfl)).elim
      (fun hyA => Set.disjoint_left.mp hAB hyA hyB)
      (fun h => hy (hne hbp hA.1.2.2.1 h))
  · intro he
    exact (he (show x ∈ ({x, y} : Set V) from Or.inl rfl)).elim
      (fun hxB => Set.disjoint_left.mp hAB hxA hxB)
      (fun h => hx (hne hB.1.2.2.2 hap h))
  · intro i
    fin_cases i
    · exact ⟨hs, hR, hRdis.mono_right hsmall⟩
    · exact ⟨ht, hT, hTdis.mono_right hsmall⟩

/-- A bump beyond four fan blades gives a turtle when it spans clean
attachments to both interior hubs and avoids the fan. -/
theorem hasTurtle_of_fan_with_exterior_bump_and_two_arms {x y : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    {L R T : Graph V E} {a b s t : V}
    (horder : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, a, b]) (hL : IsBump S L a b)
    (hdis : Disjoint V(L) (⋃ i, V(P i) ∪ V(Q i)))
    (hs : s ∈ S.Ω.interval a b) (ht : t ∈ S.Ω.interval a b)
    (hR : IsGraphPathWithEnds S.G R s x) (hT : IsGraphPathWithEnds S.G T t y)
    (hRdis : Disjoint (V(R) \ {s, x}) ((⋃ i, V(P i) ∪ V(Q i)) ∪ V(L) ∪ S.Ω.bar))
    (hTdis : Disjoint (V(T) \ {t, y}) ((⋃ i, V(P i) ∪ V(Q i)) ∪ V(L) ∪ S.Ω.bar)) :
    HasTurtle S :=
  turtle_of_fan_legs_and_neck h hx hy horder (Or.inl ⟨hL, rfl⟩) hdis
    ⟨hs, notMem_empty _⟩ ⟨ht, notMem_empty _⟩ hR hT hRdis hTdis

private theorem in_interval {a b c : V} (h : S.Ω.IsClockwise3 a b c) :
    b ∈ S.Ω.interval a c := by
  obtain ⟨hab, _, hbc, _, hb, _⟩ := S.Ω.isClockwise3_iff.mp h
  exact ⟨⟨hb, fun he => he.elim hab.symm hbc⟩, h⟩

private theorem outside_neck_interval {a b c : V} (h : b ∈ S.Ω.interval c a) :
    b ∉ closedSocietyInterval S.Ω a c := by
  rintro (hb | hb)
  · exact h.1.2 ((pair_comm a c) ▸ hb)
  · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h hb

/-- Two strictly separated jumps beyond four fan blades give a turtle
when the hubs are interior. The two arms may meet each other. -/
theorem hasTurtle_of_fan_with_two_ordered_jumps {x y : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    {C D R T : Graph V E} {a s p q t b : V}
    (horder : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, a, s, p, q, t, b])
    (hC : IsBump S C a p) (hD : IsBump S D q b) (hCD : Disjoint V(C) V(D))
    (hdis : Disjoint (V(C) ∪ V(D)) (⋃ i, V(P i) ∪ V(Q i)))
    (hR : IsGraphPathWithEnds S.G R s x) (hT : IsGraphPathWithEnds S.G T t y)
    (hRdis : Disjoint (V(R) \ {s, x}) ((⋃ i, V(P i) ∪ V(Q i)) ∪ (V(C) ∪ V(D)) ∪ S.Ω.bar))
    (hTdis : Disjoint (V(T) \ {t, y}) ((⋃ i, V(P i) ∪ V(Q i)) ∪ (V(C) ∪ V(D)) ∪ S.Ω.bar)) :
    HasTurtle S := by
  let L := subgraphUnion S.G C D
  let Z := closedSocietyInterval S.Ω p q
  have hLV : V(L) = V(C) ∪ V(D) := vertexSet_subgraphUnion _ _ _
  have hp : p ∈ S.Ω.interval a b := in_interval (horder.sublist (by jump_sublist))
  have hq : q ∈ S.Ω.interval a b := in_interval (horder.sublist (by jump_sublist))
  have hpq : S.Ω.IsClockwise3 a p q := horder.sublist (by jump_sublist)
  have hneck : IsTurtleNeck S a b L Z := by
    classical
    right
    refine ⟨p, q, C, D, Or.inr hp, Or.inr hq, hC,
      ⟨Society.IsOmegaPathWithEnds.symm S hD.1, hD.2.trans (pair_comm _ _).subset⟩,
      hCD.inter_eq.subset.trans (empty_subset _), rfl, ?_⟩
    rw [ite_eq_right (S.Ω.isClockwise3_iff.mp hpq).2.2.1, ite_eq_left (Or.inl hpq)]
  have hsZ : s ∈ S.Ω.interval a b \ Z :=
    ⟨in_interval (horder.sublist (by jump_sublist)),
      outside_neck_interval (S.Ω.mem_interval_rotate_right
        (in_interval (horder.sublist (by jump_sublist)) : p ∈ S.Ω.interval s q))⟩
  have htZ : t ∈ S.Ω.interval a b \ Z :=
    ⟨in_interval (horder.sublist (by jump_sublist)),
      outside_neck_interval (S.Ω.mem_interval_rotate_left
        (in_interval (horder.sublist (by jump_sublist)) : q ∈ S.Ω.interval p t))⟩
  exact turtle_of_fan_legs_and_neck h hx hy (horder.sublist (by jump_sublist))
    hneck (hLV ▸ hdis) hsZ htZ hR hT (hLV ▸ hRdis) (hLV ▸ hTdis)

/-- The two neck paths of a turtle may have a common inner end. -/
theorem hasTurtle_of_fan_with_jumps_at_common_end {x y : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    {C D R T : Graph V E} {a s p t b : V}
    (horder : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, a, s, p, t, b])
    (hC : IsBump S C a p) (hD : IsBump S D p b) (hCD : V(C) ∩ V(D) ⊆ {p})
    (hdis : Disjoint (V(C) ∪ V(D)) (⋃ i, V(P i) ∪ V(Q i)))
    (hR : IsGraphPathWithEnds S.G R s x) (hT : IsGraphPathWithEnds S.G T t y)
    (hRdis : Disjoint (V(R) \ {s, x}) ((⋃ i, V(P i) ∪ V(Q i)) ∪ (V(C) ∪ V(D)) ∪ S.Ω.bar))
    (hTdis : Disjoint (V(T) \ {t, y}) ((⋃ i, V(P i) ∪ V(Q i)) ∪ (V(C) ∪ V(D)) ∪ S.Ω.bar)) :
    HasTurtle S := by
  classical
  let L := subgraphUnion S.G C D
  have hLV : V(L) = V(C) ∪ V(D) := vertexSet_subgraphUnion _ _ _
  have hp : p ∈ S.Ω.interval a b := in_interval (horder.sublist (by jump_sublist))
  have hneck : IsTurtleNeck S a b L {p} := by
    right
    refine ⟨p, p, C, D, Or.inr hp, Or.inr hp, hC,
      ⟨Society.IsOmegaPathWithEnds.symm S hD.1, hD.2.trans (pair_comm _ _).subset⟩,
      fun w hw => ?_, rfl, by simp⟩
    have he : w = p := hCD hw
    exact he.symm ▸ ⟨Or.inr rfl, Or.inr rfl⟩
  have hsp : s ≠ p := (S.Ω.isClockwise3_iff.mp
    (show S.Ω.IsClockwise3 a s p from horder.sublist (by jump_sublist))).2.2.1
  have htp : t ≠ p := (S.Ω.isClockwise3_iff.mp
    (show S.Ω.IsClockwise3 a p t from horder.sublist (by jump_sublist))).2.2.1.symm
  exact turtle_of_fan_legs_and_neck h hx hy (horder.sublist (by jump_sublist)) hneck (hLV ▸ hdis)
    ⟨in_interval (horder.sublist (by jump_sublist)), hsp⟩
    ⟨in_interval (horder.sublist (by jump_sublist)), htp⟩ hR hT (hLV ▸ hRdis) (hLV ▸ hTdis)

end Paper2.ExtKNTW18
