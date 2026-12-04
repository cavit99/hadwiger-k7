module

public import Paper2.ExtKNTW18Leaps.Jump
import GraphMinor.GM09.Section6
import GraphMinor.GM09.Section9
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem interval_of_clockwise {a b c : V}
    (h : S.Ω.IsClockwise3 a b c) : b ∈ S.Ω.interval a c := by
  obtain ⟨hab, _, hbc, _, hb, _⟩ := S.Ω.isClockwise3_iff.mp h
  exact ⟨⟨hb, by simp [hab.symm, hbc]⟩, h⟩

private theorem insert_outside_outer {a b c d e f y : V}
    (h : S.Ω.IsClockwiseSeq [a, b, c, d, e, f])
    (hy : y ∈ S.Ω.interval f b) (hya : y ≠ a) :
    S.Ω.IsClockwiseSeq [a, y, b, c, d, e, f] ∨
      S.Ω.IsClockwiseSeq [a, b, c, d, e, f, y] := by
  obtain ⟨L, _, hLset, hfirst, hL⟩ :=
    S.Ω.exists_isClockwiseSeq_of_subset_bar (W := S.Ω.bar) Subset.rfl (h.2.1 a (by simp))
  let t : Fin L.length → V := fun i => L[i]
  have ht : S.Ω.IsClockwiseSeq (List.ofFn t) := List.ofFn_getElem.symm ▸ hL
  have hidx (v : V) (hv : v ∈ S.Ω.bar) : ∃ i, t i = v := by
    have hm : v ∈ L := by
      change v ∈ {w | w ∈ L}
      rwa [hLset]
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i, hi⟩, he⟩
  obtain ⟨ia, rfl⟩ := hidx a (h.2.1 a (by simp))
  obtain ⟨ib, rfl⟩ := hidx b (h.2.1 b (by simp))
  obtain ⟨ic, rfl⟩ := hidx c (h.2.1 c (by simp))
  obtain ⟨id, rfl⟩ := hidx d (h.2.1 d (by simp))
  obtain ⟨ie, rfl⟩ := hidx e (h.2.1 e (by simp))
  obtain ⟨ifin, rfl⟩ := hidx f (h.2.1 f (by simp))
  obtain ⟨iy, rfl⟩ := hidx y hy.1.1
  have hinj := List.nodup_ofFn.mp ht.1
  have ha0 : ia.val = 0 := congrArg Fin.val (show
      ia = ⟨0, Nat.zero_lt_of_lt ia.isLt⟩ from
    hinj ((hfirst (Nat.zero_lt_of_lt ia.isLt)).symm))
  have after_base {j : Fin L.length} (hj : t j ≠ t ia) : ia < j := by
    have hn : j.val ≠ ia.val := fun he => hj (congrArg t (Fin.ext he))
    omega
  have interval {j k l : Fin L.length} (hjk : j < k) (hkl : k < l) :
      t k ∈ S.Ω.interval (t j) (t l) :=
    S.Ω.mem_interval_of_lt hL hjk hkl l.isLt
  have step {j k : Fin L.length} (hjk : S.Ω.IsClockwise3 (t ia) (t j) (t k)) : j < k := by
    obtain ⟨_, hak, hjk', _⟩ := S.Ω.isClockwise3_iff.mp hjk
    rcases lt_or_gt_of_ne (fun he : j = k => hjk' (congrArg t he)) with hlt | hgt
    · exact hlt
    · exact (Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _)
        (interval_of_clockwise hjk)
        (S.Ω.mem_interval_rotate_left (interval (after_base hak.symm) hgt))).elim
  have hab : ia < ib := after_base (fun he => (List.nodup_cons.mp h.1).1 (by simp [he]))
  have hbc := step (j := ib) (k := ic) (h.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hcd := step (j := ic) (k := id) (h.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hde := step (j := id) (k := ie) (h.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hef := step (j := ie) (k := ifin) (h.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hyb : iy ≠ ib := fun he =>
    S.Ω.not_mem_interval_right (t ifin) (t ib) (he ▸ hy)
  have hyf : iy ≠ ifin := fun he =>
    S.Ω.not_mem_interval_left (t ifin) (t ib) (he ▸ hy)
  rcases lt_or_gt_of_ne hyb with hyb | hby
  · exact Or.inl (clockwise_map_of_increasing ht (I := [ia, iy, ib, ic, id, ie, ifin])
      (List.isChain_iff_pairwise.mp (by
        simp [List.isChain_cons_cons, after_base hya, hyb, hbc, hcd, hde, hef])))
  · have hfy : ifin < iy := by
      rcases lt_or_gt_of_ne hyf with hyf | hfy
      · exact (Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hy (interval hby hyf)).elim
      · exact hfy
    exact Or.inr (clockwise_map_of_increasing ht (I := [ia, ib, ic, id, ie, ifin, iy])
      (List.isChain_iff_pairwise.mp (by simp [List.isChain_cons_cons, hab, hbc, hcd, hde, hef, hfy])))

private theorem reverse_bump {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨h.1.symm S, h.2.trans (pair_comm _ _).subset⟩

private theorem three_crosses {A B C : Graph V E} {a b c d e f : V}
    (hc : S.Ω.IsClockwiseSeq [a, b, c, d, e, f])
    (hA : IsBump S A a d) (hB : IsBump S B b e) (hC : IsBump S C c f)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hBC : Disjoint V(B) V(C)) :
    HasSocietyObstruction S := by
  refine Or.inr (Or.inl ⟨![a,b,c], ![d,e,f], ![A,B,C], hc, ?_, ?_⟩)
  · intro i
    fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hAB | exact hAC | exact hBC
      | exact hAB.symm | exact hAC.symm | exact hBC.symm

private theorem shared_gridlet {A B C D : Graph V E} {a b c d e f g : V}
    (hc : S.Ω.IsClockwiseSeq [a, b, c, d, e, f, g])
    (hA : IsBump S A a e) (hB : IsBump S B b d)
    (hC : IsBump S C c g) (hD : IsBump S D d f)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hCD : Disjoint V(C) V(D)) (hBD : V(B) ∩ V(D) ⊆ {d}) :
    HasSocietyObstruction S := by
  refine Or.inr (Or.inr (Or.inl ⟨![a,b,c,d], ![e,d,g,f], ![A,B,C,D],
    Or.inr (Or.inr ⟨rfl, hc⟩), ?_, ?_⟩))
  · intro i
    fin_cases i <;> assumption
  · intro i j hij z hz
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact ⟨hBD hz, hBD hz, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨hBD ⟨hz.2, hz.1⟩, hBD ⟨hz.2, hz.1⟩, Or.inr ⟨rfl, rfl⟩⟩
      | exfalso
        first
          | exact Set.disjoint_left.mp hAB hz.1 hz.2
          | exact Set.disjoint_left.mp hAC hz.1 hz.2
          | exact Set.disjoint_left.mp hAD hz.1 hz.2
          | exact Set.disjoint_left.mp hBC hz.1 hz.2
          | exact Set.disjoint_left.mp hCD hz.1 hz.2
          | exact Set.disjoint_left.mp hAB hz.2 hz.1
          | exact Set.disjoint_left.mp hAC hz.2 hz.1
          | exact Set.disjoint_left.mp hAD hz.2 hz.1
          | exact Set.disjoint_left.mp hBC hz.2 hz.1
          | exact Set.disjoint_left.mp hCD hz.2 hz.1

private theorem switch_at_contact {D Q : Graph V E} {x y z : V}
    (hD : IsBump S D y z) (hQ : IsBump S Q x y) (hxz : x ≠ z) :
    (V(Q) ∩ V(D) ⊆ {y}) ∨ ∃ Q', IsBump S Q' x z ∧ V(Q') ⊆ V(Q) ∪ V(D) := by
  classical
  by_cases hsingle : V(Q) ∩ V(D) ⊆ {y}
  · exact Or.inl hsingle
  refine Or.inr ?_
  obtain ⟨v, ⟨hvQ, hvD⟩, hvy⟩ := not_subset.mp hsingle
  obtain ⟨w, hw, L, R, hLQ, _, hL, hR, hLR, _, _, hwfirst⟩ :=
    hQ.1.1.exists_first_split_at_mem ⟨v, hvQ, hvD⟩
  have hwy : w ≠ y := by
    intro he
    subst w
    have hRset : V(R) = {y} := by
      obtain ⟨_, W, hn, hv, _⟩ := hR
      have hlen := hn.length_eq_zero
      cases W with
      | nil => simpa using hv
      | cons => simp [GraphWalk.length] at hlen
    have hall : V(L) ∪ V(R) = V(Q) :=
      (vertexSet_subgraphUnion Q L R).symm.trans (congrArg (fun P : Graph V E => V(P)) hLR)
    have hvL : v ∈ V(L) := (hall.symm ▸ hvQ : v ∈ V(L) ∪ V(R)).resolve_right
      (fun h => hvy (hRset ▸ h))
    exact Set.disjoint_left.mp hwfirst ⟨hvL, hvy⟩ hvD
  obtain ⟨D₁, D₂, _, hD₂D, hD₁, hD₂, _, hDD, _⟩ := hD.1.1.exists_split_at hw.2
  have hyL : y ∉ V(L) := fun hy => Set.disjoint_left.mp hwfirst
    ⟨hy, fun e : y = w => hwy e.symm⟩ hD.1.1.left_mem
  have hyD₂ : y ∉ V(D₂) := fun hy => hwy
    (show y ∈ ({w} : Set V) from hDD ▸ ⟨hD₁.left_mem, hy⟩).symm
  obtain ⟨Q', hQ', hQ'sub⟩ := Society.exists_path_subset_union_of_paths
    (hL.mono hQ.1.1.le) (hD₂.mono hD.1.1.le)
  refine ⟨Q', ⟨⟨hQ', hxz, hQ.1.2.2.1, hD.1.2.2.2⟩, ?_⟩,
    hQ'sub.trans (union_subset_union hLQ.vertexSet_mono hD₂D.vertexSet_mono)⟩
  intro t ht
  rcases hQ'sub ht.1 with htL | htD₂
  · exact Or.inl ((hQ.2 ⟨hLQ.vertexSet_mono htL, ht.2⟩).resolve_right
      (fun he => hyL (he ▸ htL)))
  · exact Or.inr ((hD.2 ⟨hD₂D.vertexSet_mono htD₂, ht.2⟩).resolve_left
      (fun he => hyD₂ (he ▸ htD₂)))

private theorem jump_meeting_inner_bump
    {A B C Q : Graph V E} {a b c d e f x y : V}
    (h : S.Ω.IsClockwiseSeq [a, b, c, d, e, f])
    (hA : IsBump S A a d) (hB : IsBump S B b f) (hC : IsBump S C c e)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hBC : Disjoint V(B) V(C))
    (hQ : IsBump S Q x y) (hQA : Disjoint V(Q) V(A)) (hQB : Disjoint V(Q) V(B))
    (hx : x ∈ S.Ω.interval f b) (hy : y ∈ V(C)) :
    HasSocietyObstruction S := by
  have hxa : x ≠ a := fun he => Set.disjoint_left.mp hQA (he ▸ hQ.1.1.left_mem) hA.1.1.left_mem
  have different {v : V} (hv : v ∈ S.Ω.interval b f) : x ≠ v := fun he =>
    Set.disjoint_left.mp (S.Ω.disjoint_interval_swap f b) hx (he.symm ▸ hv)
  have hxc : x ≠ c := different (interval_of_clockwise (h.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hxe : x ≠ e := different (interval_of_clockwise (h.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hy' := hC.2 ⟨hy, hQ.1.2.2.2⟩
  classical
  rcases insert_outside_outer h hx hxa with hleft | hright
  · have cross {J : Graph V E} (hJ : IsBump S J x e)
        (hJA : Disjoint V(J) V(A)) (hJB : Disjoint V(J) V(B)) : HasSocietyObstruction S :=
      three_crosses (hleft.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        hA hJ hB hJA.symm hAB hJB
    rcases hy' with hyc | hye
    · subst y
      rcases switch_at_contact hC hQ hxe with hsingle | ⟨J, hJ, hsub⟩
      · exact shared_gridlet hleft hA hQ hB hC hQA.symm hAB hAC hQB hBC hsingle
      · exact cross hJ ((hQA.union_left hAC.symm).mono_left hsub)
          ((hQB.union_left hBC.symm).mono_left hsub)
    · subst y
      exact cross hQ hQA hQB
  · have cross {J : Graph V E} (hJ : IsBump S J x c)
        (hJA : Disjoint V(J) V(A)) (hJB : Disjoint V(J) V(B)) : HasSocietyObstruction S :=
      three_crosses (hright.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        hA hB (reverse_bump hJ) hAB hJA.symm hJB.symm
    rcases hy' with hyc | hye
    · subst y
      exact cross hQ hQA hQB
    · subst y
      rcases switch_at_contact (reverse_bump hC) hQ hxc with hsingle | ⟨J, hJ, hsub⟩
      · exact shared_gridlet
          (hright.append_comm (L₁ := [a]) (L₂ := [b, c, d, e, f, x]))
          hB hC (reverse_bump hA) (reverse_bump hQ) hBC hAB.symm hQB.symm hAC.symm
          hQA.symm (fun _ hz => hsingle ⟨hz.2, hz.1⟩)
      · exact cross hJ ((hQA.union_left hAC.symm).mono_left hsub)
          ((hQB.union_left hBC.symm).mono_left hsub)

private theorem jump_meeting_outer_bump
    {A B C Q : Graph V E} {a b c d e f x y : V}
    (h : S.Ω.IsClockwiseSeq [a, b, c, d, e, f])
    (hA : IsBump S A a d) (hB : IsBump S B b f) (hC : IsBump S C c e)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hBC : Disjoint V(B) V(C))
    (hQ : IsBump S Q x y) (hQA : Disjoint V(Q) V(A)) (hQC : Disjoint V(Q) V(C))
    (hx : x ∈ V(B)) (hy : y ∈ S.Ω.interval c e) :
    HasSocietyObstruction S := by
  have hyd : y ≠ d := fun he => Set.disjoint_left.mp hQA (he ▸ hQ.1.1.right_mem) hA.1.1.right_mem
  have hrot := h.append_comm (L₁ := [a, b, c]) (L₂ := [d, e, f])
  have different {v : V} (hv : v ∈ S.Ω.interval e c) : y ≠ v := fun he =>
    Set.disjoint_left.mp (S.Ω.disjoint_interval_swap c e) hy (he.symm ▸ hv)
  have hyb : y ≠ b := different (interval_of_clockwise (hrot.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hyf : y ≠ f := different (interval_of_clockwise (hrot.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hx' := hB.2 ⟨hx, hQ.1.2.2.1⟩
  classical
  rcases insert_outside_outer hrot hy hyd with hlate | hearly
  · have hlate' := hlate.append_comm (L₁ := [d, y, e, f]) (L₂ := [a, b, c])
    have cross {J : Graph V E} (hJ : IsBump S J y b)
        (hJA : Disjoint V(J) V(A)) (hJC : Disjoint V(J) V(C)) : HasSocietyObstruction S :=
      three_crosses (hlate'.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        hA (reverse_bump hJ) hC hJA.symm hAC hJC
    rcases hx' with hxb | hxf
    · subst x
      exact cross (reverse_bump hQ) hQA hQC
    · subst x
      rcases switch_at_contact (reverse_bump hB) (reverse_bump hQ) hyb with hsingle | ⟨J, hJ, hsub⟩
      · exact shared_gridlet hlate (reverse_bump hA) (reverse_bump hQ) (reverse_bump hC)
          (reverse_bump hB) hQA.symm hAC hAB hQC hBC.symm hsingle
      · exact cross hJ ((hQA.union_left hAB.symm).mono_left hsub)
          ((hQC.union_left hBC).mono_left hsub)
  · have hearly' := hearly.append_comm (L₁ := [d, e, f]) (L₂ := [a, b, c, y])
    have cross {J : Graph V E} (hJ : IsBump S J y f)
        (hJA : Disjoint V(J) V(A)) (hJC : Disjoint V(J) V(C)) : HasSocietyObstruction S :=
      three_crosses (hearly'.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        hA hC hJ hAC hJA.symm hJC.symm
    rcases hx' with hxb | hxf
    · subst x
      rcases switch_at_contact hB (reverse_bump hQ) hyf with hsingle | ⟨J, hJ, hsub⟩
      · exact shared_gridlet (hearly.append_comm (L₁ := [d]) (L₂ := [e, f, a, b, c, y]))
          (reverse_bump hC) (reverse_bump hB) hA hQ hBC.symm hAC.symm hQC.symm
          hAB.symm hQA.symm (fun _ hz => hsingle ⟨hz.2, hz.1⟩)
      · exact cross hJ ((hQA.union_left hAB.symm).mono_left hsub)
          ((hQC.union_left hBC).mono_left hsub)
    · subst x
      exact cross (reverse_bump hQ) hQA hQC

private theorem obstruction_of_coterminal_jump_of_three_bumps
    {A B C Q : Graph V E} {a b c d e f x y : V}
    (h : S.Ω.IsClockwiseSeq [a, b, c, d, e, f])
    (hA : IsBump S A a d) (hB : IsBump S B b f) (hC : IsBump S C c e)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hBC : Disjoint V(B) V(C))
    (hQ : IsBump S Q x y) (hQA : Disjoint V(Q) V(A))
    (hmeetB : ¬ Disjoint V(Q) V(B) → x ∈ V(B) ∨ y ∈ V(B))
    (hmeetC : ¬ Disjoint V(Q) V(C) → x ∈ V(C) ∨ y ∈ V(C))
    (hjump : (Disjoint V(Q) V(B) ∧ S.Ω.Crosses b f x y) ∨
      (Disjoint V(Q) V(C) ∧ S.Ω.Crosses c e x y)) :
    HasSocietyObstruction S := by
  classical
  by_cases hQB : Disjoint V(Q) V(B)
  · by_cases hQC : Disjoint V(Q) V(C)
    · apply obstruction_of_jump_and_two_bumps h hA hB hC hQ _ (hjump.imp And.right And.right)
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim
        | exact hAB | exact hAC | exact hQA.symm | exact hBC | exact hQB.symm | exact hQC.symm
        | exact hAB.symm | exact hAC.symm | exact hQA | exact hBC.symm | exact hQB | exact hQC
    · have foot {p : V} (hfo : p ∈ S.Ω.bar) (hp : p ∈ S.Ω.interval f b) : p ∉ V(C) := by
        intro hpc
        have hc' : c ∈ S.Ω.interval b f := interval_of_clockwise (h.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        have he' : e ∈ S.Ω.interval b f := interval_of_clockwise (h.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
        exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap f b) hp
          ((hC.2 ⟨hpc, hfo⟩).elim (fun he => he.symm ▸ hc') (fun he => he.symm ▸ he'))
      have hcr := (hjump.resolve_right (fun hp => hQC hp.1)).2
      rcases S.Ω.crosses_iff_interval.mp hcr with ⟨_, hy⟩ | ⟨_, hx⟩
      · exact jump_meeting_inner_bump h hA hB hC hAB hAC hBC (reverse_bump hQ) hQA hQB hy
          ((hmeetC hQC).resolve_right (foot hQ.1.2.2.2 hy))
      · exact jump_meeting_inner_bump h hA hB hC hAB hAC hBC hQ hQA hQB hx
          ((hmeetC hQC).resolve_left (foot hQ.1.2.2.1 hx))
  · obtain ⟨hQC, hcr⟩ := hjump.resolve_left (fun hp => hQB hp.1)
    have foot {p : V} (hfo : p ∈ S.Ω.bar) (hp : p ∈ S.Ω.interval c e) : p ∉ V(B) := by
      intro hpb
      have hb' : b ∈ S.Ω.interval e c := S.Ω.mem_interval_rotate_right
        (interval_of_clockwise (h.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
      have hf' : f ∈ S.Ω.interval e c := S.Ω.mem_interval_rotate_left
        (interval_of_clockwise (h.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
      exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap c e) hp
        ((hB.2 ⟨hpb, hfo⟩).elim (fun he => he.symm ▸ hb') (fun he => he.symm ▸ hf'))
    rcases S.Ω.crosses_iff_interval.mp hcr with ⟨hx, _⟩ | ⟨hy, _⟩
    · exact jump_meeting_outer_bump h hA hB hC hAB hAC hBC (reverse_bump hQ) hQA hQC
        ((hmeetB hQB).resolve_left (foot hQ.1.2.2.1 hx)) hx
    · exact jump_meeting_outer_bump h hA hB hC hAB hAC hBC hQ hQA hQC
        ((hmeetB hQB).resolve_right (foot hQ.1.2.2.2 hy)) hy

/-- KNTW Lemma 4.4 for an arbitrary leap of length at least two.
Coterminality is needed only to ensure that a touched ordinary bump
contains one of the jump's boundary feet. -/
theorem Leap.obstruction_of_coterminal_jump {k : ℕ} (L : Leap S k) (hk : 2 ≤ k)
    {Q : Graph V E} {x y : V} (hQ : IsBump S Q x y)
    (hQA : Disjoint V(Q) V(L.path 0))
    (hmeet : ∀ i, i ≠ 0 → ¬ Disjoint V(Q) V(L.path i) → x ∈ V(L.path i) ∨ y ∈ V(L.path i))
    {i : Fin (k + 1)} (hi : i ≠ 0) (hQi : Disjoint V(Q) V(L.path i))
    (hcr : S.Ω.Crosses (L.left i) (L.right i) x y) : HasSocietyObstruction S := by
  have finish {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s)
      (hj : (Disjoint V(Q) V(L.path r) ∧ S.Ω.Crosses (L.left r) (L.right r) x y) ∨
        (Disjoint V(Q) V(L.path s) ∧ S.Ω.Crosses (L.left s) (L.right s) x y)) :
      HasSocietyObstruction S := by
    have hs : 0 < s := hr.trans hrs
    have hclock : S.Ω.IsClockwiseSeq
        [L.left 0, L.left r, L.left s, L.right 0, L.right s, L.right r] :=
      clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 0, leapLeft r, leapLeft s, leapRight 0, leapRight s, leapRight r])
        (List.isChain_iff_pairwise.mp (by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          have hbound := s.isLt
          simp only [Fin.lt_def, Leap.left_val, Leap.right_zero,
            Leap.right_val hr.ne', Leap.right_val hs.ne', Fin.val_zero] at *
          omega))
    exact obstruction_of_coterminal_jump_of_three_bumps hclock
      (L.bump 0) (L.bump r) (L.bump s) (L.disjoint hr.ne) (L.disjoint hs.ne) (L.disjoint hrs.ne)
      hQ hQA (hmeet r hr.ne') (hmeet s hs.ne') hj
  let j₁ : Fin (k + 1) := ⟨1, by omega⟩
  let j₂ : Fin (k + 1) := ⟨2, by omega⟩
  have h₁ : 0 < j₁ := by change 0 < 1; decide
  have h₁₂ : j₁ < j₂ := by change 1 < 2; decide
  rcases lt_trichotomy i j₁ with hlt | he | hgt
  · exfalso
    apply hi
    apply Fin.ext
    change i.val = 0
    change i.val < 1 at hlt
    omega
  · subst i
    exact finish h₁ h₁₂ (Or.inl ⟨hQi, hcr⟩)
  · exact finish h₁ hgt (Or.inr ⟨hQi, hcr⟩)

/-- The boundary and the vertex sets of the bumps of a leap. -/
def Leap.frame {k : ℕ} (L : Leap S k) : Set V :=
  S.Ω.bar ∪ ⋃ i, V(L.path i)

/-- A path from a frame contact to a boundary foot, meeting no other
boundary vertex and touching only bumps containing that foot. -/
structure Leap.JumpStub {k : ℕ} (L : Leap S k) (P : Graph V E) (x a : V) : Prop where
  path : IsGraphPathWithEnds S.G P x a
  foot : a ∈ S.Ω.bar
  clean : V(P) ∩ S.Ω.bar ⊆ {a}
  touches : ∀ i, ¬ Disjoint V(P) V(L.path i) → a ∈ V(L.path i)

/-- A contact on a bump extends to a boundary foot by a clean subpath
of the bump. If the contact is itself a boundary foot, the stub may be
trivial. -/
theorem Leap.exists_jump_stub {k : ℕ} (L : Leap S k) {i : Fin (k + 1)} {x : V}
    (hx : x ∈ V(L.path i)) :
    ∃ P a, L.JumpStub P x a ∧ P ≤ L.path i ∧ (a = L.left i ∨ a = L.right i) := by
  classical
  let h := L.bump i
  obtain ⟨X, Y, hX, hY, hXp, hYp, _, hXY, _⟩ := h.1.1.exists_split_at hx
  have touches {P : Graph V E} {w a : V} (hP : IsGraphPathWithEnds (L.path i) P w a) (j : Fin (k + 1))
      (hd : ¬ Disjoint V(P) V(L.path j)) : a ∈ V(L.path j) := by
    have e : j = i := by
      by_contra hj
      exact hd ((L.disjoint (Ne.symm hj)).mono_left hP.le.vertexSet_mono)
    subst j
    exact hP.le.vertexSet_mono hP.right_mem
  by_cases hxr : x = L.right i
  · refine ⟨Y, L.right i, ⟨hYp.mono h.1.1.le, h.1.2.2.2, ?_, touches hYp⟩,
      hY, Or.inr rfl⟩
    intro z hz
    rcases h.2 ⟨hY.vertexSet_mono hz.1, hz.2⟩ with he | he
    · have hzx : z ∈ ({x} : Set V) := hXY ▸ ⟨he.symm ▸ hXp.left_mem, hz.1⟩
      exact hzx.trans hxr
    · exact he
  · refine ⟨X, L.left i, ⟨hXp.symm.mono h.1.1.le, h.1.2.2.1, ?_, touches hXp.symm⟩,
      hX, Or.inl rfl⟩
    intro z hz
    rcases h.2 ⟨hX.vertexSet_mono hz.1, hz.2⟩ with he | he
    · exact he
    · have hzx : z ∈ ({x} : Set V) := hXY ▸ ⟨hz.1, he.symm ▸ hYp.right_mem⟩
      exact (hxr (hzx.symm.trans he)).elim

/-- A boundary contact can use a trivial stub. -/
theorem Leap.jump_stub_at_boundary {k : ℕ} (L : Leap S k) {a : V} (ha : a ∈ S.Ω.bar) :
    ∃ P, L.JumpStub P a a ∧ V(P) = {a} := by
  let W : GraphWalk S.G a a := .nil (S.bar_subset ha)
  have hW : W.IsSimple := by change [a].Nodup; simp
  have hV : V(walkSubgraph W) = {a} := by rw [vertexSet_walkSubgraph]; exact Set.ext (by simp [W])
  refine ⟨walkSubgraph W, ⟨isGraphPathWithEnds_walkSubgraph hW, ha, ?_, ?_⟩, hV⟩
  · rw [hV]
    exact inter_subset_left
  · intro i hn
    rw [hV, Set.disjoint_singleton_left, not_not] at hn
    exact hn

/-- Extend a frame bridge to its chosen boundary feet. If those feet
cross an ordinary bump, and both stubs avoid the crossed and crossing
bumps, the extended path gives a society obstruction. -/
theorem Leap.obstruction_of_frame_bridge {k : ℕ} (L : Leap S k) (hk : 2 ≤ k)
    {R X Y : Graph V E} {x y a b : V} {i : Fin (k + 1)} (hi : i ≠ 0)
    (hR : IsGraphPathWithEnds S.G R x y) (hRint : Disjoint (V(R) \ {x, y}) L.frame)
    (hX : L.JumpStub X x a) (hY : L.JumpStub Y y b)
    (hXA : Disjoint V(X) V(L.path 0)) (hYA : Disjoint V(Y) V(L.path 0))
    (hXi : Disjoint V(X) V(L.path i)) (hYi : Disjoint V(Y) V(L.path i))
    (hc : S.Ω.Crosses (L.left i) (L.right i) a b) :
    HasSocietyObstruction S := by
  have between : V(R) ∩ L.frame ⊆ {x, y} := by
    intro z hz
    by_contra hn
    exact Set.disjoint_left.mp hRint ⟨hz.1, hn⟩ hz.2
  obtain ⟨T, hT, hTs⟩ := Society.exists_path_subset_union_of_paths hX.path.symm hR
  obtain ⟨Q, hQ, hQs⟩ := Society.exists_path_subset_union_of_paths hT hY.path
  have hsub : V(Q) ⊆ (V(X) ∪ V(R)) ∪ V(Y) :=
    hQs.trans (union_subset_union hTs Subset.rfl)
  have hQR : IsBump S Q a b := by
    refine ⟨⟨hQ, hc.ne_ends.2, hX.foot, hY.foot⟩, ?_⟩
    intro z hz
    rcases hsub hz.1 with (hzX | hzR) | hzY
    · exact Or.inl (hX.clean ⟨hzX, hz.2⟩)
    · rcases between ⟨hzR, Or.inl hz.2⟩ with hx | hy
      · exact Or.inl (hX.clean ⟨hx.symm ▸ hX.path.left_mem, hz.2⟩)
      · exact Or.inr (hY.clean ⟨hy.symm ▸ hY.path.left_mem, hz.2⟩)
    · exact Or.inr (hY.clean ⟨hzY, hz.2⟩)
  have hRcontact {j : Fin (k + 1)} {v : V} (hvR : v ∈ V(R)) (hvP : v ∈ V(L.path j)) :
      v = x ∨ v = y :=
    between ⟨hvR, Or.inr (mem_iUnion.mpr ⟨j, hvP⟩)⟩
  have hdis {j : Fin (k + 1)} (hXj : Disjoint V(X) V(L.path j)) (hYj : Disjoint V(Y) V(L.path j)) :
      Disjoint V(Q) V(L.path j) := by
    refine Set.disjoint_left.mpr fun z hz hP => ?_
    rcases hsub hz with (h | h) | h
    · exact Set.disjoint_left.mp hXj h hP
    · rcases hRcontact h hP with rfl | rfl
      · exact Set.disjoint_left.mp hXj hX.path.left_mem hP
      · exact Set.disjoint_left.mp hYj hY.path.left_mem hP
    · exact Set.disjoint_left.mp hYj h hP
  have hmeet (j : Fin (k + 1)) (_ : j ≠ 0) (hn : ¬ Disjoint V(Q) V(L.path j)) :
      a ∈ V(L.path j) ∨ b ∈ V(L.path j) := by
    by_cases hXj : Disjoint V(X) V(L.path j)
    · exact Or.inr (hY.touches j (fun hYj => hn (hdis hXj hYj)))
    · exact Or.inl (hX.touches j hXj)
  exact L.obstruction_of_coterminal_jump hk hQR (hdis hXA hYA) hmeet hi (hdis hXi hYi) hc

/-- A bridge between two ordinary bumps with a third ordinary bump
strictly between them yields a coterminal jump. This excludes a forward
path directly between the two extreme bumps in KNTW Lemma 4.16. -/
theorem Leap.obstruction_of_bridge_skipping_bump {k : ℕ} (L : Leap S k)
    {r i s : Fin (k + 1)} (hr : 0 < r) (hri : r < i) (his : i < s)
    {R : Graph V E} {x y : V} (hx : x ∈ V(L.path r)) (hy : y ∈ V(L.path s))
    (hR : IsGraphPathWithEnds S.G R x y) (hRint : Disjoint (V(R) \ {x, y}) L.frame) :
    HasSocietyObstruction S := by
  have hi := hr.trans hri
  have hs := hi.trans his
  have hk := s.isLt
  have hk₂ : 2 ≤ k := by
    simp only [Fin.lt_def, Fin.val_zero] at hr hri his
    omega
  have hclock : S.Ω.IsClockwiseSeq [L.left r, L.left i, L.left s, L.right s, L.right i, L.right r] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft r, leapLeft i, leapLeft s, leapRight s, leapRight i, leapRight r])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        simp only [Fin.lt_def, Leap.left_val, Leap.right_val hr.ne', Leap.right_val hi.ne',
          Leap.right_val hs.ne', Fin.val_zero] at *
        omega))
  obtain ⟨X, a, hX, hXP, ha⟩ := L.exists_jump_stub hx
  obtain ⟨Y, b, hY, hYP, hb⟩ := L.exists_jump_stub hy
  have hright : b ∈ S.Ω.interval (L.left i) (L.right i) := by
    rcases hb with rfl | rfl
    all_goals exact interval_of_clockwise (hclock.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hleft : a ∈ S.Ω.interval (L.right i) (L.left i) := by
    rcases ha with rfl | rfl
    · exact S.Ω.mem_interval_rotate_right (interval_of_clockwise (hclock.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
    · exact S.Ω.mem_interval_rotate_left (interval_of_clockwise (hclock.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  exact L.obstruction_of_frame_bridge hk₂ hi.ne' hR hRint hX hY
    ((L.disjoint hr.ne').mono_left hXP.vertexSet_mono)
    ((L.disjoint hs.ne').mono_left hYP.vertexSet_mono)
    ((L.disjoint hri.ne).mono_left hXP.vertexSet_mono)
    ((L.disjoint his.ne.symm).mono_left hYP.vertexSet_mono)
    (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hright, hleft⟩))

private theorem Leap.clockwise_two_ordinary {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s) :
    S.Ω.IsClockwiseSeq [L.left r, L.left s, L.right s, L.right r] := by
  have hs := hr.trans hrs
  exact clockwise_map_of_increasing L.clockwise
    (I := [leapLeft r, leapLeft s, leapRight s, leapRight r])
    (List.isChain_iff_pairwise.mp (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      have hsk := s.isLt
      simp only [Fin.lt_def, Leap.left_val, Leap.right_val hr.ne', Leap.right_val hs.ne',
        Fin.val_zero] at *
      omega))

private theorem not_mem_closed_of_mem_swap {Ω : CyclicPerm V} {a b x : V}
    (h : x ∈ Ω.interval a b) : x ∉ closedSocietyInterval Ω b a := by
  intro hz
  rcases hz with (rfl | rfl) | hz
  · exact Ω.not_mem_interval_right _ _ h
  · exact Ω.not_mem_interval_left _ _ h
  · exact Set.disjoint_left.mp (Ω.disjoint_interval_swap _ _) h hz

/-- A vertex of an inside ordinary bump cannot lie in the region from
the right foot to the left foot of an outside bump. -/
theorem Leap.inside_bump_excludes_outer_region {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s) {x : V} (hx : x ∈ V(L.path s)) :
    x ∉ V(L.path r) ∪ closedSocietyInterval S.Ω (L.right r) (L.left r) := by
  intro h
  rcases h with h | h
  · exact Set.disjoint_left.mp (L.disjoint hrs.ne.symm) hx h
  · have hb : x ∈ S.Ω.bar := by
      rcases h with (rfl | rfl) | h
      · exact (L.bump r).1.2.2.2
      · exact (L.bump r).1.2.2.1
      · exact h.1.1
    have hc := L.clockwise_two_ordinary hr hrs
    rcases (L.bump s).2 ⟨hx, hb⟩ with rfl | rfl
    all_goals
      exact not_mem_closed_of_mem_swap (interval_of_clockwise (hc.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
          exact List.Sublist.slnil))) h

/-- A vertex of an outside ordinary bump cannot lie in the region from
the left foot to the right foot of an inside bump. -/
theorem Leap.outside_bump_excludes_inner_region {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s) {x : V} (hx : x ∈ V(L.path r)) :
    x ∉ V(L.path s) ∪ closedSocietyInterval S.Ω (L.left s) (L.right s) := by
  intro h
  rcases h with h | h
  · exact Set.disjoint_left.mp (L.disjoint hrs.ne) hx h
  · have hb : x ∈ S.Ω.bar := by
      rcases h with (rfl | rfl) | h
      · exact (L.bump s).1.2.2.1
      · exact (L.bump s).1.2.2.2
      · exact h.1.1
    have hc := L.clockwise_two_ordinary hr hrs
    rcases (L.bump r).2 ⟨hx, hb⟩ with rfl | rfl
    · exact not_mem_closed_of_mem_swap (S.Ω.mem_interval_rotate_right
        (interval_of_clockwise (hc.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
            exact List.Sublist.slnil)))) h
    · exact not_mem_closed_of_mem_swap (S.Ω.mem_interval_rotate_left
        (interval_of_clockwise (hc.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
            exact List.Sublist.slnil)))) h

private theorem first_ordinary_index {k : ℕ} (hk : 3 ≤ k) :
    0 < (1 : Fin (k + 1)) ∧ (1 : Fin (k + 1)) < Fin.last k := by
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one', Fin.val_last]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The two extreme ordinary bumps of a leap of length at least three
cannot be joined by a path with interior outside the frame unless there
is a society obstruction. -/
theorem Leap.obstruction_of_bridge_between_extreme_bumps {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {R : Graph V E} {x y : V} (hx : x ∈ V(L.path (Fin.last k))) (hy : y ∈ V(L.path 1))
    (hR : IsGraphPathWithEnds S.G R x y) (hRint : Disjoint (V(R) \ {x, y}) L.frame) :
    HasSocietyObstruction S := by
  let i : Fin (k + 1) := ⟨2, by omega⟩
  have h₁ := first_ordinary_index hk
  have h₁₂ : (1 : Fin (k + 1)) < i := by
    simp only [Fin.lt_def, Fin.val_one', i]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h₂k : i < Fin.last k := by simp only [Fin.lt_def, i, Fin.val_last]; omega
  rw [pair_comm] at hRint
  exact L.obstruction_of_bridge_skipping_bump h₁.1 h₁₂ h₂k hy hx hR.symm hRint

/-- Two body paths from the inside of a bump neck to distinct legs
supply the remaining data of a turtle. -/
theorem turtle_of_paths_to_distinct_legs {P Q N A B : Graph V E}
    {p p' q q' u v a b c : V}
    (hc : S.Ω.IsClockwiseSeq [p, q, p', q', u, v])
    (hP : IsBump S P p p') (hQ : IsBump S Q q q') (hN : IsBump S N u v)
    (hPQ : Disjoint V(P) V(Q)) (hPN : Disjoint V(P) V(N)) (hQN : Disjoint V(Q) V(N))
    (ha : a ∈ S.Ω.interval u v) (hb : b ∈ V(P)) (hc' : c ∈ V(Q))
    (hA : IsGraphPathWithEnds S.G A a b) (hB : IsGraphPathWithEnds S.G B a c)
    (hAi : Disjoint (V(A) \ {a, b}) (V(P) ∪ V(Q) ∪ V(N) ∪ S.Ω.bar))
    (hBi : Disjoint (V(B) \ {a, c}) (V(P) ∪ V(Q) ∪ V(N) ∪ S.Ω.bar)) :
    HasSocietyObstruction S := by
  have outside {D : Graph V E} {x y w r s : V} (hD : IsBump S D x y) (hw : w ∈ V(D))
      (hx : x ∈ S.Ω.interval r s) (hy : y ∈ S.Ω.interval r s) :
      w ∉ closedSocietyInterval S.Ω s r := by
    intro hz
    have hbar : w ∈ S.Ω.bar := by
      rcases hz with (rfl | rfl) | h
      · exact (S.Ω.isClockwise3_iff.mp hx.2).2.2.2.2.2.1
      · exact (S.Ω.isClockwise3_iff.mp hx.2).2.2.2.1
      · exact h.1.1
    rcases hD.2 ⟨hw, hbar⟩ with rfl | rfl
    · exact not_mem_closed_of_mem_swap hx hz
    · exact not_mem_closed_of_mem_swap hy hz
  have hq : q ∈ S.Ω.interval p v := interval_of_clockwise (hc.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hq' : q' ∈ S.Ω.interval p v := interval_of_clockwise (hc.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hp : p ∈ S.Ω.interval u q' := S.Ω.mem_interval_rotate_right
    (interval_of_clockwise (hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hp' : p' ∈ S.Ω.interval u q' := S.Ω.mem_interval_rotate_right
    (interval_of_clockwise (hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have avoid_neck {D : Graph V E} {w : V} (hd : Disjoint V(D) V(N)) (hw : w ∈ V(D)) :
      w ∉ ({u, v} : Set V) := by
    rintro (rfl | rfl)
    · exact Set.disjoint_left.mp hd hw hN.1.1.left_mem
    · exact Set.disjoint_left.mp hd hw hN.1.1.right_mem
  refine Or.inl ⟨![p,q,u], ![p',q',v], ![P,Q], N, ∅,
    ![a,a], ![b,c], ![A,B], hc, hP, hQ, Or.inl ⟨hN, rfl⟩, hPQ, hPN, hQN,
    ?_, ?_, ?_, ?_, ?_⟩
  · change b ≠ c
    exact fun e => Set.disjoint_left.mp hPQ hb (e.symm ▸ hc')
  · intro i
    fin_cases i
    · exact ⟨Or.inl (Or.inl hb), avoid_neck hPN hb⟩
    · exact ⟨Or.inl (Or.inr hc'), avoid_neck hQN hc'⟩
  · intro h
    have hm := h (show c ∈ ({b, c} : Set V) from Or.inr rfl)
    exact hm.elim (fun hP' => Set.disjoint_left.mp hPQ hP' hc') (outside hQ hc' hq hq')
  · intro h
    have hm := h (show b ∈ ({b, c} : Set V) from Or.inl rfl)
    exact hm.elim (Set.disjoint_left.mp hPQ hb) (outside hP hb hp hp')
  · intro i
    fin_cases i
    · exact ⟨⟨ha, Set.notMem_empty _⟩, hA, hAi⟩
    · exact ⟨⟨ha, Set.notMem_empty _⟩, hB, hBi⟩

/-- Ordered attachments to an ordinary bump and to a boundary foot
yield a turtle when the latter attachment supplies the second leg.
The original crossing bump supplies two body paths. -/
theorem obstruction_of_ordered_attachments_with_turtle_order
    {C P N X Y R H : Graph V E} {a d p p' u v x t b z : V}
    (hC : IsBump S C a d) (hP : IsBump S P p p') (hN : IsBump S N u v)
    (hCP : Disjoint V(C) V(P)) (hCN : Disjoint V(C) V(N)) (hPN : Disjoint V(P) V(N))
    (hX : IsGraphPathWithEnds C X a x) (hY : IsGraphPathWithEnds C Y d t)
    (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x b) (hH : IsGraphPathWithEnds S.G H t z)
    (hRH : Disjoint V(R) V(H)) (hb : b ∈ V(P)) (hz : z ∈ S.Ω.bar)
    (hzC : z ∉ V(C)) (hzP : z ∉ V(P)) (hzN : z ∉ V(N))
    (hRi : Disjoint (V(R) \ {x, b}) (V(C) ∪ V(P) ∪ V(N) ∪ S.Ω.bar))
    (hHi : Disjoint (V(H) \ {t, z}) (V(C) ∪ V(P) ∪ V(N) ∪ S.Ω.bar))
    (ha : a ∈ S.Ω.interval u v)
    (hc : S.Ω.IsClockwiseSeq [z, p, d, p', u, v] ∨
      S.Ω.IsClockwiseSeq [p, d, p', z, u, v] ∨
      S.Ω.IsClockwiseSeq [p', z, p, d, u, v] ∨
      S.Ω.IsClockwiseSeq [d, p', z, p, u, v]) : HasSocietyObstruction S := by
  classical
  let W := V(C) ∪ V(P) ∪ V(N) ∪ S.Ω.bar
  have endings {D : Graph V E} {l r w : V} (hd : Disjoint (V(D) \ {l, r}) W)
      (hD : w ∈ V(D)) (hW : w ∈ W) : w = l ∨ w = r := by
    by_contra hn
    exact Set.disjoint_left.mp hd ⟨hD, hn⟩ hW
  have hxc := hX.le.vertexSet_mono hX.right_mem
  have htc := hY.le.vertexSet_mono hY.right_mem
  have hYbar {w : V} (hwY : w ∈ V(Y)) (hw : w ∈ S.Ω.bar) : w = d := by
    rcases hC.2 ⟨hY.le.vertexSet_mono hwY, hw⟩ with rfl | he
    · exact (Set.disjoint_left.mp hXY hX.left_mem hwY).elim
    · exact he
  have hXbar {w : V} (hwX : w ∈ V(X)) (hw : w ∈ S.Ω.bar) : w = a := by
    rcases hC.2 ⟨hX.le.vertexSet_mono hwX, hw⟩ with he | rfl
    · exact he
    · exact (Set.disjoint_left.mp hXY hwX hY.left_mem).elim
  have hHC {w : V} (hwH : w ∈ V(H)) (hwC : w ∈ V(C)) : w = t :=
    (endings hHi hwH (Or.inl (Or.inl (Or.inl hwC)))).resolve_right (fun he => hzC (he ▸ hwC))
  have hHP : Disjoint V(H) V(P) := Set.disjoint_left.mpr fun w hwH hwP => by
    rcases endings hHi hwH (Or.inl (Or.inl (Or.inr hwP))) with rfl | rfl
    · exact Set.disjoint_left.mp hCP htc hwP
    · exact hzP hwP
  have hHN : Disjoint V(H) V(N) := Set.disjoint_left.mpr fun w hwH hwN => by
    rcases endings hHi hwH (Or.inl (Or.inr hwN)) with rfl | rfl
    · exact Set.disjoint_left.mp hCN htc hwN
    · exact hzN hwN
  let J := subgraphUnion S.G Y H
  have hJ : IsGraphPathWithEnds S.G J d z :=
    (hY.mono hC.1.1.le).subgraphUnion hH (subset_antisymm
      (fun _ hv => hHC hv.2 (hY.le.vertexSet_mono hv.1))
      (singleton_subset_iff.mpr ⟨hY.right_mem, hH.left_mem⟩))
  have hJb : IsBump S J d z := by
    refine ⟨⟨hJ, fun he => hzC (he ▸ hC.1.1.right_mem), hC.1.2.2.2, hz⟩, ?_⟩
    rintro w ⟨hw, hwbar⟩
    rcases hw with hwY | hwH
    · exact Or.inl (hYbar hwY hwbar)
    · rcases endings hHi hwH (Or.inr hwbar) with rfl | rfl
      · exact Or.inl (hYbar hY.right_mem hwbar)
      · exact Or.inr rfl
  have hJP : Disjoint V(J) V(P) := (hCP.mono_left hY.le.vertexSet_mono).union_left hHP
  have hJN : Disjoint V(J) V(N) := (hCN.mono_left hY.le.vertexSet_mono).union_left hHN
  obtain ⟨T, Y', _, _, hT, hY', _, hi, _⟩ := hC.1.1.exists_split_at htc
  have he : Y' = Y := hC.1.1.symm.subpath_unique_of_left hY'.symm hY
  subst Y'
  obtain ⟨A, hA, hAs⟩ := Society.exists_path_subset_union_of_paths (hX.mono hC.1.1.le) hR
  have hAi : Disjoint (V(A) \ {a, b}) (V(P) ∪ V(J) ∪ V(N) ∪ S.Ω.bar) := by
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    have avoid_X (hwX : w ∈ V(X)) : False := by
      rcases hwF with ((hwP | hwJ) | hwN) | hwbar
      · exact Set.disjoint_left.mp hCP (hX.le.vertexSet_mono hwX) hwP
      · rcases hwJ with hwY | hwH
        · exact Set.disjoint_left.mp hXY hwX hwY
        · have he := hHC hwH (hX.le.vertexSet_mono hwX)
          exact Set.disjoint_left.mp hXY hwX (he.symm ▸ hY.right_mem)
      · exact Set.disjoint_left.mp hCN (hX.le.vertexSet_mono hwX) hwN
      · exact hw.2 (Or.inl (hXbar hwX hwbar))
    rcases hAs hw.1 with hwX | hwR
    · exact avoid_X hwX
    · have end_on_frame (hwW : w ∈ W) : False :=
        (endings hRi hwR hwW).elim
          (fun he => avoid_X (he.symm ▸ hX.right_mem)) (fun he => hw.2 (Or.inr he))
      rcases hwF with ((hwP | hwJ) | hwN) | hwbar
      · exact end_on_frame (Or.inl (Or.inl (Or.inr hwP)))
      · rcases hwJ with hwY | hwH
        · exact end_on_frame (Or.inl (Or.inl (Or.inl (hY.le.vertexSet_mono hwY))))
        · exact Set.disjoint_left.mp hRH hwR hwH
      · exact end_on_frame (Or.inl (Or.inr hwN))
      · exact end_on_frame (Or.inr hwbar)
  have hTi : Disjoint (V(T) \ {a, t}) (V(P) ∪ V(J) ∪ V(N) ∪ S.Ω.bar) := by
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    have hwC := hT.le.vertexSet_mono hw.1
    have avoid_Y (hwY : w ∈ V(Y)) : False :=
      hw.2 (Or.inr (show w ∈ ({t} : Set V) from hi ▸ ⟨hw.1, hwY⟩))
    rcases hwF with ((hwP | hwJ) | hwN) | hwbar
    · exact Set.disjoint_left.mp hCP hwC hwP
    · rcases hwJ with hwY | hwH
      · exact avoid_Y hwY
      · exact hw.2 (Or.inr (hHC hwH hwC))
    · exact Set.disjoint_left.mp hCN hwC hwN
    · rcases hC.2 ⟨hwC, hwbar⟩ with rfl | rfl
      · exact hw.2 (Or.inl rfl)
      · exact avoid_Y hY.left_mem
  have ht : t ∈ V(J) := Or.inl hY.right_mem
  have hTi' : Disjoint (V(T) \ {a, t}) (V(J) ∪ V(P) ∪ V(N) ∪ S.Ω.bar) := by
    simpa only [union_comm V(J) V(P)] using hTi
  have hAi' : Disjoint (V(A) \ {a, b}) (V(J) ∪ V(P) ∪ V(N) ∪ S.Ω.bar) := by
    simpa only [union_comm V(J) V(P)] using hAi
  rcases hc with hc | hc | hc | hc
  · exact turtle_of_paths_to_distinct_legs hc (reverse_bump hJb) hP hN hJP hJN hPN ha ht hb
      (hT.mono hC.1.1.le) hA hTi' hAi'
  · exact turtle_of_paths_to_distinct_legs hc hP hJb hN hJP.symm hPN hJN ha hb ht
      hA (hT.mono hC.1.1.le) hAi hTi
  · exact turtle_of_paths_to_distinct_legs hc (reverse_bump hP) (reverse_bump hJb) hN
      hJP.symm hPN hJN ha hb ht hA (hT.mono hC.1.1.le) hAi hTi
  · exact turtle_of_paths_to_distinct_legs hc hJb (reverse_bump hP) hN hJP hJN hPN ha ht hb
      (hT.mono hC.1.1.le) hA hTi' hAi'

private theorem clockwise_six_of_prefix_intervals {a b c d e f : V}
    (hbc : b ∈ S.Ω.interval a c) (hcd : c ∈ S.Ω.interval a d)
    (hde : d ∈ S.Ω.interval a e) (hef : e ∈ S.Ω.interval a f) :
    S.Ω.IsClockwiseSeq [a,b,c,d,e,f] := by
  obtain ⟨L, _, hLset, hfirst, hL⟩ := S.Ω.exists_isClockwiseSeq_of_subset_bar
    (W := S.Ω.bar) Subset.rfl (S.Ω.isClockwise3_iff.mp hbc.2).2.2.2.1
  let t : Fin L.length → V := fun i => L[i]
  have ht : S.Ω.IsClockwiseSeq (List.ofFn t) := List.ofFn_getElem.symm ▸ hL
  have hidx (w : V) (hw : w ∈ S.Ω.bar) : ∃ i, t i = w := by
    have hm : w ∈ L := by
      change w ∈ {w | w ∈ L}
      rwa [hLset]
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨i, hi⟩, he⟩
  obtain ⟨ia, rfl⟩ := hidx a (S.Ω.isClockwise3_iff.mp hbc.2).2.2.2.1
  obtain ⟨ib, rfl⟩ := hidx b hbc.1.1
  obtain ⟨ic, rfl⟩ := hidx c hcd.1.1
  obtain ⟨id, rfl⟩ := hidx d hde.1.1
  obtain ⟨ie, rfl⟩ := hidx e hef.1.1
  obtain ⟨ifin, rfl⟩ := hidx f (S.Ω.isClockwise3_iff.mp hef.2).2.2.2.2.2.1
  have hinj := List.nodup_ofFn.mp ht.1
  have ha0 : ia.val = 0 := congrArg Fin.val (show ia = ⟨0, Nat.zero_lt_of_lt ia.isLt⟩ from
    hinj ((hfirst (Nat.zero_lt_of_lt ia.isLt)).symm))
  have after_base {j : Fin L.length} (hj : t j ≠ t ia) : ia < j := by
    have hn : j.val ≠ ia.val := fun he => hj (congrArg t (Fin.ext he))
    omega
  have step {j l : Fin L.length} (hjl : t j ∈ S.Ω.interval (t ia) (t l)) : j < l := by
    obtain ⟨_, hal, hjl', _⟩ := S.Ω.isClockwise3_iff.mp hjl.2
    rcases lt_or_gt_of_ne (fun he : j = l => hjl' (congrArg t he)) with hl | hg
    · exact hl
    · exact (Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hjl
        (S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt hL
          (after_base hal.symm) hg j.isLt))).elim
  have hab : ia < ib := after_base (fun he => hbc.1.2 (Or.inl he))
  exact clockwise_map_of_increasing ht (I := [ia, ib, ic, id, ie, ifin])
    (List.isChain_iff_pairwise.mp (by
      simp [List.isChain_cons_cons, hab, step hbc, step hcd, step hde, step hef]))

private theorem Leap.clockwise_crossing_and_two_bumps {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s) :
    S.Ω.IsClockwiseSeq [L.left 0, L.left r, L.left s, L.right 0, L.right s, L.right r] := by
  have hs := hr.trans hrs
  exact clockwise_map_of_increasing L.clockwise
    (I := [leapLeft 0, leapLeft r, leapLeft s, leapRight 0, leapRight s, leapRight r])
    (List.isChain_iff_pairwise.mp (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      have hsk := s.isLt
      simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val hr.ne',
        Leap.right_val hs.ne', Fin.val_zero] at *
      omega))

/-- A boundary foot between the two chosen nested ordinary bumps lies
in one of the two legal positions for the corresponding turtle legs. -/
theorem Leap.clockwise_turtle_legs_from_middle_foot {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s) {z : V}
    (hz : z ∈ S.Ω.interval (L.left r) (L.left s) ∪ S.Ω.interval (L.right s) (L.right r)) :
    (S.Ω.IsClockwiseSeq [z, L.left s, L.right 0, L.right s, L.right r, L.left r] ∨
      S.Ω.IsClockwiseSeq [L.left s, L.right 0, L.right s, z, L.right r, L.left r]) ∧
    (S.Ω.IsClockwiseSeq [z, L.right r, L.left 0, L.left r, L.left s, L.right s] ∨
      S.Ω.IsClockwiseSeq [L.right r, L.left 0, L.left r, z, L.left s, L.right s]) := by
  have hc := L.clockwise_crossing_and_two_bumps hr hrs
  have h₁ : L.left s ∈ S.Ω.interval (L.left r) (L.right 0) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have h₂ : L.right 0 ∈ S.Ω.interval (L.left r) (L.right s) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 1) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp)
  have h₃ : L.right s ∈ S.Ω.interval (L.left r) (L.right r) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 1) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
  have h₄ : L.left r ∈ S.Ω.interval (L.left 0) (L.left s) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
  have h₅ : L.left s ∈ S.Ω.interval (L.left 0) (L.right s) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 2) (i₃ := 4) (by decide) (by decide) (by simp)
  have h₆ : L.right s ∈ S.Ω.interval (L.left 0) (L.right r) :=
    S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
  rcases hz with hz | hz
  · have hleft := clockwise_six_of_prefix_intervals hz h₁ h₂ h₃
    have hright := clockwise_six_of_prefix_intervals
      (S.Ω.mem_interval_left_of_mem_interval_right h₄ hz)
      (S.Ω.interval_subset_interval_right h₄ hz) h₅ h₆
    exact ⟨Or.inl (hleft.append_comm (L₁ := [L.left r])),
      Or.inr (hright.append_comm (L₂ := [L.right r]))⟩
  · have hleft := clockwise_six_of_prefix_intervals h₁ h₂
      (S.Ω.mem_interval_left_of_mem_interval_right h₃ hz) (S.Ω.interval_subset_interval_right h₃ hz)
    have hright := clockwise_six_of_prefix_intervals h₄ h₅
      (S.Ω.mem_interval_left_of_mem_interval_right h₆ hz) (S.Ω.interval_subset_interval_right h₆ hz)
    exact ⟨Or.inr (hleft.append_comm (L₁ := [L.left r])),
      Or.inl (hright.append_comm (L₂ := [z, L.right r]))⟩

/-- Boundary vertices in the two gaps between ordinary bumps. -/
def Leap.middleBoundary {k : ℕ} (L : Leap S k) (r s : Fin (k + 1)) : Set V :=
  S.Ω.interval (L.left r) (L.left s) ∪ S.Ω.interval (L.right s) (L.right r)

/-- The attachment region between two ordinary bumps, including the
bumps whose indices lie strictly between them. -/
def Leap.MiddleContact {k : ℕ} (L : Leap S k) (r s : Fin (k + 1)) (w : V) : Prop :=
  w ∈ L.middleBoundary r s ∨ ∃ i, r < i ∧ i < s ∧ w ∈ V(L.path i)

private theorem Leap.turtle_frame_subset {k : ℕ} (L : Leap S k) (r s : Fin (k + 1)) :
    V(L.path 0) ∪ V(L.path r) ∪ V(L.path s) ∪ S.Ω.bar ⊆ L.frame := by
  rintro w (((h | h) | h) | h)
  · exact Or.inr (mem_iUnion.mpr ⟨0, h⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨r, h⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨s, h⟩)
  · exact Or.inl h

/-- A vertex in the open strips of the middle region is on the boundary
and on none of the crossing or two delimiting bumps. -/
theorem Leap.middle_boundary_not_mem_extremes {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s) {z : V} (hz : z ∈ L.middleBoundary r s) :
    z ∈ S.Ω.bar ∧ z ∉ V(L.path 0) ∧ z ∉ V(L.path r) ∧ z ∉ V(L.path s) := by
  have hzbar := hz.elim (fun h => h.1.1) (fun h => h.1.1)
  have hc := L.clockwise_turtle_legs_from_middle_foot hr hrs hz
  have ne_l0 : z ≠ L.left 0 := by
    intro he
    rcases hc.2 with h | h <;> simpa [he] using h.1
  have ne_r0 : z ≠ L.right 0 := by
    intro he
    rcases hc.1 with h | h <;> simpa [he] using h.1
  have ne_lr : z ≠ L.left r := by
    intro he
    rcases hc.1 with h | h <;> simpa [he] using h.1
  have ne_rr : z ≠ L.right r := by
    intro he
    rcases hc.1 with h | h <;> simpa [he] using h.1
  have ne_ls : z ≠ L.left s := by
    intro he
    rcases hc.1 with h | h <;> simpa [he] using h.1
  have ne_rs : z ≠ L.right s := by
    intro he
    rcases hc.1 with h | h <;> simpa [he] using h.1
  exact ⟨hzbar,
    fun hm => ((L.bump 0).2 ⟨hm, hzbar⟩).elim ne_l0 ne_r0,
    fun hm => ((L.bump r).2 ⟨hm, hzbar⟩).elim ne_lr ne_rr,
    fun hm => ((L.bump s).2 ⟨hm, hzbar⟩).elim ne_ls ne_rs⟩

private theorem Leap.exists_middle_foot_extension {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) {R H : Graph V E} {x t b w : V}
    (hH : IsGraphPathWithEnds S.G H t w) (hRH : Disjoint V(R) V(H))
    (hx : x ∈ V(L.path 0)) (hb : b ∈ V(L.path r) ∪ V(L.path s))
    (hRi : Disjoint (V(R) \ {x, b}) L.frame) (hHi : Disjoint (V(H) \ {t, w}) L.frame)
    (hw : L.MiddleContact r s w) :
    ∃ Q z, IsGraphPathWithEnds S.G Q t z ∧ Disjoint V(R) V(Q) ∧
      z ∈ L.middleBoundary r s ∧
      Disjoint (V(Q) \ {t, z}) (V(L.path 0) ∪ V(L.path r) ∪ V(L.path s) ∪ S.Ω.bar) := by
  rcases hw with hw | ⟨i, hri, his, hwi⟩
  · exact ⟨H, w, hH, hRH, hw, hHi.mono_right (L.turtle_frame_subset r s)⟩
  have hi := hr.trans hri
  have hs := hi.trans his
  have hc : S.Ω.IsClockwiseSeq [L.left r, L.left i, L.left s, L.right s, L.right i, L.right r] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft r, leapLeft i, leapLeft s, leapRight s, leapRight i, leapRight r])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        have hsk := s.isLt
        simp only [Fin.lt_def, Leap.left_val, Leap.right_val hr.ne', Leap.right_val hi.ne',
          Leap.right_val hs.ne', Fin.val_zero] at *
        omega))
  obtain ⟨J, z, hJ, hJi, hfoot⟩ := L.exists_jump_stub hwi
  have hz : z ∈ L.middleBoundary r s := by
    rcases hfoot with rfl | rfl
    · exact Or.inl (S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by simp))
    · exact Or.inr (S.Ω.mem_interval_of_lt hc (i₁ := 3) (i₂ := 4) (i₃ := 5)
        (by decide) (by decide) (by simp))
  have hd₀ := (L.disjoint hi.ne').mono_left hJi.vertexSet_mono
  have hdr := (L.disjoint hri.ne.symm).mono_left hJi.vertexSet_mono
  have hds := (L.disjoint his.ne).mono_left hJi.vertexSet_mono
  have hRJ : Disjoint V(R) V(J) := Set.disjoint_left.mpr fun v hvR hvJ => by
    have hvF : v ∈ L.frame := Or.inr (mem_iUnion.mpr ⟨i, hJi.vertexSet_mono hvJ⟩)
    by_cases he : v ∈ ({x, b} : Set V)
    · rcases he with rfl | rfl
      · exact Set.disjoint_left.mp hd₀ hvJ hx
      · exact hb.elim (Set.disjoint_left.mp hdr hvJ) (Set.disjoint_left.mp hds hvJ)
    · exact Set.disjoint_left.mp hRi ⟨hvR, he⟩ hvF
  obtain ⟨Q, hQ, hQs⟩ := Society.exists_path_subset_union_of_paths hH hJ.path
  refine ⟨Q, z, hQ, (hRH.union_right hRJ).mono_right hQs, hz, ?_⟩
  have avoids {v : V} (hv : v ∈ V(J)) (hn : v ≠ z)
      (hm : v ∈ V(L.path 0) ∪ V(L.path r) ∪ V(L.path s) ∪ S.Ω.bar) : False := by
    rcases hm with (((h | h) | h) | h)
    · exact Set.disjoint_left.mp hd₀ hv h
    · exact Set.disjoint_left.mp hdr hv h
    · exact Set.disjoint_left.mp hds hv h
    · exact hn (hJ.clean ⟨hv, h⟩)
  refine Set.disjoint_left.mpr fun v hv hvF => ?_
  rcases hQs hv.1 with hvH | hvJ
  · by_cases he : v ∈ ({t, w} : Set V)
    · rcases he with rfl | rfl
      · exact hv.2 (Or.inl rfl)
      · exact avoids hJ.path.left_mem (fun e => hv.2 (Or.inr e)) hvF
    · exact Set.disjoint_left.mp hHi ⟨hvH, he⟩ (L.turtle_frame_subset r s hvF)
  · exact avoids hvJ (fun e => hv.2 (Or.inr e)) hvF

/-- An attachment on the left part of the crossing bump to an inside
ordinary bump cannot coexist with an ordered attachment to the middle
region from the right part, unless there is a turtle. -/
theorem Leap.obstruction_of_inside_and_middle_attachments {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s)
    {X Y R H : Graph V E} {x t b w : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) t) (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x b) (hH : IsGraphPathWithEnds S.G H t w)
    (hRH : Disjoint V(R) V(H)) (hb : b ∈ V(L.path s)) (hw : L.MiddleContact r s w)
    (hRi : Disjoint (V(R) \ {x, b}) L.frame) (hHi : Disjoint (V(H) \ {t, w}) L.frame) :
    HasSocietyObstruction S := by
  have hs := hr.trans hrs
  obtain ⟨Q, z, hQ, hRQ, hz, hQi⟩ := L.exists_middle_foot_extension hr hH hRH
    (hX.le.vertexSet_mono hX.right_mem) (Or.inr hb) hRi hHi hw
  obtain ⟨hzbar, hzC, hzN, hzP⟩ := L.middle_boundary_not_mem_extremes hr hrs hz
  have hclock := L.clockwise_crossing_and_two_bumps hr hrs
  have ha : L.left 0 ∈ S.Ω.interval (L.right r) (L.left r) := S.Ω.mem_interval_rotate_right
    (S.Ω.mem_interval_of_lt hclock (i₁ := 0) (i₂ := 1) (i₃ := 5) (by decide) (by decide) (by simp))
  have horder := (L.clockwise_turtle_legs_from_middle_foot hr hrs hz).1
  exact obstruction_of_ordered_attachments_with_turtle_order (L.bump 0) (L.bump s)
    (reverse_bump (L.bump r)) (L.disjoint hs.ne'.symm) (L.disjoint hr.ne'.symm)
    (L.disjoint hrs.ne.symm) hX hY hXY hR hQ hRQ hb hzbar hzC hzP hzN
    (by simpa only [union_comm V(L.path s) V(L.path r), union_assoc] using
      hRi.mono_right (L.turtle_frame_subset r s))
    (by simpa only [union_comm V(L.path s) V(L.path r), union_assoc] using hQi) ha
    (horder.elim Or.inl (fun h => Or.inr (Or.inl h)))

/-- An attachment on the right part of the crossing bump to an outside
ordinary bump cannot coexist with an ordered attachment to the middle
region from the left part, unless there is a turtle. -/
theorem Leap.obstruction_of_outside_and_middle_attachments {k : ℕ} (L : Leap S k)
    {r s : Fin (k + 1)} (hr : 0 < r) (hrs : r < s)
    {X Y R H : Graph V E} {x t b w : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.right 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.left 0) t) (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x b) (hH : IsGraphPathWithEnds S.G H t w)
    (hRH : Disjoint V(R) V(H)) (hb : b ∈ V(L.path r)) (hw : L.MiddleContact r s w)
    (hRi : Disjoint (V(R) \ {x, b}) L.frame) (hHi : Disjoint (V(H) \ {t, w}) L.frame) :
    HasSocietyObstruction S := by
  have hs := hr.trans hrs
  obtain ⟨Q, z, hQ, hRQ, hz, hQi⟩ := L.exists_middle_foot_extension hr hH hRH
    (hX.le.vertexSet_mono hX.right_mem) (Or.inl hb) hRi hHi hw
  obtain ⟨hzbar, hzC, hzP, hzN⟩ := L.middle_boundary_not_mem_extremes hr hrs hz
  have hclock := L.clockwise_crossing_and_two_bumps hr hrs
  have ha : L.right 0 ∈ S.Ω.interval (L.left s) (L.right s) :=
    S.Ω.mem_interval_of_lt hclock (i₁ := 2) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp)
  have horder := (L.clockwise_turtle_legs_from_middle_foot hr hrs hz).2
  exact obstruction_of_ordered_attachments_with_turtle_order (reverse_bump (L.bump 0))
    (reverse_bump (L.bump r)) (L.bump s) (L.disjoint hr.ne'.symm) (L.disjoint hs.ne'.symm)
    (L.disjoint hrs.ne) hX hY hXY hR hQ hRQ hb hzbar hzC hzP hzN
    (hRi.mono_right (L.turtle_frame_subset r s)) hQi ha
    (horder.elim Or.inl (fun h => Or.inr (Or.inl h)))

/-- The third-spoke placement in KNTW Lemma 4.16, Claim (10). The
forward paths start on the inside ordinary bump or on a crossing
spoke, respectively. The two complementary cycle paths attach the
crossing spokes to the middle region. -/
theorem Leap.first_forward_meets_third_spoke {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    (hobs : ¬ HasSocietyObstruction S)
    {R₁ R₂ R₃ H₁ H₂ Q₁ : Graph V E} {c₁ c₂ w a₁ b₁ : V}
    (hR₁ : IsGraphPathWithEnds (L.path 0) R₁ (L.left 0) c₁)
    (hR₂ : IsGraphPathWithEnds (L.path 0) R₂ (L.right 0) c₂)
    (hR₁₂ : Disjoint V(R₁) V(R₂))
    (hH₁ : IsGraphPathWithEnds S.G H₁ c₁ w) (hH₂ : IsGraphPathWithEnds S.G H₂ c₂ w)
    (hw : L.MiddleContact 1 (Fin.last k) w)
    (hH₁i : Disjoint (V(H₁) \ {c₁, w}) L.frame)
    (hH₂i : Disjoint (V(H₂) \ {c₂, w}) L.frame)
    (hQ₁ : IsGraphPathWithEnds S.G Q₁ a₁ b₁) (ha₁ : a₁ ∈ V(L.path (Fin.last k)))
    (hQ₁i : Disjoint (V(Q₁) \ {a₁, b₁}) L.frame)
    (hQ₁H₂ : Disjoint (V(Q₁) \ {a₁, b₁}) V(H₂))
    (hb₁ : b₁ ∈ V(L.path 1) ∪ V(R₁) ∪ V(R₂) ∪ V(R₃))
    (hnext : b₁ ∈ V(R₂) → ∃ (Q₂ : Graph V E) (a₂ b₂ : V),
      IsGraphPathWithEnds S.G Q₂ a₂ b₂ ∧ a₂ ∈ V(R₂) ∧ b₂ ∈ V(L.path 1) ∧
      Disjoint (V(Q₂) \ {a₂, b₂}) L.frame ∧ Disjoint (V(Q₂) \ {a₂, b₂}) V(H₁)) :
    b₁ ∈ V(R₃) := by
  classical
  obtain ⟨h₁, h₁k⟩ := first_ordinary_index hk
  have hk₀ := h₁.trans h₁k
  have hw_out : w ∉ V(L.path 0) ∧ w ∉ V(L.path 1) ∧ w ∉ V(L.path (Fin.last k)) := by
    rcases hw with hw' | ⟨i, h₁i, hik, hwi⟩
    · exact (L.middle_boundary_not_mem_extremes h₁ h₁k hw').2
    · exact ⟨Set.disjoint_left.mp (L.disjoint (h₁.trans h₁i).ne') hwi,
        Set.disjoint_left.mp (L.disjoint h₁i.ne.symm) hwi,
        Set.disjoint_left.mp (L.disjoint hik.ne) hwi⟩
  have independent {D C X Y : Graph V E} {a b c : V} (hX : X ≤ L.path 0) (hY : Y ≤ L.path 0)
      (hXY : Disjoint V(X) V(Y)) (ha : a ∈ V(X)) (hc : c ∈ V(Y))
      (hb : b ∈ V(L.path 1) ∪ V(L.path (Fin.last k)))
      (hDi : Disjoint (V(D) \ {a, b}) V(C)) (hCi : Disjoint (V(C) \ {c, w}) L.frame) :
      Disjoint V(D) V(C) := by
    have hit {v : V} (hv : v ∈ V(C)) (hvF : v ∈ L.frame) : v = c ∨ v = w := by
      by_contra hn
      exact Set.disjoint_left.mp hCi ⟨hv, hn⟩ hvF
    refine Set.disjoint_left.mpr fun v hvD hvC => ?_
    by_cases hv : v ∈ ({a, b} : Set V)
    · rcases hv with rfl | rfl
      · have ha₀ := hX.vertexSet_mono ha
        rcases hit hvC (Or.inr (mem_iUnion.mpr ⟨0, ha₀⟩)) with rfl | rfl
        · exact Set.disjoint_left.mp hXY ha hc
        · exact hw_out.1 ha₀
      · have hbF : v ∈ L.frame := Or.inr (hb.elim
          (fun h => mem_iUnion.mpr ⟨1, h⟩) (fun h => mem_iUnion.mpr ⟨Fin.last k, h⟩))
        rcases hit hvC hbF with rfl | rfl
        · exact hb.elim (Set.disjoint_left.mp (L.disjoint h₁.ne'.symm) (hY.vertexSet_mono hc))
            (Set.disjoint_left.mp (L.disjoint hk₀.ne'.symm) (hY.vertexSet_mono hc))
        · exact hb.elim hw_out.2.1 hw_out.2.2
    · exact Set.disjoint_left.mp hDi ⟨hvD, hv⟩ hvC
  rcases hb₁ with ((hb₁ | hb₁) | hb₁) | hb₁
  · exact (hobs (L.obstruction_of_bridge_between_extreme_bumps hk ha₁ hb₁ hQ₁ hQ₁i)).elim
  · obtain ⟨X, hXR, _, hX⟩ := hR₁.exists_subpath hR₁.left_mem hb₁
    rw [pair_comm] at hQ₁i hQ₁H₂
    have hQH := independent hR₁.le hR₂.le hR₁₂ hb₁ hR₂.right_mem (Or.inr ha₁) hQ₁H₂ hH₂i
    exact (hobs (L.obstruction_of_inside_and_middle_attachments h₁ h₁k hX hR₂
      (hR₁₂.mono_left hXR.vertexSet_mono) hQ₁.symm hH₂ hQH ha₁ hw hQ₁i hH₂i)).elim
  · obtain ⟨Q₂, a₂, b₂, hQ₂, ha₂, hb₂, hQ₂i, hQ₂H₁⟩ := hnext hb₁
    obtain ⟨X, hXR, _, hX⟩ := hR₂.exists_subpath hR₂.left_mem ha₂
    have hQH := independent hR₂.le hR₁.le hR₁₂.symm ha₂ hR₁.right_mem (Or.inl hb₂) hQ₂H₁ hH₁i
    exact (hobs (L.obstruction_of_outside_and_middle_attachments h₁ h₁k hX hR₁
      (hR₁₂.symm.mono_left hXR.vertexSet_mono) hQ₂ hH₁ hQH hb₂ hw hQ₂i hH₁i)).elim
  · exact hb₁

end Paper2.ExtKNTW18Leaps
