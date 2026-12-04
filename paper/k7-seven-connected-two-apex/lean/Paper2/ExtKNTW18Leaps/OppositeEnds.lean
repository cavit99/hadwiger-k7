module

public import Paper2.ExtKNTW18Leaps.StableVertex
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- Two disjoint crossing bumps with all four feet in a single open
boundary interval, in clockwise order from that interval's start. -/
structure IntervalCross (S : Society V E) (s t : V) where
  P : Graph V E
  Q : Graph V E
  a : V
  b : V
  c : V
  d : V
  first : IsBump S P a c
  second : IsBump S Q b d
  disjoint : Disjoint V(P) V(Q)
  order : S.Ω.IsClockwiseSeq [s,a,b,c,d,t]

/-- The vertices of the two crossing paths retain boundary access
after deleting any one vertex. -/
theorem IntervalCross.walk_to_boundary_after_deleting {s t : V} (C : IntervalCross S s t)
    (v x : V) (hx : x ∈ (V(C.P) ∪ V(C.Q)) \ {v}) :
    ∃ a ∈ (S.deleteBarVertex v).Ω.bar, ∃ W : GraphWalk (S.deleteBarVertex v).G x a,
      ∀ w ∈ W.support, w ∈ (V(C.P) ∪ V(C.Q)) \ {v} := by
  rcases hx.1 with hp | hq
  · obtain ⟨a,ha,W,hW⟩ := walk_to_boundary_after_deleting_from_bump C.first v x ⟨hp,hx.2⟩
    exact ⟨a,ha,W,fun w hw => ⟨Or.inl (hW w hw).1,(hW w hw).2⟩⟩
  · obtain ⟨a,ha,W,hW⟩ := walk_to_boundary_after_deleting_from_bump C.second v x ⟨hq,hx.2⟩
    exact ⟨a,ha,W,fun w hw => ⟨Or.inr (hW w hw).1,(hW w hw).2⟩⟩

private theorem tail_avoiding_vertex {G P : Graph V E} {a b x w : V}
    (hP : IsGraphPathWithEnds G P a b) (hx : x ∈ V(P)) (h : x ≠ w) :
    ∃ T u, (u = a ∨ u = b) ∧ IsGraphPathWithEnds G T u x ∧ T ≤ P ∧ w ∉ V(T) := by
  obtain ⟨X,Y,hXP,hYP,hX,hY,_,hXY,_⟩ := hP.exists_split_at hx
  by_cases hw : w ∈ V(X)
  · exact ⟨Y,b,Or.inr rfl,(hY.mono hP.le).symm,hYP,fun hwY =>
      h (show w ∈ ({x} : Set V) from hXY ▸ ⟨hw,hwY⟩).symm⟩
  · exact ⟨X,a,Or.inl rfl,hX.mono hP.le,hXP,hw⟩

/-- If the chosen deletion leaves no jump over a bump, a path with both
ends on one side of it is disjoint from any path on the other side
that avoids the removed vertex. The first path may use that vertex. -/
theorem Leap.disjoint_opposite_paths_after_deletion {k : ℕ} (L : Leap S k)
    {v : V} (hno : L.NoJumpAfterDeleting v) {i : Fin (k+1)} (hi : i ≠ 0)
    {P Q : Graph V E} {a c b d : V}
    (hP : IsGraphPathWithEnds S.G P a c) (hQ : IsGraphPathWithEnds S.G Q b d)
    (hPd : Disjoint V(P) V(L.path i)) (hQd : Disjoint V(Q) V(L.path i)) (hQv : v ∉ V(Q))
    (ha : a ∈ S.Ω.interval (L.right i) (L.left i))
    (hc : c ∈ S.Ω.interval (L.right i) (L.left i))
    (hb : b ∈ S.Ω.interval (L.left i) (L.right i)) :
    Disjoint V(P) V(Q) := by
  refine disjoint_left.mpr fun x hxP hxQ => ?_
  obtain ⟨T,u,hu,hT,hTP,hTv⟩ := tail_avoiding_vertex hP hxP (fun e : x = v => hQv (e ▸ hxQ))
  obtain ⟨U,hUQ,_,hU⟩ := hQ.exists_subpath hxQ hQ.left_mem
  obtain ⟨W,hW,hWV⟩ := Society.exists_path_subset_union_of_paths hT hU
  exact hno i hi W u b hW (fun h => (hWV h).elim hTv (fun h => hQv (hUQ.vertexSet_mono h)))
    (((hPd.mono_left hTP.vertexSet_mono).union_left (hQd.mono_left hUQ.vertexSet_mono)).mono_left hWV)
    (hu.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hc)) hb

private theorem combined_cross_order {l r : V} (X : IntervalCross S r l) (Y : IntervalCross S l r) :
    S.Ω.IsClockwiseSeq [r,X.a,X.b,X.c,X.d,l,Y.a,Y.b,Y.c,Y.d] := by
  let U := [X.a,X.b,X.c,X.d]
  let W := [Y.a,Y.b,Y.c,Y.d]
  have hX : S.Ω.IsClockwiseSeq (([r] ++ U) ++ [l]) := X.order
  have hrot : S.Ω.IsClockwiseSeq (l :: r :: U) := hX.append_comm
  have hl : l ∈ S.Ω.bar := hrot.2.1 _ (by simp)
  have hr : r ∈ S.Ω.bar := hrot.2.1 _ (by simp)
  have hlr : l ≠ r := fun e => (List.nodup_cons.mp hrot.1).1 (by simp [e])
  have hY : S.Ω.IsClockwiseSeq (l :: (W ++ [r])) := Y.order
  have hsub := sublist_intervalList_of_clockwise hl hr hlr hY
  have hfull := clockwise_refine_interval S.Ω hl hr hrot
  have hs : S.Ω.IsClockwiseSeq (([l] ++ W) ++ ([r] ++ U)) := by
    apply hfull.sublist
    simpa only [List.append_assoc] using
      ((List.Sublist.refl [l]).append hsub).append (List.Sublist.refl ([r] ++ U))
  exact hs.append_comm

/-- Opposite surviving configurations cannot coexist. The ordinary
bump between them provides the connector of a separated doublecross. -/
theorem Leap.separated_doublecross_of_opposite_interval_crosses {k : ℕ} (L : Leap S k)
    {v : V} (hno : L.NoJumpAfterDeleting v) {i : Fin (k + 1)} (hi : i ≠ 0)
    (X : IntervalCross S (L.right i) (L.left i))
    (Y : IntervalCross S (L.left i) (L.right i))
    (hX : Disjoint (V(X.P) ∪ V(X.Q)) V(L.path i))
    (hY : Disjoint (V(Y.P) ∪ V(Y.Q)) V(L.path i))
    (hv : v ∉ V(Y.P) ∪ V(Y.Q)) : HasSeparatedDoublecross S := by
  let l := L.left i
  let r := L.right i
  have order := combined_cross_order X Y
  have hl : l ∈ S.Ω.bar := (L.bump i).1.2.2.1
  have hr : r ∈ S.Ω.bar := (L.bump i).1.2.2.2
  have hlr : l ≠ r := (L.bump i).1.2.1
  have outer (x : V) (hx : x ∈ [X.a,X.b,X.c,X.d]) : x ∈ S.Ω.interval r l :=
    (S.Ω.mem_intervalList_iff hr hl hlr.symm x).mp
      ((sublist_intervalList_of_clockwise hr hl hlr.symm X.order).subset hx)
  have inner (x : V) (hx : x ∈ [Y.a,Y.b,Y.c,Y.d]) : x ∈ S.Ω.interval l r :=
    (S.Ω.mem_intervalList_iff hl hr hlr x).mp
      ((sublist_intervalList_of_clockwise hl hr hlr Y.order).subset hx)
  have hXP := hX.mono_left (subset_union_left : V(X.P) ⊆ _)
  have hXQ := hX.mono_left (subset_union_right : V(X.Q) ⊆ _)
  have hYP := hY.mono_left (subset_union_left : V(Y.P) ⊆ _)
  have hYQ := hY.mono_left (subset_union_right : V(Y.Q) ⊆ _)
  have cross {P Q : Graph V E} {a b c d : V}
      (hP : IsBump S P a c) (hQ : IsBump S Q b d)
      (hPd : Disjoint V(P) V(L.path i)) (hQd : Disjoint V(Q) V(L.path i))
      (hQv : v ∉ V(Q)) (ha : a ∈ [X.a,X.b,X.c,X.d]) (hc : c ∈ [X.a,X.b,X.c,X.d])
      (hb : b ∈ [Y.a,Y.b,Y.c,Y.d]) : Disjoint V(P) V(Q) :=
    L.disjoint_opposite_paths_after_deletion hno hi hP.1.1 hQ.1.1 hPd hQd hQv
      (outer a ha) (outer c hc) (inner b hb)
  have hPP := cross X.first Y.first hXP hYP (fun h => hv (Or.inl h)) (by simp) (by simp) (by simp)
  have hPQ := cross X.first Y.second hXP hYQ (fun h => hv (Or.inr h)) (by simp) (by simp) (by simp)
  have hQP := cross X.second Y.first hXQ hYP (fun h => hv (Or.inl h)) (by simp) (by simp) (by simp)
  have hQQ := cross X.second Y.second hXQ hYQ (fun h => hv (Or.inr h)) (by simp) (by simp) (by simp)
  have hrot : S.Ω.IsClockwiseSeq [Y.d,r,X.a,X.b,X.c,X.d,l,Y.a,Y.b,Y.c] :=
    order.append_comm (L₂ := [Y.d])
  have hri : r ∈ S.Ω.interval Y.d X.b := S.Ω.mem_interval_of_lt hrot
    (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hli : l ∈ S.Ω.interval X.d Y.b := S.Ω.mem_interval_of_lt order
    (i₁ := 4) (i₂ := 5) (i₃ := 7) (by decide) (by decide) (by simp)
  have hK := (L.bump i).1.1.symm
  refine separated_doublecross_of_free_connector (Or.inl rfl)
    (order.sublist (by simp)) X.first X.second Y.first Y.second X.disjoint hPP hPQ hQP hQQ Y.disjoint
    hK ⟨Or.inr (Or.inr hri),?_⟩ ⟨Or.inr (Or.inr hli),?_⟩
    (hXP.symm.mono_left sdiff_subset) (hXQ.symm.mono_left sdiff_subset)
    (hYP.symm.mono_left sdiff_subset) (hYQ.symm.mono_left sdiff_subset)
  · rintro (h | h | h)
    · exact S.Ω.not_mem_interval_right _ _ (h ▸ hri)
    · exact disjoint_left.mp hXP (h.symm ▸ X.first.1.1.right_mem) hK.left_mem
    · exact S.Ω.not_mem_interval_left _ _ (h ▸ hri)
  · rintro (h | h | h)
    · exact S.Ω.not_mem_interval_left _ _ (h ▸ hli)
    · exact disjoint_left.mp hYP (h.symm ▸ Y.first.1.1.right_mem) hK.right_mem
    · exact S.Ω.not_mem_interval_right _ _ (h ▸ hli)

end Paper2.ExtKNTW18Leaps
