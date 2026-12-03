module

public import Paper2.HighTangle.ReceiverObstructionForest
import GraphMinor.GM09.Restriction
import GraphMinor.GM14.AnnulusRural

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

private theorem receiver_range_ncard {m : ℕ} (v : Fin m → V) :
    (range v).ncard ≤ m := by
  rw [← image_univ]
  have bound : (v '' (univ : Set (Fin m))).ncard ≤ (univ : Set (Fin m)).ncard := ncard_image_le
  exact bound.trans (by simp)

private theorem receiver_restrict_bump {S U : Society V E} {X : Set V}
    (graph : U.G = S.G) (order : S.Ω.IsRestriction X U.Ω)
    {P : Graph V E} {a b : V} (path : IsBump S P a b)
    (ha : a ∈ U.Ω.bar) (hb : b ∈ U.Ω.bar) :
    IsBump U P a b :=
  ⟨⟨graph.symm ▸ path.1.1, path.1.2.1, ha, hb⟩,
    fun _ h => path.2 ⟨h.1, order.bar_subset h.2⟩⟩

private theorem receiver_restrict_closed_interval {Ω Ω' : CyclicPerm V} {X : Set V}
    (order : Ω.IsRestriction X Ω') {a b : V}
    (ha : a ∈ Ω'.bar) (hb : b ∈ Ω'.bar) :
    closedSocietyInterval Ω' a b = closedSocietyInterval Ω a b ∩ Ω'.bar := by
  rw [closedSocietyInterval, closedSocietyInterval, order.interval_eq ha hb]
  ext v
  simp only [mem_union, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  have ends : v = a ∨ v = b → v ∈ Ω'.bar :=
    fun h => h.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  tauto

private theorem receiver_restrict_clockwise {Ω Ω' : CyclicPerm V} {X : Set V}
    (order : Ω.IsRestriction X Ω') {l : List V} (h : Ω.IsClockwiseSeq l)
    (keep : ∀ v ∈ l, v ∈ X) : Ω'.IsClockwiseSeq l :=
  order.isClockwiseSeq_iff.2 ⟨fun v hv => order.1.symm ▸ ⟨h.2.1 v hv, keep v hv⟩, h⟩

private theorem receiver_reverse_restriction {Ω Ω' : CyclicPerm V} {X : Set V}
    (order : Ω.IsRestriction X Ω') : Ω.reverse.IsRestriction X Ω'.reverse := by
  refine ⟨order.1, ?_⟩
  intro v hv
  have prev := Ω'.invFunBar_mem hv
  have step := order.2 _ prev
  rw [Ω'.toFun_invFunBar hv] at step
  exact GM14.firstHitIn_reverse_of_firstHitIn (order.bar_subset prev) prev step

private theorem receiver_restrict_turtle_neck {S : Society V E}
    {u v : V} {L : Graph V E} {Z : Set V} (neck : IsTurtleNeck S u v L Z) :
    ∃ Y : Set V, Y ⊆ S.Ω.bar ∧ Y.ncard ≤ 2 ∧
      ∀ (U : Society V E) {X : Set V}, U.G = S.G → S.Ω.IsRestriction X U.Ω →
        u ∈ U.Ω.bar → v ∈ U.Ω.bar → Y ⊆ U.Ω.bar → IsTurtleNeck U u v L (Z ∩ U.Ω.bar) := by
  classical
  rcases neck with ⟨path, rfl⟩ | ⟨x, y, P, Q, hx, hy, pathP, pathQ, meet, hL, hZ⟩
  · exact ⟨∅, empty_subset _, by simp, fun _ _ graph order hu hv _ =>
      Or.inl ⟨receiver_restrict_bump graph order path hu hv, by simp⟩⟩
  have hxS : x ∈ S.Ω.bar := pathP.1.2.2.2
  have hyS : y ∈ S.Ω.bar := pathQ.1.2.2.2
  refine ⟨{x, y}, insert_subset hxS (singleton_subset_iff.2 hyS),
    (ncard_insert_le x ({y} : Set V)).trans (by simp), ?_⟩
  intro U X graph order hu hv keep
  have hx' : x ∈ U.Ω.bar := keep (by simp)
  have hy' : y ∈ U.Ω.bar := keep (by simp)
  have dir : (U.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v) ↔
      (S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v) := by
    rw [order.isClockwise3_iff]
    simp [hu, hx', hy']
  refine Or.inr ⟨x, y, P, Q, ?_, ?_, receiver_restrict_bump graph order pathP hu hx',
    receiver_restrict_bump graph order pathQ hv hy', meet, graph.symm ▸ hL, ?_⟩
  · rw [receiver_restrict_closed_interval order hu hv]
    exact ⟨hx, hx'⟩
  · rw [receiver_restrict_closed_interval order hu hv]
    exact ⟨hy, hy'⟩
  · rw [hZ]
    by_cases hxy : x = y
    · simp [hxy, hy']
    · simp only [hxy, ite_false]
      by_cases h : S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v
      · rw [ite_eq_left h, ite_eq_left (dir.2 h), receiver_restrict_closed_interval order hx' hy']
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (dir.1 h')), receiver_restrict_closed_interval order hy' hx']

/-- Every obstruction only needs at most twelve of the original
boundary vertices. Restricting the cyclic order to any set retaining
those vertices preserves the obstruction on the same graph. -/
theorem receiver_obstruction_restrict_boundary (S : Society V E) (h : HasSocietyObstruction S) :
    ∃ T ⊆ S.Ω.bar, T.ncard ≤ 12 ∧
      ∀ (U : Society V E) {X : Set V}, T ⊆ X → U.G = S.G →
        S.Ω.IsRestriction X U.Ω → HasSocietyObstruction U := by
  classical
  have range_bound {m : ℕ} (u v : Fin m → V) :
      (range u ∪ range v).ncard ≤ 2 * m := by
    have hu := receiver_range_ncard u
    have hv := receiver_range_ncard v
    exact (ncard_union_le _ _).trans (by omega)
  have of_restriction {Ω : CyclicPerm V} {T X : Set V} (hs : T ⊆ S.Ω.bar)
      (keep : T ⊆ X) (res : S.Ω.IsRestriction X Ω) : T ⊆ Ω.bar := by
    rw [res.1]
    exact subset_inter hs keep
  have wb {m : ℕ} {u v : Fin m → V} {P : Fin m → Graph V E}
      (hp : ∀ i, IsBump S (P i) (u i) (v i)) : range u ∪ range v ⊆ S.Ω.bar := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hp i).1.2.2.1
    · exact (hp i).1.2.2.2
  rcases h with turtle | three | gridlet | doublecross
  · obtain ⟨u, v, P, L, Z, a, b, Q, cw, leg₀, leg₁, neck, sep₀₁, sep₀L, sep₁L,
      bne, bpos, b₀, b₁, body⟩ := turtle
    obtain ⟨Y, hY, sizeY, keepNeck⟩ := receiver_restrict_turtle_neck neck
    let T := (range u ∪ range v) ∪ (Y ∪ ((range a ∪ range b) ∩ S.Ω.bar))
    have keepU (i : Fin 3) : u i ∈ T := Or.inl (Or.inl (mem_range_self i))
    have keepV (i : Fin 3) : v i ∈ T := Or.inl (Or.inr (mem_range_self i))
    have keepA (i : Fin 2) : a i ∈ T := Or.inr (Or.inr ⟨Or.inl (mem_range_self i),
      S.Ω.interval_subset_bar _ _ (body i).1.1⟩)
    have keepB (i : Fin 2) (hi : b i ∈ S.Ω.bar) : b i ∈ T :=
      Or.inr (Or.inr ⟨Or.inr (mem_range_self i), hi⟩)
    have hT : T ⊆ S.Ω.bar := by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | (hy | h))
      · fin_cases i <;> exact cw.2.1 _ (by simp)
      · fin_cases i <;> exact cw.2.1 _ (by simp)
      · exact hY hy
      · exact h.2
    have tSize : T.ncard ≤ 12 := by
      have h := ncard_union_le (range u ∪ range v) (Y ∪ ((range a ∪ range b) ∩ S.Ω.bar))
      have h₀ := ncard_union_le Y ((range a ∪ range b) ∩ S.Ω.bar)
      have h₁ : ((range a ∪ range b) ∩ S.Ω.bar).ncard ≤ 4 :=
        (ncard_le_ncard inter_subset_left ((finite_range a).union (finite_range b))).trans (range_bound a b)
      have h₂ := range_bound u v
      exact h.trans (by omega)
    refine ⟨T, hT, tSize, ?_⟩
    intro U X keep graph order
    have keepBar := of_restriction hT keep order
    have hu (i : Fin 3) := keepBar (keepU i)
    have hv (i : Fin 3) := keepBar (keepV i)
    have bAt (i : Fin 2) : b i ∈ (V(P 0) ∪ V(P 1) ∪
        closedSocietyInterval U.Ω (v 2) (u 2)) \ {u 2, v 2} := by
      refine ⟨(bpos i).1.elim Or.inl (fun h => Or.inr ?_), (bpos i).2⟩
      rw [receiver_restrict_closed_interval order (hv 2) (hu 2)]
      refine ⟨h, keepBar (keepB i ?_)⟩
      exact h.elim (fun eq => eq.elim (fun e => e.symm ▸ hT (keepV 2))
        (fun e => e.symm ▸ hT (keepU 2))) (fun h' => S.Ω.interval_subset_bar _ _ h')
    refine Or.inl ⟨u, v, P, L, Z ∩ U.Ω.bar, a, b, Q, ?_,
      receiver_restrict_bump graph order leg₀ (hu 0) (hv 0),
      receiver_restrict_bump graph order leg₁ (hu 1) (hv 1),
      keepNeck U graph order (hu 2) (hv 2) (fun _ h => keepBar (Or.inr (Or.inl h))),
      sep₀₁, sep₀L, sep₁L, bne, bAt, ?_, ?_, ?_⟩
    · apply receiver_restrict_clockwise order cw
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact keep (by first | apply keepU | apply keepV)
    · rw [receiver_restrict_closed_interval order (hv 2) (hu 0)]
      exact fun h => b₀ (h.trans (union_subset_union_right _ inter_subset_left))
    · rw [receiver_restrict_closed_interval order (hv 1) (hu 2)]
      exact fun h => b₁ (h.trans (union_subset_union_right _ inter_subset_left))
    · intro i
      have ha := (body i).1
      rw [order.interval_eq (hu 2) (hv 2)]
      refine ⟨⟨⟨ha.1, keepBar (keepA i)⟩, fun h => ha.2 h.1⟩,
        graph.symm ▸ (body i).2.1, ?_⟩
      exact (body i).2.2.mono_right (union_subset_union_right _ order.bar_subset)
  · obtain ⟨u, v, P, cw, paths, apart⟩ := three
    have hT := wb paths
    refine ⟨range u ∪ range v, hT, (range_bound u v).trans (by decide), ?_⟩
    intro U X keep graph order
    have keepBar := of_restriction hT keep order
    have hu (i : Fin 3) : u i ∈ range u ∪ range v := Or.inl (mem_range_self i)
    have hv (i : Fin 3) : v i ∈ range u ∪ range v := Or.inr (mem_range_self i)
    refine Or.inr (Or.inl ⟨u, v, P, ?_, fun i =>
      receiver_restrict_bump graph order (paths i) (keepBar (hu i)) (keepBar (hv i)), apart⟩)
    apply receiver_restrict_clockwise order cw
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact keep (by first | apply hu | apply hv)
  · obtain ⟨u, v, P, cw, paths, meet⟩ := gridlet
    have hT := wb paths
    refine ⟨range u ∪ range v, hT, (range_bound u v).trans (by decide), ?_⟩
    intro U X keep graph order
    have keepBar := of_restriction hT keep order
    have hu (i : Fin 4) : u i ∈ range u ∪ range v := Or.inl (mem_range_self i)
    have hv (i : Fin 4) : v i ∈ range u ∪ range v := Or.inr (mem_range_self i)
    refine Or.inr (Or.inr (Or.inl ⟨u, v, P, ?_, fun i =>
      receiver_restrict_bump graph order (paths i) (keepBar (hu i)) (keepBar (hv i)), meet⟩))
    rcases cw with cw | cw | ⟨eq, cw⟩
    · apply Or.inl (receiver_restrict_clockwise order cw ?_)
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact keep (by first | apply hu | apply hv)
    · apply Or.inr (Or.inl (receiver_restrict_clockwise order cw ?_))
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact keep (by first | apply hu | apply hv)
    · refine Or.inr (Or.inr ⟨eq, receiver_restrict_clockwise order cw ?_⟩)
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact keep (by first | apply hu | apply hv)
  · obtain ⟨u, v, P, Q, a, b, Ω, orientation, cw, paths, apart, qpath, apos, bpos, away⟩ := doublecross
    let T := (range u ∪ range v) ∪ (({a, b} : Set V) ∩ S.Ω.bar)
    have hT : T ⊆ S.Ω.bar := union_subset (wb paths) inter_subset_right
    have hsize : T.ncard ≤ 12 := by
      have h := ncard_union_le (range u ∪ range v) (({a, b} : Set V) ∩ S.Ω.bar)
      have h₀ := range_bound u v
      have h₁ : (({a, b} : Set V) ∩ S.Ω.bar).ncard ≤ 2 :=
        (ncard_le_ncard inter_subset_left ((finite_singleton b).insert a)).trans
          ((ncard_insert_le a ({b} : Set V)).trans (by simp))
      exact h.trans (by omega)
    refine ⟨T, hT, hsize, ?_⟩
    intro U X keep graph order
    have keepBar := of_restriction hT keep order
    have hu (i : Fin 4) : u i ∈ T := Or.inl (Or.inl (mem_range_self i))
    have hv (i : Fin 4) : v i ∈ T := Or.inl (Or.inr (mem_range_self i))
    have bar : Ω.bar = S.Ω.bar := orientation.elim (fun h => h ▸ rfl) (fun h => h ▸ rfl)
    have hl (w : V) (hw : w ∈ [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3]) : w ∈ X := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact keep (by first | apply hu | apply hv)
    have transport (Ψ : CyclicPerm V) (choice : Ψ = U.Ω ∨ Ψ = U.Ω.reverse)
        (bar' : Ψ.bar = U.Ω.bar) (restriction : Ω.IsRestriction X Ψ) : HasSeparatedDoublecross U := by
      have interval {x c d : V} (hx : x ∈ ({a, b} : Set V)) (hc : c ∈ T) (hd : d ∈ T)
          (h : x ∈ closedSocietyInterval Ω c d) : x ∈ closedSocietyInterval Ψ c d := by
        have hx' : x ∈ Ω.bar := h.elim
          (fun eq => eq.elim (fun e => e.symm ▸ (bar.symm ▸ hT hc)) (fun e => e.symm ▸ (bar.symm ▸ hT hd)))
          (fun h' => Ω.interval_subset_bar _ _ h')
        rw [receiver_restrict_closed_interval restriction (bar'.symm ▸ keepBar hc) (bar'.symm ▸ keepBar hd)]
        exact ⟨h, bar'.symm ▸ keepBar (Or.inr ⟨hx, bar ▸ hx'⟩)⟩
      exact ⟨u, v, P, Q, a, b, Ψ, choice, receiver_restrict_clockwise restriction cw hl,
        fun i => receiver_restrict_bump graph order (paths i) (keepBar (hu i)) (keepBar (hv i)),
        apart, graph.symm ▸ qpath,
        ⟨apos.1.elim Or.inl (fun h => Or.inr (interval (Or.inl rfl) (hv 3) (hu 1) h)), apos.2⟩,
        ⟨bpos.1.elim Or.inl (fun h => Or.inr (interval (Or.inr rfl) (hv 1) (hu 3) h)), bpos.2⟩, away⟩
    refine Or.inr (Or.inr (Or.inr ?_))
    rcases orientation with eq | eq
    · exact transport U.Ω (Or.inl rfl) rfl (eq.symm ▸ order)
    · exact transport U.Ω.reverse (Or.inr rfl) rfl (eq.symm ▸ receiver_reverse_restriction order)

end Paper2.HighTangle
