module

public import Paper2.ExtKNTW18Leaps.FrameLinkage
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section3c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- Keep the section of a connector from its second foot to its
first contact with a specified set, keeping the whole path when it
has no contact. -/
theorem truncate_connector_at_first_contact {H B : Graph V E} {u v : V} {X : Set V}
    (hB : IsGraphPathWithEnds H B u v) :
    ∃ T x, IsGraphPathWithEnds H T x v ∧ T ≤ B ∧
      (x = u ∨ x ∈ X) ∧ V(T) ∩ X ⊆ {x} := by
  by_cases hm : (V(B) ∩ X).Nonempty
  · obtain ⟨y,hy,hYX⟩ := hm
    obtain ⟨D,hDB,_,hD⟩ := hB.exists_subpath hB.right_mem hy
    obtain ⟨a,ha,b,hb,T,hTD,hT⟩ := hD.exists_isFromToPathWithEnds
      (X := {v}) (Y := X) (mem_singleton _) hYX
    have ha' : a = v := ha
    subst a
    exact ⟨T,b,hT.1.symm,hTD.trans hDB,Or.inr hb,hT.2.2.subset⟩
  · exact ⟨B,u,hB,le_rfl,Or.inl rfl,
      fun z hz => (hm ⟨z,hz⟩).elim⟩

/-- Two vertices in the interior of a graph path can be joined by a
subpath contained in that interior. The vertices may coincide. -/
theorem exists_path_in_path_interior {H P : Graph V E} {p q x y : V}
    (hP : IsGraphPathWithEnds H P p q)
    (hx : x ∈ V(P) \ {p,q}) (hy : y ∈ V(P) \ {p,q}) :
    ∃ B, IsGraphPathWithEnds H B x y ∧ B ≤ P ∧ V(B) ⊆ V(P) \ {p,q} := by
  obtain ⟨B, hB, _, hBp⟩ := hP.exists_subpath hx.1 hy.1
  refine ⟨B, hBp, hB, ?_⟩
  by_cases e : x = y
  · subst y
    let W : GraphWalk P x x := .nil hx.1
    have hW : W.IsSimple := List.nodup_singleton _
    have hEq := eq_of_isGraphPathWithEnds_le hP hBp hB
      ((isGraphPathWithEnds_walkSubgraph hW).mono hP.le) (walkSubgraph_le W)
    rw [hEq, vertexSet_walkSubgraph]
    simpa [W] using hx
  · obtain ⟨A', B', K, u, v, he, hA', hB', hK, _, hKA, hKB⟩ :=
      path_sections_at_distinct_vertices hP hx.1 hy.1 e
    rw [eq_of_isGraphPathWithEnds_le hP hBp hB (hK.mono hP.le) hK.le]
    refine fun w hw => ⟨hK.le.vertexSet_mono hw, ?_⟩
    have hu : u ∉ V(K) := fun h => hx.2
      ((show u = x from hKA ⟨h, hA'.right_mem⟩).symm ▸
        (he.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1) : u ∈ ({p,q} : Set V)))
    have hv : v ∉ V(K) := fun h => hy.2
      ((show v = y from hKB ⟨h, hB'.right_mem⟩).symm ▸
        (he.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2) : v ∈ ({p,q} : Set V)))
    rintro (rfl | rfl) <;> rcases he with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · exact hu (he₁.symm ▸ hw)
    · exact hv (he₂.symm ▸ hw)
    · exact hv (he₂.symm ▸ hw)
    · exact hu (he₁.symm ▸ hw)

/-- Removing the middle section of a tunnel's border produces two disjoint
paths. One is the rerouted border and the other follows the two legs through
the released section. -/
theorem Leap.tunnel_paths {k : ℕ} (L : Leap S k) {H : Graph V E}
    {i : Fin (k + 1)} (hi : i ≠ 0) (hI : L.path i ≤ H)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path i) X (L.left i) p)
    (hm : IsGraphPathWithEnds (L.path i) Y p q)
    (hq : IsGraphPathWithEnds (L.path i) Z q (L.right i))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q})
    (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds H Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds H Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds H Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path i) ⊆ {x})
    (hQ₂f : V(Q₂) ∩ V(L.path i) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q}) :
    ∃ J K, IsGraphPathWithEnds H J (L.left i) (L.right i) ∧
      IsGraphPathWithEnds H K a b ∧ Disjoint V(J) V(K) ∧
      V(J) = (V(X) ∪ V(Q₀)) ∪ V(Z) ∧
      V(K) ⊆ (V(Q₁) ∪ (V(Y) \ {p,q})) ∪ V(Q₂) := by
  classical
  have hOrd : V(L.path i) ⊆ L.ordinaryFrame :=
    fun _ hw => Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hw⟩)
  have hpI := hp.le.vertexSet_mono hp.right_mem
  have hqI := hq.le.vertexSet_mono hq.left_mem
  have hMeetX : V(X) ∩ V(Q₀) = {p} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hp.right_mem, hQ₀.left_mem⟩)
    rintro w ⟨hwX, hwQ⟩
    by_cases he : w ∈ ({p,q} : Set V)
    · exact he.resolve_right (fun e => disjoint_left.mp hXZ (e ▸ hwX) hq.left_mem)
    · exact (disjoint_left.mp hQ₀f ⟨hwQ, he⟩ (hOrd (hp.le.vertexSet_mono hwX))).elim
  have hMeetZ : V(Q₀) ∩ V(Z) = {q} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hQ₀.right_mem, hq.left_mem⟩)
    rintro w ⟨hwQ, hwZ⟩
    by_cases he : w ∈ ({p,q} : Set V)
    · exact he.resolve_left (fun e => disjoint_left.mp hXZ hp.right_mem (e ▸ hwZ))
    · exact (disjoint_left.mp hQ₀f ⟨hwQ, he⟩ (hOrd (hq.le.vertexSet_mono hwZ))).elim
  let A := subgraphUnion H X Q₀
  let J := subgraphUnion H A Z
  have hA : IsGraphPathWithEnds H A (L.left i) q := (hp.mono hI).subgraphUnion hQ₀ hMeetX
  have hJ : IsGraphPathWithEnds H J (L.left i) (L.right i) := hA.subgraphUnion (hq.mono hI)
    (subset_antisymm (fun _ hw => (show _ ∈ V(X) ∨ _ ∈ V(Q₀) from hw.1).elim
      (fun h => (disjoint_left.mp hXZ h hw.2).elim) (fun h => hMeetZ ▸ ⟨h, hw.2⟩))
      (singleton_subset_iff.mpr ⟨hA.right_mem, hq.left_mem⟩))
  have hYd : Disjoint (V(Y) \ {p,q}) V(J) := by
    refine disjoint_left.mpr fun w hw hwJ => ?_
    rcases hwJ with (h | h) | h
    · exact hw.2 (Or.inl (show w ∈ ({p} : Set V) from hXY ▸ ⟨h, hw.1⟩))
    · exact disjoint_left.mp hQ₀f ⟨h, hw.2⟩ (hOrd (hm.le.vertexSet_mono hw.1))
    · exact hw.2 (Or.inr (show w ∈ ({q} : Set V) from hYZ ▸ ⟨hw.1, h⟩))
  obtain ⟨B, hBp, _, hBavoid⟩ := exists_path_in_path_interior hm hx hy
  have avoid {R : Graph V E} {w : V} (hw : w ∈ V(Y) \ {p,q})
      (hR : V(R) ∩ V(L.path i) ⊆ {w}) (hRQ : Disjoint V(R) V(Q₀)) :
      Disjoint V(R) V(J) := by
    refine disjoint_left.mpr fun v hv hvJ => ?_
    rcases hvJ with (h | h) | h
    · have he := hR ⟨hv, hp.le.vertexSet_mono h⟩
      exact disjoint_left.mp hYd hw (Or.inl (Or.inl (he ▸ h)))
    · exact disjoint_left.mp hRQ hv h
    · have he := hR ⟨hv, hq.le.vertexSet_mono h⟩
      exact disjoint_left.mp hYd hw (Or.inr (he ▸ h))
  obtain ⟨D, hD, hDs⟩ := Society.exists_path_subset_union_of_paths hQ₁ (hBp.mono hI)
  obtain ⟨K, hK, hKs⟩ := Society.exists_path_subset_union_of_paths hD hQ₂
  refine ⟨J, K, hJ, hK, ?_, rfl, hKs.trans
    (union_subset ((hDs.trans (union_subset_union subset_rfl hBavoid)).trans subset_union_left)
      subset_union_right)⟩
  exact ((((avoid hx hQ₁f hQ₁d).union_left (hYd.mono_left hBavoid)).mono_left hDs).union_left
    (avoid hy hQ₂f hQ₂d)).symm.mono_right hKs

theorem Leap.outer_cross_to_second_feet_clockwise (L : Leap S 4) {a : V}
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) :
    S.Ω.IsClockwiseSeq [L.right 2,L.right 1,a,L.left 1,L.left 2,L.left 3,
      L.left 4,L.right 0,L.right 4,L.right 3] := by
  let W := [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3]
  have h : S.Ω.IsClockwiseSeq ([L.left 1] ++ W ++ [L.right 2,L.right 1]) :=
    clockwise_map_of_increasing L.clockwise (I := [1,2,3,4,5,6,7,8,9]) (by decide)
  have h' : S.Ω.IsClockwiseSeq ([L.right 2,L.right 1,L.left 1] ++ W) := by
    have h'' : S.Ω.IsClockwiseSeq (([L.left 1] ++ W) ++ [L.right 2,L.right 1]) := h
    exact h''.append_comm
  exact clockwise_insert_between S.Ω (L := [L.right 2]) (M := W) h' ha

theorem Leap.outer_tunnel_clockwise (L : Leap S 4) {a b : V}
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : b ∈ S.Ω.interval (L.left 1) (L.left 2) ∪
      S.Ω.interval (L.right 2) (L.right 1)) :
    S.Ω.IsClockwiseSeq [L.right 2,L.right 1,a,L.left 1,b,L.left 2,
      L.left 3,L.left 4,L.right 0,L.right 4,L.right 3] ∨
    S.Ω.IsClockwiseSeq [L.right 2,b,L.right 1,a,L.left 1,L.left 2,
      L.left 3,L.left 4,L.right 0,L.right 4,L.right 3] := by
  have ha' := L.outer_cross_to_second_feet_clockwise ha
  rcases hb with hb | hb
  · exact Or.inl (clockwise_insert_between S.Ω (L := [L.right 2,L.right 1,a])
      (M := [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3]) ha' hb)
  · exact Or.inr (clockwise_insert_in_gap S.Ω ha' hb)

/-- A crossing bump disjoint from the three retained ordinary bumps
forms a length-three leap when its left foot is in their exterior arc
and its right foot is the original right crossing foot. -/
theorem Leap.restrict_outer_bump_with_crossing (L : Leap S 4)
    {C : Graph V E} {z : V} (hC : IsBump S C z (L.right 0))
    (hz : z ∈ S.Ω.interval (L.right 2) (L.left 2))
    (hC₂ : Disjoint V(C) V(L.path 2)) (hC₃ : Disjoint V(C) V(L.path 3))
    (hC₄ : Disjoint V(C) V(L.path 4)) :
    ∃ M : Leap S 3, M.path 0 = C ∧
      M.path 1 = L.path 2 ∧ M.path 2 = L.path 3 ∧ M.path 3 = L.path 4 ∧
      M.left 1 = L.left 2 ∧ M.right 1 = L.right 2 ∧
      S.Ω.intervalList (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1 =
        S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 := by
  let t : Fin 8 → V := ![z,L.left 2,L.left 3,L.left 4,L.right 0,
    L.right 4,L.right 3,L.right 2]
  let P : Fin 4 → Graph V E := ![C,L.path 2,L.path 3,L.path 4]
  have h : S.Ω.IsClockwiseSeq [L.left 2,L.left 3,L.left 4,L.right 0,
      L.right 4,L.right 3,L.right 2] :=
    clockwise_map_of_increasing L.clockwise (I := [2,3,4,5,6,7,8]) (by decide)
  have h' : S.Ω.IsClockwiseSeq ([L.right 2,L.left 2] ++
      [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3]) := h.append_comm (L₂ := [L.right 2])
  have hord : S.Ω.IsClockwiseSeq (List.ofFn t) := by
    change S.Ω.IsClockwiseSeq ([z,L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3] ++ [L.right 2])
    exact (clockwise_insert_in_gap S.Ω h' hz).append_comm (L₁ := [L.right 2])
  let M : Leap S 3 :=
    { feet := t
      path := P
      clockwise := hord
      bump := by
        intro i
        fin_cases i
        · exact hC
        · exact L.bump 2
        · exact L.bump 3
        · exact L.bump 4
      disjoint := by
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim
          | exact hC₂ | exact hC₂.symm
          | exact hC₃ | exact hC₃.symm
          | exact hC₄ | exact hC₄.symm
          | exact L.disjoint (by decide) }
  exact ⟨M,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The replacement outside bump retains its feet, and an exterior
foot of the released path can be used as a new crossing foot. -/
theorem Leap.replace_outer_bump_and_crossing (L : Leap S 4) {C J : Graph V E} {a b : V}
    (hC : IsBump S C a (L.right 0)) (hJ : IsBump S J (L.left 1) (L.right 1))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : L.MiddleContact 1 (Fin.last 4) b)
    (hCJ : Disjoint V(C) V(J))
    (hC₂ : Disjoint V(C) V(L.path 2)) (hC₃ : Disjoint V(C) V(L.path 3))
    (hC₄ : Disjoint V(C) V(L.path 4))
    (hJ₂ : Disjoint V(J) V(L.path 2)) (hJ₃ : Disjoint V(J) V(L.path 3))
    (hJ₄ : Disjoint V(J) V(L.path 4)) :
    ∃ M : Leap S 4, M.path 0 = C ∧ M.path 1 = J ∧ M.path 2 = L.path 2 ∧
      M.path 3 = L.path 3 ∧ M.path 4 = L.path 4 ∧ M.MiddleContact 1 (Fin.last 4) b := by
  let W := [L.left 1,L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2]
  let t : Fin 10 → V := ![a,L.left 1,L.left 2,L.left 3,L.left 4,L.right 0,
    L.right 4,L.right 3,L.right 2,L.right 1]
  let P : Fin 5 → Graph V E := ![C,J,L.path 2,L.path 3,L.path 4]
  have hord : S.Ω.IsClockwiseSeq (W ++ [L.right 1]) :=
    clockwise_map_of_increasing L.clockwise (I := [1,2,3,4,5,6,7,8,9]) (by decide)
  have hrot : S.Ω.IsClockwiseSeq (L.right 1 :: W) := hord.append_comm
  have hnew : S.Ω.IsClockwiseSeq (List.ofFn t) := by
    change S.Ω.IsClockwiseSeq ((a :: W) ++ [L.right 1])
    exact (clockwise_insert_in_gap S.Ω hrot ha).append_comm (L₁ := [L.right 1])
  let M : Leap S 4 :=
    { feet := t
      path := P
      clockwise := hnew
      bump := by
        intro i
        fin_cases i
        · exact hC
        · exact hJ
        · exact L.bump 2
        · exact L.bump 3
        · exact L.bump 4
      disjoint := by
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim | exact hCJ | exact hCJ.symm
          | exact hC₂ | exact hC₂.symm | exact hC₃ | exact hC₃.symm | exact hC₄ | exact hC₄.symm
          | exact hJ₂ | exact hJ₂.symm | exact hJ₃ | exact hJ₃.symm | exact hJ₄ | exact hJ₄.symm
          | exact L.disjoint (by decide) }
  refine ⟨M,rfl,rfl,rfl,rfl,rfl,?_⟩
  rcases hb with hb | ⟨i,hi,hik,hb⟩
  · exact Or.inl hb
  · refine Or.inr ⟨i,hi,hik,?_⟩
    fin_cases i <;> first
      | exact hb
      | exact ((by decide : ¬ (1 : Fin 5) < 0) hi).elim
      | exact ((by decide : ¬ (1 : Fin 5) < 1) hi).elim

/-- A foot in either interval between the first two bumps is in the
middle part of a length-four leap. -/
theorem Leap.middle_contact_of_second_strip_foot (L : Leap S 4) {b : V}
    (hb : b ∈ S.Ω.interval (L.left 1) (L.left 2) ∪ S.Ω.interval (L.right 2) (L.right 1)) :
    L.MiddleContact 1 (Fin.last 4) b := by
  let W := [L.left 1,L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2]
  have hord : S.Ω.IsClockwiseSeq (W ++ [L.right 1]) :=
    clockwise_map_of_increasing L.clockwise (I := [1,2,3,4,5,6,7,8,9]) (by decide)
  apply Or.inl
  rcases hb with hb | hb
  · exact Or.inl (S.Ω.interval_subset_interval_left
      (S.Ω.mem_interval_of_lt hord (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp [W])) hb)
  · exact Or.inr (S.Ω.interval_subset_interval_right
      (S.Ω.mem_interval_of_lt hord (i₁ := 5) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp [W])) hb)

end Paper2.ExtKNTW18Leaps
