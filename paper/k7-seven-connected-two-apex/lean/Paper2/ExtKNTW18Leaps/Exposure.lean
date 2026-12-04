module

public import Paper2.ExtKNTW18Leaps.Jump
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section3a

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem disjoint_of_inter_eq_singleton {X Y Z : Set V} {p : V}
    (hmeet : X ∩ Y = {p}) (hZ : Z ⊆ X) (hp : p ∉ Z) : Disjoint Z Y :=
  Set.disjoint_left.mpr fun z hz hy =>
    hp ((show z ∈ ({p} : Set V) from hmeet ▸ ⟨hZ hz, hy⟩) ▸ hz)

private theorem isBump_of_graphPath {P : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds S.G P a b) (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (hne : a ≠ b) (hclean : V(P) ∩ S.Ω.bar ⊆ {a, b}) : IsBump S P a b :=
  ⟨⟨hP, hne, ha, hb⟩, hclean⟩

/-- The ordered left and right stubs of the crossing bump can be
extended through distinct middle bumps to give a separated doublecross.
The unused half of the left contact's bump is the separating path. -/
theorem separated_doublecross_of_distinct_middle_contacts
    {t : Fin 12 → V} {P : Fin 6 → Graph V E}
    (hclock : S.Ω.IsClockwiseSeq (List.ofFn t))
    (hP : ∀ k, ExtLinkages.IsCleanBoundaryPath S (P k)
      (t (![0, 1, 2, 3, 4, 5] k)) (t (![6, 11, 10, 9, 8, 7] k)))
    (hdis : Pairwise fun k l => Disjoint V(P k) V(P l))
    {i j : Fin 6} (hi : 1 < i) (hi' : i < 5) (hj : 1 < j) (hj' : j < 5) (hij : i ≠ j)
    {X Y R L : Graph V E} {x x' y y' : V}
    (hX : IsGraphPathWithEnds (P 0) X (t 0) x)
    (hY : IsGraphPathWithEnds (P 0) Y (t 6) x') (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hL : IsGraphPathWithEnds S.G L x' y')
    (hRL : Disjoint V(R) V(L))
    (hR0 : V(R) ∩ V(P 0) = {x}) (hL0 : V(L) ∩ V(P 0) = {x'})
    (hRi : V(R) ∩ V(P i) = {y}) (hLj : V(L) ∩ V(P j) = {y'})
    (hRd : ∀ k, k ≠ 0 → k ≠ i → Disjoint V(R) V(P k))
    (hLd : ∀ k, k ≠ 0 → k ≠ j → Disjoint V(L) V(P k))
    (hRy : y ∉ S.Ω.bar) (hLy : y' ∉ S.Ω.bar)
    (hRbar : V(R) ∩ S.Ω.bar ⊆ {x, y}) (hLbar : V(L) ∩ S.Ω.bar ⊆ {x', y'}) :
    HasSeparatedDoublecross S := by
  classical
  let u : Fin 6 → Fin 12 := ![0, 1, 2, 3, 4, 5]
  let v : Fin 6 → Fin 12 := ![6, 11, 10, 9, 8, 7]
  have hu (k : Fin 6) : (u k).val = k.val := by fin_cases k <;> rfl
  have hv (k : Fin 6) (hk : 0 < k) : (v k).val = 12 - k.val := by
    fin_cases k <;> first | exact (lt_irrefl _ hk).elim | rfl
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have hb (k : Fin 6) : IsBump S (P k) (t (u k)) (t (v k)) := ⟨(hP k).1, (hP k).2.subset⟩
  have hyn : y ∈ V(P i) := (show y ∈ V(R) ∩ V(P i) from hRi.symm ▸ mem_singleton y).2
  have hyn' : y' ∈ V(P j) := (show y' ∈ V(L) ∩ V(P j) from hLj.symm ▸ mem_singleton y').2
  have hbar (a : Fin 12) : t a ∈ S.Ω.bar :=
    hclock.2.1 _ (List.mem_ofFn.mpr ⟨a, rfl⟩)
  have hinj := List.nodup_ofFn.mp hclock.1
  obtain ⟨I, J, hI, hJ, hIy, hJy, _, hIJ, _⟩ := (hb i).1.1.exists_split_at hyn
  obtain ⟨K, M, hK, _, hKy, hMy, _, hKM, _⟩ := (hb j).1.1.exists_split_at hyn'
  have hbarX : V(X) ∩ S.Ω.bar ⊆ {t 0} := by
    intro z hz
    rcases (hb 0).2 ⟨hX.le.vertexSet_mono hz.1, hz.2⟩ with hz0 | hz6
    · exact hz0
    · exact (Set.disjoint_left.mp hXY hz.1 (hz6.symm ▸ hY.left_mem)).elim
  have hbarY : V(Y) ∩ S.Ω.bar ⊆ {t 6} := by
    intro z hz
    rcases (hb 0).2 ⟨hY.le.vertexSet_mono hz.1, hz.2⟩ with hz0 | hz6
    · exact (Set.disjoint_left.mp hXY (hz0.symm ▸ hX.left_mem) hz.1).elim
    · exact hz6
  have hbarJ : V(J) ∩ S.Ω.bar ⊆ {t (v i)} := by
    intro z hz
    rcases (hb i).2 ⟨hJ.vertexSet_mono hz.1, hz.2⟩ with hu' | hv'
    · have he := (show z ∈ ({y} : Set V) from hIJ ▸ ⟨hu'.symm ▸ hIy.left_mem, hz.1⟩)
      exact (hRy (he ▸ hz.2)).elim
    · exact hv'
  have hbarK : V(K) ∩ S.Ω.bar ⊆ {t (u j)} := by
    intro z hz
    rcases (hb j).2 ⟨hK.vertexSet_mono hz.1, hz.2⟩ with hu' | hv'
    · exact hu'
    · have he := (show z ∈ ({y'} : Set V) from hKM ▸ ⟨hz.1, hv'.symm ▸ hMy.right_mem⟩)
      exact (hLy (he ▸ hz.2)).elim
  have hRbar' : V(R) ∩ S.Ω.bar ⊆ {t 0} := by
    intro z hz
    rcases hRbar hz with hx' | hy'
    · exact hbarX ⟨hx'.symm ▸ hX.right_mem, hz.2⟩
    · exact (hRy (hy' ▸ hz.2)).elim
  have hLbar' : V(L) ∩ S.Ω.bar ⊆ {t 6} := by
    intro z hz
    rcases hLbar hz with hx' | hy'
    · exact hbarY ⟨hx'.symm ▸ hY.right_mem, hz.2⟩
    · exact (hLy (hy' ▸ hz.2)).elim
  have clip {A B C : Graph V E} {p : V} (hAB : V(A) ∩ V(B) = {p})
      (hCB : C ≤ B) (hpA : p ∈ V(A)) (hpC : p ∈ V(C)) : V(C) ∩ V(A) = {p} :=
    subset_antisymm (fun _ hz => hAB ▸ ⟨hz.2, hCB.vertexSet_mono hz.1⟩)
      (singleton_subset_iff.mpr ⟨hpC, hpA⟩)
  have hXR := (hX.mono (hb 0).1.1.le).subgraphUnion hR
    (clip hR0 hX.le hR.left_mem hX.right_mem)
  have hYL := (hY.mono (hb 0).1.1.le).subgraphUnion hL
    (clip hL0 hY.le hL.left_mem hY.right_mem)
  let A := subgraphUnion S.G (subgraphUnion S.G X R) J
  let B := subgraphUnion S.G (subgraphUnion S.G Y L) K
  have hApath : IsGraphPathWithEnds S.G A (t 0) (t (v i)) := by
    apply hXR.subgraphUnion (hJy.mono (hb i).1.1.le)
    rw [vertexSet_subgraphUnion, union_inter_distrib_right,
      ((hdis hi0.symm).mono hX.le.vertexSet_mono hJ.vertexSet_mono).inter_eq, empty_union]
    exact inter_comm _ _ |>.trans (clip hRi hJ hR.right_mem hJy.left_mem)
  have hBpath : IsGraphPathWithEnds S.G B (t 6) (t (u j)) := by
    apply hYL.subgraphUnion (hKy.symm.mono (hb j).1.1.le)
    rw [vertexSet_subgraphUnion, union_inter_distrib_right,
      ((hdis hj0.symm).mono hY.le.vertexSet_mono hK.vertexSet_mono).inter_eq, empty_union]
    exact inter_comm _ _ |>.trans (clip hLj hK hL.right_mem hKy.right_mem)
  have hAset : V(A) = V(X) ∪ V(R) ∪ V(J) := rfl
  have hBset : V(B) = V(Y) ∪ V(L) ∪ V(K) := rfl
  have hAbump : IsBump S A (t (v i)) (t 0) := by
    apply isBump_of_graphPath hApath.symm (hbar _) (hbar _) (hinj.ne (by
      have := hv i (by omega); omega))
    rw [hAset, union_inter_distrib_right, union_inter_distrib_right]
    exact union_subset (union_subset (fun _ h => Or.inr (hbarX h)) (fun _ h => Or.inr (hRbar' h)))
      (fun _ h => Or.inl (hbarJ h))
  have hBbump : IsBump S B (t (u j)) (t 6) := by
    apply isBump_of_graphPath hBpath.symm (hbar _) (hbar _) (hinj.ne (by
      have := hu j; omega))
    rw [hBset, union_inter_distrib_right, union_inter_distrib_right]
    exact union_subset (union_subset (fun _ h => Or.inr (hbarY h)) (fun _ h => Or.inr (hLbar' h)))
      (fun _ h => Or.inl (hbarK h))
  have hAB : Disjoint V(A) V(B) := by
    have hXL : Disjoint V(X) V(L) :=
      disjoint_of_inter_eq_singleton (inter_comm _ _ |>.trans hL0) hX.le.vertexSet_mono
        (fun hz => Set.disjoint_left.mp hXY hz hY.right_mem)
    have hYR : Disjoint V(Y) V(R) :=
      disjoint_of_inter_eq_singleton (inter_comm _ _ |>.trans hR0) hY.le.vertexSet_mono
        (fun hz => Set.disjoint_left.mp hXY hX.right_mem hz)
    rw [hAset, hBset]
    apply Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact (hXY.union_left hYR.symm).union_left ((hdis hi0).mono hJ.vertexSet_mono hY.le.vertexSet_mono)
    · exact (hXL.union_left hRL).union_left ((hLd i hi0 hij).mono_right hJ.vertexSet_mono).symm
    · exact (((hdis hj0.symm).mono hX.le.vertexSet_mono hK.vertexSet_mono).union_left
        ((hRd j hj0 hij.symm).mono_right hK.vertexSet_mono)).union_left
        ((hdis hij).mono hJ.vertexSet_mono hK.vertexSet_mono)
  have hAext (k : Fin 6) (hk0 : k ≠ 0) (hki : k ≠ i) : Disjoint V(A) V(P k) := by
    rw [hAset, disjoint_union_left, disjoint_union_left]
    exact ⟨⟨(hdis hk0.symm).mono_left hX.le.vertexSet_mono, hRd k hk0 hki⟩,
      (hdis hki.symm).mono_left hJ.vertexSet_mono⟩
  have hBext (k : Fin 6) (hk0 : k ≠ 0) (hkj : k ≠ j) : Disjoint V(B) V(P k) := by
    rw [hBset, disjoint_union_left, disjoint_union_left]
    exact ⟨⟨(hdis hk0.symm).mono_left hY.le.vertexSet_mono, hLd k hk0 hkj⟩,
      (hdis hkj.symm).mono_left hK.vertexSet_mono⟩
  have hI_B : Disjoint V(I) V(B) := by
    rw [hBset, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨(hdis hi0).mono hI.vertexSet_mono hY.le.vertexSet_mono,
      ((hLd i hi0 hij).mono_right hI.vertexSet_mono).symm⟩,
      (hdis hij).mono hI.vertexSet_mono hK.vertexSet_mono⟩
  have hI_A : Disjoint (V(I) \ {t (u i), y}) V(A) := by
    rw [hAset, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨(hdis hi0).mono (sdiff_subset.trans hI.vertexSet_mono) hX.le.vertexSet_mono,
      Set.disjoint_left.mpr fun z hz hzr => hz.2 (Or.inr
        (show z ∈ ({y} : Set V) from hRi ▸ ⟨hzr, hI.vertexSet_mono hz.1⟩))⟩,
      Set.disjoint_left.mpr fun z hz hzj => hz.2 (Or.inr
        (show z ∈ ({y} : Set V) from hIJ ▸ ⟨hz.1, hzj⟩))⟩
  have hc : S.Ω.IsClockwiseSeq [t (u j), t 5, t 6, t 7, t (v i), t 11, t 0, t 1] := by
    have hinc : S.Ω.IsClockwiseSeq [t 0, t 1, t (u j), t 5, t 6, t 7, t (v i), t 11] := by
      have := hv i (by omega)
      have := hu j
      exact clockwise_map_of_increasing hclock
        (I := [0, 1, u j, 5, 6, 7, v i, 11])
        (List.isChain_iff_pairwise.mp (by simp only [List.isChain_cons_cons,
          List.isChain_singleton, and_true]; omega))
    exact CyclicPerm.IsClockwiseSeq.append_comm (L₁ := [t 0, t 1]) hinc
  have h_int : t (u i) ∈ S.Ω.interval (t 1) (t 5) := by
    have hhor : S.Ω.IsClockwise3 (t 1) (t (u i)) (t 5) := by
      have := hu i
      exact clockwise_map_of_increasing hclock (I := [1, u i, 5])
        (List.isChain_iff_pairwise.mp (by simp only [List.isChain_cons_cons,
          List.isChain_singleton, and_true]; omega))
    exact ⟨⟨hbar _, by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hinj.ne (by have := hu i; omega), hinj.ne (by have := hu i; omega)⟩⟩, hhor⟩
  refine ⟨S.Ω, ![t (u j), t 5, t (v i), t 11], ![t 6, t 7, t 0, t 1],
    ![B, P 5, A, P 1], I, t (u i), y, Or.inl rfl, hc, ?_, ?_,
    hIy.mono (hb i).1.1.le, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hBbump
    · exact hb 5
    · exact hAbump
    · exact ⟨Society.IsOmegaPathWithEnds.symm S (hb 1).1,
        (hb 1).2.trans (pair_comm _ _).subset⟩
  · have hA1 := hAext 1 (by decide) (by omega)
    have hA5 := hAext 5 (by decide) (by omega)
    have hB1 := hBext 1 (by decide) (by omega)
    have hB5 := hBext 5 (by decide) (by omega)
    have h51 := hdis (show (5 : Fin 6) ≠ 1 by decide)
    intro k l hkl
    fin_cases k <;> fin_cases l
    all_goals first
      | exact (hkl rfl).elim
      | exact hAB
      | exact hAB.symm
      | exact hA1
      | exact hA1.symm
      | exact hA5
      | exact hA5.symm
      | exact hB1
      | exact hB1.symm
      | exact hB5
      | exact hB5.symm
      | exact h51
      | exact h51.symm
  · refine ⟨Or.inr (Or.inr h_int), ?_⟩
    change t (u i) ∉ ({t 5, t 6, t 1} : Set V)
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    have := hu i
    exact ⟨hinj.ne (by omega), hinj.ne (by omega), hinj.ne (by omega)⟩
  · refine ⟨Or.inl (show y ∈ V(A) by rw [hAset]; exact Or.inl (Or.inr hR.right_mem)), ?_⟩
    change y ∉ ({t 7, t 0, t 11} : Set V)
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun he => hRy (he.symm ▸ hbar 7), fun he => hRy (he.symm ▸ hbar 0),
      fun he => hRy (he.symm ▸ hbar 11)⟩
  · rw [disjoint_iUnion_right]
    intro k
    fin_cases k
    · exact hI_B.mono_left sdiff_subset
    · exact (hdis (show i ≠ 5 by omega)).mono_left (sdiff_subset.trans hI.vertexSet_mono)
    · exact hI_A
    · exact (hdis (show i ≠ 1 by omega)).mono_left (sdiff_subset.trans hI.vertexSet_mono)

private theorem stub_to_boundary {P : Graph V E} {a b x : V}
    (hP : IsBump S P a b) (hx : x ∈ V(P)) :
    ∃ T z, z ∈ ({a, b} : Set V) ∧ IsGraphPathWithEnds P T x z ∧
      V(T) ∩ S.Ω.bar ⊆ {z} := by
  obtain ⟨L, R, hL, hR, hLa, hRb, _, hLR, _⟩ := hP.1.1.exists_split_at hx
  by_cases hxb : x = b
  · refine ⟨R, b, Or.inr rfl, hRb, fun z hz => ?_⟩
    rcases hP.2 ⟨hR.vertexSet_mono hz.1, hz.2⟩ with he | he
    · have hm : z ∈ ({x} : Set V) := hLR ▸ ⟨he.symm ▸ hLa.left_mem, hz.1⟩
      exact hxb ▸ hm
    · exact he
  · refine ⟨L, a, Or.inl rfl, hLa.symm, fun z hz => ?_⟩
    rcases hP.2 ⟨hL.vertexSet_mono hz.1, hz.2⟩ with he | he
    · exact he
    · have hm : z ∈ ({x} : Set V) := hLR ▸ ⟨hz.1, he.symm ▸ hRb.right_mem⟩
      exact (hxb (hm.symm.trans he)).elim

/-- A path from the two extreme ordinary bumps that avoids the
crossing bump and all the middle bumps gives a forbidden jump.
The contacts may be at boundary feet or in the interiors of the bumps. -/
theorem obstruction_of_bridge_between_extremes
    {t : Fin 12 → V} {P : Fin 6 → Graph V E} {R : Graph V E} {x y : V}
    (hc : S.Ω.IsClockwiseSeq (List.ofFn t))
    (hp : ∀ k, ExtLinkages.IsCleanBoundaryPath S (P k)
      (t (![0, 1, 2, 3, 4, 5] k)) (t (![6, 11, 10, 9, 8, 7] k)))
    (hdis : Pairwise fun k l => Disjoint V(P k) V(P l))
    (hr : IsGraphPathWithEnds S.G R x y)
    (hx : V(R) ∩ V(P 1) = {x}) (hy : V(R) ∩ V(P 5) = {y})
    (hR : ∀ k, k ≠ (1 : Fin 6) → k ≠ 5 → Disjoint V(R) V(P k))
    (hRbar : V(R) ∩ S.Ω.bar ⊆ {x, y}) :
    HasSocietyObstruction S := by
  let u : Fin 6 → Fin 12 := ![0, 1, 2, 3, 4, 5]
  let v : Fin 6 → Fin 12 := ![6, 11, 10, 9, 8, 7]
  have hB (k : Fin 6) : IsBump S (P k) (t (u k)) (t (v k)) := ⟨(hp k).1, (hp k).2.subset⟩
  have hmem (k : Fin 12) : t k ∈ S.Ω.bar := hc.2.1 _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  obtain ⟨X, a, ha, hXa, hXbar⟩ := stub_to_boundary (hB 1)
    (show x ∈ V(R) ∩ V(P 1) from hx.symm ▸ mem_singleton x).2
  obtain ⟨Y, b, hb, hYb, hYbar⟩ := stub_to_boundary (hB 5)
    (show y ∈ V(R) ∩ V(P 5) from hy.symm ▸ mem_singleton y).2
  have hxR : V(X) ∩ V(R) = {x} := subset_antisymm
    (fun _ hz => hx ▸ ⟨hz.2, hXa.le.vertexSet_mono hz.1⟩)
    (singleton_subset_iff.mpr ⟨hXa.left_mem, hr.left_mem⟩)
  have hyR : V(R) ∩ V(Y) = {y} := subset_antisymm
    (fun _ hz => hy ▸ ⟨hz.1, hYb.le.vertexSet_mono hz.2⟩)
    (singleton_subset_iff.mpr ⟨hr.right_mem, hYb.left_mem⟩)
  have hXY := (hdis (show (1 : Fin 6) ≠ 5 by decide)).mono
    hXa.le.vertexSet_mono hYb.le.vertexSet_mono
  let Q := subgraphUnion S.G (subgraphUnion S.G X R) Y
  have hQ : IsGraphPathWithEnds S.G Q a b := by
    apply ((hXa.symm.mono (hB 1).1.1.le).subgraphUnion hr hxR).subgraphUnion
      (hYb.mono (hB 5).1.1.le)
    rw [vertexSet_subgraphUnion, union_inter_distrib_right, hXY.inter_eq, empty_union, hyR]
  have hQa : a ∈ S.Ω.bar := by
    rcases ha with he | he
    · exact he.symm ▸ hmem 1
    · exact he.symm ▸ hmem 11
  have hQb : b ∈ S.Ω.bar := by
    rcases hb with he | he
    · exact he.symm ▸ hmem 5
    · exact he.symm ▸ hmem 7
  have hRclean : V(R) ∩ S.Ω.bar ⊆ {a, b} := by
    intro z hz
    rcases hRbar hz with hx' | hy'
    · exact Or.inl (hXbar ⟨hx'.symm ▸ hXa.left_mem, hz.2⟩)
    · exact Or.inr (hYbar ⟨hy'.symm ▸ hYb.left_mem, hz.2⟩)
  have hQbump : IsBump S Q a b := by
    apply isBump_of_graphPath hQ hQa hQb
      (fun he => Set.disjoint_left.mp hXY hXa.right_mem (he.symm ▸ hYb.right_mem))
    dsimp only [Q]
    rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, union_inter_distrib_right,
      union_inter_distrib_right]
    exact union_subset (union_subset (fun _ h => Or.inl (hXbar h)) hRclean)
      (fun _ h => Or.inr (hYbar h))
  have hQd (k : Fin 6) (hk1 : k ≠ 1) (hk5 : k ≠ 5) : Disjoint V(Q) V(P k) := by
    change Disjoint (V(X) ∪ V(R) ∪ V(Y)) _
    exact (((hdis hk1.symm).mono_left hXa.le.vertexSet_mono).union_left (hR k hk1 hk5)).union_left
      ((hdis hk5.symm).mono_left hYb.le.vertexSet_mono)
  have hhit (k : Fin 6) (hk : ¬ Disjoint V(Q) V(P k)) : a ∈ V(P k) ∨ b ∈ V(P k) := by
    by_cases h1 : k = 1
    · subst k
      exact Or.inl (hXa.le.vertexSet_mono hXa.right_mem)
    by_cases h5 : k = 5
    · subst k
      exact Or.inr (hYb.le.vertexSet_mono hYb.right_mem)
    exact (hk (hQd k h1 h5)).elim
  have cc {p q r : Fin 12} (hpq : p < q) (hqr : q < r) :
      S.Ω.IsClockwise3 (t p) (t q) (t r) :=
    clockwise_map_of_increasing hc (I := [p, q, r]) (by simp [hpq, hqr, hpq.trans hqr])
  have hinj := List.nodup_ofFn.mp hc.1
  have interval_of_clockwise {p q r : Fin 12} (hne₁ : q ≠ p) (hne₂ : q ≠ r)
      (h : S.Ω.IsClockwise3 (t p) (t q) (t r)) : t q ∈ S.Ω.interval (t p) (t r) :=
    ⟨⟨hmem _, fun he => he.elim (hinj.ne hne₁) (hinj.ne hne₂)⟩, h⟩
  have hai : a ∈ S.Ω.interval (t 10) (t 2) := by
    rcases ha with he | he
    · have h := cc (p := 1) (q := 2) (r := 10) (by decide) (by decide)
      exact he.symm ▸ interval_of_clockwise (by decide) (by decide)
        (S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate h))
    · have h := cc (p := 2) (q := 10) (r := 11) (by decide) (by decide)
      exact he.symm ▸ interval_of_clockwise (by decide) (by decide) (S.Ω.isClockwise3_rotate h)
  have hbi : b ∈ S.Ω.interval (t 2) (t 10) := by
    rcases hb with he | he
    · exact he.symm ▸ interval_of_clockwise (by decide) (by decide)
        (cc (p := 2) (q := 5) (r := 10) (by decide) (by decide))
    · exact he.symm ▸ interval_of_clockwise (by decide) (by decide)
        (cc (p := 2) (q := 7) (r := 10) (by decide) (by decide))
  exact obstruction_of_coterminal_jump hc hp hdis hQbump (hQd 0 (by decide) (by decide))
    hhit (i := 2) (by decide) (hQd 2 (by decide) (by decide))
    (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hbi, hai⟩))

end Paper2.ExtKNTW18Leaps
