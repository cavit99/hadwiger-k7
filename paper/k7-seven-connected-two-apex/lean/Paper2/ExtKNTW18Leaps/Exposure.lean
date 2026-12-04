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
    (hP : IsBump S P a b) (hx : x ∈ V(P)) (hxb : x ≠ b) :
    ∃ T, IsGraphPathWithEnds P T x a ∧ V(T) ∩ S.Ω.bar ⊆ {a} := by
  obtain ⟨L, R, hL, _, hLa, hRb, _, hLR, _⟩ := hP.1.1.exists_split_at hx
  refine ⟨L, hLa.symm, fun z hz => ?_⟩
  rcases hP.2 ⟨hL.vertexSet_mono hz.1, hz.2⟩ with he | he
  · exact he
  · have hm : z ∈ ({x} : Set V) := hLR ▸ ⟨hz.1, he.symm ▸ hRb.right_mem⟩
    exact (hxb (hm.symm.trans he)).elim

private theorem swap_bump {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨h.1.symm S, h.2.trans (pair_comm _ _).subset⟩

private theorem join_boundary_stubs
    {A B C D R : Graph V E} {a a' b b' x y : V}
    (hB : IsBump S B a a') (hD : IsBump S D b b')
    (hBA : Disjoint V(B) V(A)) (hBC : Disjoint V(B) V(C))
    (hDA : Disjoint V(D) V(A)) (hDC : Disjoint V(D) V(C))
    (hBD : Disjoint V(B) V(D))
    (hR : IsGraphPathWithEnds S.G R x y) (hx : x ∈ V(B)) (hy : y ∈ V(D))
    (hxa' : x ≠ a') (hyb' : y ≠ b')
    (hRA : Disjoint V(R) V(A)) (hRC : Disjoint V(R) V(C))
    (hRbar : V(R) ∩ S.Ω.bar ⊆ {x, y}) :
    ∃ Q, IsBump S Q a b ∧ Disjoint V(Q) V(A) ∧ Disjoint V(Q) V(C) := by
  obtain ⟨X, hX, hXbar⟩ := stub_to_boundary hB hx hxa'
  obtain ⟨Y, hY, hYbar⟩ := stub_to_boundary hD hy hyb'
  obtain ⟨M, hM, hMsub⟩ :=
    Society.exists_path_subset_union_of_paths (hX.symm.mono hB.1.1.le) hR
  obtain ⟨Q, hQ, hQsub⟩ :=
    Society.exists_path_subset_union_of_paths hM (hY.mono hD.1.1.le)
  have hsub := hQsub.trans (union_subset_union hMsub Subset.rfl)
  have hab : a ≠ b := fun e =>
    Set.disjoint_left.mp hBD hB.1.1.left_mem (e.symm ▸ hD.1.1.left_mem)
  refine ⟨Q, isBump_of_graphPath hQ hB.1.2.2.1 hD.1.2.2.1 hab ?_, ?_, ?_⟩
  · intro z hz
    rcases hsub hz.1 with (h | h) | h
    · exact Or.inl (hXbar ⟨h, hz.2⟩)
    · rcases hRbar ⟨h, hz.2⟩ with (rfl | rfl)
      · exact Or.inl (hXbar ⟨hX.left_mem, hz.2⟩)
      · exact Or.inr (hYbar ⟨hY.left_mem, hz.2⟩)
    · exact Or.inr (hYbar ⟨h, hz.2⟩)
  · exact ((hBA.mono_left hX.le.vertexSet_mono).union_left hRA |>.union_left
      (hDA.mono_left hY.le.vertexSet_mono)).mono_left hsub
  · exact ((hBC.mono_left hX.le.vertexSet_mono).union_left hRC |>.union_left
      (hDC.mono_left hY.le.vertexSet_mono)).mono_left hsub

private theorem gridlet_at_shared_foot
    {A B C D : Graph V E} {a b c d e f g : V}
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
      | exact (Set.disjoint_left.mp hAB hz.1 hz.2).elim
      | exact (Set.disjoint_left.mp hAC hz.1 hz.2).elim
      | exact (Set.disjoint_left.mp hAD hz.1 hz.2).elim
      | exact (Set.disjoint_left.mp hBC hz.1 hz.2).elim
      | exact (Set.disjoint_left.mp hCD hz.1 hz.2).elim
      | exact (Set.disjoint_left.mp hAB hz.2 hz.1).elim
      | exact (Set.disjoint_left.mp hAC hz.2 hz.1).elim
      | exact (Set.disjoint_left.mp hAD hz.2 hz.1).elim
      | exact (Set.disjoint_left.mp hBC hz.2 hz.1).elim
      | exact (Set.disjoint_left.mp hCD hz.2 hz.1).elim
      | exact ⟨hBD hz, hBD hz, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨hBD ⟨hz.2, hz.1⟩, hBD ⟨hz.2, hz.1⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Joining the outside and inside ordinary bumps past a retained middle
bump yields three crossed paths or a gridlet. If both contacts are feet on
the same side of the crossing bump, the gridlet has a shared foot. -/
theorem obstruction_of_bridge_past_middle_bump
    {A B C D R : Graph V E} {u₀ u₁ u₂ u₃ v₀ v₃ v₂ v₁ x y : V}
    (hc : S.Ω.IsClockwiseSeq [u₀, u₁, u₂, u₃, v₀, v₃, v₂, v₁])
    (hA : IsBump S A u₀ v₀) (hB : IsBump S B u₁ v₁)
    (hC : IsBump S C u₂ v₂) (hD : IsBump S D u₃ v₃)
    (hd : Pairwise fun i j : Fin 4 => Disjoint V((![A, B, C, D] : Fin 4 → Graph V E) i)
      V((![A, B, C, D] : Fin 4 → Graph V E) j))
    (hR : IsGraphPathWithEnds S.G R x y)
    (hx : V(R) ∩ V(B) = {x}) (hy : V(R) ∩ V(D) = {y})
    (hRA : Disjoint V(R) V(A)) (hRC : Disjoint V(R) V(C))
    (hRbar : V(R) ∩ S.Ω.bar ⊆ {x, y}) :
    HasSocietyObstruction S := by
  have hxB : x ∈ V(B) := (show x ∈ V(R) ∩ V(B) from hx.symm ▸ mem_singleton x).2
  have hyD : y ∈ V(D) := (show y ∈ V(R) ∩ V(D) from hy.symm ▸ mem_singleton y).2
  have hAB : Disjoint V(A) V(B) := hd (by decide : (0 : Fin 4) ≠ 1)
  have hAC : Disjoint V(A) V(C) := hd (by decide : (0 : Fin 4) ≠ 2)
  have hAD : Disjoint V(A) V(D) := hd (by decide : (0 : Fin 4) ≠ 3)
  have hBC : Disjoint V(B) V(C) := hd (by decide : (1 : Fin 4) ≠ 2)
  have hBD : Disjoint V(B) V(D) := hd (by decide : (1 : Fin 4) ≠ 3)
  have hCD : Disjoint V(C) V(D) := hd (by decide : (2 : Fin 4) ≠ 3)
  have cross {P Q T : Graph V E} {a b c d e f : V}
      (hP : IsBump S P a d) (hQ : IsBump S Q b e) (hT : IsBump S T c f)
      (hpq : Disjoint V(P) V(Q)) (hpt : Disjoint V(P) V(T)) (hqt : Disjoint V(Q) V(T))
      (h : S.Ω.IsClockwiseSeq [a,b,c,d,e,f]) : HasSocietyObstruction S := by
    refine Or.inr (Or.inl ⟨![a,b,c], ![d,e,f], ![P,Q,T], h, ?_, ?_⟩)
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim
        | exact hpq | exact hpt | exact hqt
        | exact hpq.symm | exact hpt.symm | exact hqt.symm
  classical
  by_cases hup : x ≠ v₁ ∧ y ≠ u₃
  · obtain ⟨Q, hQ, hQA, hQC⟩ := join_boundary_stubs hB (swap_bump hD)
      hAB.symm hBC hAD.symm hCD.symm hBD hR hxB hyD hup.1 hup.2 hRA hRC hRbar
    exact cross hA hQ hC hQA.symm hAC hQC (hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  by_cases hdown : x ≠ u₁ ∧ y ≠ v₃
  · obtain ⟨Q, hQ, hQA, hQC⟩ := join_boundary_stubs (swap_bump hB) hD
      hAB.symm hBC hAD.symm hCD.symm hBD hR hxB hyD hdown.1 hdown.2 hRA hRC hRbar
    have h := hc.sublist (M := [u₀,u₂,u₃,v₀,v₂,v₁]) (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact cross (swap_bump hA) (swap_bump hC) hQ hAC hQA.symm hQC.symm
      (h.append_comm (L₁ := [u₀,u₂,u₃]) (L₂ := [v₀,v₂,v₁]))
  simp only [not_and_or, not_not] at hup hdown
  rcases hup with hxv | hyu
  · have hyv : y = v₃ := hdown.resolve_left fun e => hB.1.2.1 (e.symm.trans hxv)
    subst x y
    have h := hc.sublist (M := [u₀,u₁,u₂,v₀,v₃,v₂,v₁]) (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact gridlet_at_shared_foot
      (h.append_comm (L₁ := [u₀,u₁,u₂]) (L₂ := [v₀,v₃,v₂,v₁])) (swap_bump hA)
      (swap_bump (isBump_of_graphPath hR hB.1.2.2.2 hD.1.2.2.2
        (fun e => Set.disjoint_left.mp hBD hxB (e.symm ▸ hyD)) hRbar))
      (swap_bump hC) (swap_bump hB) hRA.symm hAC hAB hRC hBC.symm hx.subset
  · have hxu : x = u₁ := hdown.resolve_right fun e => hD.1.2.1 (hyu.symm.trans e)
    subst x y
    exact gridlet_at_shared_foot (hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      hA (isBump_of_graphPath hR hB.1.2.2.1 hD.1.2.2.1
        (fun e => Set.disjoint_left.mp hBD hxB (e.symm ▸ hyD)) hRbar)
      hC hD hRA.symm hAC hAD hRC hCD hy.subset

/-- The final obstruction in KNTW Lemma 4.16. After the crossing bump
has been rerouted on one arc of the circuit, the other arc joins the ray
from the outside ordinary bump to the third spoke. The first forward path
then completes a bridge to the inside ordinary bump. -/
theorem Leap.obstruction_of_circuit_exit {k : ℕ} (L : Leap S k)
    {i j l : Fin (k + 1)} (hi : 0 < i) (hij : i < j) (hjl : j < l)
    {Ray Arc Spoke Q : Graph V E} {a c d z b : V}
    (hRay : IsGraphPathWithEnds S.G Ray a c)
    (hArc : IsGraphPathWithEnds S.G Arc c d)
    (hSpoke : IsGraphPathWithEnds S.G Spoke d z)
    (hQ : IsGraphPathWithEnds S.G Q z b)
    (ha : a ∈ V(L.path i)) (hb : b ∈ V(L.path l))
    (havoid : Disjoint (V(Ray) ∪ V(Arc) ∪ V(Spoke) ∪ V(Q)) (V(L.path 0) ∪ V(L.path j)))
    (hleft : (V(Ray) ∪ V(Arc) ∪ V(Spoke) ∪ V(Q)) ∩ V(L.path i) ⊆ {a})
    (hright : (V(Ray) ∪ V(Arc) ∪ V(Spoke) ∪ V(Q)) ∩ V(L.path l) ⊆ {b})
    (hbar : (V(Ray) ∪ V(Arc) ∪ V(Spoke) ∪ V(Q)) ∩ S.Ω.bar ⊆ {a, b}) :
    HasSocietyObstruction S := by
  obtain ⟨T, hT, hTsub⟩ := Society.exists_path_subset_union_of_paths hRay hArc
  obtain ⟨U, hU, hUsub⟩ := Society.exists_path_subset_union_of_paths hT hSpoke
  obtain ⟨R, hR, hRsub⟩ := Society.exists_path_subset_union_of_paths hU hQ
  have hsub := hRsub.trans
    (union_subset_union (hUsub.trans (union_subset_union hTsub Subset.rfl)) Subset.rfl)
  have hcc : S.Ω.IsClockwiseSeq
      [L.left 0, L.left i, L.left j, L.left l, L.right 0, L.right l, L.right j, L.right i] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0, leapLeft i, leapLeft j, leapLeft l,
        leapRight 0, leapRight l, leapRight j, leapRight i])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        have hj := hi.trans hij
        have hl := hj.trans hjl
        have hbound := l.isLt
        simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val hi.ne',
          Leap.right_val hj.ne', Leap.right_val hl.ne', Fin.val_zero] at *
        omega))
  let ix : Fin 4 → Fin (k + 1) := ![0, i, j, l]
  have hix : StrictMono ix := by
    intro m n hmn
    fin_cases m <;> fin_cases n
    all_goals first
      | exact (by decide : ¬ _ < _) hmn |>.elim
      | exact hi | exact hi.trans hij | exact hi.trans (hij.trans hjl)
      | exact hij | exact hij.trans hjl | exact hjl
  exact obstruction_of_bridge_past_middle_bump hcc (L.bump 0) (L.bump i) (L.bump j) (L.bump l)
    (by
      intro m n h
      fin_cases m <;> fin_cases n <;> exact L.disjoint (hix.injective.ne h)) hR
    (subset_antisymm (fun _ hv => hleft ⟨hsub hv.1, hv.2⟩)
      (singleton_subset_iff.mpr ⟨hR.left_mem, ha⟩))
    (subset_antisymm (fun _ hv => hright ⟨hsub hv.1, hv.2⟩)
      (singleton_subset_iff.mpr ⟨hR.right_mem, hb⟩))
    (havoid.mono hsub subset_union_left) (havoid.mono hsub subset_union_right)
    (fun _ hv => hbar ⟨hsub hv.1, hv.2⟩)

/-- A bridge between the extreme bumps of a clean leap, avoiding the
crossing bump and the middle bumps, yields a society obstruction. -/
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
  have hB (k : Fin 6) : IsBump S (P k)
      (t (![0, 1, 2, 3, 4, 5] k)) (t (![6, 11, 10, 9, 8, 7] k)) :=
    ⟨(hp k).1, (hp k).2.subset⟩
  exact obstruction_of_bridge_past_middle_bump
    (clockwise_map_of_increasing hc (I := [0,1,2,5,6,7,10,11]) (by decide))
    (hB 0) (hB 1) (hB 2) (hB 5) (by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first | exact (hij rfl).elim | exact hdis (by decide))
    hr hx hy (hR 0 (by decide) (by decide)) (hR 2 (by decide) (by decide)) hRbar

end Paper2.ExtKNTW18Leaps
