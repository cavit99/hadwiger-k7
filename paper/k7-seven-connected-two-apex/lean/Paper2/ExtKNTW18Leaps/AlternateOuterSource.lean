module

public import Paper2.ExtKNTW18Leaps.GapSlide
import GraphMinor.GM09.Section2c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k} {F : L.CircuitFrame}

private theorem reverse_bump {P : Graph V E} {x y : V} (h : IsBump S P x y) :
    IsBump S P y x :=
  ⟨h.1.symm S,h.2.trans (pair_comm _ _).subset⟩

private theorem Leap.alternate_gap_clockwise (L : Leap S k) (hk : 3 ≤ k) {a w : V}
    (ha : a ∈ S.Ω.interval (L.right 2) (L.right 1))
    (hw : w ∈ S.Ω.interval a (L.right 1)) :
    S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left (Fin.last k),L.right 0,
      L.right (Fin.last k),L.right 2,a,w,L.right 1] := by
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂v : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    simp only [h₁v,Fin.val_zero] at h
    omega
  have h₂ : (2 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    simp only [h₂v,Fin.val_zero] at h
    omega
  have hk₀ : (Fin.last k : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    simp only [Fin.val_last,Fin.val_zero] at h
    omega
  have hbase : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left (Fin.last k),L.right 0,
      L.right (Fin.last k),L.right 2,L.right 1] := by
    apply clockwise_map_of_increasing L.clockwise (I := [leapLeft 0,leapLeft 1,
      leapLeft (Fin.last k),leapRight 0,leapRight (Fin.last k),leapRight 2,leapRight 1])
    apply List.isChain_iff_pairwise.mp
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
      Leap.left_val,Leap.right_zero,Leap.right_val h₁,Leap.right_val h₂,
      Leap.right_val hk₀,Fin.val_zero,Fin.val_last,h₁v,h₂v]
    omega
  exact clockwise_insert_between S.Ω
    (L := [L.left 0,L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k),L.right 2])
    (M := []) (clockwise_insert_between S.Ω
      (L := [L.left 0,L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k)])
      (M := []) hbase ha) hw

namespace Leap.CircuitFrame.RayPair

variable (R : F.RayPair)

private theorem alternate_outer_bump
    (hk : 3 ≤ k) {Q : Graph V E} {a b : V}
    (ha : a ∈ S.Ω.bar) (ha₁ : a ∉ V(L.path 1))
    (hb : b ∈ V(L.path 1)) (hbL : b ∉ V(R.leftSection))
    (hQ : IsGraphPathWithEnds S.G Q a b)
    (hQonly : ∀ z ∈ V(Q), z ∈ L.ordinaryFrame → z = a ∨ z = b) :
    ∃ U, IsGraphPathWithEnds (L.path 1) U (L.right 1) b ∧
      Disjoint V(U) V(R.leftSection) ∧ IsBump S (subgraphUnion S.G U Q) (L.right 1) a := by
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    change 1 % (k + 1) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have border : V(L.path 1) ⊆ L.ordinaryFrame := fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1,h₁⟩,h⟩)
  let P := subgraphUnion (L.path 1) R.rightSection R.middleSection
  have hP : IsGraphPathWithEnds (L.path 1) P (L.right 1) R.leftEnd :=
    R.right_path.subgraphUnion R.middle_path.symm
      (subset_antisymm (fun _ h => R.right_inter ⟨h.2,h.1⟩)
        (singleton_subset_iff.mpr ⟨R.right_path.right_mem,R.middle_path.right_mem⟩))
  have hbP : b ∈ V(P) := by
    rw [R.section_cover] at hb
    rcases hb with (h | h) | h
    · exact (hbL h).elim
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨U,J,hUP,_,hU,hJ,_,hUJ,_⟩ := hP.exists_split_at hbP
  have hUL : Disjoint V(U) V(R.leftSection) := by
    refine Set.disjoint_left.mpr fun z hz hL => ?_
    have e : z = R.leftEnd := (hUP.vertexSet_mono hz).elim
      (fun h => (Set.disjoint_left.mp R.sections_disjoint.symm h hL).elim)
      (fun h => R.left_inter ⟨h,hL⟩)
    have hh : z ∈ V(U) ∩ V(J) := ⟨hz,e.symm ▸ hJ.right_mem⟩
    rw [hUJ] at hh
    exact hbL ((show z = b from hh) ▸ hL)
  have hU' := hU.mono hP.le
  let O := subgraphUnion S.G U Q
  have hO : IsGraphPathWithEnds S.G O (L.right 1) a := by
    apply (hU'.mono (L.bump 1).1.1.le).subgraphUnion hQ.symm
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.right_mem,hQ.right_mem⟩)
    rintro z ⟨hz,hq⟩
    exact (hQonly z hq (border (hU'.le.vertexSet_mono hz))).resolve_left
      (fun e => ha₁ (e ▸ hU'.le.vertexSet_mono hz))
  refine ⟨U,hU',hUL,⟨⟨hO,fun e => ha₁ (e ▸ (L.bump 1).1.1.right_mem),
    (L.bump 1).1.2.2.2,ha⟩,?_⟩⟩
  rintro z ⟨hz | hz,hbar⟩
  · exact Or.inl (((L.bump 1).2 ⟨hU'.le.vertexSet_mono hz,hbar⟩).resolve_left
      (fun e => Set.disjoint_left.mp hUL hz (e.symm ▸ R.left_path.left_mem)))
  · rcases hQonly z hz (Or.inl hbar) with e | e
    · exact Or.inr e
    · exact Or.inl (e.trans (((L.bump 1).2 ⟨hb,e ▸ hbar⟩).resolve_left
        (fun he => hbL (he.symm ▸ R.left_path.left_mem))))

/-- In the alternate-leap branch of KNTW Lemma 4.16, Claim (8), arrival
outside the left section frees that section for a gridlet. -/
theorem alternate_outer_bridge_gridlet
    (A : F.Arcs) (hcan : L.path 0 = A.crossingBump)
    (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {a b : V} (ha : a ∈ S.Ω.interval (L.right 2) (L.right 1))
    (hw : F.root 2 ∈ S.Ω.interval a (L.right 1))
    (hb : b ∈ V(L.path 1)) (hbL : b ∉ V(R.leftSection))
    (hbridge : Λ.Bridge a b) :
    HasGridlet S := by
  have hclk := L.alternate_gap_clockwise hk ha hw
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < 1 % (k + 1)
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  have h₀k : (0 : Fin (k + 1)) < Fin.last k := by change 0 < k; omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change 1 % (k + 1) < k
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hbump (i : Fin (k + 1)) (hi : i ≠ 0) : V(L.path i) ⊆ L.ordinaryFrame :=
    fun _ hz => Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hz⟩)
  have ha₁ : a ∉ V(L.path 1) := by
    intro h
    rcases (L.bump 1).2 ⟨h,ha.1.1⟩ with e | e
    · exact S.Ω.not_mem_interval_left _ _
        (e ▸ S.Ω.mem_interval_of_lt hclk (i₁ := 1) (i₂ := 6) (i₃ := 8) (by decide) (by decide) (by simp))
    · exact S.Ω.not_mem_interval_right _ _ (e ▸ ha)
  have hak : a ∉ V(L.path (Fin.last k)) := by
    intro h
    rcases (L.bump (Fin.last k)).2 ⟨h,ha.1.1⟩ with e | e
    · exact S.Ω.not_mem_interval_left _ _ (e ▸ S.Ω.mem_interval_of_lt hclk
        (i₁ := 2) (i₂ := 6) (i₃ := 8) (by decide) (by decide) (by simp))
    · exact S.Ω.not_mem_interval_left _ _ (e ▸ S.Ω.mem_interval_of_lt hclk
        (i₁ := 4) (i₂ := 6) (i₃ := 8) (by decide) (by decide) (by simp))
  have ha₀ : a ∉ V(L.path 0) := by
    intro h
    rcases (L.bump 0).2 ⟨h,ha.1.1⟩ with e | e
    · exact S.Ω.not_mem_interval_left _ _ (e ▸ S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 6) (i₃ := 8) (by decide) (by decide) (by simp))
    · exact S.Ω.not_mem_interval_left _ _ (e ▸ S.Ω.mem_interval_of_lt hclk
        (i₁ := 3) (i₂ := 6) (i₃ := 8) (by decide) (by decide) (by simp))
  obtain ⟨Q,hQ,hQi⟩ := hbridge
  have hcov := R.covers_circuit_frame hΛ
  have hQonly {z : V} (hz : z ∈ V(Q)) (hf : z ∈ Λ.frame) : z = a ∨ z = b := by
    by_contra! h
    exact hQi z hz h.1 h.2 hf
  obtain ⟨U,hU,hUL,hOb⟩ := R.alternate_outer_bump hk ha.1.1 ha₁ hb hbL hQ
    (fun _ hp hf => hQonly hp (hcov (Or.inl (Or.inl hf))))
  let O := subgraphUnion S.G U Q
  obtain ⟨T,hT,hTd⟩ := A.outside_ray_to_third_tip hk hno R.left_ray
  obtain ⟨D₁,hD₁,hD₁s⟩ := Society.exists_path_subset_union_of_paths
    (R.left_path.mono (L.bump 1).1.1.le) R.left_ray.path.1.symm
  obtain ⟨D₂,hD₂,hD₂s⟩ := Society.exists_path_subset_union_of_paths hD₁ (hT.mono F.circuit.1)
  obtain ⟨D,hD,hDs⟩ := Society.exists_path_subset_union_of_paths hD₂ (F.path 2).1.symm
  have hDV : V(D) ⊆ ((V(R.leftSection) ∪ V(R.leftRay)) ∪ V(T)) ∪ V(F.spoke 2) :=
    hDs.trans (union_subset_union (hD₂s.trans (union_subset_union hD₁s Subset.rfl)) Subset.rfl)
  have hDf : V(D) ∩ L.ordinaryFrame ⊆ V(R.leftSection) ∪ {F.root 2} := by
    rintro z ⟨hz,hf⟩
    rcases hDV hz with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inl ((R.left_ray.path.eq_right_of_mem_Y h hf).symm ▸ R.left_path.right_mem)
    · obtain ⟨i,rfl⟩ := F.cycle_contact ⟨hT.le.vertexSet_mono h,hf⟩
      fin_cases i
      · exact (Set.disjoint_left.mp hTd h A.crossing_path.left_mem).elim
      · exact (Set.disjoint_left.mp hTd h A.crossing_path.right_mem).elim
      · exact Or.inr ((F.path 2).eq_left_of_mem_X (F.path 2).1.right_mem hf)
    · exact Or.inr ((F.path 2).eq_left_of_mem_X h hf)
  have hDne : L.left 1 ≠ F.root 2 := by
    intro e
    apply Set.disjoint_left.mp (F.spoke_disjoint_outside hk 2) (F.path 2).1.left_mem
    rw [← e]
    exact (L.bump 1).1.1.left_mem
  have hDb : IsBump S D (L.left 1) (F.root 2) := by
    refine ⟨⟨hD,hDne,(L.bump 1).1.2.2.1,hw.1.1⟩,?_⟩
    rintro z ⟨hp,hbar⟩
    rcases hDf ⟨hp,Or.inl hbar⟩ with h | h
    · exact Or.inl (((L.bump 1).2 ⟨R.left_path.le.vertexSet_mono h,hbar⟩).resolve_right
        (fun e => Set.disjoint_left.mp R.sections_disjoint h (e.symm ▸ R.right_path.left_mem)))
    · exact Or.inr h
  have hD₀ : Disjoint V(D) V(L.path 0) := by
    rw [hcan,A.crossingBump_vertices]
    apply Disjoint.mono_left hDV
    simp only [disjoint_union_left]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [← A.crossingBump_vertices,← hcan]
      exact (L.disjoint h₁.ne').mono_left R.left_path.le.vertexSet_mono
    · refine ((R.left_ray.disjoint 0).union_right ?_).union_right (R.left_ray.disjoint 1)
      exact Set.disjoint_left.mpr fun _ h hc => Set.disjoint_left.mp hTd hT.left_mem
        (R.left_ray.path.eq_left_of_mem_X h (A.crossing_path.le.vertexSet_mono hc) ▸ hc)
    · refine (disjoint_left.mpr (fun _ h hs => ?_)).union_right hTd |>.union_right
        (disjoint_left.mpr (fun _ h hs => ?_))
      · exact Set.disjoint_left.mp hTd h
          ((F.path 0).eq_right_of_mem_Y hs (hT.le.vertexSet_mono h) ▸ A.crossing_path.left_mem)
      · exact Set.disjoint_left.mp hTd h
          ((F.path 1).eq_right_of_mem_Y hs (hT.le.vertexSet_mono h) ▸ A.crossing_path.right_mem)
    · refine ((F.disjoint (by decide : (2 : Fin 3) ≠ 0)).union_right ?_).union_right (F.disjoint (by decide))
      exact Set.disjoint_left.mpr fun _ h hc => A.third_tip_not_mem_crossing
        ((F.path 2).eq_right_of_mem_Y h (A.crossing_path.le.vertexSet_mono hc) ▸ hc)
  have hO₀ : Disjoint V(O) V(L.path 0) := by
    refine ((L.disjoint h₁.ne').mono_left hU.le.vertexSet_mono).union_left ?_
    refine Set.disjoint_left.mpr fun z hp h₀ => ?_
    have hf : z ∈ Λ.frame := by
      rw [hcan,A.crossingBump_vertices] at h₀
      rcases h₀ with (h | h) | h
      · exact hcov (Or.inr (mem_iUnion.mpr ⟨0,h⟩))
      · exact hcov (Or.inl (Or.inr (A.crossing_path.le.vertexSet_mono h)))
      · exact hcov (Or.inr (mem_iUnion.mpr ⟨1,h⟩))
    rcases hQonly hp hf with rfl | rfl
    · exact ha₀ h₀
    · exact Set.disjoint_left.mp (L.disjoint h₁.ne') hb h₀
  have hOD : Disjoint V(O) V(D) := by
    refine Set.disjoint_left.mpr fun z ho hd => ?_
    have hDcontact (hp : z ∈ V(L.path 1)) : z ∈ V(R.leftSection) := by
      exact (hDf ⟨hd,hbump _ h₁.ne' hp⟩).resolve_right fun e =>
        Set.disjoint_left.mp (F.spoke_disjoint_outside hk 2) (F.path 2).1.left_mem
          (show F.root 2 ∈ V(L.path 1) from e ▸ hp)
    rcases ho with ho | ho
    · exact Set.disjoint_left.mp hUL ho (hDcontact (hU.le.vertexSet_mono ho))
    · have hf : z ∈ Λ.frame := by
        rcases hDV hd with ((h | h) | h) | h
        · exact hcov (Or.inl (Or.inl (hbump _ h₁.ne' (R.left_path.le.vertexSet_mono h))))
        · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))
        · exact hcov (Or.inl (Or.inr (hT.le.vertexSet_mono h)))
        · exact hcov (Or.inr (mem_iUnion.mpr ⟨2,h⟩))
      rcases hQonly ho hf with rfl | rfl
      · exact (hDf ⟨hd,Or.inl ha.1.1⟩).elim (fun h => ha₁ (R.left_path.le.vertexSet_mono h))
          (fun e => S.Ω.not_mem_interval_left _ _ (e.symm ▸ hw))
      · exact hbL (hDcontact hb)
  have hOk : Disjoint V(O) V(L.path (Fin.last k)) := by
    refine ((L.disjoint h₁k.ne).mono_left hU.le.vertexSet_mono).union_left ?_
    refine Set.disjoint_left.mpr fun _ hz h => ?_
    rcases hQonly hz (hcov (Or.inl (Or.inl (hbump _ h₀k.ne' h)))) with rfl | rfl
    · exact hak h
    · exact Set.disjoint_left.mp (L.disjoint h₁k.ne) hb h
  have hDk : Disjoint V(D) V(L.path (Fin.last k)) := by
    refine Set.disjoint_left.mpr fun _ hz h => ?_
    rcases hDf ⟨hz,hbump _ h₀k.ne' h⟩ with hr | he
    · exact Set.disjoint_left.mp (L.disjoint h₁k.ne) (R.left_path.le.vertexSet_mono hr) h
    · rcases (L.bump (Fin.last k)).2 ⟨he ▸ h,hw.1.1⟩ with e | e
      · exact S.Ω.not_mem_interval_left _ _ (e ▸ S.Ω.mem_interval_of_lt hclk
          (i₁ := 2) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
      · exact S.Ω.not_mem_interval_left _ _ (e ▸ S.Ω.mem_interval_of_lt hclk
          (i₁ := 4) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
  have hclock : S.Ω.IsClockwiseSeq [L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k),
      a,F.root 2,L.right 1,L.left 0] := by
    have h := hclk.sublist (M := [L.left 0,L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k),
      a,F.root 2,L.right 1])
      (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact h.append_comm (L₁ := [L.left 0])
  refine ⟨![L.left 1,L.left (Fin.last k),L.right 0,a],![F.root 2,L.right (Fin.last k),L.left 0,L.right 1],
    ![D,L.path (Fin.last k),L.path 0,O],Or.inl hclock,?_,?_⟩
  · intro i
    fin_cases i
    · exact hDb
    · exact L.bump (Fin.last k)
    · exact reverse_bump (L.bump 0)
    · exact reverse_bump hOb
  · intro i j hij z h
    have hd := L.disjoint h₀k.ne
    exfalso
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact Set.disjoint_left.mp hO₀ h.1 h.2 | exact Set.disjoint_left.mp hO₀.symm h.1 h.2
      | exact Set.disjoint_left.mp hD₀ h.1 h.2 | exact Set.disjoint_left.mp hD₀.symm h.1 h.2
      | exact Set.disjoint_left.mp hOD h.1 h.2 | exact Set.disjoint_left.mp hOD.symm h.1 h.2
      | exact Set.disjoint_left.mp hOk h.1 h.2 | exact Set.disjoint_left.mp hOk.symm h.1 h.2
      | exact Set.disjoint_left.mp hDk h.1 h.2 | exact Set.disjoint_left.mp hDk.symm h.1 h.2
      | exact Set.disjoint_left.mp hd h.1 h.2 | exact Set.disjoint_left.mp hd.symm h.1 h.2

end Leap.CircuitFrame.RayPair

private def middleFeet {n : ℕ} (h : 4 ≤ n) (t : Fin n → V) : List V :=
  List.ofFn fun i : Fin (n - 4) => t ⟨i.val + 2,by have := i.isLt; omega⟩

private theorem ofFn_split_two_ends {n : ℕ} (h : 4 ≤ n) (t : Fin n → V) :
    List.ofFn t =
      [t ⟨0,by omega⟩,t ⟨1,by omega⟩] ++ middleFeet h t ++
        [t ⟨n - 2,by omega⟩,t ⟨n - 1,by omega⟩] := by
  apply List.ext_getElem
  · simp [middleFeet]
    omega
  · intro i hi hi'
    rw [List.getElem_ofFn]
    simp only [List.length_ofFn] at hi
    by_cases hmid : i < ([t ⟨0,by omega⟩,t ⟨1,by omega⟩] ++ middleFeet h t).length
    · rw [List.getElem_append_left hmid]
      by_cases hfirst : i < ([t ⟨0,by omega⟩,t ⟨1,by omega⟩] : List V).length
      · rw [List.getElem_append_left hfirst]
        simp only [List.length_cons,List.length_nil] at hfirst
        have he : i = 0 ∨ i = 1 := by omega
        rcases he with rfl | rfl <;> rfl
      · rw [List.getElem_append_right (Nat.le_of_not_gt hfirst)]
        simp only [middleFeet,List.getElem_ofFn,List.length_cons,List.length_nil]
        congr 1
        apply Fin.ext
        simp at hfirst
        change i = i - 2 + 2
        omega
    · rw [List.getElem_append_right (Nat.le_of_not_gt hmid)]
      simp only [middleFeet,List.length_append,List.length_cons,List.length_nil,List.length_ofFn] at hmid ⊢
      have he : i = n - 2 ∨ i = n - 1 := by omega
      rcases he with rfl | rfl
      · simp only [show n - 2 - (2 + (n - 4)) = 0 by omega, List.getElem_cons_zero]
      · simp only [show n - 1 - (2 + (n - 4)) = 1 by omega, List.getElem_cons_succ,List.getElem_cons_zero]

/-- Replace both outer feet and the first crossing foot in the specific
order used when the third root follows the bridge source on the rim. -/
theorem Leap.alternate_outer_leap (L : Leap S k) (hk : 3 ≤ k)
    {a w : V} {O C : Graph V E}
    (ha : a ∈ S.Ω.interval (L.right 2) (L.right 1))
    (hw : w ∈ S.Ω.interval a (L.right 1))
    (hO : IsBump S O (L.right 1) a) (hC : IsBump S C w (L.right 0))
    (hOC : Disjoint V(O) V(C))
    (hOd : ∀ i, 1 < i → Disjoint V(O) V(L.path i))
    (hCd : ∀ i, 1 < i → Disjoint V(C) V(L.path i)) :
    ∃ M : Leap S k, M.path 0 = C ∧ M.path 1 = O ∧
      M.left 0 = w ∧ M.right 0 = L.right 0 ∧ M.left 1 = L.right 1 ∧ M.right 1 = a ∧
      (∀ i, 1 < i → M.path i = L.path i ∧ M.left i = L.left i ∧ M.right i = L.right i) ∧
      M.augmentationSources = L.augmentationSources := by
  let n := 2 * (k + 1)
  have hn : 4 ≤ n := by dsimp [n]; omega
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂v : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < (1 : Fin (k + 1)).val
    omega
  have h₂ : (0 : Fin (k + 1)) < 2 := by
    change 0 < (2 : Fin (k + 1)).val
    omega
  let f (p : Fin n) := if p.val = 0 then w else if p.val = 1 then L.right 1
    else if p.val = n - 1 then a else L.feet p
  have fv (p : Fin n) (hp : 2 ≤ p.val) (hq : p.val < n - 1) : f p = L.feet p := by
    simp only [f,show p.val ≠ 0 by omega,show p.val ≠ 1 by omega,show p.val ≠ n - 1 by omega,ite_false]
  have hL₀ : f (leapLeft 0) = w := by
    unfold f
    rw [Leap.left_val,Fin.val_zero]
    exact ite_eq_left rfl
  have hR₀ : f (leapRight 0) = L.right 0 := by
    apply fv
    · rw [Leap.right_zero]; omega
    · rw [Leap.right_zero]; dsimp [n]; omega
  have hL₁ : f (leapLeft 1) = L.right 1 := by
    simp only [f,Leap.left_val,h₁v,Nat.one_ne_zero,ite_false,ite_true]
  have hv₁ : (leapRight (1 : Fin (k + 1))).val = n - 1 := by
    rw [Leap.right_val h₁.ne',h₁v]
  have hv₂ : (leapRight (2 : Fin (k + 1))).val = n - 2 := by
    rw [Leap.right_val h₂.ne',h₂v]
  have hR₁ : f (leapRight 1) = a := by
    simp only [f,hv₁,show n - 1 ≠ 0 by omega,show n - 1 ≠ 1 by omega,ite_false,ite_true]
  have hOrd (i : Fin (k + 1)) (hi : 1 < i) : f (leapLeft i) = L.left i ∧ f (leapRight i) = L.right i := by
    have hi' : 1 < i.val := by
      simpa only [Fin.lt_def,h₁v] using hi
    have hi₀ := (h₁.trans hi).ne'
    have := i.isLt
    refine ⟨fv _ ?_ ?_,fv _ ?_ ?_⟩
    · rw [Leap.left_val]; omega
    · rw [Leap.left_val]; dsimp [n]; omega
    · rw [Leap.right_val hi₀]; omega
    · rw [Leap.right_val hi₀]; dsimp [n]; omega
  have hold := ofFn_split_two_ends hn L.feet
  have hA : [L.feet ⟨0,by omega⟩,L.feet ⟨1,by omega⟩] = [L.left 0,L.left 1] := by
    simp only [Leap.left]
    exact congrArg₂ (fun x y => [L.feet x,L.feet y]) rfl (Fin.ext h₁v.symm)
  have hB : [L.feet ⟨n - 2,by omega⟩,L.feet ⟨n - 1,by omega⟩] = [L.right 2,L.right 1] :=
    congrArg₂ (fun x y => [L.feet x,L.feet y]) (Fin.ext hv₂.symm) (Fin.ext hv₁.symm)
  have hbase : S.Ω.IsClockwiseSeq (middleFeet hn L.feet ++ [L.right 2,L.right 1]) := by
    apply L.clockwise.sublist
    rw [hold,hA,hB,List.append_assoc]
    exact List.sublist_append_right _ _
  have hadd := clockwise_insert_between S.Ω (L := middleFeet hn L.feet) (M := []) hbase ha
  have hnew := clockwise_insert_between S.Ω (L := middleFeet hn L.feet ++ [L.right 2])
    (M := []) (by simpa only [List.append_assoc,List.singleton_append] using hadd) hw
  have hrot : S.Ω.IsClockwiseSeq ([w,L.right 1] ++ middleFeet hn L.feet ++ [L.right 2,a]) := by
    have h : S.Ω.IsClockwiseSeq ((middleFeet hn L.feet ++ [L.right 2,a]) ++ [w,L.right 1]) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hnew
    simpa only [List.append_assoc] using h.append_comm (L₂ := [w,L.right 1])
  have hf : S.Ω.IsClockwiseSeq (List.ofFn f) := by
    rw [ofFn_split_two_ends hn f]
    have hm : middleFeet hn f = middleFeet hn L.feet := by
      unfold middleFeet
      congr 1
      funext i
      apply fv
      · simp
      · have := i.isLt
        change i.val + 2 < n - 1
        omega
    rw [hm]
    have hf₀ : f ⟨0,by omega⟩ = w := hL₀
    have hf₁ : f ⟨1,by omega⟩ = L.right 1 := (congrArg f (Fin.ext h₁v)).symm.trans hL₁
    have hf₂ : f ⟨n - 2,by omega⟩ = L.right 2 :=
      (congrArg f (Fin.ext hv₂)).symm.trans ((hOrd 2 (by rw [Fin.lt_def,h₁v,h₂v]; decide)).2)
    have hf₃ : f ⟨n - 1,by omega⟩ = a := (congrArg f (Fin.ext hv₁)).symm.trans hR₁
    rwa [hf₀,hf₁,hf₂,hf₃]
  let p (i : Fin (k + 1)) := if i = 0 then C else if i = 1 then O else L.path i
  have hp₀ : p 0 = C := by simp [p]
  have hp₁ : p 1 = O := by simp [p,h₁.ne']
  have hp (i : Fin (k + 1)) (hi : 1 < i) : p i = L.path i := by simp [p,hi.ne',(h₁.trans hi).ne']
  have idx (i : Fin (k + 1)) (hi₀ : i ≠ 0) (hi₁ : i ≠ 1) : 1 < i := by
    have h := Fin.val_ne_of_ne hi₀
    have h' := Fin.val_ne_of_ne hi₁
    simp only [Fin.lt_def,h₁v,Fin.val_zero] at *
    omega
  let M : Leap S k :=
    { feet := f
      path := p
      clockwise := hf
      bump := fun i => by
        rcases eq_or_ne i 0 with rfl | hi₀
        · rw [hp₀,hL₀,hR₀]; exact hC
        rcases eq_or_ne i 1 with rfl | hi₁
        · rw [hp₁,hL₁,hR₁]; exact hO
        · rw [hp i (idx i hi₀ hi₁),(hOrd i (idx i hi₀ hi₁)).1,(hOrd i (idx i hi₀ hi₁)).2]
          exact L.bump i
      disjoint := by
        intro i j hij
        rcases eq_or_ne i 0 with rfl | hi₀
        · rw [hp₀]
          rcases eq_or_ne j 1 with rfl | hj₁
          · rw [hp₁]; exact hOC.symm
          · rw [hp j (idx j hij.symm hj₁)]; exact hCd j (idx j hij.symm hj₁)
        rcases eq_or_ne j 0 with rfl | hj₀
        · rw [hp₀]
          rcases eq_or_ne i 1 with rfl | hi₁
          · rw [hp₁]; exact hOC
          · rw [hp i (idx i hi₀ hi₁)]; exact (hCd i (idx i hi₀ hi₁)).symm
        rcases eq_or_ne i 1 with rfl | hi₁
        · rw [hp₁,hp j (idx j hj₀ hij.symm)]
          exact hOd j (idx j hj₀ hij.symm)
        rcases eq_or_ne j 1 with rfl | hj₁
        · rw [hp i (idx i hi₀ hi₁),hp₁]
          exact (hOd i (idx i hi₀ hi₁)).symm
        rw [hp i (idx i hi₀ hi₁),hp j (idx j hj₀ hj₁)]
        exact L.disjoint hij }
  refine ⟨M,hp₀,hp₁,hL₀,hR₀,hL₁,hR₁,fun i hi => ⟨hp i hi,hOrd i hi⟩,?_⟩
  rw [M.augmentationSources_eq,L.augmentationSources_eq]
  congr 1
  exact iUnion_congr fun i => congrArg Graph.vertexSet (hp i.val (idx _ i.property.1 i.property.2))

private def alternateSpoke : Fin 3 ≃ Fin 3 := Equiv.swap 0 2

private def alternateIndex : Fin 5 ≃ Fin 5 :=
  (Equiv.swap 0 2).trans (Equiv.swap 3 4)

namespace Leap.CircuitFrame.RayPair

variable (R : F.RayPair)

/-- Change the roles of the first and third circuit spokes after sliding
the old left section of the outer bump to the new right foot. -/
private theorem frame_of_alternate_outer_section
    (A : F.Arcs) (hk : 3 ≤ k) {a : V} {T : Graph V E}
    (ha : a ∈ S.Ω.interval (L.right 2) (L.right 1))
    (hw : F.root 2 ∈ S.Ω.interval a (L.right 1))
    (hT : IsGraphPathWithEnds S.G T a R.leftEnd)
    (hTS : V(T) ∩ L.augmentationSources ⊆ {a})
    (hTB : V(T) ∩ R.targets ⊆ {R.leftEnd})
    (hTD : ∀ i, i ≠ (3 : Fin 5) → Disjoint V(T) V(R.paths i))
    (ha₁ : a ≠ L.left 1) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair),
      (∀ i, 1 < i → M.path i = L.path i) ∧ M.augmentationSources = L.augmentationSources ∧
      F'.cycle = F.cycle ∧ F'.root 2 = L.left 0 ∧ R'.targets = R.targets ∧
      (∀ i, i ≠ (4 : Fin 5) → R'.paths i = R.paths (alternateIndex i) ∧
        R'.roots i = R.roots (alternateIndex i)) ∧
      R'.paths 4 = T ∧ R'.roots 4 = a ∧
      (∀ i, R'.tips i = R.tips (alternateIndex i)) := by
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂v : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < (1 : Fin (k + 1)).val
    omega
  have h₂ : (0 : Fin (k + 1)) < 2 := by
    change 0 < (2 : Fin (k + 1)).val
    omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change (1 : Fin (k + 1)).val < k
    omega
  have hOld : L.augmentationSources ⊆ L.ordinaryFrame := by
    rw [L.ordinaryFrame_eq_sources_union h₁.ne']
    exact subset_union_left
  have hP₁ : V(L.path 1) ⊆ L.ordinaryFrame := fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1,h₁.ne'⟩,h⟩)
  have haBefore (i : Fin (k + 1)) (hi : 1 < i) : a ∈ S.Ω.interval (L.right i) (L.right 1) := by
    rcases eq_or_ne i 2 with rfl | hi₂
    · exact ha
    have hi₂' : (2 : Fin (k + 1)) < i := by
      have h := Fin.val_ne_of_ne hi₂
      simp only [Fin.lt_def,h₂v,h₁v] at hi h ⊢
      omega
    have h : S.Ω.IsClockwiseSeq [L.right i,L.right 2,L.right 1] := by
      apply clockwise_map_of_increasing L.clockwise (I := [leapRight i,leapRight 2,leapRight 1])
      apply List.isChain_iff_pairwise.mp
      have := i.isLt
      simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
        Leap.right_val (h₁.trans hi).ne',Leap.right_val h₂.ne',Leap.right_val h₁.ne',h₁v,h₂v] at *
      omega
    exact S.Ω.interval_subset_interval_right
      (S.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)) ha
  have hgapD (i : Fin (k + 1)) (hi : 1 < i) {z : V}
      (hz : z ∈ S.Ω.interval (L.right i) (L.right 1)) : z ∉ V(L.path i) := by
    intro hp
    rcases (L.bump i).2 ⟨hp,hz.1.1⟩ with e | e
    · have ho : S.Ω.IsClockwiseSeq [L.left i,L.right i,L.right 1] := by
        apply clockwise_map_of_increasing L.clockwise (I := [leapLeft i,leapRight i,leapRight 1])
        apply List.isChain_iff_pairwise.mp
        have := i.isLt
        simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
          Leap.left_val,Leap.right_val (h₁.trans hi).ne',Leap.right_val h₁.ne',h₁v] at *
        omega
      exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hz
        (e.symm ▸ S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt ho
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)))
    · exact S.Ω.not_mem_interval_left _ _ (e ▸ hz)
  let U := subgraphUnion (L.path 1) R.rightSection R.middleSection
  have hU : IsGraphPathWithEnds (L.path 1) U (L.right 1) R.leftEnd :=
    R.right_path.subgraphUnion R.middle_path.symm
      (subset_antisymm (fun _ h => R.right_inter ⟨h.2,h.1⟩)
        (singleton_subset_iff.mpr ⟨R.right_path.right_mem,R.middle_path.right_mem⟩))
  have hTU : V(T) ∩ V(U) = {R.leftEnd} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.right_mem,hU.right_mem⟩)
    rintro z ⟨hz,h | h⟩
    · exact (Set.disjoint_left.mp (hTD 4 (by decide)) hz h).elim
    · exact hTB ⟨hz,Or.inr h⟩
  let O := subgraphUnion S.G U T
  have hO : IsGraphPathWithEnds S.G O (L.right 1) a :=
    (hU.mono (L.bump 1).1.1.le).subgraphUnion hT.symm (by rwa [inter_comm])
  have hOclean : V(O) ∩ S.Ω.bar ⊆ {L.right 1,a} := by
    rintro z ⟨hz | hz,hbar⟩
    · refine Or.inl (((L.bump 1).2 ⟨hU.le.vertexSet_mono hz,hbar⟩).resolve_left ?_)
      intro e
      have h : L.left 1 ∈ V(U) := (show z = L.left 1 from e) ▸ hz
      rcases h with hr | hm
      · exact Set.disjoint_left.mp R.sections_disjoint R.left_path.left_mem hr
      · have he : L.left 1 = R.leftEnd := R.left_inter ⟨hm,R.left_path.left_mem⟩
        have hs : L.left 1 ∈ L.augmentationSources := (R.fromTo hk 3).left_mem_X
        exact ha₁ (hTS ⟨he ▸ hT.right_mem,hs⟩).symm
    · exact Or.inr (hTS ⟨hz,L.augmentationSources_eq.symm ▸ Or.inl hbar⟩)
  have hOne : L.right 1 ≠ a := fun e =>
    Set.disjoint_left.mp (hTD 4 (by decide)) hT.left_mem (e ▸ R.right_path.left_mem)
  have hOd (i : Fin (k + 1)) (hi : 1 < i) : Disjoint V(O) V(L.path i) := by
    refine ((L.disjoint hi.ne).mono_left hU.le.vertexSet_mono).union_left ?_
    refine Set.disjoint_left.mpr fun z hz hj => hgapD i hi (haBefore i hi) ?_
    have hs : z ∈ L.augmentationSources :=
      L.augmentationSources_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨⟨i,(h₁.trans hi).ne',hi.ne'⟩,hj⟩)
    exact hTS ⟨hz,hs⟩ ▸ hj
  have hOU (i : Fin 3) : Disjoint V(O) V(F.spoke i) := by
    refine ((F.spoke_disjoint_outside hk i).symm.mono_left hU.le.vertexSet_mono).union_left ?_
    fin_cases i
    · exact hTD 0 (by decide)
    · exact hTD 1 (by decide)
    · exact hTD 2 (by decide)
  have hOCy : Disjoint V(O) V(F.cycle) := by
    refine ((F.cycle_disjoint_outside hk).symm.mono_left hU.le.vertexSet_mono).union_left ?_
    refine Set.disjoint_left.mpr fun z hz hcy => ?_
    have e : z = R.leftEnd := hTB ⟨hz,Or.inl (Or.inl (Or.inl hcy))⟩
    exact Set.disjoint_left.mp (F.cycle_disjoint_outside hk) hcy (e.symm ▸ R.left_ray.outside)
  let C₁ := subgraphUnion S.G (F.spoke 2) A.right
  have hC₁ : IsGraphPathWithEnds S.G C₁ (F.root 2) (F.tip 1) := by
    apply (F.path 2).1.subgraphUnion (A.right_path.symm.mono F.circuit.1)
    exact subset_antisymm (fun _ h => (F.path 2).eq_right_of_mem_Y h.1
      (A.right_path.le.vertexSet_mono h.2))
      (singleton_subset_iff.mpr ⟨(F.path 2).1.right_mem,A.right_path.right_mem⟩)
  let C := subgraphUnion S.G C₁ (F.spoke 1)
  have hC : IsGraphPathWithEnds S.G C (F.root 2) (L.right 0) := by
    rw [← F.root_one]
    apply hC₁.subgraphUnion (F.path 1).1.symm
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hC₁.right_mem,(F.path 1).1.right_mem⟩)
    rintro z ⟨h | h,hs⟩
    · exact (Set.disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 1)) h hs).elim
    · exact (F.path 1).eq_right_of_mem_Y hs (A.right_path.le.vertexSet_mono h)
  have hCf : V(C) ∩ L.ordinaryFrame ⊆ {F.root 2,L.right 0} := by
    rintro z ⟨(hz | hz) | hz,hf⟩
    · exact Or.inl ((F.path 2).eq_left_of_mem_X hz hf)
    · obtain ⟨i,rfl⟩ := F.cycle_contact ⟨A.right_path.le.vertexSet_mono hz,hf⟩
      fin_cases i
      · exact (A.first_tip_not_mem_right hz).elim
      · exact Or.inr (((F.path 1).eq_left_of_mem_X (F.path 1).1.right_mem hf).trans F.root_one)
      · exact Or.inl ((F.path 2).eq_left_of_mem_X (F.path 2).1.right_mem hf)
    · exact Or.inr (((F.path 1).eq_left_of_mem_X hz hf).trans F.root_one)
  have hCne : F.root 2 ≠ L.right 0 := fun e =>
    Set.disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 1)) (F.path 2).1.left_mem
      ((e.trans F.root_one.symm).symm ▸ (F.path 1).1.left_mem)
  have hCb : IsBump S C (F.root 2) (L.right 0) :=
    ⟨⟨hC,hCne,hw.1.1,(L.bump 0).1.2.2.2⟩,fun _ h => hCf ⟨h.1,Or.inl h.2⟩⟩
  have hCd (i : Fin (k + 1)) (hi : 1 < i) : Disjoint V(C) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hi' => ?_
    have hf : z ∈ L.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨i,(h₁.trans hi).ne'⟩,hi'⟩)
    rcases hCf ⟨hz,hf⟩ with e | e
    · exact hgapD i hi (S.Ω.interval_subset_interval_right (haBefore i hi) hw) (e ▸ hi')
    · exact Set.disjoint_left.mp (L.disjoint (h₁.trans hi).ne) (L.bump 0).1.1.right_mem
        (show L.right 0 ∈ V(L.path i) from e ▸ hi')
  have hOC : Disjoint V(O) V(C) :=
    ((hOU 2).union_right (hOCy.mono_right A.right_path.le.vertexSet_mono)).union_right (hOU 1)
  obtain ⟨M,hM₀,hM₁,hu₀,hv₀,hu₁,hv₁,hMp,hS⟩ :=
    L.alternate_outer_leap hk ha hw ⟨⟨hO,hOne,(L.bump 1).1.2.2.2,ha.1.1⟩,hOclean⟩ hCb hOC hOd hCd
  have hOrd : M.ordinaryFrame = L.augmentationSources ∪ V(O) := by
    rw [M.ordinaryFrame_eq_sources_union h₁.ne',hS,hM₁]
  have hspoke (i : Fin 3) :
      IsFromToPathWithEnds S.G (F.spoke i) M.ordinaryFrame V(F.cycle) (F.root i) (F.tip i) := by
    refine ⟨(F.path i).1,subset_antisymm ?_ (singleton_subset_iff.mpr ⟨(F.path i).1.left_mem,?_⟩),(F.path i).2.2⟩
    · rintro z ⟨hz,hf⟩
      rcases hOrd ▸ hf with h | h
      · exact (F.path i).eq_left_of_mem_X hz (hOld h)
      · exact (Set.disjoint_left.mp (hOU i) h hz).elim
    · have hs : F.root i ∈ L.augmentationSources := by
        fin_cases i
        · exact (R.fromTo hk 0).left_mem_X
        · exact (R.fromTo hk 1).left_mem_X
        · exact (R.fromTo hk 2).left_mem_X
      exact hOrd.symm ▸ Or.inl hs
  let F' : M.CircuitFrame :=
    { cycle := F.cycle
      circuit := F.circuit
      spoke := F.spoke ∘ alternateSpoke
      root := F.root ∘ alternateSpoke
      tip := F.tip ∘ alternateSpoke
      path := fun i => hspoke (alternateSpoke i)
      disjoint := fun _ _ h => F.disjoint (alternateSpoke.injective.ne h)
      root_zero := hu₀.symm
      root_one := F.root_one.trans hv₀.symm
      root_two := by
        left
        unfold Leap.middleBoundary
        rw [hu₁,(hMp _ h₁k).2.1]
        left
        change F.root 0 ∈ S.Ω.interval (L.right 1) (L.left (Fin.last k))
        rw [F.root_zero]
        have ho := L.alternate_gap_clockwise hk ha hw
        exact S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt ho
          (i₁ := 0) (i₂ := 2) (i₃ := 8) (by decide) (by decide) (by simp))
      cycle_contact := by
        rintro z ⟨hz,hf⟩
        rcases hOrd ▸ hf with h | h
        · obtain ⟨i,rfl⟩ := F.cycle_contact ⟨hz,hOld h⟩
          exact ⟨alternateSpoke.symm i,congrArg F.tip (alternateSpoke.apply_symm_apply i)⟩
        · exact (Set.disjoint_left.mp hOCy h hz).elim }
  have keepRay {D : Graph V E} {c x : V} (h : F.Ray D c x) (hB : V(D) ⊆ R.targets)
      (hx : x ∈ V(O)) : F'.Ray D c x := by
    refine ⟨⟨h.path.1,h.path.2.1,?_⟩,fun i => h.disjoint (alternateSpoke i),hM₁.symm ▸ hx⟩
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h.path.1.right_mem,hOrd.symm ▸ Or.inr hx⟩)
    rintro z ⟨hz,hf⟩
    rcases hOrd ▸ hf with h' | h' | h'
    · exact h.path.eq_right_of_mem_Y hz (hOld h')
    · exact h.path.eq_right_of_mem_Y hz (hP₁ (hU.le.vertexSet_mono h'))
    · have e : z = R.leftEnd := hTB ⟨h',hB hz⟩
      exact h.path.eq_right_of_mem_Y hz (hP₁ (e.symm ▸ R.left_ray.outside))
  have hLe : U ≤ M.path 1 := by
    rw [hM₁]
    exact le_subgraphUnion_left (hU.le.trans (L.bump 1).1.1.le) hT.le
  have hTe : T ≤ M.path 1 := by
    rw [hM₁]
    exact le_subgraphUnion_right (hU.le.trans (L.bump 1).1.1.le) hT.le
  let R' : F'.RayPair :=
    { leftRay := R.rightRay
      rightRay := R.leftRay
      leftContact := R.rightContact
      rightContact := R.leftContact
      leftEnd := R.rightEnd
      rightEnd := R.leftEnd
      left_ray := keepRay R.right_ray (fun _ h => Or.inl (Or.inr h)) (Or.inl (Or.inl R.right_path.right_mem))
      right_ray := keepRay R.left_ray (fun _ h => Or.inl (Or.inl (Or.inr h))) (Or.inr hT.right_mem)
      distinct_ends := R.distinct_ends.symm
      leftSection := R.rightSection
      rightSection := T
      middleSection := R.middleSection
      left_path := hu₁.symm ▸ R.right_path.of_le ((le_subgraphUnion_left R.right_path.le R.middle_path.le).trans hLe)
      right_path := hv₁.symm ▸ hT.of_le hTe
      middle_path := R.middle_path.symm.of_le ((le_subgraphUnion_right R.right_path.le R.middle_path.le).trans hLe)
      sections_disjoint := (hTD 4 (by decide)).symm
      left_inter := R.right_inter
      right_inter := fun _ h => hTB ⟨h.2,Or.inr h.1⟩ }
  refine ⟨M,F',R',fun i hi => (hMp i hi).1,hS,rfl,F.root_zero,?_,?_,rfl,hv₁,?_⟩
  · change V(F.cycle) ∪ V(R.rightRay) ∪ V(R.leftRay) ∪ V(R.middleSection) =
      V(F.cycle) ∪ V(R.leftRay) ∪ V(R.rightRay) ∪ V(R.middleSection)
    ac_rfl
  · intro i hi
    fin_cases i
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,hu₁⟩
    · exact (hi rfl).elim
  · intro i
    fin_cases i <;> rfl

private def alternateLinkage {G : Graph V E} {A B : Set V} (Λ : OrderedLinkage G A B 5) :
    OrderedLinkage G A B 5 where
  length i := Λ.length (alternateIndex i)
  vertex i := Λ.vertex (alternateIndex i)
  mem_graph i := Λ.mem_graph (alternateIndex i)
  mem_source i := Λ.mem_source (alternateIndex i)
  mem_target i := Λ.mem_target (alternateIndex i)

private theorem alternateLinkage_chain {G : Graph V E} {A B : Set V} (Λ : OrderedLinkage G A B 5)
    {x y : V} {l : List (V × V)} (hc : Λ.BridgeChain x y l) : (alternateLinkage Λ).BridgeChain x y l := by
  have hframe : (alternateLinkage Λ).frame = Λ.frame := by
    suffices (⋃ i, range ((alternateLinkage Λ).vertex i)) = ⋃ i, range (Λ.vertex i) by
      unfold OrderedLinkage.frame
      rw [this]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨alternateIndex i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := alternateIndex.surjective i
      exact ⟨j,hi⟩
  refine ⟨hc.first,hc.last,fun t ht => ?_,hc.backwards.imp (fun _ _ h => ?_)⟩
  · unfold OrderedLinkage.Bridge
    rw [hframe]
    exact hc.paths t ht
  · obtain ⟨i,p,q,hpq,hp,hq⟩ := h
    obtain ⟨j,rfl⟩ := alternateIndex.surjective i
    exact ⟨j,p,q,hpq,hp,hq⟩

/-- When the third root follows the source and the bridge enters the
left section, the alternate leap strictly shortens the chain. -/
theorem shorter_chain_in_alternate_outer_leap
    (A : F.Arcs) (hk : 3 ≤ k)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hActual : ∀ i, ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a b y : V} {l : List (V × V)}
    (ha : a ∈ S.Ω.interval (L.right 2) (L.right 1))
    (hw : F.root 2 ∈ S.Ω.interval a (L.right 1))
    (haB : a ∉ R.targets) (hy : y ∈ R.targets) (hb : b ∈ V(R.leftSection))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    (hchain : Λ.BridgeChain a y ((a,b) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a,b) :: l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5)
      (c : V) (l' : List (V × V)),
      ((L.left 1,c) :: l').length < ((a,b) :: l).length ∧
      (∀ i, 1 < i → M.path i = L.path i) ∧
      F'.cycle = F.cycle ∧ F'.root 2 = L.left 0 ∧ L.left 1 ∈ M.augmentationSources ∧ y ∈ R'.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (L.left 1) y ((L.left 1,c) :: l') ∧
      (∀ i j, Λ'.vertex i j ≠ L.left 1) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  rcases l with _ | ⟨⟨s,c⟩,l⟩
  · have e : b = y := by simpa using hchain.last
    obtain ⟨j,hj⟩ := (hΛ 3).symm ▸ (show y ∈ V(R.leftSection) from e ▸ hb)
    exact (hfy 3 j hj).elim
  obtain ⟨i,p,q,hpq,hbq,hsp⟩ := (List.isChain_cons_cons.mp hchain.backwards).1
  change b = Λ.vertex i q at hbq
  change s = Λ.vertex i p at hsp
  obtain ⟨j,hj⟩ := (hΛ 3).symm ▸ hb
  have ei : i = 3 := congrArg Sigma.fst
    (hinj (a₁ := ⟨i,q⟩) (a₂ := ⟨3,j⟩) (hbq.symm.trans hj.symm))
  subst i
  have ej : q = j := eq_of_heq (Sigma.mk.inj_iff.mp
    (hinj (a₁ := ⟨3,q⟩) (a₂ := ⟨3,j⟩) (hbq.symm.trans hj.symm))).2
  subst j b s
  have hlen : ((L.left 1,c) :: l).length <
      ((a,Λ.vertex 3 q) :: (Λ.vertex 3 p,c) :: l).length := by simp
  have haS : a ∈ L.augmentationSources := L.augmentationSources_eq.symm ▸ Or.inl ha.1.1
  have source : Λ.vertex 3 0 = L.left 1 :=
    (R.fromTo hk 3).eq_left_of_mem_X (hΛ 3 ▸ mem_range_self 0) ((Λ.mem_source 3 0).mpr rfl)
  have tip : Λ.vertex 3 (Fin.last (Λ.length 3)) = R.leftEnd :=
    (R.fromTo hk 3).eq_right_of_mem_Y (hΛ 3 ▸ mem_range_self _) ((Λ.mem_target 3 _).mpr rfl)
  obtain ⟨Q,hQ,hQi⟩ := hchain.paths (a,Λ.vertex 3 q) List.mem_cons_self
  obtain ⟨Γ,lead,hc,hstart,hfinish,hfree₁,hfree₂,hlead,hnew,hother,hwalk⟩ :=
    Λ.shorten_first_bridge_by_source_slide W hW hinj haS haB hy hfa hfy hpq hQ hQi hchain hskip
  obtain ⟨P,hP,hPorder⟩ := hwalk 3
  let T := walkSubgraph P
  have hT : IsGraphPathWithEnds S.G T a R.leftEnd :=
    hstart ▸ hfinish.trans tip ▸ isGraphPathWithEnds_walkSubgraph hP
  have hTV : V(T) = range (Γ.vertex 3) := by
    rw [vertexSet_walkSubgraph,hPorder]
    exact Set.ext fun _ => List.mem_ofFn
  have contact {z : V} (hz : z ∈ V(T)) (hf : z ∈ Λ.frame) :
      z = a ∨ z ∈ V(R.paths 3) := by
    have hr : z ∈ range (Γ.vertex 3) := hTV ▸ hz
    have hm := List.mem_ofFn.mpr hr
    rw [hnew,List.mem_append] at hm
    rcases hm with hl | h
    · by_cases he : z = a
      · exact Or.inl he
      · have hb : z = Λ.vertex 3 q := by
          by_contra! hn
          exact hQi z (hlead z hl) he hn hf
        exact Or.inr (hb.symm ▸ (hΛ 3 ▸ mem_range_self q))
    · exact Or.inr (hΛ 3 ▸ List.mem_ofFn.mp (List.mem_of_mem_drop h))
  have hTD (i : Fin 5) (hi : i ≠ 3) : Disjoint V(T) V(R.paths i) := by
    refine Set.disjoint_left.mpr fun z hz hzi => ?_
    obtain ⟨r,hr⟩ := (hΛ i).symm ▸ hzi
    rcases contact hz (Or.inr (mem_iUnion.mpr ⟨i,r,hr⟩)) with e | h
    · exact hfa i r (hr.trans e)
    · exact Set.disjoint_left.mp (R.disjoint hk hi.symm) h hzi
  have hTB : V(T) ∩ R.targets ⊆ {R.leftEnd} := by
    rintro z ⟨hz,hb⟩
    obtain ⟨j,rfl⟩ := hTV ▸ hz
    exact ((congrArg (Γ.vertex 3) ((Γ.mem_target 3 j).mp hb)).trans hfinish).trans tip
  have hTS : V(T) ∩ L.augmentationSources ⊆ {a} := by
    rintro z ⟨hz,hs⟩
    obtain ⟨j,rfl⟩ := hTV ▸ hz
    exact (congrArg (Γ.vertex 3) ((Γ.mem_source 3 j).mp hs)).trans hstart
  obtain ⟨M,F',R',hp,hA,hC,hroot,hB,hpaths,hpath₄,hroot₄,htips⟩ :=
    R.frame_of_alternate_outer_section A hk ha hw hT hTS hTB hTD
      (fun e => hfa 3 0 (source.trans e.symm))
  let D := alternateLinkage Γ
  have hin (i : Fin 5) (hi : i ≠ 4) : alternateIndex i ≠ 3 := by
    fin_cases i <;> first | decide | exact (hi rfl).elim
  have hΛ' (i : Fin 5) : range (D.vertex i) = V(R'.paths i) := by
    rcases eq_or_ne i 4 with rfl | e
    · exact hTV.symm.trans (congrArg Graph.vertexSet hpath₄.symm)
    · rw [(hpaths i e).1, ← hΛ]
      change range (Γ.vertex (alternateIndex i)) = range (Λ.vertex (alternateIndex i))
      ext z
      exact List.mem_ofFn.symm.trans (by rw [hother _ (hin i e)]; exact List.mem_ofFn)
  have hActual' (i : Fin 5) : ∃ U : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
      U.IsSimple ∧ U.support = List.ofFn (D.vertex i) := by
    rcases eq_or_ne i 4 with rfl | e
    · rw [hpath₄,hroot₄,htips]
      change ∃ U : GraphWalk (walkSubgraph P) a R.leftEnd,
        U.IsSimple ∧ U.support = List.ofFn (Γ.vertex 3)
      rw [← hstart,← (hfinish.trans tip)]
      obtain ⟨U,hs,_⟩ := exists_walk_walkSubgraph P
      refine ⟨U,?_,hs.trans hPorder⟩
      change U.support.Nodup
      rwa [hs]
    · rw [(hpaths i e).1,(hpaths i e).2,htips]
      change ∃ U : GraphWalk (R.paths (alternateIndex i)) (R.roots (alternateIndex i)) (R.tips (alternateIndex i)),
        U.IsSimple ∧ U.support = List.ofFn (Γ.vertex (alternateIndex i))
      rw [hother _ (hin i e)]
      exact hActual (alternateIndex i)
  have hcl := alternateLinkage_chain Γ hc
  refine ⟨M,F',R',?_⟩
  rw [hA,hB]
  exact ⟨D,c,l,hlen,hp,hC,hroot,(R.fromTo hk 3).left_mem_X,hy,hΛ',source ▸ hcl,
    fun i j => source ▸ hfree₁ (alternateIndex i) j,fun i j => hfree₂ (alternateIndex i) j,hActual'⟩

end Leap.CircuitFrame.RayPair

end Paper2.ExtKNTW18Leaps
