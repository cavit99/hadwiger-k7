module

public import Paper2.ExtKNTW18Leaps.DiverseLinkage
public import Paper2.ExtKNTW18Leaps.TerminalExchange
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section3c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S (k + 1)}

/-- A forward bridge starting in the outer boundary gap can reach the
outermost bump or the first circuit spoke. The other two spokes give
obstructions when combined with the circuit's middle attachment. -/
theorem Arcs.outside_gap_bridge_endpoint {F : L.CircuitFrame} (A : F.Arcs)
    (hk : 3 ≤ k + 1) (hno : ¬ HasSocietyObstruction S)
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (haS : ∀ i, a ∉ V(F.spoke i))
    (hQi : Disjoint (V(Q) \ {a, b}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)))
    (hb : b ∈ V(L.path 1) ∪ V(F.spoke 0) ∪ V(F.spoke 1) ∪ V(F.spoke 2)) :
    b ∈ V(L.path 1) ∪ V(F.spoke 0) := by
  obtain ⟨M, hfeet, hcross, hpaths⟩ := A.exists_crossing_reroute
  have hleft (i : Fin (k + 1 + 1)) : M.left i = L.left i := congrFun hfeet _
  have hright (i : Fin (k + 1 + 1)) : M.right i = L.right i := congrFun hfeet _
  have hFrame : M.frame ⊆ L.ordinaryFrame ∪ V(A.crossingBump) := by
    rintro z (hz | hz)
    · exact Or.inl (Or.inl hz)
    · obtain ⟨i, hp⟩ := mem_iUnion.mp hz
      rcases eq_or_ne i 0 with rfl | hi
      · exact Or.inr (hcross ▸ hp)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hpaths i hi ▸ hp⟩))
  let span := L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)
  have hSpan : L.ordinaryFrame ∪ V(A.crossingBump) ⊆ span := by
    rw [A.crossingBump_vertices]
    rintro z (h | (h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (mem_iUnion.mpr ⟨0, h⟩)
    · exact Or.inl (Or.inr (A.crossing_path.le.vertexSet_mono h))
    · exact Or.inr (mem_iUnion.mpr ⟨1, h⟩)
  have haO : a ∈ L.ordinaryFrame := Or.inl ha.1.1
  have ha₀ : a ∉ V(M.path 0) := by
    intro h
    rcases A.crossingBump_contact ⟨hcross ▸ h, haO⟩ with e | e
    · exact haS 0 ((e.trans F.root_zero.symm).symm ▸ (F.path 0).1.left_mem)
    · exact haS 1 ((e.trans F.root_one.symm).symm ▸ (F.path 1).1.left_mem)
  have haM : a ∈ S.Ω.interval (M.right 1) (M.left 1) := by rwa [hleft, hright]
  have hw : M.MiddleContact 1 (Fin.last (k + 1)) (F.root 2) := by
    rcases F.root_two with h | ⟨i, hi, hl, hp⟩
    · exact Or.inl (by rwa [Leap.middleBoundary, hleft, hleft, hright, hright])
    · refine Or.inr ⟨i, hi, hl, ?_⟩
      rwa [hpaths i (fun e => (not_lt_of_ge (Fin.zero_le _)) (e ▸ hi))]
  have clean {P : Graph V E} {v w : V}
      (h : V(P) ∩ (L.ordinaryFrame ∪ V(A.crossingBump)) ⊆ {v, w}) :
      Disjoint (V(P) \ {v, w}) M.frame :=
    Set.disjoint_left.mpr fun _ hz hf => hz.2 (h ⟨hz.1, hFrame hf⟩)
  rcases hb with (hb | hb) | hb
  · exact hb
  · obtain ⟨H, hH, hHV, hHF⟩ := A.leftAttachment
    have hHX {z : V} (hz : z ∈ V(H)) : z ∉ V(F.spoke 1) := by
      intro hf
      rcases hHV hz with hl | hl
      · exact A.second_tip_not_mem_left ((F.path 1).eq_right_of_mem_Y hf
          (A.left_path.le.vertexSet_mono hl) ▸ hl)
      · exact Set.disjoint_left.mp (F.disjoint (by decide : (1 : Fin 3) ≠ 2)) hf hl
    have hQH : Disjoint V(Q) V(H) := by
      refine Set.disjoint_left.mpr fun z hz hH' => ?_
      have hHspan : z ∈ span := (hHV hH').elim
        (fun h => Or.inl (Or.inr (A.left_path.le.vertexSet_mono h)))
        (fun h => Or.inr (mem_iUnion.mpr ⟨2, h⟩))
      by_cases h : z = a ∨ z = b
      · rcases h with rfl | rfl
        · exact (hHF ⟨hH', Or.inl haO⟩).elim
            (fun e => haS 0 (e.symm ▸ (F.path 0).1.right_mem))
            (fun e => haS 2 (e.symm ▸ (F.path 2).1.left_mem))
        · exact hHX hH' hb
      · exact Set.disjoint_left.mp hQi ⟨hz, h⟩ hHspan
    have hC := A.crossing_path.le.trans F.circuit.1
    have hL := (F.path 0).1.le
    have hR := (F.path 1).1.le
    have h₀ : F.spoke 0 ≤ M.path 0 := by
      rw [hcross]
      exact (le_subgraphUnion_left hL hC).trans (le_subgraphUnion_left (subgraphUnion_le hL hC) hR)
    have h₁ : F.spoke 1 ≤ M.path 0 := by
      rw [hcross]
      exact le_subgraphUnion_right (subgraphUnion_le hL hC) hR
    have spokePath {i : Fin 3} {r : V} (h : F.spoke i ≤ M.path 0) (hr : r = F.root i) :
        IsGraphPathWithEnds (M.path 0) (F.spoke i) r (F.tip i) := by
      subst r
      obtain ⟨_, W, hs, hv, he⟩ := (F.path i).1
      exact ⟨h, W, hs, hv, he⟩
    have hS₀ := spokePath h₀ ((hleft 0).trans F.root_zero.symm)
    have hS₁ := spokePath h₁ ((hright 0).trans F.root_one.symm)
    obtain ⟨P, hP, _, hp⟩ := hS₁.exists_subpath hS₁.left_mem hb
    have hQ' := hQi.mono_right (hFrame.trans hSpan)
    rw [pair_comm] at hQ'
    exact (hno (M.obstruction_of_outer_gap_attachment hk hp hS₀
      ((F.disjoint (by decide : (1 : Fin 3) ≠ 0)).mono_left hP.vertexSet_mono)
      hQ.symm hH hQH hQ' (clean hHF) haM ha₀ hw)).elim
  · obtain ⟨T, hTsub, _, hT⟩ := (F.path 2).1.exists_subpath hb (F.path 2).1.left_mem
    obtain ⟨P, hP, hPsub⟩ := Society.exists_path_subset_union_of_paths hQ hT
    have hTcross : Disjoint V(T) V(A.crossingBump) := by
      rw [A.crossingBump_vertices]
      have hd (j : Fin 3) (hj : (2 : Fin 3) ≠ j) :=
        (F.disjoint hj).mono_left hTsub.vertexSet_mono
      refine ((hd 0 (by decide)).union_right ?_).union_right (hd 1 (by decide))
      exact Set.disjoint_left.mpr fun _ hz hc => A.third_tip_not_mem_crossing
        ((F.path 2).eq_right_of_mem_Y (hTsub.vertexSet_mono hz)
          (A.crossing_path.le.vertexSet_mono hc) ▸ hc)
    have hPframe : Disjoint (V(P) \ {a, F.root 2}) M.frame := by
      refine Set.disjoint_left.mpr fun z hz hf => ?_
      have step (h : z ∈ V(F.spoke 2)) : False := by
        rcases hFrame hf with ho | hc
        · exact hz.2 (Or.inr ((F.path 2).eq_left_of_mem_X h ho))
        · have hb' : z ∈ V(T) := by
            rcases hPsub hz.1 with hQ' | hT'
            · have h' : z = a ∨ z = b := by
                by_contra hn
                exact Set.disjoint_left.mp hQi ⟨hQ', hn⟩ (hSpan (hFrame hf))
              rcases h' with rfl | rfl
              · exact (hz.2 (Or.inl rfl)).elim
              · exact hT.left_mem
            · exact hT'
          exact Set.disjoint_left.mp hTcross hb' hc
      rcases hPsub hz.1 with h | h
      · by_cases he : z = b
        · exact step (he.symm ▸ hb)
        · exact Set.disjoint_left.mp hQi ⟨h, fun hm => hm.elim (fun e => hz.2 (Or.inl e)) he⟩
            (hSpan (hFrame hf))
      · exact step (hTsub.vertexSet_mono h)
    exact (hno (M.obstruction_of_outer_boundary_middle_bridge hk hP haM ha₀ hw hPframe)).elim

/-- Reversing the ordinary order gives the corresponding restriction
for a bridge from the inner boundary gap. -/
theorem Arcs.inside_gap_bridge_endpoint {F : L.CircuitFrame} (A : F.Arcs)
    (hk : 3 ≤ k + 1) (hno : ¬ HasSocietyObstruction S)
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ S.Ω.interval (L.left (Fin.last (k + 1))) (L.right (Fin.last (k + 1))))
    (haS : ∀ i, a ∉ V(F.spoke i))
    (hQi : Disjoint (V(Q) \ {a, b}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)))
    (hb : b ∈ V(L.path (Fin.last (k + 1))) ∪ V(F.spoke 0) ∪ V(F.spoke 1) ∪ V(F.spoke 2)) :
    b ∈ V(L.path (Fin.last (k + 1))) ∪ V(F.spoke 1) := by
  have hO := L.flip_outside hk
  have hspan : L.flip.ordinaryFrame ∪ V((F.flipFrame hk).cycle) ∪ ⋃ i, V((F.flipFrame hk).spoke i) ⊆
      L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i) := by
    rintro z ((h | h) | h)
    · exact Or.inl (Or.inl (L.flip_ordinaryFrame ▸ h))
    · exact Or.inl (Or.inr h)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨flipTipIndex i, hi⟩)
  have hb' : b ∈ V(L.flip.path 1) ∪ V((F.flipFrame hk).spoke 0) ∪ V((F.flipFrame hk).spoke 1) ∪
      V((F.flipFrame hk).spoke 2) := by
    rw [hO.1]
    rcases hb with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
  have hg : a ∈ S.Ω.interval (L.flip.right 1) (L.flip.left 1) := by rwa [hO.2.1, hO.2.2]
  have h := (A.flipArcs hk).outside_gap_bridge_endpoint hk hno hQ hg
    (fun i => haS (flipTipIndex i)) (hQi.mono_right hspan) hb'
  rw [hO.1] at h
  exact h


variable {F : L.CircuitFrame} (R : F.RayPair)
variable {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}

/-- If the terminal vertex belongs to the outside bump, the two gap
restrictions apply directly to the first bridge of an augmentation. -/
theorem RayPair.first_bridge_gap_endpoint (A : F.Arcs) (hk : 3 ≤ k + 1)
    (hno : ¬ HasSocietyObstruction S)
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {a b y : V} {l : List (V × V)} (hc : Λ.BridgeChain a y ((a, b) :: l))
    (hy : y ∈ R.targets) (hy₁ : y ∈ V(L.path 1))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y) :
    (a ∈ S.Ω.interval (L.right 1) (L.left 1) → b ∈ V(L.path 1) ∪ V(F.spoke 0)) ∧
    (a ∈ S.Ω.interval (L.left (Fin.last (k + 1))) (L.right (Fin.last (k + 1))) →
      b ∈ V(F.spoke 1)) := by
  have h₁ : (1 : Fin (k + 1 + 1)).val = 1 := by
    change 1 % (k + 1 + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁k : (1 : Fin (k + 1 + 1)) < Fin.last (k + 1) := by
    change (1 : Fin (k + 1 + 1)).val < k + 1
    omega
  obtain ⟨Q, hQ, hQi⟩ := hc.paths (a, b) List.mem_cons_self
  have hclean : Disjoint (V(Q) \ {a, b}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)) :=
    Set.disjoint_left.mpr fun z hz hf => hQi z hz.1 (fun e => hz.2 (Or.inl e))
      (fun e => hz.2 (Or.inr e)) (R.covers_circuit_frame hΛ hf)
  have haS (i : Fin 3) (hs : a ∈ V(F.spoke i)) : False := by
    fin_cases i
    · obtain ⟨j, hj⟩ := (hΛ 0).symm ▸ hs
      exact hfa 0 j hj
    · obtain ⟨j, hj⟩ := (hΛ 1).symm ▸ hs
      exact hfa 1 j hj
    · obtain ⟨j, hj⟩ := (hΛ 2).symm ▸ hs
      exact hfa 2 j hj
  have hb : b ∈ V(L.path 1) ∪ V(F.spoke 0) ∪ V(F.spoke 1) ∪ V(F.spoke 2) := by
    cases l with
    | nil =>
      have e : b = y := by simpa using hc.last
      exact Or.inl (Or.inl (Or.inl (e.symm ▸ hy₁)))
    | cons t l =>
      obtain ⟨i, p, q, _, h, _⟩ := (List.isChain_cons_cons.mp hc.backwards).1
      change b = Λ.vertex i q at h
      have hs : b ∈ V(R.paths i) := h.symm ▸ ((hΛ i) ▸ mem_range_self q)
      fin_cases i
      · exact Or.inl (Or.inl (Or.inr hs))
      · exact Or.inl (Or.inr hs)
      · exact Or.inr hs
      · exact Or.inl (Or.inl (Or.inl (R.left_path.le.vertexSet_mono hs)))
      · exact Or.inl (Or.inl (Or.inl (R.right_path.le.vertexSet_mono hs)))
  refine ⟨fun ha => A.outside_gap_bridge_endpoint hk hno hQ ha haS hclean hb, ?_⟩
  intro ha
  have hbₖ : b ∉ V(L.path (Fin.last (k + 1))) := by
    intro h
    have e : b = a := R.first_bridge_inter_nonouter_bump hΛ h₁k hc hy hfy hQi
      ⟨hQ.right_mem, h⟩
    rcases (L.bump (Fin.last (k + 1))).2 ⟨e ▸ h, ha.1.1⟩ with ef | ef
    · exact S.Ω.not_mem_interval_left _ _ (ef ▸ ha)
    · exact S.Ω.not_mem_interval_right _ _ (ef ▸ ha)
  have hb₁ : b ∉ V(L.path 1) := by
    intro hb₁
    obtain ⟨M, hfeet, hcross, hpaths⟩ := A.exists_crossing_reroute
    have hleft (i : Fin (k + 1 + 1)) : M.left i = L.left i := congrFun hfeet _
    have hright (i : Fin (k + 1 + 1)) : M.right i = L.right i := congrFun hfeet _
    have h₀₁ : (0 : Fin (k + 1 + 1)) < 1 := by change 0 < (1 : Fin (k + 1 + 1)).val; omega
    have h₀k := h₀₁.trans h₁k
    have h₁M : M.path 1 = L.path 1 := hpaths 1 h₀₁.ne'
    have hkM : M.path (Fin.last (k + 1)) = L.path (Fin.last (k + 1)) := hpaths _ h₀k.ne'
    have hframe : M.frame ⊆ L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i) := by
      rintro z (hz | hz)
      · exact Or.inl (Or.inl (Or.inl hz))
      · obtain ⟨i, hp⟩ := mem_iUnion.mp hz
        rcases eq_or_ne i 0 with rfl | hi
        · rw [hcross, A.crossingBump_vertices] at hp
          rcases hp with (h | h) | h
          · exact Or.inr (mem_iUnion.mpr ⟨0, h⟩)
          · exact Or.inl (Or.inr (A.crossing_path.le.vertexSet_mono h))
          · exact Or.inr (mem_iUnion.mpr ⟨1, h⟩)
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hpaths i hi ▸ hp⟩)))
    have haₖ : a ∉ V(M.path (Fin.last (k + 1))) := by
      rw [hkM]
      intro h
      rcases (L.bump (Fin.last (k + 1))).2 ⟨h, ha.1.1⟩ with e | e
      · exact S.Ω.not_mem_interval_left _ _ (e ▸ ha)
      · exact S.Ω.not_mem_interval_right _ _ (e ▸ ha)
    have ha₀ : a ∉ V(M.path 0) := by
      intro h
      rcases A.crossingBump_contact ⟨hcross ▸ h, Or.inl ha.1.1⟩ with e | e
      · exact haS 0 ((e.trans F.root_zero.symm).symm ▸ (F.path 0).1.left_mem)
      · exact haS 1 ((e.trans F.root_one.symm).symm ▸ (F.path 1).1.left_mem)
    have hbM : b ∈ V(M.path 1) := h₁M.symm ▸ hb₁
    obtain ⟨P, r, hP, hPsub, hr⟩ := M.exists_jump_stub hbM
    obtain ⟨T, hT, hTbar⟩ := M.jump_stub_at_boundary ha.1.1
    have hd {i : Fin (k + 1 + 1)} (h : a ∉ V(M.path i)) : Disjoint V(T) V(M.path i) :=
      hTbar.symm ▸ Set.disjoint_singleton_left.mpr h
    have hc : S.Ω.IsClockwiseSeq
        [M.left 1, M.left (Fin.last (k + 1)), M.right (Fin.last (k + 1)), M.right 1] := by
      apply clockwise_map_of_increasing M.clockwise
        (I := [leapLeft 1, leapLeft (Fin.last (k + 1)), leapRight (Fin.last (k + 1)), leapRight 1])
      apply List.isChain_iff_pairwise.mp
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
        Leap.left_val, Leap.right_val h₀₁.ne', Leap.right_val h₀k.ne', Fin.val_last, h₁]
      omega
    have hr' : r ∈ S.Ω.interval (M.right (Fin.last (k + 1))) (M.left (Fin.last (k + 1))) := by
      rcases hr with rfl | rfl
      · exact S.Ω.mem_interval_rotate_right
          (S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
      · exact S.Ω.mem_interval_rotate_left
          (S.Ω.mem_interval_of_lt hc (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    exact hno (M.obstruction_of_frame_bridge (by omega) h₀k.ne' hQ
      (hclean.mono_right hframe) hT hP (hd ha₀)
      ((M.disjoint h₀₁.ne').mono_left hPsub.vertexSet_mono) (hd haₖ)
      ((M.disjoint h₁k.ne).mono_left hPsub.vertexSet_mono)
      (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨by rwa [hleft, hright], hr'⟩)))
  apply (A.inside_gap_bridge_endpoint hk hno hQ ha haS hclean ?_).resolve_left hbₖ
  rcases hb with ((h | h) | h) | h
  · exact (hb₁ h).elim
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame
