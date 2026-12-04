module

public import Paper2.ExtKNTW18Leaps.GapEndpoints
public import Paper2.ExtKNTW18Leaps.FrameShortening
import Paper2.ExtKNTW18Leaps.LeapRerouting
import GraphMinor.GM09.Section2c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S (k + 1)} {F : L.CircuitFrame}
variable (R : F.RayPair)
variable {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}

/-- Sliding the crossing foot in the inner gap leaves the ordinary bumps,
the circuit, and the rays in place. The resulting chain starts at the
vacated crossing foot. -/
theorem shorten_by_sliding_inner_root (A : F.Arcs) (hk : 3 ≤ k + 1)
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hOldWalk : ∀ i, ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a c y : V}
    (ha : a ∈ L.augmentationSources) (haB : a ∉ R.targets) (hy : y ∈ R.targets)
    (hg : a ∈ S.Ω.interval (L.left (Fin.last (k + 1))) (L.right (Fin.last (k + 1))))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    {p q : Fin (Λ.length 1 + 1)} (hpq : p < q) {l : List (V × V)}
    (hchain : Λ.BridgeChain a y ((a, Λ.vertex 1 q) :: (Λ.vertex 1 p, c) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, Λ.vertex 1 q) :: (Λ.vertex 1 p, c) :: l =
      l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S (k + 1)) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5),
      M.right 0 = a ∧ (∀ i, i ≠ 0 → M.path i = L.path i) ∧
      M.augmentationSources = L.augmentationSources ∧
      F'.cycle = F.cycle ∧ F'.tip = F.tip ∧ F'.root 2 = F.root 2 ∧
      R'.leftRay = R.leftRay ∧ R'.rightRay = R.rightRay ∧ R'.targets = R.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (F.root 1) y ((F.root 1, c) :: l) ∧
      (∀ i j, Λ'.vertex i j ≠ F.root 1) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  have source₁ : Λ.vertex 1 0 = F.root 1 := by
    apply (R.fromTo hk 1).eq_left_of_mem_X
    · exact (hΛ 1) ▸ mem_range_self 0
    · exact (Λ.mem_source 1 0).mpr rfl
  have tip₁ : Λ.vertex 1 (Fin.last (Λ.length 1)) = F.tip 1 := by
    apply (R.fromTo hk 1).eq_right_of_mem_Y
    · exact (hΛ 1) ▸ mem_range_self _
    · exact (Λ.mem_target 1 _).mpr rfl
  obtain ⟨Q, hQ, hQi⟩ := hchain.paths (a, Λ.vertex 1 q) List.mem_cons_self
  change ∀ z ∈ V(Q), z ≠ a → z ≠ Λ.vertex 1 q → z ∉ Λ.frame at hQi
  obtain ⟨Λ', lead, hc, hstart, hfinish, hfree₁, hfree₂, hlead, hnew, hother, hwalk⟩ :=
    Λ.shorten_first_bridge_by_source_slide W hW hinj ha haB hy hfa hfy hpq hQ hQi hchain hskip
  obtain ⟨P, hP, hPorder⟩ := hwalk 1
  let T := walkSubgraph P
  have hT : IsGraphPathWithEnds S.G T a (F.tip 1) :=
    hstart ▸ hfinish.trans tip₁ ▸ isGraphPathWithEnds_walkSubgraph hP
  have hTV : V(T) = range (Λ'.vertex 1) := by
    rw [vertexSet_walkSubgraph, hPorder]
    exact Set.ext fun _ => List.mem_ofFn
  have hq : 0 < q := (Fin.zero_le p).trans_lt hpq
  have hsplit {z : V} (hz : z ∈ V(T)) :
      z ∈ V(Q) ∨ ∃ j : Fin (Λ.length 1 + 1), q ≤ j ∧ Λ.vertex 1 j = z := by
    rw [hTV] at hz
    have hm : z ∈ List.ofFn (Λ'.vertex 1) := List.mem_ofFn.mpr hz
    rw [hnew, List.mem_append] at hm
    rcases hm with h | h
    · exact Or.inl (hlead _ h)
    obtain ⟨j, hj, he⟩ := List.mem_drop_iff_getElem.mp h
    rw [List.getElem_ofFn] at he
    simp only [List.length_ofFn] at hj
    exact Or.inr ⟨⟨q.val + j, by omega⟩, Nat.le_add_right _ _, he⟩
  have old_on_spoke {j : Fin (Λ.length 1 + 1)} :
      Λ.vertex 1 j ∈ V(F.spoke 1) := (hΛ 1) ▸ mem_range_self j
  have after_root {j : Fin (Λ.length 1 + 1)} (hj : q ≤ j) :
      Λ.vertex 1 j ∉ L.ordinaryFrame := by
    intro h
    have he := ((F.path 1).eq_left_of_mem_X old_on_spoke h).trans source₁.symm
    have e := eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨1, j⟩) (a₂ := ⟨1, 0⟩) he)).2
    exact ((hq.trans_le hj).ne' e)
  have haOrd : a ∈ L.ordinaryFrame := by
    rcases ha with h | e | e
    · exact h.1
    · exact Or.inl (e.symm ▸ (L.bump 1).1.2.2.1)
    · exact Or.inl (e.symm ▸ (L.bump 1).1.2.2.2)
  have hTpath : IsFromToPathWithEnds S.G T L.ordinaryFrame V(F.cycle) a (F.tip 1) := by
    refine ⟨hT, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.left_mem, haOrd⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.right_mem, (F.path 1).right_mem_Y⟩)⟩
    · rintro z ⟨hz, ho⟩
      rcases hsplit hz with h | ⟨j, hj, rfl⟩
      · by_contra hn
        exact hQi z h hn (fun e => after_root (j := q) le_rfl (e ▸ ho))
          (R.covers_circuit_frame hΛ (Or.inl (Or.inl ho)))
      · exact (after_root hj ho).elim
    · rintro z ⟨hz, hv⟩
      rcases hsplit hz with h | ⟨j, _, rfl⟩
      · have hza : z ≠ a := fun he => haB (Or.inl (Or.inl (Or.inl (he ▸ hv))))
        by_cases e : z = Λ.vertex 1 q
        · exact (F.path 1).eq_right_of_mem_Y (e.symm ▸ old_on_spoke) hv
        · exact (hQi z h hza e (R.covers_circuit_frame hΛ (Or.inl (Or.inr hv)))).elim
      · exact (F.path 1).eq_right_of_mem_Y old_on_spoke hv
  have hTdis {i : Fin 3} (h : i ≠ 1) : Disjoint V(T) V(F.spoke i) := by
    refine Set.disjoint_left.mpr fun z hz hi => ?_
    rcases hsplit hz with he | ⟨j, _, rfl⟩
    · have hza : z ≠ a := by
        intro e
        subst z
        fin_cases i
        · obtain ⟨j, hj⟩ := (hΛ 0).symm ▸ hi
          exact hfa 0 j hj
        · exact h rfl
        · obtain ⟨j, hj⟩ := (hΛ 2).symm ▸ hi
          exact hfa 2 j hj
      exact hQi z he hza
        (fun e => Set.disjoint_left.mp (F.disjoint h) hi (e.symm ▸ old_on_spoke))
        (R.covers_circuit_frame hΛ (Or.inr (mem_iUnion.mpr ⟨i, hi⟩)))
    · exact Set.disjoint_left.mp (F.disjoint h) hi old_on_spoke
  have h₁ : (1 : Fin (k + 1 + 1)).val = 1 := by
    change 1 % (k + 1 + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₀₁ : (0 : Fin (k + 1 + 1)) < 1 := by
    change 0 < (1 : Fin (k + 1 + 1)).val
    omega
  have hk₀ : (Fin.last (k + 1) : Fin (k + 1 + 1)) ≠ 0 := by simp
  let U := subgraphUnion S.G (F.spoke 0) A.crossing
  have hU : IsGraphPathWithEnds S.G U (L.left 0) (F.tip 1) := by
    rw [← F.root_zero]
    apply (F.path 0).1.subgraphUnion (A.crossing_path.mono F.circuit.1)
    exact subset_antisymm (fun _ h => (F.path 0).eq_right_of_mem_Y h.1
      (A.crossing_path.le.vertexSet_mono h.2))
      (singleton_subset_iff.mpr ⟨(F.path 0).1.right_mem, A.crossing_path.left_mem⟩)
  have hUOrd : V(U) ∩ L.ordinaryFrame ⊆ {L.left 0} := by
    rintro z ⟨hz | hz, ho⟩
    · exact ((F.path 0).eq_left_of_mem_X hz ho).trans F.root_zero
    · rcases A.crossingBump_contact ⟨Or.inl (Or.inr hz), ho⟩ with h | h
      · exact h
      · have e := (F.path 1).eq_right_of_mem_Y ((h.trans F.root_one.symm).symm ▸ (F.path 1).1.left_mem)
          (A.crossing_path.le.vertexSet_mono hz)
        exact (after_root (Fin.le_last q) ((e.trans tip₁.symm) ▸ ho)).elim
  have hUT : V(U) ∩ V(T) = {F.tip 1} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.right_mem, hT.right_mem⟩)
    rintro z ⟨hz | hz, ht⟩
    · exact (Set.disjoint_left.mp (hTdis (by decide : (0 : Fin 3) ≠ 1)) ht hz).elim
    · exact hTpath.eq_right_of_mem_Y ht (A.crossing_path.le.vertexSet_mono hz)
  have ha₀ : a ≠ L.left 0 := fun h => hfa 0 0 (by
    have hsrc := (R.fromTo hk 0).eq_left_of_mem_X
      (hΛ 0 ▸ mem_range_self 0) ((Λ.mem_source 0 0).mpr rfl)
    exact hsrc.trans (F.root_zero.trans h.symm))
  have hZ := hU.subgraphUnion hT.symm hUT
  have hBump : IsBump S (subgraphUnion S.G U T) (L.left 0) a := by
    refine ⟨⟨hZ, ha₀.symm, (L.bump 0).1.2.2.1, hg.1.1⟩, ?_⟩
    rintro z ⟨hz | hz, hb⟩
    · exact Or.inl (hUOrd ⟨hz, Or.inl hb⟩)
    · exact Or.inr (hTpath.eq_left_of_mem_X hz (Or.inl hb))
  have haBumps (i : Fin (k + 1 + 1)) (hi : i ≠ 0) : a ∉ V(L.path i) := by
    intro hp
    rcases (L.bump i).2 ⟨hp, hg.1.1⟩ with e | e
    · change a = L.left i at e
      have hle : i ≤ Fin.last (k + 1) := Fin.le_last _
      rcases lt_or_eq_of_le hle with hl | rfl
      · have hh : S.Ω.IsClockwiseSeq
            [L.left i, L.left (Fin.last (k + 1)), L.right 0, L.right (Fin.last (k + 1))] := by
          apply clockwise_map_of_increasing L.clockwise
            (I := [leapLeft i, leapLeft (Fin.last (k + 1)), leapRight 0,
              leapRight (Fin.last (k + 1))])
          apply List.isChain_iff_pairwise.mp
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
            Leap.left_val, Leap.right_zero, Leap.right_val hk₀, Fin.val_last] at *
          omega
        have hx : L.left i ∈ S.Ω.interval (L.right (Fin.last (k + 1))) (L.left (Fin.last (k + 1))) :=
          S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hh
            (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp))
        exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (e ▸ hg) hx
      · exact S.Ω.not_mem_interval_left _ _ (e ▸ hg)
    · change a = L.right i at e
      have hle : i ≤ Fin.last (k + 1) := Fin.le_last _
      rcases lt_or_eq_of_le hle with hl | rfl
      · have hh : S.Ω.IsClockwiseSeq
            [L.left (Fin.last (k + 1)), L.right (Fin.last (k + 1)), L.right i] := by
          apply clockwise_map_of_increasing L.clockwise
            (I := [leapLeft (Fin.last (k + 1)), leapRight (Fin.last (k + 1)), leapRight i])
          apply List.isChain_iff_pairwise.mp
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
            Leap.left_val, Leap.right_val hk₀, Leap.right_val hi, Fin.val_last] at *
          omega
        have hx : L.right i ∈ S.Ω.interval (L.right (Fin.last (k + 1))) (L.left (Fin.last (k + 1))) :=
          S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt hh
            (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
        exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (e ▸ hg) hx
      · exact S.Ω.not_mem_interval_right _ _ (e ▸ hg)
  have hdis (i : Fin (k + 1 + 1)) (hi : i ≠ 0) :
      Disjoint V(subgraphUnion S.G U T) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hp => ?_
    have hf : z ∈ L.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩)
    rcases hz with hz | hz
    · have e : z = L.left 0 := hUOrd ⟨hz, hf⟩
      have hr : L.left 0 ∈ V(L.path i) := by rwa [← e]
      exact Set.disjoint_left.mp (L.disjoint hi.symm) (L.bump 0).1.1.left_mem hr
    · exact haBumps i hi (hTpath.eq_left_of_mem_X hz hf ▸ hp)
  obtain ⟨M, _, hML, hMR, hrest⟩ := L.slide_last_crossing_foot hg hBump hdis
  have hOrd : M.ordinaryFrame = L.ordinaryFrame := by
    unfold Leap.ordinaryFrame
    congr 1
    exact iUnion_congr fun i => congrArg Graph.vertexSet (hrest i.1 i.2).1
  have hS : M.augmentationSources = L.augmentationSources := by
    rw [Leap.augmentationSources, Leap.augmentationSources, hOrd, (hrest 1 h₀₁.ne').1,
      (hrest 1 h₀₁.ne').2.1, (hrest 1 h₀₁.ne').2.2]
  let F' : M.CircuitFrame :=
    { cycle := F.cycle
      spoke := Function.update F.spoke 1 T
      root := Function.update F.root 1 a
      tip := F.tip
      circuit := F.circuit
      path := by
        intro i
        rw [hOrd]
        by_cases h : i = 1
        · subst i
          simpa only [Function.update_self] using hTpath
        · simpa only [Function.update_of_ne h] using F.path i
      disjoint := by
        intro i j hij
        by_cases hi : i = 1
        · subst i
          simpa only [Function.update_self, Function.update_of_ne hij.symm] using hTdis hij.symm
        by_cases hj : j = 1
        · subst j
          simpa only [Function.update_self, Function.update_of_ne hi] using (hTdis hi).symm
        simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using F.disjoint hij
      root_zero := by
        rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), F.root_zero, hML]
      root_one := (Function.update_self 1 a F.root).trans hMR.symm
      root_two := by
        rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        rcases F.root_two with h | ⟨i, hi, hj, h⟩
        · exact Or.inl (by simpa only [Leap.middleBoundary, (hrest 1 h₀₁.ne').2.1,
            (hrest 1 h₀₁.ne').2.2, (hrest _ hk₀).2.1, (hrest _ hk₀).2.2] using h)
        · exact Or.inr ⟨i, hi, hj, ((hrest i (h₀₁.trans hi).ne').1).symm ▸ h⟩
      cycle_contact := by rw [hOrd]; exact F.cycle_contact }
  have ray_disjoint {D : Graph V E} {z x : V} (h : F.Ray D z x) (hB : V(D) ⊆ R.targets) :
      F'.Ray D z x := by
    refine ⟨by rw [hOrd]; exact h.path, fun i => ?_, ((hrest 1 h₀₁.ne').1).symm ▸ h.outside⟩
    change Disjoint V(D) V(Function.update F.spoke 1 T i)
    by_cases e : i = 1
    · subst i
      rw [Function.update_self]
      refine Set.disjoint_left.mpr fun v hv ht => ?_
      rcases hsplit ht with he | ⟨j, _, rfl⟩
      · exact hQi v he (fun e => haB (e ▸ hB hv))
          (fun e => Set.disjoint_left.mp (h.disjoint 1) hv (e.symm ▸ old_on_spoke))
          (Or.inl (Or.inr (hB hv)))
      · exact Set.disjoint_left.mp (h.disjoint 1) hv old_on_spoke
    · rw [Function.update_of_ne e]
      exact h.disjoint i
  have hM₁ := hrest 1 h₀₁.ne'
  let R' : F'.RayPair :=
    { leftRay := R.leftRay
      rightRay := R.rightRay
      leftContact := R.leftContact
      rightContact := R.rightContact
      leftEnd := R.leftEnd
      rightEnd := R.rightEnd
      left_ray := ray_disjoint R.left_ray (fun _ h => Or.inl (Or.inl (Or.inr h)))
      right_ray := ray_disjoint R.right_ray (fun _ h => Or.inl (Or.inr h))
      distinct_ends := R.distinct_ends
      leftSection := R.leftSection
      rightSection := R.rightSection
      middleSection := R.middleSection
      left_path := by rw [hM₁.1, hM₁.2.1]; exact R.left_path
      right_path := by rw [hM₁.1, hM₁.2.2]; exact R.right_path
      middle_path := hM₁.1.symm ▸ R.middle_path
      sections_disjoint := R.sections_disjoint
      left_inter := R.left_inter
      right_inter := R.right_inter }
  have hΛ' (i : Fin 5) : range (Λ'.vertex i) = V(R'.paths i) := by
    by_cases e : i = 1
    · subst i
      change range (Λ'.vertex 1) = V(Function.update F.spoke 1 T 1)
      rw [Function.update_self]
      exact hTV.symm
    have hr : range (Λ'.vertex i) = range (Λ.vertex i) := by
      ext z
      change (∃ j, Λ'.vertex i j = z) ↔ (∃ j, Λ.vertex i j = z)
      rw [← List.mem_ofFn, ← List.mem_ofFn, hother i e]
    rw [hr, hΛ]
    fin_cases i
    · change V(F.spoke 0) = V(Function.update F.spoke 1 T 0)
      rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    · exact (e rfl).elim
    · change V(F.spoke 2) = V(Function.update F.spoke 1 T 2)
      rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    · rfl
    · rfl
  refine ⟨M, F', R', ?_⟩
  have hTargets : R'.targets = R.targets := rfl
  rw [hS, hTargets]
  have hRoot : F'.root 2 = F.root 2 := by
    change Function.update F.root 1 a 2 = F.root 2
    exact Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1) _ _
  refine ⟨Λ', hMR, fun i hi => (hrest i hi).1, rfl, rfl, rfl, hRoot, rfl, rfl, rfl, hΛ',
    source₁ ▸ hc, fun i j => source₁ ▸ hfree₁ i j, hfree₂, ?_⟩
  intro i
  by_cases e : i = 1
  · subst i
    obtain ⟨U, hU, _⟩ := exists_walk_walkSubgraph P
    have hs : U.IsSimple := by change U.support.Nodup; rw [hU]; exact hP
    have hp : R'.paths 1 = T := by
      change Function.update F.spoke 1 T 1 = T
      exact Function.update_self 1 T F.spoke
    have hr : R'.roots 1 = a := by
      change Function.update F.root 1 a 1 = a
      exact Function.update_self 1 a F.root
    have ht : R'.tips 1 = F.tip 1 := rfl
    rw [hp, hr, ht, ← hstart, ← hfinish.trans tip₁]
    exact ⟨U, hs, hU.trans hPorder⟩
  · have hp : R'.paths i = R.paths i := by
      fin_cases i
      · change Function.update F.spoke 1 T 0 = F.spoke 0
        exact Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1) _ _
      · exact (e rfl).elim
      · change Function.update F.spoke 1 T 2 = F.spoke 2
        exact Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1) _ _
      · rfl
      · rfl
    have hr : R'.roots i = R.roots i := by
      fin_cases i
      · change Function.update F.root 1 a 0 = F.root 0
        exact Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1) _ _
      · exact (e rfl).elim
      · exact hRoot
      · exact hM₁.2.1
      · exact hM₁.2.2
    have ht : R'.tips i = R.tips i := by fin_cases i <;> rfl
    rw [hp, hr, ht, hother i e]
    exact hOldWalk i

/-- The inner-gap case of the shortest-augmentation reduction. The
new first bridge misses every ordinary bump after the first one. -/
theorem shorter_chain_of_source_in_inner_gap (A : F.Arcs) (hk : 3 ≤ k + 1)
    (hno : ¬ HasSocietyObstruction S) (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hOldWalk : ∀ i, ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a b y : V} {l : List (V × V)}
    (ha : a ∈ L.augmentationSources) (haB : a ∉ R.targets) (hy : y ∈ R.targets)
    (hy₁ : y ∈ V(L.path 1))
    (hg : a ∈ S.Ω.interval (L.left (Fin.last (k + 1))) (L.right (Fin.last (k + 1))))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    (hc : Λ.BridgeChain a y ((a, b) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, b) :: l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S (k + 1)) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5)
      (c : V) (l' : List (V × V)) (Q : Graph V E),
      ((F.root 1, c) :: l').length < ((a, b) :: l).length ∧
      F'.cycle = F.cycle ∧ F'.root 2 = F.root 2 ∧ (∀ i, i ≠ 0 → M.path i = L.path i) ∧
      F.root 1 ∈ M.augmentationSources ∧ y ∈ R'.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (F.root 1) y ((F.root 1, c) :: l') ∧
      (∀ i j, Λ'.vertex i j ≠ F.root 1) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      IsGraphPathWithEnds S.G Q (F.root 1) c ∧
      (∀ z ∈ V(Q), z ≠ F.root 1 → z ≠ c → z ∉ Λ'.frame) ∧
      (∀ i, 1 < i → Disjoint V(Q) V(M.path i)) ∧
      (∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  have hb := (R.first_bridge_gap_endpoint A hk hno hΛ hc hy hy₁ hfa hfy).2 hg
  rcases l with _ | ⟨⟨s, c⟩, l⟩
  · have e : b = y := by simpa using hc.last
    exact (Set.disjoint_left.mp (F.spoke_disjoint_outside hk 1) hb (e.symm ▸ hy₁)).elim
  obtain ⟨i, p, q, hpq, hbq, hsp⟩ := (List.isChain_cons_cons.mp hc.backwards).1
  change b = Λ.vertex i q at hbq
  change s = Λ.vertex i p at hsp
  obtain ⟨j, hj⟩ := (hΛ 1).symm ▸ hb
  have ei : i = 1 := congrArg Sigma.fst
    (hinj (a₁ := ⟨i, q⟩) (a₂ := ⟨1, j⟩) (hbq.symm.trans hj.symm))
  subst i
  have ej : q = j := eq_of_heq (Sigma.mk.inj_iff.mp
    (hinj (a₁ := ⟨1, q⟩) (a₂ := ⟨1, j⟩) (hbq.symm.trans hj.symm))).2
  subst j
  have hlen :
      ((F.root 1, c) :: l).length <
        ((a, Λ.vertex 1 q) :: (Λ.vertex 1 p, c) :: l).length := by simp
  subst b s
  obtain ⟨M, F', R', Λ', _, hpaths, hS, hC, _, hRoot, _, _, hB, hΛ', hc', hfa', hfy', hW'⟩ :=
    R.shorten_by_sliding_inner_root A hk hΛ W hW hOldWalk hinj ha haB hy hg hfa hfy hpq hc hskip
  have hy' : y ∈ R'.targets := hB.symm ▸ hy
  obtain ⟨Q, hQ, hQi⟩ := hc'.paths (F.root 1, c) List.mem_cons_self
  have ha' : F.root 1 ∈ M.augmentationSources := by
    rw [hS, F.root_one]
    rw [L.augmentationSources_eq]
    exact Or.inl (L.bump 0).1.2.2.2
  refine ⟨M, F', R', Λ', c, l, Q, hlen, hC, hRoot, hpaths, ha', hy', hΛ', hc', hfa', hfy',
    hQ, hQi, ?_, hW'⟩
  intro i hi
  refine Set.disjoint_left.mpr fun z hz hp => ?_
  have e : z = F.root 1 :=
    R'.first_bridge_inter_nonouter_bump hΛ' hi hc' hy' hfy' hQi ⟨hz, hp⟩
  have hi₀ : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le 1) hi).ne'
  have hr : L.right 0 ∈ V(L.path i) := by
    rw [← F.root_one, ← e, ← hpaths i hi₀]
    exact hp
  exact Set.disjoint_left.mp (L.disjoint hi₀.symm) (L.bump 0).1.1.right_mem hr

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair
