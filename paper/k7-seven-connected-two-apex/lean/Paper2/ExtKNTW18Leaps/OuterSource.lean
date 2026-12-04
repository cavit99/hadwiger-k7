module

public import Paper2.ExtKNTW18Leaps.GapSlide
import Paper2.ExtKNTW18Leaps.LeapRerouting
import GraphMinor.GM09.Section2c
import GraphMinor.GM14.AnnulusRural

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem walks_after_source_spoke_replacement {m : ℕ}
    {L M : Leap S m} {F : L.CircuitFrame} {F' : M.CircuitFrame}
    (R : F.RayPair) {R' : F'.RayPair} {A B A' B' : Set V}
    {Λ : OrderedLinkage S.G A B 5} {Λ' : OrderedLinkage S.G A' B' 5}
    {a b : V} {j : Fin 5} (P : GraphWalk S.G a b) (hP : P.IsSimple)
    (hnew : P.support = List.ofFn (Λ'.vertex j))
    (hp : R'.paths j = walkSubgraph P) (ha : a = R'.roots j) (hb : b = R'.tips j)
    (hpaths : ∀ i, i ≠ j → R'.paths i = R.paths i)
    (hroots : ∀ i, i ≠ j → R'.roots i = R.roots i)
    (htips : ∀ i, i ≠ j → R'.tips i = R.tips i)
    (hother : ∀ i, i ≠ j → List.ofFn (Λ'.vertex i) = List.ofFn (Λ.vertex i))
    (hW : ∀ i, ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i)) :
    ∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
      T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i) := by
  intro i
  rcases eq_or_ne i j with rfl | e
  · rw [hp, ← ha, ← hb]
    obtain ⟨T, hs, _⟩ := exists_walk_walkSubgraph P
    refine ⟨T, ?_, hs.trans hnew⟩
    change T.support.Nodup
    rwa [hs]
  · rw [hpaths i e, hroots i e, htips i e, hother i e]
    exact hW i

variable {k : ℕ} {L : Leap S (k + 1)} {F : L.CircuitFrame}
variable (R : F.RayPair)
variable {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}

/-- Moving the crossing foot to the source in the outer gap frees the
original crossing foot as the source of a shorter chain. -/
theorem shorten_by_sliding_outer_root (A : F.Arcs) (hk : 3 ≤ k + 1)
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a c y : V}
    (ha : a ∈ L.augmentationSources) (haB : a ∉ R.targets) (hy : y ∈ R.targets)
    (hg : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    {p q : Fin (Λ.length 0 + 1)} (hpq : p < q) {l : List (V × V)}
    (hchain : Λ.BridgeChain a y ((a, Λ.vertex 0 q) :: (Λ.vertex 0 p, c) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, Λ.vertex 0 q) :: (Λ.vertex 0 p, c) :: l =
      l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S (k + 1)) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5),
      M.left 0 = a ∧ (∀ i, i ≠ 0 → M.path i = L.path i) ∧
      M.augmentationSources = L.augmentationSources ∧
      F'.cycle = F.cycle ∧ F'.tip = F.tip ∧ F'.root 2 = F.root 2 ∧
      R'.leftRay = R.leftRay ∧ R'.rightRay = R.rightRay ∧ R'.targets = R.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (F.root 0) y ((F.root 0, c) :: l) ∧
      (∀ i j, Λ'.vertex i j ≠ F.root 0) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ T : GraphWalk S.G (Λ'.vertex i 0) (Λ'.vertex i (Fin.last (Λ'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) ∧
      ((∀ i, ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i)) →
        ∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
          T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  have source₀ : Λ.vertex 0 0 = F.root 0 := by
    apply (R.fromTo hk 0).eq_left_of_mem_X
    · exact (hΛ 0) ▸ mem_range_self 0
    · exact (Λ.mem_source 0 0).mpr rfl
  have tip₀ : Λ.vertex 0 (Fin.last (Λ.length 0)) = F.tip 0 := by
    apply (R.fromTo hk 0).eq_right_of_mem_Y
    · exact (hΛ 0) ▸ mem_range_self _
    · exact (Λ.mem_target 0 _).mpr rfl
  obtain ⟨Q, hQ, hQi⟩ := hchain.paths (a, Λ.vertex 0 q) List.mem_cons_self
  change ∀ z ∈ V(Q), z ≠ a → z ≠ Λ.vertex 0 q → z ∉ Λ.frame at hQi
  obtain ⟨Λ', lead, hc, hstart, hfinish, hfree₁, hfree₂, hlead, hnew, hother, hwalk⟩ :=
    Λ.shorten_first_bridge_by_source_slide W hW hinj ha haB hy hfa hfy hpq hQ hQi hchain hskip
  obtain ⟨P, hP, hPorder⟩ := hwalk 0
  let T := walkSubgraph P
  have hT : IsGraphPathWithEnds S.G T a (F.tip 0) :=
    hstart ▸ hfinish.trans tip₀ ▸ isGraphPathWithEnds_walkSubgraph hP
  have hTV : V(T) = range (Λ'.vertex 0) := by
    rw [vertexSet_walkSubgraph, hPorder]
    exact Set.ext fun _ => List.mem_ofFn
  have hq : 0 < q := (Fin.zero_le p).trans_lt hpq
  have hsplit {z : V} (hz : z ∈ V(T)) :
      z ∈ V(Q) ∨ ∃ j : Fin (Λ.length 0 + 1), q ≤ j ∧ Λ.vertex 0 j = z := by
    rw [hTV] at hz
    have hm : z ∈ List.ofFn (Λ'.vertex 0) := List.mem_ofFn.mpr hz
    rw [hnew, List.mem_append] at hm
    rcases hm with h | h
    · exact Or.inl (hlead _ h)
    obtain ⟨j, hj, he⟩ := List.mem_drop_iff_getElem.mp h
    rw [List.getElem_ofFn] at he
    simp only [List.length_ofFn] at hj
    exact Or.inr ⟨⟨q.val + j, by omega⟩, Nat.le_add_right _ _, he⟩
  have old_on_spoke {j : Fin (Λ.length 0 + 1)} :
      Λ.vertex 0 j ∈ V(F.spoke 0) := (hΛ 0) ▸ mem_range_self j
  have after_root {j : Fin (Λ.length 0 + 1)} (hj : q ≤ j) :
      Λ.vertex 0 j ∉ L.ordinaryFrame := by
    intro h
    have he := ((F.path 0).eq_left_of_mem_X old_on_spoke h).trans source₀.symm
    have e := eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨0, j⟩) (a₂ := ⟨0, 0⟩) he)).2
    exact ((hq.trans_le hj).ne' e)
  have haOrd : a ∈ L.ordinaryFrame := by
    rcases ha with h | e | e
    · exact h.1
    · exact Or.inl (e.symm ▸ (L.bump 1).1.2.2.1)
    · exact Or.inl (e.symm ▸ (L.bump 1).1.2.2.2)
  have hTpath : IsFromToPathWithEnds S.G T L.ordinaryFrame V(F.cycle) a (F.tip 0) := by
    refine ⟨hT, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.left_mem, haOrd⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.right_mem, (F.path 0).right_mem_Y⟩)⟩
    · rintro z ⟨hz, ho⟩
      rcases hsplit hz with h | ⟨j, hj, rfl⟩
      · by_contra hn
        exact hQi z h hn (fun e => after_root (j := q) le_rfl (e ▸ ho))
          (R.covers_circuit_frame hΛ (Or.inl (Or.inl ho)))
      · exact (after_root hj ho).elim
    · rintro z ⟨hz, hv⟩
      rcases hsplit hz with h | ⟨j, _, rfl⟩
      · have hza : z ≠ a := fun he => haB (Or.inl (Or.inl (Or.inl (he ▸ hv))))
        by_cases e : z = Λ.vertex 0 q
        · exact (F.path 0).eq_right_of_mem_Y (e.symm ▸ old_on_spoke) hv
        · exact (hQi z h hza e (R.covers_circuit_frame hΛ (Or.inl (Or.inr hv)))).elim
      · exact (F.path 0).eq_right_of_mem_Y old_on_spoke hv
  have hTdis {i : Fin 3} (h : i ≠ 0) : Disjoint V(T) V(F.spoke i) := by
    refine Set.disjoint_left.mpr fun z hz hi => ?_
    rcases hsplit hz with he | ⟨j, _, rfl⟩
    · have hza : z ≠ a := by
        intro e
        subst z
        fin_cases i
        · exact h rfl
        · obtain ⟨j, hj⟩ := (hΛ 1).symm ▸ hi
          exact hfa 1 j hj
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
  let U := subgraphUnion S.G A.crossing (F.spoke 1)
  have hU : IsGraphPathWithEnds S.G U (F.tip 0) (L.right 0) := by
    rw [← F.root_one]
    apply (A.crossing_path.mono F.circuit.1).subgraphUnion (F.path 1).1.symm
    exact subset_antisymm (fun _ h => (F.path 1).eq_right_of_mem_Y h.2
      (A.crossing_path.le.vertexSet_mono h.1))
      (singleton_subset_iff.mpr ⟨A.crossing_path.right_mem, (F.path 1).1.right_mem⟩)
  have hUOrd : V(U) ∩ L.ordinaryFrame ⊆ {L.right 0} := by
    rintro z ⟨hz | hz, ho⟩
    · rcases A.crossingBump_contact ⟨Or.inl (Or.inr hz), ho⟩ with h | h
      · have e := (F.path 0).eq_right_of_mem_Y ((h.trans F.root_zero.symm).symm ▸ (F.path 0).1.left_mem)
          (A.crossing_path.le.vertexSet_mono hz)
        exact (after_root (Fin.le_last q) ((e.trans tip₀.symm) ▸ ho)).elim
      · exact h
    · exact ((F.path 1).eq_left_of_mem_X hz ho).trans F.root_one
  have hTU : V(T) ∩ V(U) = {F.tip 0} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.right_mem, hU.left_mem⟩)
    rintro z ⟨ht, hz | hz⟩
    · exact hTpath.eq_right_of_mem_Y ht (A.crossing_path.le.vertexSet_mono hz)
    · exact (Set.disjoint_left.mp (hTdis (by decide : (1 : Fin 3) ≠ 0)) ht hz).elim
  have ha₀ : a ≠ L.right 0 := fun h => hfa 1 0 (by
    have hsrc := (R.fromTo hk 1).eq_left_of_mem_X
      (hΛ 1 ▸ mem_range_self 0) ((Λ.mem_source 1 0).mpr rfl)
    exact hsrc.trans (F.root_one.trans h.symm))
  have hZ := hT.subgraphUnion hU hTU
  have hBump : IsBump S (subgraphUnion S.G T U) a (L.right 0) := by
    refine ⟨⟨hZ, ha₀, hg.1.1, (L.bump 0).1.2.2.2⟩, ?_⟩
    rintro z ⟨hz | hz, hb⟩
    · exact Or.inl (hTpath.eq_left_of_mem_X hz (Or.inl hb))
    · exact Or.inr (hUOrd ⟨hz, Or.inl hb⟩)
  have haBumps (i : Fin (k + 1 + 1)) (hi : i ≠ 0) : a ∉ V(L.path i) := by
    intro hp
    have hf := (L.bump i).2 ⟨hp, hg.1.1⟩
    rcases eq_or_ne i 1 with rfl | hne
    · rcases hf with e | e
      · exact S.Ω.not_mem_interval_right _ _ (e ▸ hg)
      · exact S.Ω.not_mem_interval_left _ _ (e ▸ hg)
    have hli : 1 < i := by
      change (1 : Fin (k + 1 + 1)).val < i.val
      have := Fin.val_ne_of_ne hi
      have := Fin.val_ne_of_ne hne
      simp only [h₁, Fin.val_zero] at *
      omega
    have hclk : S.Ω.IsClockwiseSeq [L.left 1, L.left i, L.right i, L.right 1] := by
      apply clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1, leapLeft i, leapRight i, leapRight 1])
      apply List.isChain_iff_pairwise.mp
      have := i.isLt
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
        Leap.left_val, Leap.right_val hi, Leap.right_val h₀₁.ne', h₁] at *
      omega
    apply Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hg
    rcases hf with rfl | rfl
    · exact S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
    · exact S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have hdis (i : Fin (k + 1 + 1)) (hi : i ≠ 0) :
      Disjoint V(subgraphUnion S.G T U) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hp => ?_
    have hf : z ∈ L.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩)
    rcases hz with hz | hz
    · exact haBumps i hi (hTpath.eq_left_of_mem_X hz hf ▸ hp)
    · have e : z = L.right 0 := hUOrd ⟨hz, hf⟩
      have hr : L.right 0 ∈ V(L.path i) := by rwa [← e]
      exact Set.disjoint_left.mp (L.disjoint hi.symm) (L.bump 0).1.1.right_mem hr
  obtain ⟨M, _, hML, hMR, hrest⟩ := L.slide_first_crossing_foot hg hBump hdis
  have hOrd : M.ordinaryFrame = L.ordinaryFrame := by
    unfold Leap.ordinaryFrame
    congr 1
    exact iUnion_congr fun i => congrArg Graph.vertexSet (hrest i.1 i.2).1
  have hS : M.augmentationSources = L.augmentationSources := by
    rw [Leap.augmentationSources, Leap.augmentationSources, hOrd, (hrest 1 h₀₁.ne').1,
      (hrest 1 h₀₁.ne').2.1, (hrest 1 h₀₁.ne').2.2]
  let F' : M.CircuitFrame :=
    { cycle := F.cycle
      spoke := Function.update F.spoke 0 T
      root := Function.update F.root 0 a
      tip := F.tip
      circuit := F.circuit
      path := by
        intro i
        rw [hOrd]
        by_cases h : i = 0
        · subst i
          simpa only [Function.update_self] using hTpath
        · simpa only [Function.update_of_ne h] using F.path i
      disjoint := by
        intro i j hij
        by_cases hi : i = 0
        · subst i
          simpa only [Function.update_self, Function.update_of_ne hij.symm] using hTdis hij.symm
        by_cases hj : j = 0
        · subst j
          simpa only [Function.update_self, Function.update_of_ne hi] using (hTdis hi).symm
        simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using F.disjoint hij
      root_zero := (Function.update_self 0 a F.root).trans hML.symm
      root_one := by
        rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), F.root_one, hMR]
      root_two := by
        rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
        rcases F.root_two with h | ⟨i, hi, hj, h⟩
        · exact Or.inl (by simpa only [Leap.middleBoundary, (hrest 1 h₀₁.ne').2.1,
            (hrest 1 h₀₁.ne').2.2, (hrest _ hk₀).2.1, (hrest _ hk₀).2.2] using h)
        · exact Or.inr ⟨i, hi, hj, ((hrest i (h₀₁.trans hi).ne').1).symm ▸ h⟩
      cycle_contact := by rw [hOrd]; exact F.cycle_contact }
  have ray_disjoint {D : Graph V E} {z x : V} (h : F.Ray D z x) (hB : V(D) ⊆ R.targets) :
      F'.Ray D z x := by
    refine ⟨by rw [hOrd]; exact h.path, fun i => ?_, ((hrest 1 h₀₁.ne').1).symm ▸ h.outside⟩
    change Disjoint V(D) V(Function.update F.spoke 0 T i)
    by_cases e : i = 0
    · subst i
      rw [Function.update_self]
      refine Set.disjoint_left.mpr fun v hv ht => ?_
      rcases hsplit ht with he | ⟨j, _, rfl⟩
      · exact hQi v he (fun e => haB (e ▸ hB hv))
          (fun e => Set.disjoint_left.mp (h.disjoint 0) hv (e.symm ▸ old_on_spoke))
          (Or.inl (Or.inr (hB hv)))
      · exact Set.disjoint_left.mp (h.disjoint 0) hv old_on_spoke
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
    by_cases e : i = 0
    · subst i
      change range (Λ'.vertex 0) = V(Function.update F.spoke 0 T 0)
      rw [Function.update_self]
      exact hTV.symm
    have hr : range (Λ'.vertex i) = range (Λ.vertex i) := by
      ext z
      change (∃ j, Λ'.vertex i j = z) ↔ (∃ j, Λ.vertex i j = z)
      rw [← List.mem_ofFn, ← List.mem_ofFn, hother i e]
    rw [hr, hΛ]
    fin_cases i
    · exact (e rfl).elim
    · change V(F.spoke 1) = V(Function.update F.spoke 0 T 1)
      rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    · change V(F.spoke 2) = V(Function.update F.spoke 0 T 2)
      rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    · rfl
    · rfl
  refine ⟨M, F', R', ?_⟩
  have hTargets : R'.targets = R.targets := rfl
  rw [hS, hTargets]
  refine ⟨Λ', hML, fun i hi => (hrest i hi).1, rfl, rfl, rfl,
    Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0) a F.root, rfl, rfl, rfl, hΛ',
    source₀ ▸ hc, fun i j => source₀ ▸ hfree₁ i j, hfree₂, hwalk, ?_⟩
  refine R.walks_after_source_spoke_replacement P hP hPorder rfl
    (hstart.trans (Function.update_self 0 a F.root).symm) (hfinish.trans tip₀) ?_ ?_ ?_ hother
  · intro i e
    fin_cases i
    · exact (e rfl).elim
    · exact Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) T F.spoke
    · exact Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0) T F.spoke
    · rfl
    · rfl
  · intro i e
    fin_cases i
    · exact (e rfl).elim
    · exact Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) a F.root
    · exact Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0) a F.root
    · exact hM₁.2.1
    · exact hM₁.2.2
  · intro i _
    fin_cases i <;> rfl

/-- An outer-gap bridge into the first circuit spoke gives a strictly
shorter chain whose new source is the original crossing foot. -/
theorem shorter_chain_of_outer_gap_to_crossing_spoke (A : F.Arcs) (hk : 3 ≤ k + 1)
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a b y : V} {l : List (V × V)}
    (ha : a ∈ L.augmentationSources) (haB : a ∉ R.targets) (hy : y ∈ R.targets)
    (hy₁ : y ∈ V(L.path 1)) (hg : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : b ∈ V(F.spoke 0))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    (hc : Λ.BridgeChain a y ((a, b) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, b) :: l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S (k + 1)) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5)
      (c : V) (l' : List (V × V)),
      ((F.root 0, c) :: l').length < ((a, b) :: l).length ∧
      F'.cycle = F.cycle ∧ F'.root 2 = F.root 2 ∧ (∀ i, i ≠ 0 → M.path i = L.path i) ∧
      F.root 0 ∈ M.augmentationSources ∧ y ∈ R'.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (F.root 0) y ((F.root 0, c) :: l') ∧
      (∀ i j, Λ'.vertex i j ≠ F.root 0) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ T : GraphWalk S.G (Λ'.vertex i 0) (Λ'.vertex i (Fin.last (Λ'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) ∧
      ((∀ i, ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i)) →
        ∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
          T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  rcases l with _ | ⟨⟨s, c⟩, l⟩
  · have e : b = y := by simpa using hc.last
    exact (Set.disjoint_left.mp (F.spoke_disjoint_outside hk 0) hb (e.symm ▸ hy₁)).elim
  obtain ⟨i, p, q, hpq, hbq, hsp⟩ := (List.isChain_cons_cons.mp hc.backwards).1
  change b = Λ.vertex i q at hbq
  change s = Λ.vertex i p at hsp
  obtain ⟨j, hj⟩ := (hΛ 0).symm ▸ hb
  have ei : i = 0 := congrArg Sigma.fst
    (hinj (a₁ := ⟨i, q⟩) (a₂ := ⟨0, j⟩) (hbq.symm.trans hj.symm))
  subst i
  have ej : q = j := eq_of_heq (Sigma.mk.inj_iff.mp
    (hinj (a₁ := ⟨0, q⟩) (a₂ := ⟨0, j⟩) (hbq.symm.trans hj.symm))).2
  subst j b s
  obtain ⟨M, F', R', Λ', _, hpaths, hS, hC, _, hroot, _, _, hB, hΛ', hc', hfa', hfy', hW', hWA'⟩ :=
    R.shorten_by_sliding_outer_root A hk hΛ W hW hinj ha haB hy hg hfa hfy hpq hc hskip
  have ha' : F.root 0 ∈ M.augmentationSources := by
    rw [hS, F.root_zero, L.augmentationSources_eq]
    exact Or.inl (L.bump 0).1.2.2.1
  exact ⟨M, F', R', Λ', c, l, by simp, hC, hroot, hpaths, ha', hB.symm ▸ hy,
    hΛ', hc', hfa', hfy', hW', hWA'⟩

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ}

private theorem clockwise_replace_last {L : List V} {a : V}
    (hL : 2 < L.length) (hC : S.Ω.IsClockwiseSeq L)
    (ha : a ∈ S.Ω.interval (L[L.length - 2]'(by omega)) (L[0]'(by omega))) :
    S.Ω.IsClockwiseSeq (L.set (L.length - 1) a) := by
  rcases L with _ | ⟨p, L⟩
  · simp at hL
  rcases L.eq_nil_or_concat' with rfl | ⟨M, q, rfl⟩
  · simp at hL
  rcases M.eq_nil_or_concat' with rfl | ⟨N, r, rfl⟩
  · simp at hL
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hC ha ⊢
  have hswap : S.Ω.IsClockwiseSeq (N ++ [r, q, p]) := by
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using
      (show S.Ω.IsClockwiseSeq ([p] ++ N ++ [r, q]) from by
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using hC).append_comm
          (L₁ := [p]) (L₂ := N ++ [r, q])
  have hr : a ∈ S.Ω.interval r p := by
    simpa [List.getElem_append_right] using ha
  have hnew := clockwise_replace_between (L := N) (M := []) hswap hr
  have hresult : S.Ω.IsClockwiseSeq (p :: (N ++ [r, a])) := by
    simpa only [List.singleton_append, List.append_assoc, List.nil_append] using
      (show S.Ω.IsClockwiseSeq ((N ++ [r, a]) ++ [p]) from by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using hnew).append_comm
  convert hresult using 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_set]
  by_cases he : (p :: (N ++ [r, q])).length - 1 = i
  · subst i
    simp [List.getElem_append_right]
  · rcases i with _ | i
    · simp
    rw [ite_eq_right he]
    simp only [List.getElem_cons_succ]
    by_cases hiN : i < N.length
    · rw [List.getElem_append_left hiN, List.getElem_append_left hiN]
    · have e : i = N.length := by
        simp at he hi
        omega
      subst i
      simp [List.getElem_append_right]

/-- The right foot of the first ordinary bump can move anywhere
between the right foot of the second bump and the left crossing foot. -/
theorem Leap.slide_outer_right_foot (L : Leap S k) (hk : 3 ≤ k)
    {a : V} {O : Graph V E}
    (ha : a ∈ S.Ω.interval (L.right 2) (L.left 0))
    (hO : IsBump S O (L.left 1) a)
    (hd : ∀ i, i ≠ 1 → Disjoint V(O) V(L.path i)) :
    ∃ M : Leap S k, M.path 1 = O ∧ M.right 1 = a ∧
      (∀ i, M.left i = L.left i) ∧ (∀ i, i ≠ 1 → M.right i = L.right i) ∧
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧ M.augmentationSources = L.augmentationSources := by
  classical
  have hv₁ : (1 : Fin (k + 1)).val = 1 := Fin.val_one' _ |>.trans (Nat.mod_eq_of_lt (by omega))
  have hv₂ : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := fun e =>
    (by decide : (1 : ℕ) ≠ 0) (hv₁.symm.trans (congrArg Fin.val e))
  have h₂ : (2 : Fin (k + 1)) ≠ 0 := fun e =>
    (by decide : (2 : ℕ) ≠ 0) (hv₂.symm.trans (congrArg Fin.val e))
  let v := leapRight (1 : Fin (k + 1))
  let f := Function.update L.feet v a
  have hv : v.val = 2 * (k + 1) - 1 := by change (leapRight (1 : Fin (k + 1))).val = _; rw [Leap.right_val h₁, hv₁]
  have hleft (i : Fin (k + 1)) : f (leapLeft i) = L.left i := by
    apply Function.update_of_ne
    intro e
    have he := congrArg Fin.val e
    rw [Leap.left_val, hv] at he
    have := i.isLt
    omega
  have hright (i : Fin (k + 1)) (hi : i ≠ 1) : f (leapRight i) = L.right i := by
    apply Function.update_of_ne
    intro e
    have he := congrArg Fin.val e
    rw [hv] at he
    rcases eq_or_ne i 0 with rfl | h
    · rw [Leap.right_zero] at he
      omega
    · rw [Leap.right_val h] at he
      have := i.isLt
      exact hi (Fin.ext (by rw [hv₁]; omega))
  have hj : f (leapRight (1 : Fin (k + 1))) = a := Function.update_self v a L.feet
  have hC : S.Ω.IsClockwiseSeq (List.ofFn f) := by
    have hlist : List.ofFn f = (List.ofFn L.feet).set ((List.ofFn L.feet).length - 1) a := by
      apply List.ext_getElem (by simp)
      intro i h h'
      rw [List.getElem_ofFn, List.getElem_set]
      simp only [List.length_ofFn]
      let j : Fin (2 * (k + 1)) := ⟨i, by simpa only [List.length_ofFn] using h⟩
      change f j = _
      by_cases e : i = 2 * (k + 1) - 1
      · rw [ite_eq_left e.symm]
        rw [show j = v from Fin.ext (e.trans hv.symm)]
        exact hj
      · rw [ite_eq_right (Ne.symm e), List.getElem_ofFn]
        exact Function.update_of_ne (fun he : j = v => e (congrArg Fin.val he |>.trans hv)) a L.feet
    rw [hlist]
    apply clockwise_replace_last (by simp; omega) L.clockwise
    simp only [List.getElem_ofFn, List.length_ofFn]
    have e : (⟨2 * (k + 1) - 2, by omega⟩ : Fin (2 * (k + 1))) = leapRight 2 :=
      Fin.ext (by rw [Leap.right_val h₂, hv₂])
    rwa [e]
  let p := Function.update L.path 1 O
  have hp (i : Fin (k + 1)) (hi : i ≠ 1) : p i = L.path i := Function.update_of_ne hi O L.path
  have hp₁ : p 1 = O := Function.update_self 1 O L.path
  let M : Leap S k :=
    { feet := f
      path := p
      clockwise := hC
      bump := fun i => by
        rcases eq_or_ne i 1 with rfl | hi
        · rw [hp₁, hleft, hj]; exact hO
        · rw [hp i hi, hleft, hright i hi]; exact L.bump i
      disjoint := fun i j hij => by
        rcases eq_or_ne i 1 with rfl | hi
        · rw [hp₁, hp j hij.symm]; exact hd j hij.symm
        rcases eq_or_ne j 1 with rfl | hj
        · rw [hp i hi, hp₁]; exact (hd i hi).symm
        rw [hp i hi, hp j hj]
        exact L.disjoint hij }
  refine ⟨M, hp₁, hj, hleft, hright, hp, ?_⟩
  rw [M.augmentationSources_eq, L.augmentationSources_eq]
  congr 1
  exact iUnion_congr fun i => congrArg Graph.vertexSet (hp i.val i.property.2)

namespace Leap.CircuitFrame.RayPair

variable {L : Leap S k} {F : L.CircuitFrame} (R : F.RayPair)

/-- Replace the right section of the outside bump, keeping the circuit
and both ray ends. The replacement starts at the new right boundary foot. -/
theorem frame_of_slid_right_outer_section (hk : 3 ≤ k)
    {T : Graph V E} {a : V} (ha : a ∈ S.Ω.interval (L.right 2) (L.left 0))
    (ha₁ : a ≠ L.right 1)
    (hT : IsGraphPathWithEnds S.G T a R.rightEnd)
    (hTS : V(T) ∩ L.augmentationSources ⊆ {a})
    (hTB : V(T) ∩ R.targets ⊆ {R.rightEnd})
    (hTD : ∀ i, i ≠ (4 : Fin 5) → Disjoint V(T) V(R.paths i))
    (hT₀ : Disjoint V(T) V(L.path 0))
    (haD : ∀ i, i ≠ 0 → i ≠ 1 → a ∉ V(L.path i))
    (hroot : F.root 2 ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) a ∨
      ∃ i, 1 < i ∧ i < Fin.last k ∧ F.root 2 ∈ V(L.path i)) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair),
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧ M.augmentationSources = L.augmentationSources ∧
      F'.cycle = F.cycle ∧ F'.root = F.root ∧ R'.targets = R.targets ∧
      (∀ i, i ≠ (4 : Fin 5) → R'.paths i = R.paths i) ∧ R'.paths 4 = T ∧
      (∀ i, i ≠ (4 : Fin 5) → R'.roots i = R.roots i) ∧ R'.roots 4 = a ∧ R'.tips = R.tips := by
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    change 1 % (k + 1) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change 1 % (k + 1) < k
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let U := subgraphUnion (L.path 1) R.leftSection R.middleSection
  have hU : IsGraphPathWithEnds (L.path 1) U (L.left 1) R.rightEnd :=
    R.left_path.subgraphUnion R.middle_path
      (subset_antisymm (fun _ h => R.left_inter ⟨h.2,h.1⟩)
        (singleton_subset_iff.mpr ⟨R.left_path.right_mem, R.middle_path.left_mem⟩))
  have hTU : V(T) ∩ V(U) = {R.rightEnd} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.right_mem, hU.right_mem⟩)
    rintro z ⟨hz, h | h⟩
    · exact (Set.disjoint_left.mp (hTD 3 (by decide)) hz h).elim
    · exact hTB ⟨hz, Or.inr h⟩
  let O := subgraphUnion S.G U T
  have hO : IsGraphPathWithEnds S.G O (L.left 1) a :=
    (hU.mono (L.bump 1).1.1.le).subgraphUnion hT.symm (by rwa [inter_comm])
  have hOclean : V(O) ∩ S.Ω.bar ⊆ {L.left 1,a} := by
    rintro z ⟨hz | hz, hb⟩
    · rcases (L.bump 1).2 ⟨hU.le.vertexSet_mono hz, hb⟩ with e | e
      · exact Or.inl e
      · have hv : L.right 1 ∈ L.augmentationSources := (R.fromTo hk 4).left_mem_X
        have hr : L.right 1 ∉ V(U) := by
          intro hm
          rcases hm with hl | hm
          · exact Set.disjoint_left.mp R.sections_disjoint hl R.right_path.left_mem
          · have he : L.right 1 = R.rightEnd := R.right_inter ⟨hm, R.right_path.left_mem⟩
            exact ha₁ (hTS ⟨he ▸ hT.right_mem, hv⟩).symm
        exact (hr ((show z = L.right 1 from e) ▸ hz)).elim
    · exact Or.inr (hTS ⟨hz, L.augmentationSources_eq.symm ▸ Or.inl hb⟩)
  have hOavoids (i : Fin (k + 1)) (hi : i ≠ 1) : Disjoint V(O) V(L.path i) := by
    refine ((L.disjoint hi.symm).mono_left hU.le.vertexSet_mono).union_left ?_
    rcases eq_or_ne i 0 with rfl | hi₀
    · exact hT₀
    · refine Set.disjoint_left.mpr fun z hz hi' => haD i hi₀ hi ?_
      have hs : z ∈ L.augmentationSources :=
        L.augmentationSources_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨⟨i, hi₀, hi⟩, hi'⟩)
      exact hTS ⟨hz, hs⟩ ▸ hi'
  have hne : L.left 1 ≠ a := fun h =>
    Set.disjoint_left.mp (hTD 3 (by decide)) hT.left_mem (h ▸ R.left_path.left_mem)
  obtain ⟨M, hM, hright, hleft, hright', hpath, hS⟩ := L.slide_outer_right_foot hk ha
    ⟨⟨hO, hne, (L.bump 1).1.2.2.1, ha.1.1⟩, hOclean⟩ hOavoids
  have hOrd : M.ordinaryFrame = L.augmentationSources ∪ V(O) := by
    rw [M.ordinaryFrame_eq_sources_union h₁, hS, hM]
  have hOld : L.augmentationSources ⊆ L.ordinaryFrame := by
    rw [L.ordinaryFrame_eq_sources_union h₁]
    exact subset_union_left
  have hUOrd : V(U) ⊆ L.ordinaryFrame :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1,h₁⟩, hU.le.vertexSet_mono h⟩)
  have hFr (i : Fin 3) : V(F.spoke i) ∩ M.ordinaryFrame = {F.root i} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨(F.path i).1.left_mem, ?_⟩)
    · rintro z ⟨hz, h⟩
      rw [hOrd] at h
      rcases h with h | h | h
      · exact (F.path i).eq_left_of_mem_X hz (hOld h)
      · exact (F.path i).eq_left_of_mem_X hz (hUOrd h)
      · fin_cases i
        · exact (Set.disjoint_left.mp (hTD 0 (by decide)) h hz).elim
        · exact (Set.disjoint_left.mp (hTD 1 (by decide)) h hz).elim
        · exact (Set.disjoint_left.mp (hTD 2 (by decide)) h hz).elim
    · have h := (R.fromTo hk (Fin.castLE (by decide : 3 ≤ 5) i)).left_mem_X
      apply (hOrd.symm ▸ Or.inl ?_ : F.root i ∈ M.ordinaryFrame)
      fin_cases i <;> exact h
  let F' : M.CircuitFrame :=
    { cycle := F.cycle
      circuit := F.circuit
      spoke := F.spoke
      root := F.root
      tip := F.tip
      path := fun i => ⟨(F.path i).1, hFr i, (F.path i).2.2⟩
      disjoint := F.disjoint
      root_zero := F.root_zero.trans (hleft 0).symm
      root_one := F.root_one.trans (hright' 0 h₁.symm).symm
      root_two := by
        rcases hroot with h | ⟨i, hi, hil, h⟩
        · exact Or.inl (by
            simpa only [Leap.middleBoundary, hleft, hright, hright' _ h₁k.ne'] using h)
        · exact Or.inr ⟨i, hi, hil, (hpath i hi.ne').symm ▸ h⟩
      cycle_contact := by
        rintro z ⟨hz,h⟩
        rw [hOrd] at h
        rcases h with h | h | h
        · exact F.cycle_contact ⟨hz,hOld h⟩
        · exact F.cycle_contact ⟨hz,hUOrd h⟩
        · have e := hTB ⟨h, Or.inl (Or.inl (Or.inl hz))⟩
          exact (Set.disjoint_left.mp (F.cycle_disjoint_outside hk) hz
            (e.symm ▸ R.right_ray.outside)).elim }
  have hTh : T ≤ M.path 1 := by
    rw [hM]
    exact le_subgraphUnion_right (hU.le.trans (L.bump 1).1.1.le) hT.le
  have hLh : R.leftSection ≤ M.path 1 := by
    rw [hM]
    exact (le_subgraphUnion_left R.left_path.le R.middle_path.le).trans
      (le_subgraphUnion_left (hU.le.trans (L.bump 1).1.1.le) hT.le)
  have hMh : R.middleSection ≤ M.path 1 := by
    rw [hM]
    exact (le_subgraphUnion_right R.left_path.le R.middle_path.le).trans
      (le_subgraphUnion_left (hU.le.trans (L.bump 1).1.1.le) hT.le)
  have keepRay {D : Graph V E} {c x : V} (h : F.Ray D c x) (hB : V(D) ⊆ R.targets)
      (hx : x ∈ V(O)) : F'.Ray D c x := by
    refine ⟨⟨h.path.1, h.path.2.1, ?_⟩, h.disjoint, hM.symm ▸ hx⟩
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h.path.1.right_mem, hOrd.symm ▸ Or.inr hx⟩)
    rintro z ⟨hz,hzO⟩
    rw [hOrd] at hzO
    rcases hzO with hzO | hzO | hzO
    · exact h.path.eq_right_of_mem_Y hz (hOld hzO)
    · exact h.path.eq_right_of_mem_Y hz (hUOrd hzO)
    · have e := hTB ⟨hzO,hB hz⟩
      exact h.path.eq_right_of_mem_Y hz
        (Or.inr (mem_iUnion.mpr ⟨⟨1,h₁⟩, e.symm ▸ R.right_ray.outside⟩))
  let R' : F'.RayPair :=
    { leftRay := R.leftRay
      rightRay := R.rightRay
      leftContact := R.leftContact
      rightContact := R.rightContact
      leftEnd := R.leftEnd
      rightEnd := R.rightEnd
      left_ray := keepRay R.left_ray (fun _ h => Or.inl (Or.inl (Or.inr h)))
        (Or.inl (Or.inl R.left_path.right_mem))
      right_ray := keepRay R.right_ray (fun _ h => Or.inl (Or.inr h)) (Or.inr hT.right_mem)
      distinct_ends := R.distinct_ends
      leftSection := R.leftSection
      rightSection := T
      middleSection := R.middleSection
      left_path := (hleft 1).symm ▸ R.left_path.of_le hLh
      right_path := hright.symm ▸ hT.of_le hTh
      middle_path := R.middle_path.of_le hMh
      sections_disjoint := (hTD 3 (by decide)).symm
      left_inter := R.left_inter
      right_inter := fun _ hz => hTB ⟨hz.2,Or.inr hz.1⟩ }
  refine ⟨M,F',R',hpath,hS,rfl,rfl,rfl,?_,rfl,?_,hright,rfl⟩
  · intro i hi
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  · intro i hi
    fin_cases i <;> first | rfl | exact hleft 1 | exact (hi rfl).elim

/-- Sliding the right foot of the outermost ordinary bump over the
first bridge removes that bridge from the chain. The old foot becomes
its source, while the middle root and both ray ends are retained. -/
theorem shorten_by_sliding_right_outer_section
    (A : F.Arcs) (hcan : L.path 0 = A.crossingBump) (hk : 3 ≤ k)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a c y : V} (ha : a ∈ S.Ω.interval (L.right 2) (L.left 0))
    (haB : a ∉ R.targets) (hy : y ∈ R.targets)
    (haD : ∀ i, i ≠ 0 → i ≠ 1 → a ∉ V(L.path i))
    (hroot : F.root 2 ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) a ∨
      ∃ i, 1 < i ∧ i < Fin.last k ∧ F.root 2 ∈ V(L.path i))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    {p q : Fin (Λ.length 4 + 1)} (hpq : p < q) {l : List (V × V)}
    (hchain : Λ.BridgeChain a y ((a, Λ.vertex 4 q) :: (Λ.vertex 4 p, c) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, Λ.vertex 4 q) :: (Λ.vertex 4 p, c) :: l =
      l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5),
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧ M.augmentationSources = L.augmentationSources ∧
      F'.cycle = F.cycle ∧ F'.root = F.root ∧ R'.targets = R.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (L.right 1) y ((L.right 1,c) :: l) ∧
      (∀ i j, Λ'.vertex i j ≠ L.right 1) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ T : GraphWalk S.G (Λ'.vertex i 0) (Λ'.vertex i (Fin.last (Λ'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) ∧
      ((∀ i, ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i)) →
        ∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
          T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  have haS : a ∈ L.augmentationSources := L.augmentationSources_eq.symm ▸ Or.inl ha.1.1
  have source : Λ.vertex 4 0 = L.right 1 :=
    (R.fromTo hk 4).eq_left_of_mem_X (hΛ 4 ▸ mem_range_self 0) ((Λ.mem_source 4 0).mpr rfl)
  have tip : Λ.vertex 4 (Fin.last (Λ.length 4)) = R.rightEnd :=
    (R.fromTo hk 4).eq_right_of_mem_Y (hΛ 4 ▸ mem_range_self _) ((Λ.mem_target 4 _).mpr rfl)
  obtain ⟨Q, hQ, hQi⟩ := hchain.paths (a, Λ.vertex 4 q) List.mem_cons_self
  obtain ⟨Λ', lead, hc, hstart, hfinish, hfree₁, hfree₂, hlead, hnew, hother, hwalk⟩ :=
    Λ.shorten_first_bridge_by_source_slide W hW hinj haS haB hy hfa hfy hpq hQ hQi hchain hskip
  obtain ⟨P, hP, hPorder⟩ := hwalk 4
  let T := walkSubgraph P
  have hT : IsGraphPathWithEnds S.G T a R.rightEnd :=
    hstart ▸ hfinish.trans tip ▸ isGraphPathWithEnds_walkSubgraph hP
  have hTV : V(T) = range (Λ'.vertex 4) := by
    rw [vertexSet_walkSubgraph, hPorder]
    exact Set.ext fun _ => List.mem_ofFn
  have contact {z : V} (hz : z ∈ V(T)) (hf : z ∈ Λ.frame) :
      z = a ∨ z ∈ V(R.paths 4) := by
    have hr : z ∈ range (Λ'.vertex 4) := hTV ▸ hz
    have hm : z ∈ List.ofFn (Λ'.vertex 4) := List.mem_ofFn.mpr hr
    rw [hnew, List.mem_append] at hm
    rcases hm with hl | h
    · by_cases he : z = a
      · exact Or.inl he
      · have hb : z = Λ.vertex 4 q := by
          by_contra! hn
          exact hQi z (hlead z hl) he hn hf
        exact Or.inr (hb.symm ▸ (hΛ 4 ▸ mem_range_self q))
    · exact Or.inr (hΛ 4 ▸ List.mem_ofFn.mp (List.mem_of_mem_drop h))
  have hTD (i : Fin 5) (hi : i ≠ 4) : Disjoint V(T) V(R.paths i) := by
    refine Set.disjoint_left.mpr fun z hz hzi => ?_
    obtain ⟨r, hr⟩ := (hΛ i).symm ▸ hzi
    rcases contact hz (Or.inr (mem_iUnion.mpr ⟨i,r,hr⟩)) with e | h
    · exact hfa i r (hr.trans e)
    · exact Set.disjoint_left.mp (R.disjoint hk hi.symm) h hzi
  have hTB : V(T) ∩ R.targets ⊆ {R.rightEnd} := by
    rintro z ⟨hz, hb⟩
    obtain ⟨j, rfl⟩ := hTV ▸ hz
    exact ((congrArg (Λ'.vertex 4) ((Λ'.mem_target 4 j).mp hb)).trans hfinish).trans tip
  have hTS : V(T) ∩ L.augmentationSources ⊆ {a} := by
    rintro z ⟨hz, hs⟩
    obtain ⟨j, rfl⟩ := hTV ▸ hz
    exact (congrArg (Λ'.vertex 4) ((Λ'.mem_source 4 j).mp hs)).trans hstart
  have hT₀ : Disjoint V(T) V(L.path 0) := by
    rw [hcan, A.crossingBump_vertices]
    refine ((hTD 0 (by decide)).union_right ?_).union_right (hTD 1 (by decide))
    refine Set.disjoint_left.mpr fun z hz hc' => ?_
    have hzC := A.crossing_path.le.vertexSet_mono hc'
    have e : z = R.rightEnd := hTB ⟨hz, Or.inl (Or.inl (Or.inl hzC))⟩
    exact Set.disjoint_left.mp (F.cycle_disjoint_outside hk) hzC (e.symm ▸ R.right_ray.outside)
  obtain ⟨M,F',R',hp,hs,hC,hR,hB,hpath,hpath₄,hroots,hroot₄,htips⟩ := R.frame_of_slid_right_outer_section
    hk ha (fun e => hfa 4 0 (source.trans e.symm)) hT hTS hTB hTD hT₀ haD hroot
  have hΛ' (i : Fin 5) : range (Λ'.vertex i) = V(R'.paths i) := by
    rcases eq_or_ne i 4 with rfl | e
    · rw [hpath₄, hTV]
    · rw [hpath i e, ← hΛ i]
      ext z
      exact List.mem_ofFn.symm.trans (by rw [hother i e]; exact List.mem_ofFn)
  refine ⟨M, F', R', ?_⟩
  rw [hs, hB]
  refine ⟨Λ',hp,rfl,hC,hR,rfl,hΛ',source ▸ hc,fun i j => source ▸ hfree₁ i j,hfree₂,hwalk,?_⟩
  exact R.walks_after_source_spoke_replacement P hP hPorder hpath₄
    (hstart.trans hroot₄.symm) (hfinish.trans (tip.trans (congrFun htips 4).symm))
    hpath hroots (fun i _ => congrFun htips i) hother

/-- A first bridge from the boundary arc before the crossing foot into
the right section of the outside bump permits a one-bridge shortening. -/
theorem shorter_chain_of_outer_gap_to_right_section
    (A : F.Arcs) (hcan : L.path 0 = A.crossingBump) (hk : 3 ≤ k)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a b y : V} {l : List (V × V)}
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 0))
    (haB : a ∉ R.targets) (hy : y ∈ R.targets) (hb : b ∈ V(R.rightSection))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    (hchain : Λ.BridgeChain a y ((a, b) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, b) :: l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5)
      (c : V) (l' : List (V × V)),
      ((L.right 1,c) :: l').length < ((a,b) :: l).length ∧
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧
      F'.cycle = F.cycle ∧ F'.root = F.root ∧ L.right 1 ∈ M.augmentationSources ∧ y ∈ R'.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (L.right 1) y ((L.right 1,c) :: l') ∧
      (∀ i j, Λ'.vertex i j ≠ L.right 1) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ T : GraphWalk S.G (Λ'.vertex i 0) (Λ'.vertex i (Fin.last (Λ'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) ∧
      ((∀ i, ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i)) →
        ∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
          T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  have hv₁ : (1 : Fin (k + 1)).val = 1 := Fin.val_one' _ |>.trans (Nat.mod_eq_of_lt (by omega))
  have hv₂ : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := fun e =>
    (by decide : (1 : ℕ) ≠ 0) (hv₁.symm.trans (congrArg Fin.val e))
  have h₂ : (2 : Fin (k + 1)) ≠ 0 := fun e =>
    (by decide : (2 : ℕ) ≠ 0) (hv₂.symm.trans (congrArg Fin.val e))
  have hlast : (Fin.last k : Fin (k + 1)) ≠ 0 := fun e => by
    have he := congrArg Fin.val e
    simp only [Fin.val_last, Fin.val_zero] at he
    omega
  have hcc : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.right (Fin.last k),L.right 2,L.right 1] := by
    apply clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0, leapLeft 1, leapRight (Fin.last k), leapRight 2, leapRight 1])
    apply List.isChain_iff_pairwise.mp
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
      Leap.left_val, Leap.right_val hlast, Leap.right_val h₁, Leap.right_val h₂,
      Fin.val_last, Fin.val_zero, hv₁, hv₂]
    omega
  have hadd : S.Ω.IsClockwiseSeq [L.right 1,a,L.left 0,L.left 1,L.right (Fin.last k),L.right 2] :=
    clockwise_insert_in_gap S.Ω (hcc.append_comm
      (L₁ := [L.left 0,L.left 1,L.right (Fin.last k),L.right 2]) (L₂ := [L.right 1])) ha
  have hsoba : a ∈ S.Ω.interval (L.right 2) (L.left 0) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hadd
      (i₁ := 1) (i₂ := 2) (i₃ := 5) (by decide) (by decide) (by simp))
  have houter : a ∈ S.Ω.interval (L.right 1) (L.left 1) :=
    S.Ω.mem_interval_of_lt hadd (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hD (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) : a ∉ V(L.path i) := by
    intro hh
    have hi' := Fin.val_ne_of_ne hi
    have hi₁' := Fin.val_ne_of_ne hi₁
    simp only [hv₁, Fin.val_zero] at hi' hi₁'
    have horder : S.Ω.IsClockwiseSeq [L.left 1,L.left i,L.right i,L.right 1] := by
      apply clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1, leapLeft i, leapRight i, leapRight 1])
      apply List.isChain_iff_pairwise.mp
      have := i.isLt
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
        Leap.left_val, Leap.right_val h₁, Leap.right_val hi, hv₁]
      omega
    apply Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) houter
    rcases (L.bump i).2 ⟨hh, ha.1.1⟩ with rfl | rfl
    · exact S.Ω.mem_interval_of_lt horder (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
    · exact S.Ω.mem_interval_of_lt horder (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have hm : L.right 1 ∈ S.Ω.interval (L.right (Fin.last k)) a :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hadd
      (i₁ := 0) (i₂ := 1) (i₃ := 4) (by decide) (by decide) (by simp))
  have hroot : F.root 2 ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) a ∨
      ∃ i, 1 < i ∧ i < Fin.last k ∧ F.root 2 ∈ V(L.path i) := by
    rcases F.root_two with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (S.Ω.interval_subset_interval_left hm h))
    · exact Or.inr h
  rcases l with _ | ⟨⟨s, c⟩, l⟩
  · have e : b = y := by simpa using hchain.last
    obtain ⟨j, hj⟩ := (hΛ 4).symm ▸ (show y ∈ V(R.rightSection) from e ▸ hb)
    exact (hfy 4 j hj).elim
  obtain ⟨i, p, q, hpq, hbq, hsp⟩ := (List.isChain_cons_cons.mp hchain.backwards).1
  change b = Λ.vertex i q at hbq
  change s = Λ.vertex i p at hsp
  obtain ⟨j, hj⟩ := (hΛ 4).symm ▸ hb
  have ei : i = 4 := congrArg Sigma.fst
    (hinj (a₁ := ⟨i,q⟩) (a₂ := ⟨4,j⟩) (hbq.symm.trans hj.symm))
  subst i
  have ej : q = j := eq_of_heq (Sigma.mk.inj_iff.mp
    (hinj (a₁ := ⟨4,q⟩) (a₂ := ⟨4,j⟩) (hbq.symm.trans hj.symm))).2
  subst j b s
  obtain ⟨M,F',R',Λ',hpath,hs,hC,hr,hB,hΛ',hc,hxs,hys,hwalk,hactual⟩ :=
    R.shorten_by_sliding_right_outer_section A hcan hk hΛ W hW hinj hsoba haB hy hD hroot
      hfa hfy hpq hchain hskip
  exact ⟨M,F',R',Λ',c,l,by simp,hpath,hC,hr,hs.symm ▸ (R.fromTo hk 4).left_mem_X,
    hB.symm ▸ hy,hΛ',hc,hxs,hys,hwalk,hactual⟩

end Leap.CircuitFrame.RayPair

private theorem reverse_bump {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨h.1.symm S, h.2.trans (pair_comm _ _).subset⟩

/-- A cross through the old right foot of the outside bump and a cross
through the inside bump are separated by a retained middle bump. The
connector may terminate at an attachment to the second crossing path. -/
theorem Leap.separated_doublecross_of_outer_gap_replacement (L : Leap S k)
    {j : Fin (k + 1)} (hj : 1 < j) (hjk : j < Fin.last k)
    {a z w : V} {X O Y K : Graph V E}
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 0))
    (hX : IsBump S X (L.left 0) (L.right 1))
    (hO : IsBump S O (L.left 1) a)
    (hY : IsBump S Y (L.right 0) z)
    (hXO : Disjoint V(X) V(O)) (hXY : Disjoint V(X) V(Y))
    (hOY : Disjoint V(O) V(Y)) (hXk : Disjoint V(X) V(L.path (Fin.last k)))
    (hOk : Disjoint V(O) V(L.path (Fin.last k)))
    (hYk : Disjoint V(Y) V(L.path (Fin.last k)))
    (hXj : Disjoint V(X) V(L.path j)) (hOj : Disjoint V(O) V(L.path j))
    (hkj : w ∈ V(L.path j))
    (hcase :
      (z ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∧
        IsGraphPathWithEnds (L.path j) K (L.right j) w ∧
        (w ∈ V(Y) ∨ w = L.left j) ∧ Disjoint (V(K) \ {L.right j,w}) V(Y)) ∨
      (z ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∧
        IsGraphPathWithEnds (L.path j) K (L.left j) w ∧
        (w ∈ V(Y) ∨ w = L.right j) ∧ Disjoint (V(K) \ {L.left j,w}) V(Y))) :
    HasSeparatedDoublecross S := by
  have hk : 3 ≤ k := by
    have hjv : (1 : Fin (k + 1)).val = 1 := by
      change 1 % (k + 1) = 1
      have hp : 2 ≤ k := by
        have := hj
        have := hjk
        simp only [Fin.lt_def, Fin.val_last] at *
        omega
      exact Nat.mod_eq_of_lt (by omega)
    have h := hj
    have h' := hjk
    simp only [Fin.lt_def, Fin.val_last, hjv] at h h'
    omega
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < (1 : Fin (k + 1)).val
    omega
  have hj₀ := h₁.trans hj
  have hk₀ := hj₀.trans hjk
  have hbase : S.Ω.IsClockwiseSeq
      [L.left 0,L.left 1,L.left j,L.left (Fin.last k),L.right 0,L.right (Fin.last k),L.right j,L.right 1] := by
    apply clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0,leapLeft 1,leapLeft j,leapLeft (Fin.last k),leapRight 0,
        leapRight (Fin.last k),leapRight j,leapRight 1])
    apply List.isChain_iff_pairwise.mp
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
      Leap.left_val,Leap.right_zero,Leap.right_val hk₀.ne',Leap.right_val hj₀.ne',
      Leap.right_val h₁.ne',Fin.val_last,Fin.val_zero,h₁v] at *
    omega
  have hstart : S.Ω.IsClockwiseSeq [L.right 1,a,L.left 0,L.left 1,L.left j,L.left (Fin.last k),
      L.right 0,L.right (Fin.last k),L.right j] :=
    clockwise_insert_in_gap S.Ω (hbase.append_comm (L₂ := [L.right 1])) ha
  have hleft : S.Ω.IsClockwiseSeq
      [L.right 1,a,L.left 0,L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k)] :=
    hstart.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hjL : L.left j ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) :=
    S.Ω.mem_interval_of_lt hstart (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
  have hjR : L.right j ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1) :=
    S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt hstart
      (i₁ := 0) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
  rcases hcase with ⟨hz,hK,hw,hKY⟩ | ⟨hz,hK,hw,hKY⟩
  · have h := clockwise_insert_between S.Ω
      (L := [L.right 1,a,L.left 0]) (M := [L.right 0,L.right (Fin.last k)]) hleft hz
    have hka : L.right j ∈ S.Ω.interval (L.right (Fin.last k)) a :=
      S.Ω.interval_subset_interval_left
        (S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hstart
          (i₁ := 0) (i₂ := 1) (i₃ := 7) (by decide) (by decide) (by simp))) hjR
    have hjA : L.right j ≠ a := fun e =>
      S.Ω.not_mem_interval_right _ _ (e ▸ hka)
    refine separated_doublecross_of_free_connector (Or.inl rfl) h (reverse_bump hX)
      (reverse_bump hO) (reverse_bump hY) (L.bump (Fin.last k))
      hXO hXY hXk hOY hOk hYk (hK.mono (L.bump j).1.1.le) ?_ ?_
      (hXj.symm.mono_left (sdiff_subset.trans hK.le.vertexSet_mono))
      (hOj.symm.mono_left (sdiff_subset.trans hK.le.vertexSet_mono)) hKY
      ((L.disjoint hjk.ne).mono_left (sdiff_subset.trans hK.le.vertexSet_mono))
    · refine ⟨Or.inr (Or.inr hka), ?_⟩
      rintro (e | e | e)
      · exact hjA e
      · exact Set.disjoint_left.mp (L.disjoint hj₀.ne') (L.bump j).1.1.right_mem
          (by change L.right j ∈ V(L.path 0); rw [show L.right j = L.left 0 from e]
              exact (L.bump 0).1.1.left_mem)
      · exact Set.disjoint_left.mp (L.disjoint hjk.ne) (L.bump j).1.1.right_mem
          (by change L.right j ∈ V(L.path (Fin.last k)); rw [show L.right j = L.right (Fin.last k) from e]
              exact (L.bump (Fin.last k)).1.1.right_mem)
    · refine ⟨?_, ?_⟩
      · rcases hw with hw | e
        · exact Or.inl hw
        · exact Or.inr (Or.inr (e.symm ▸ hjL))
      rintro (e | e | e)
      · exact Set.disjoint_left.mp (L.disjoint hj.ne') hkj
          (by rw [show w = L.left 1 from e]; exact (L.bump 1).1.1.left_mem)
      · exact Set.disjoint_left.mp (L.disjoint hj₀.ne') hkj
          (by rw [show w = L.right 0 from e]; exact (L.bump 0).1.1.right_mem)
      · exact Set.disjoint_left.mp (L.disjoint hjk.ne) hkj
          (by rw [show w = L.left (Fin.last k) from e]; exact (L.bump (Fin.last k)).1.1.left_mem)
  · have h : S.Ω.IsClockwiseSeq
        [a,L.left 0,L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k),z,L.right 1] :=
      clockwise_insert_between S.Ω
        (L := [a,L.left 0,L.left 1,L.left (Fin.last k),L.right 0]) (M := [])
        (hleft.append_comm (L₁ := [L.right 1])) hz
    have hr := clockwise_reverse S.Ω h
    change S.Ω.reverse.IsClockwiseSeq ([L.right 1,z,L.right (Fin.last k),L.right 0,L.left (Fin.last k)] ++
      [L.left 1,L.left 0,a]) at hr
    have hrev : S.Ω.reverse.IsClockwiseSeq [L.left 1,L.left 0,a,L.right 1,z,L.right (Fin.last k),
      L.right 0,L.left (Fin.last k)] := hr.append_comm
    have hka : L.left j ∈ S.Ω.reverse.interval (L.left (Fin.last k)) (L.left 0) := by
      rw [show S.Ω.reverse.interval (L.left (Fin.last k)) (L.left 0) = _ from
        GraphMinor.GM14.interval_reverse S.Ω _ _]
      exact S.Ω.mem_interval_of_lt hstart (i₁ := 2) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
    have hja : L.left j ≠ a := by
      intro e
      have hf : L.left j ∈ S.Ω.interval (L.left 0) (L.right 1) :=
        S.Ω.mem_interval_of_lt hbase (i₁ := 0) (i₂ := 2) (i₃ := 7) (by decide) (by decide) (by simp)
      exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha (e ▸ hf)
    refine separated_doublecross_of_free_connector (Or.inr rfl) hrev hO hX (reverse_bump hY)
      (reverse_bump (L.bump (Fin.last k))) hXO.symm hOY hOk hXY hXk hYk
      (hK.mono (L.bump j).1.1.le) ?_ ?_
      (hOj.symm.mono_left (sdiff_subset.trans hK.le.vertexSet_mono))
      (hXj.symm.mono_left (sdiff_subset.trans hK.le.vertexSet_mono)) hKY
      ((L.disjoint hjk.ne).mono_left (sdiff_subset.trans hK.le.vertexSet_mono))
    · refine ⟨Or.inr (Or.inr hka), ?_⟩
      rintro (e | e | e)
      · exact Set.disjoint_left.mp (L.disjoint hj₀.ne') (L.bump j).1.1.left_mem
          (by change L.left j ∈ V(L.path 0); rw [show L.left j = L.left 0 from e]
              exact (L.bump 0).1.1.left_mem)
      · exact hja e
      · exact Set.disjoint_left.mp (L.disjoint hjk.ne) (L.bump j).1.1.left_mem
          (by change L.left j ∈ V(L.path (Fin.last k)); rw [show L.left j = L.left (Fin.last k) from e]
              exact (L.bump (Fin.last k)).1.1.left_mem)
    · refine ⟨?_, ?_⟩
      · rcases hw with hw | e
        · exact Or.inl hw
        · refine Or.inr (Or.inr ?_)
          rw [show S.Ω.reverse.interval (L.right 1) (L.right (Fin.last k)) = _ from
            GraphMinor.GM14.interval_reverse S.Ω _ _, e]
          exact hjR
      · rintro (e | e | e)
        · exact Set.disjoint_left.mp (L.disjoint hj.ne') hkj
            (by rw [show w = L.right 1 from e]; exact (L.bump 1).1.1.right_mem)
        · exact Set.disjoint_left.mp (L.disjoint hj₀.ne') hkj
            (by rw [show w = L.right 0 from e]; exact (L.bump 0).1.1.right_mem)
        · exact Set.disjoint_left.mp (L.disjoint hjk.ne) hkj
            (by rw [show w = L.right (Fin.last k) from e]; exact (L.bump (Fin.last k)).1.1.right_mem)

/-- A path from the right crossing foot to a middle contact can complete
the inner cross when a left crossing-foot path reaches the old outer foot. -/
theorem Leap.outer_gap_doublecross_of_middle_contact (L : Leap S k) (hk : 3 ≤ k)
    {a y : V} {X O Y : Graph V E}
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 0))
    (hX : IsBump S X (L.left 0) (L.right 1))
    (hO : IsBump S O (L.left 1) a)
    (hY : IsGraphPathWithEnds S.G Y (L.right 0) y)
    (hYc : V(Y) ∩ L.ordinaryFrame ⊆ {L.right 0,y})
    (hy : L.MiddleContact 1 (Fin.last k) y)
    (hXO : Disjoint V(X) V(O)) (hXY : Disjoint V(X) V(Y)) (hOY : Disjoint V(O) V(Y))
    (hXavoid : ∀ i, 1 < i → Disjoint V(X) V(L.path i))
    (hOavoid : ∀ i, 1 < i → Disjoint V(O) V(L.path i)) :
    HasSeparatedDoublecross S := by
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < (1 : Fin (k + 1)).val
    omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change (1 : Fin (k + 1)).val < k
    omega
  have hOrd (i : Fin (k + 1)) (hi : 1 < i) : V(L.path i) ⊆ L.ordinaryFrame :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨i,(h₁.trans hi).ne'⟩,h⟩)
  have hYhit (i : Fin (k + 1)) (hi : 1 < i) : V(Y) ∩ V(L.path i) ⊆ {y} := by
    rintro z ⟨hz,hi'⟩
    rcases hYc ⟨hz,hOrd i hi hi'⟩ with e | e
    · exact (Set.disjoint_left.mp (L.disjoint (h₁.trans hi).ne) (L.bump 0).1.1.right_mem
        (show L.right 0 ∈ V(L.path i) from e ▸ hi')).elim
    · exact e
  have hYbar : V(Y) ∩ S.Ω.bar ⊆ {L.right 0,y} :=
    fun _ h => hYc ⟨h.1,Or.inl h.2⟩
  have hne : L.right 0 ≠ y := by
    intro e
    rcases hy with h | ⟨i,hi,_,h⟩
    · exact (L.middle_boundary_not_mem_extremes h₁ h₁k h).2.1 (e ▸ (L.bump 0).1.1.right_mem)
    · exact Set.disjoint_left.mp (L.disjoint (h₁.trans hi).ne) (L.bump 0).1.1.right_mem
        (by change L.right 0 ∈ V(L.path i); rwa [e])
  have hyk : y ∉ V(L.path (Fin.last k)) := by
    rcases hy with h | ⟨i,_,hi,h⟩
    · exact (L.middle_boundary_not_mem_extremes h₁ h₁k h).2.2.2
    · exact Set.disjoint_left.mp (L.disjoint hi.ne) h
  have hYk : Disjoint V(Y) V(L.path (Fin.last k)) :=
    Set.disjoint_left.mpr fun z hz hm => hyk (hYhit _ h₁k ⟨hz,hm⟩ ▸ hm)
  have hYb (hyb : y ∈ S.Ω.bar) : IsBump S Y (L.right 0) y :=
    ⟨⟨hY,hne,(L.bump 0).1.2.2.2,hyb⟩,hYbar⟩
  by_cases hm : ∃ j, 1 < j ∧ j < Fin.last k ∧ y ∈ V(L.path j)
  · obtain ⟨j,hj,hjk,hyj⟩ := hm
    have hv : S.Ω.IsClockwiseSeq [L.left 1,L.left j,L.left (Fin.last k),
        L.right (Fin.last k),L.right j,L.right 1] := by
      apply clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1,leapLeft j,leapLeft (Fin.last k),leapRight (Fin.last k),leapRight j,leapRight 1])
      apply List.isChain_iff_pairwise.mp
      simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
        Leap.left_val,Leap.right_val h₁.ne',Leap.right_val (h₁.trans hj).ne',
        Leap.right_val (h₁.trans h₁k).ne',Fin.val_last,h₁v] at *
      omega
    by_cases hr : y = L.right j
    · have hYr : ∀ z ∈ V(Y) ∩ V(L.path j), z = y := fun _ h => hYhit j hj h
      have hz : y ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1) := by
        rw [hr]
        exact S.Ω.mem_interval_of_lt hv (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
      exact L.separated_doublecross_of_outer_gap_replacement hj hjk ha hX hO
        (hYb hz.1.1) hXO hXY hOY (hXavoid _ h₁k) (hOavoid _ h₁k) hYk (hXavoid _ hj)
        (hOavoid _ hj) hyj (Or.inr ⟨hz, hr.symm ▸ (L.bump j).1.1.of_le le_rfl,
          Or.inl hY.right_mem, Set.disjoint_left.mpr fun z hz hzY =>
            hz.2 (Or.inr (hYr z ⟨hzY,hz.1⟩))⟩)
    · obtain ⟨I,K,_,_,hI,hK,_,hIK,_⟩ := (L.bump j).1.1.exists_split_at hyj
      let N := subgraphUnion S.G Y I
      have hN : IsGraphPathWithEnds S.G N (L.right 0) (L.left j) := by
        apply hY.subgraphUnion (hI.symm.mono (L.bump j).1.1.le)
        exact subset_antisymm (fun _ h => hYhit j hj ⟨h.1,hI.le.vertexSet_mono h.2⟩)
          (singleton_subset_iff.mpr ⟨hY.right_mem,hI.right_mem⟩)
      have hNc : V(N) ∩ S.Ω.bar ⊆ {L.right 0,L.left j} := by
        rintro z ⟨hz | hz,hb⟩
        · rcases hYbar ⟨hz,hb⟩ with e | e
          · exact Or.inl e
          · exact Or.inr (((L.bump j).2 ⟨e ▸ hyj,hb⟩).resolve_right (fun he => hr (e.symm.trans he)))
        · apply Or.inr
          refine ((L.bump j).2 ⟨hI.le.vertexSet_mono hz,hb⟩).resolve_right fun e => hr ?_
          have hf : L.right j ∈ V(I) ∩ V(K) :=
            ⟨(show z = L.right j from e) ▸ hz,hK.right_mem⟩
          rw [hIK] at hf
          exact (show L.right j = y from hf).symm
      have hz : L.left j ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) :=
        S.Ω.mem_interval_of_lt hv (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
      refine L.separated_doublecross_of_outer_gap_replacement hj hjk ha hX hO
        ⟨⟨hN,?_,(L.bump 0).1.2.2.2,hz.1.1⟩,hNc⟩ hXO
        (hXY.union_right ((hXavoid _ hj).mono_right hI.le.vertexSet_mono))
        (hOY.union_right ((hOavoid _ hj).mono_right hI.le.vertexSet_mono))
        (hXavoid _ h₁k) (hOavoid _ h₁k)
        (hYk.union_left ((L.disjoint hjk.ne).mono_left hI.le.vertexSet_mono))
        (hXavoid _ hj) (hOavoid _ hj) hyj
        (Or.inl ⟨hz,hK.symm,Or.inl (Or.inl hY.right_mem),?_⟩)
      · intro e
        exact Set.disjoint_left.mp (L.disjoint (h₁.trans hj).ne) (L.bump 0).1.1.right_mem
          (by change L.right 0 ∈ V(L.path j); rw [e]; exact (L.bump j).1.1.left_mem)
      · refine Set.disjoint_left.mpr fun z hz' hNz => hz'.2 (Or.inr ?_)
        rcases hNz with hzY | hzI
        · exact hYhit j hj ⟨hzY,hK.le.vertexSet_mono hz'.1⟩
        · exact hIK ▸ (show z ∈ V(I) ∩ V(K) from ⟨hzI,hz'.1⟩)
  · let j : Fin (k + 1) := ⟨2,by omega⟩
    have hj : 1 < j := by change (1 : Fin (k + 1)).val < 2; omega
    have hjk : j < Fin.last k := by change 2 < k; omega
    have hYj : Disjoint V(Y) V(L.path j) := Set.disjoint_left.mpr fun z hz hi =>
      hm ⟨j,hj,hjk,hYhit _ hj ⟨hz,hi⟩ ▸ hi⟩
    rcases hy.resolve_right hm with hy | hy
    · exact L.separated_doublecross_of_outer_gap_replacement hj hjk ha hX hO (hYb hy.1.1)
        hXO hXY hOY (hXavoid _ h₁k) (hOavoid _ h₁k) hYk (hXavoid _ hj) (hOavoid _ hj)
        (L.bump j).1.1.left_mem (Or.inl ⟨hy,(L.bump j).1.1.symm.of_le le_rfl,Or.inr rfl,hYj.symm.mono_left sdiff_subset⟩)
    · exact L.separated_doublecross_of_outer_gap_replacement hj hjk ha hX hO (hYb hy.1.1)
        hXO hXY hOY (hXavoid _ h₁k) (hOavoid _ h₁k) hYk (hXavoid _ hj) (hOavoid _ hj)
        (L.bump j).1.1.right_mem (Or.inr ⟨hy,(L.bump j).1.1.of_le le_rfl,Or.inr rfl,hYj.symm.mono_left sdiff_subset⟩)

namespace Leap.CircuitFrame.RayPair

variable {L : Leap S k} {F : L.CircuitFrame} (R : F.RayPair)

private theorem outer_bump_of_bridge_off_right_section (hk : 3 ≤ k)
    {a b : V} {Q : Graph V E} (ha : a ∈ S.Ω.bar) (hav : a ∉ V(L.path 1))
    (hb : b ∈ V(L.path 1)) (hbR : b ∉ V(R.rightSection))
    (hQ : IsGraphPathWithEnds S.G Q a b)
    (hQonly : ∀ z ∈ V(Q), z ∈ L.ordinaryFrame → z = a ∨ z = b) :
    ∃ U, IsGraphPathWithEnds (L.path 1) U (L.left 1) b ∧
      Disjoint V(U) V(R.rightSection) ∧ IsBump S (subgraphUnion S.G U Q) (L.left 1) a := by
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    change 1 % (k + 1) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have hside : V(L.path 1) ⊆ L.ordinaryFrame :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1,h₁⟩,h⟩)
  let P := subgraphUnion (L.path 1) R.leftSection R.middleSection
  have hP : IsGraphPathWithEnds (L.path 1) P (L.left 1) R.rightEnd :=
    R.left_path.subgraphUnion R.middle_path
      (subset_antisymm (fun _ h => R.left_inter ⟨h.2,h.1⟩)
        (singleton_subset_iff.mpr ⟨R.left_path.right_mem,R.middle_path.left_mem⟩))
  have hbP : b ∈ V(P) := by rw [R.section_cover] at hb; exact hb.resolve_right hbR
  obtain ⟨U,J,hUP,_,hU,hJ,_,hUJ,_⟩ := hP.exists_split_at hbP
  have hUR : Disjoint V(U) V(R.rightSection) := by
    refine Set.disjoint_left.mpr fun z hz hR => ?_
    have e : z = R.rightEnd := (hUP.vertexSet_mono hz).elim
      (fun h => (Set.disjoint_left.mp R.sections_disjoint h hR).elim)
      (fun h => R.right_inter ⟨h,hR⟩)
    have hh : z ∈ V(U) ∩ V(J) := ⟨hz,e.symm ▸ hJ.right_mem⟩
    rw [hUJ] at hh
    exact hbR ((show z = b from hh) ▸ hR)
  have hUL := hUP.trans hP.le
  let O := subgraphUnion S.G U Q
  have hO : IsGraphPathWithEnds S.G O (L.left 1) a := by
    apply (hU.mono (hP.le.trans (L.bump 1).1.1.le)).subgraphUnion hQ.symm
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.right_mem,hQ.right_mem⟩)
    rintro z ⟨hz, hq⟩
    exact (hQonly z hq (hside (hUL.vertexSet_mono hz))).resolve_left
      (fun e => hav (e ▸ hUL.vertexSet_mono hz))
  refine ⟨U,hU.mono hP.le,hUR,⟨⟨hO,fun e => hav (e ▸ (L.bump 1).1.1.left_mem),
    (L.bump 1).1.2.2.1,ha⟩,?_⟩⟩
  rintro z ⟨hz | hz,hbar⟩
  · exact Or.inl (((L.bump 1).2 ⟨hUL.vertexSet_mono hz,hbar⟩).resolve_right
      (fun e => Set.disjoint_left.mp hUR hz (e.symm ▸ R.right_path.left_mem)))
  · rcases hQonly z hz (Or.inl hbar) with e | e
    · exact Or.inr e
    · exact Or.inl (e.trans (((L.bump 1).2 ⟨hb,e ▸ hbar⟩).resolve_right
        (fun he => hbR (he.symm ▸ R.right_path.left_mem))))

/-- A bridge from the boundary arc before the crossing foot to the
outside bump, missing its right section at the arrival, yields a
separated doublecross. The unused right section supplies the outer exit. -/
private theorem outer_gap_bridge_obstruction_with_ray_on_left
    (A : F.Arcs) (hk : 3 ≤ k) (hleft : R.rightContact ∈ V(A.left))
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {a b : V} (ha : a ∈ S.Ω.interval (L.right 1) (L.left 0))
    (haf : ∀ i j, Λ.vertex i j ≠ a)
    (hb : b ∈ V(L.path 1)) (hbR : b ∉ V(R.rightSection))
    (hbridge : Λ.Bridge a b) :
    HasSeparatedDoublecross S := by
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    change 1 % (k + 1) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have hside : V(L.path 1) ⊆ L.ordinaryFrame :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1,h₁⟩,h⟩)
  obtain ⟨Q,hQ,hQi⟩ := hbridge
  have hcov := R.covers_circuit_frame hΛ
  have hQonly {z : V} (hz : z ∈ V(Q)) (hf : z ∈ Λ.frame) : z = a ∨ z = b := by
    by_contra! h
    exact hQi z hz h.1 h.2 hf
  have hanot (i : Fin 3) : a ∉ V(F.spoke i) := by
    intro h
    fin_cases i
    · obtain ⟨j,hj⟩ := (hΛ 0).symm ▸ h
      exact haf 0 j hj
    · obtain ⟨j,hj⟩ := (hΛ 1).symm ▸ h
      exact haf 1 j hj
    · obtain ⟨j,hj⟩ := (hΛ 2).symm ▸ h
      exact haf 2 j hj
  have ha₀ : a ≠ L.left 0 := fun e => hanot 0
    ((e.trans F.root_zero.symm).symm ▸ (F.path 0).1.left_mem)
  have ha₁ : a ≠ L.right 0 := fun e => hanot 1
    ((e.trans F.root_one.symm).symm ▸ (F.path 1).1.left_mem)
  have ha₂ : a ≠ F.root 2 := fun e => hanot 2 (e.symm ▸ (F.path 2).1.left_mem)
  have horder (i : Fin (k + 1)) (hi : 1 < i) :
      S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left i,L.right i,L.right 1] := by
    have h₁v : (1 : Fin (k + 1)).val = 1 := by
      change 1 % (k + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    have hi₀ : i ≠ 0 := fun e => by simp [e] at hi
    apply clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0,leapLeft 1,leapLeft i,leapRight i,leapRight 1])
    apply List.isChain_iff_pairwise.mp
    have := i.isLt
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
      Leap.left_val,Leap.right_val hi₀,Leap.right_val h₁,Fin.val_zero,h₁v] at *
    omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change 1 % (k + 1) < k
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have haD (i : Fin (k + 1)) (hi : 1 < i) : a ∉ V(L.path i) := by
    intro h
    have hc := horder i hi
    apply Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha
    rcases (L.bump i).2 ⟨h,ha.1.1⟩ with rfl | rfl
    · exact S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 2) (i₃ := 4) (by decide) (by decide) (by simp)
    · exact S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp)
  have hav : a ∉ V(L.path 1) := by
    intro h
    rcases (L.bump 1).2 ⟨h,ha.1.1⟩ with e | e
    · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha
        (e.symm ▸ S.Ω.mem_interval_of_lt (horder (Fin.last k) h₁k)
          (i₁ := 0) (i₂ := 1) (i₃ := 4) (by decide) (by decide) (by simp))
    · exact S.Ω.not_mem_interval_left _ _ (e ▸ ha)
  obtain ⟨U,hU,hUR,hOb⟩ := R.outer_bump_of_bridge_off_right_section hk ha.1.1 hav hb hbR hQ
    (fun _ hz h => hQonly hz (hcov (Or.inl (Or.inl h))))
  have hUL := hU.le
  let O := subgraphUnion S.G U Q
  obtain ⟨C,T,hC,_,hCp,hTp,_,hCT,_⟩ :=
    A.left_path.exists_split_at hleft
  have hc₂ : R.rightContact ≠ F.tip 2 := fun e =>
    Set.disjoint_left.mp (R.right_ray.disjoint 2) R.right_ray.path.1.left_mem (e.symm ▸ (F.path 2).1.right_mem)
  have hc₂' : F.tip 2 ∉ V(C) := by
    intro h
    have he : F.tip 2 ∈ V(C) ∩ V(T) := ⟨h,hTp.right_mem⟩
    rw [hCT] at he
    exact hc₂ (show F.tip 2 = R.rightContact from he).symm
  obtain ⟨H,hH,hHs,hHF⟩ := A.rightAttachment
  obtain ⟨X₁,hX₁,hX₁s⟩ := Society.exists_path_subset_union_of_paths (F.path 0).1
    (hCp.mono (A.left_path.le.trans F.circuit.1))
  obtain ⟨X₂,hX₂,hX₂s⟩ := Society.exists_path_subset_union_of_paths hX₁ R.right_ray.path.1
  obtain ⟨X,hX,hXs⟩ := Society.exists_path_subset_union_of_paths hX₂
    (R.right_path.symm.mono (L.bump 1).1.1.le)
  obtain ⟨Y,hY,hYs⟩ := Society.exists_path_subset_union_of_paths (F.path 1).1 hH
  have hXV : V(X) ⊆ (V(F.spoke 0) ∪ V(C)) ∪ V(R.rightRay) ∪ V(R.rightSection) :=
    hXs.trans (union_subset_union (hX₂s.trans (union_subset_union hX₁s Subset.rfl)) Subset.rfl)
  have hXf : V(X) ∩ L.ordinaryFrame ⊆ {L.left 0} ∪ V(R.rightSection) := by
    rintro z ⟨hz,hf⟩
    rcases hXV hz with ((hz | hz) | hz) | hz
    · exact Or.inl (((F.path 0).eq_left_of_mem_X hz hf).trans F.root_zero)
    · obtain ⟨i,rfl⟩ := F.cycle_contact ⟨A.left_path.le.vertexSet_mono (hC.vertexSet_mono hz),hf⟩
      fin_cases i
      · exact Or.inl (((F.path 0).eq_left_of_mem_X (F.path 0).1.right_mem hf).trans F.root_zero)
      · exact (A.second_tip_not_mem_left (hC.vertexSet_mono hz)).elim
      · exact (hc₂' hz).elim
    · exact Or.inr ((R.right_ray.path.eq_right_of_mem_Y hz hf).symm ▸ R.right_path.right_mem)
    · exact Or.inr hz
  have hYf : V(Y) ∩ L.ordinaryFrame ⊆ {L.right 0,F.root 2} := by
    rintro z ⟨hz,hf⟩
    rcases hYs hz with hz | hz
    · exact Or.inl (((F.path 1).eq_left_of_mem_X hz hf).trans F.root_one)
    · rcases hHF ⟨hz,Or.inl hf⟩ with e | e
      · exact Or.inl (((F.path 1).eq_left_of_mem_X (e.symm ▸ (F.path 1).1.right_mem) hf).trans F.root_one)
      · exact Or.inr e
  have hYR : Disjoint V(Y) V(L.path 1) := by
    refine Set.disjoint_left.mpr fun z hz hr => ?_
    rcases hYf ⟨hz,hside hr⟩ with e | e
    · exact Set.disjoint_left.mp (L.disjoint h₁.symm) (L.bump 0).1.1.right_mem
        (show L.right 0 ∈ V(L.path 1) from e ▸ hr)
    · exact Set.disjoint_left.mp (F.spoke_disjoint_outside hk 2) (F.path 2).1.left_mem
        (show F.root 2 ∈ V(L.path 1) from e ▸ hr)
  have hxne : L.left 0 ≠ L.right 1 := by
    intro e
    apply Set.disjoint_left.mp (L.disjoint h₁.symm) (L.bump 0).1.1.left_mem
    change L.left 0 ∈ V(L.path 1)
    rw [e]
    exact (L.bump 1).1.1.right_mem
  have hXb : IsBump S X (L.left 0) (L.right 1) := by
    refine ⟨⟨F.root_zero ▸ hX,hxne,
      (L.bump 0).1.2.2.1,(L.bump 1).1.2.2.2⟩,?_⟩
    rintro z ⟨hz,hbar⟩
    rcases hXf ⟨hz,Or.inl hbar⟩ with e | h
    · exact Or.inl e
    · exact Or.inr (((L.bump 1).2 ⟨R.right_path.le.vertexSet_mono h,hbar⟩).resolve_left
        (fun e => Set.disjoint_left.mp R.sections_disjoint (e.symm ▸ R.left_path.left_mem) h))
  have hXavoid (i : Fin (k + 1)) (hi : 1 < i) : Disjoint V(X) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hi' => ?_
    have hf : z ∈ L.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨i,fun e => by simp [e] at hi⟩,hi'⟩)
    rcases hXf ⟨hz,hf⟩ with e | h
    · exact Set.disjoint_left.mp (L.disjoint (fun e => by simp [← e] at hi))
        (L.bump 0).1.1.left_mem (show L.left 0 ∈ V(L.path i) from e ▸ hi')
    · exact Set.disjoint_left.mp (L.disjoint hi.ne) (R.right_path.le.vertexSet_mono h) hi'
  have hOavoid (i : Fin (k + 1)) (hi : 1 < i) : Disjoint V(O) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hi' => ?_
    rcases hz with hz | hz
    · exact Set.disjoint_left.mp (L.disjoint hi.ne) (hUL.vertexSet_mono hz) hi'
    · have hf : z ∈ L.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨i,fun e => by simp [e] at hi⟩,hi'⟩)
      rcases hQonly hz (hcov (Or.inl (Or.inl hf))) with rfl | rfl
      · exact haD i hi hi'
      · exact Set.disjoint_left.mp (L.disjoint hi.ne) hb hi'
  have hOY : Disjoint V(O) V(Y) := by
    refine hYR.symm.mono_left hUL.vertexSet_mono |>.union_left ?_
    refine Set.disjoint_left.mpr fun z hz hy' => ?_
    have hframe : z ∈ Λ.frame := by
      rcases hYs hy' with h | h
      · exact hcov (Or.inr (mem_iUnion.mpr ⟨1,h⟩))
      · exact hcov ((hHs h).elim
          (fun h => Or.inl (Or.inr (A.right_path.le.vertexSet_mono h)))
          (fun h => Or.inr (mem_iUnion.mpr ⟨2,h⟩)))
    rcases hQonly hz hframe with rfl | rfl
    · exact (hYf ⟨hy',Or.inl ha.1.1⟩).elim ha₁ ha₂
    · exact Set.disjoint_left.mp hYR hy' hb
  have hOX : Disjoint V(O) V(X) := by
    refine Set.disjoint_left.mpr fun z hz hx => ?_
    have hUX (hu : z ∈ V(U)) : False := by
      rcases hXf ⟨hx,hside (hUL.vertexSet_mono hu)⟩ with e | h
      · exact Set.disjoint_left.mp (L.disjoint h₁.symm) (L.bump 0).1.1.left_mem
          (show L.left 0 ∈ V(L.path 1) from e ▸ hUL.vertexSet_mono hu)
      · exact Set.disjoint_left.mp hUR hu h
    rcases hz with hz | hz
    · exact hUX hz
    · have hframe : z ∈ Λ.frame := by
        rcases hXV hx with ((h | h) | h) | h
        · exact hcov (Or.inr (mem_iUnion.mpr ⟨0,h⟩))
        · exact hcov (Or.inl (Or.inr (A.left_path.le.vertexSet_mono (hC.vertexSet_mono h))))
        · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
        · exact hcov (Or.inl (Or.inl (hside (R.right_path.le.vertexSet_mono h))))
      rcases hQonly hz hframe with rfl | rfl
      · exact (hXf ⟨hx,Or.inl ha.1.1⟩).elim ha₀
          (fun h => hav (R.right_path.le.vertexSet_mono h))
      · exact hUX hU.right_mem
  have hXY : Disjoint V(X) V(Y) := by
    refine Set.disjoint_left.mpr fun z hx hy' => ?_
    rcases hXV hx with ((hx | hx) | hx) | hx
    · rcases hYs hy' with hy' | hy'
      · exact Set.disjoint_left.mp (F.disjoint (by decide : (0 : Fin 3) ≠ 1)) hx hy'
      · rcases hHs hy' with h | h
        · exact A.first_tip_not_mem_right
            ((F.path 0).eq_right_of_mem_Y hx (A.right_path.le.vertexSet_mono h) ▸ h)
        · exact Set.disjoint_left.mp (F.disjoint (by decide : (0 : Fin 3) ≠ 2)) hx h
    · have hL := hC.vertexSet_mono hx
      have hC' := A.left_path.le.vertexSet_mono hL
      rcases hYs hy' with hy' | hy'
      · exact A.second_tip_not_mem_left ((F.path 1).eq_right_of_mem_Y hy' hC' ▸ hL)
      · rcases hHs hy' with h | h
        · exact hc₂' (A.left_right ⟨hL,h⟩ ▸ hx)
        · exact hc₂' ((F.path 2).eq_right_of_mem_Y h hC' ▸ hx)
    · rcases hYs hy' with hy' | hy'
      · exact Set.disjoint_left.mp (R.right_ray.disjoint 1) hx hy'
      · rcases hHs hy' with h | h
        · have he := R.right_ray.path.eq_left_of_mem_X hx (A.right_path.le.vertexSet_mono h)
          exact hc₂ (A.left_right ⟨hleft,he ▸ h⟩)
        · exact Set.disjoint_left.mp (R.right_ray.disjoint 2) hx h
    · exact Set.disjoint_left.mp hYR hy' (R.right_path.le.vertexSet_mono hx)
  exact L.outer_gap_doublecross_of_middle_contact hk ha hXb hOb (F.root_one ▸ hY)
    hYf F.root_two hOX.symm hXY hOY hXavoid hOavoid

end Leap.CircuitFrame.RayPair

/-- The outer-bump replacement and the freed ray produce three crossed
paths for a left-side exit, or a gridlet for a right-side exit before
the new foot. -/
theorem Leap.obstruction_of_inner_gap_outer_replacement (L : Leap S k) (hk : 3 ≤ k)
    {a z : V} {O D : Graph V E}
    (ha : a ∈ S.Ω.interval (L.right 2) (L.right 1))
    (hz : z ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∨
      z ∈ S.Ω.interval (L.right (Fin.last k)) a)
    (hO : IsBump S O (L.left 1) a) (hD : IsBump S D (L.right 1) z)
    (hO₀ : Disjoint V(O) V(L.path 0)) (hD₀ : Disjoint V(D) V(L.path 0))
    (hOD : Disjoint V(O) V(D)) (hOk : Disjoint V(O) V(L.path (Fin.last k)))
    (hDk : Disjoint V(D) V(L.path (Fin.last k))) :
    HasSocietyObstruction S := by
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
  have h₀k : (0 : Fin (k + 1)) < Fin.last k := by change 0 < k; omega
  have hbase : S.Ω.IsClockwiseSeq
      [L.left 0,L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k),L.right 2,L.right 1] := by
    apply clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0,leapLeft 1,leapLeft (Fin.last k),leapRight 0,
        leapRight (Fin.last k),leapRight 2,leapRight 1])
    apply List.isChain_iff_pairwise.mp
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
      Leap.left_val,Leap.right_zero,Leap.right_val h₀k.ne',Leap.right_val h₁.ne',
      Leap.right_val h₂.ne',Fin.val_last,Fin.val_zero,h₁v,h₂v]
    omega
  have hnew := clockwise_insert_between S.Ω
    (L := [L.left 0,L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k)]) (M := []) hbase ha
  have h : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k),a,L.right 1] :=
    hnew.sublist (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  rcases hz with hz | hz
  · have hs := clockwise_insert_between S.Ω (L := [L.left 0])
      (M := [L.right 0,L.right (Fin.last k),a,L.right 1]) h hz
    have ho : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,z,L.right 0,a,L.right 1] :=
      hs.sublist (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    refine Or.inr (Or.inl ⟨![L.left 0,L.left 1,z],![L.right 0,a,L.right 1],![L.path 0,O,D],ho,?_,?_⟩)
    · intro i
      fin_cases i
      · exact L.bump 0
      · exact hO
      · exact reverse_bump hD
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim | exact hO₀ | exact hO₀.symm
        | exact hD₀ | exact hD₀.symm | exact hOD | exact hOD.symm
  · have hs := clockwise_insert_between S.Ω
      (L := [L.left 0,L.left 1,L.left (Fin.last k),L.right 0]) (M := [L.right 1]) h hz
    have hor : S.Ω.IsClockwiseSeq [L.left 1,L.left (Fin.last k),L.right 0,L.right (Fin.last k),z,a,
        L.right 1,L.left 0] := hs.append_comm (L₁ := [L.left 0])
    refine Or.inr (Or.inr (Or.inl ⟨![L.left 1,L.left (Fin.last k),L.right 0,z],
      ![a,L.right (Fin.last k),L.left 0,L.right 1],![O,L.path (Fin.last k),L.path 0,D],
      Or.inl hor,?_,?_⟩))
    · intro i
      fin_cases i
      · exact hO
      · exact L.bump (Fin.last k)
      · exact reverse_bump (L.bump 0)
      · exact reverse_bump hD
    · intro i j hij w hw
      have hd := L.disjoint h₀k.ne
      exfalso
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim
        | exact Set.disjoint_left.mp hO₀ hw.1 hw.2 | exact Set.disjoint_left.mp hO₀.symm hw.1 hw.2
        | exact Set.disjoint_left.mp hD₀ hw.1 hw.2 | exact Set.disjoint_left.mp hD₀.symm hw.1 hw.2
        | exact Set.disjoint_left.mp hOD hw.1 hw.2 | exact Set.disjoint_left.mp hOD.symm hw.1 hw.2
        | exact Set.disjoint_left.mp hOk hw.1 hw.2 | exact Set.disjoint_left.mp hOk.symm hw.1 hw.2
        | exact Set.disjoint_left.mp hDk hw.1 hw.2 | exact Set.disjoint_left.mp hDk.symm hw.1 hw.2
        | exact Set.disjoint_left.mp hd hw.1 hw.2 | exact Set.disjoint_left.mp hd.symm hw.1 hw.2

namespace Leap.CircuitFrame.RayPair

variable {L : Leap S k} {F : L.CircuitFrame} (R : F.RayPair)

/-- KNTW Lemma 4.16, Claim (8), when the third root remains between the
outermost and innermost bumps after the slide. -/
theorem inner_gap_bridge_obstruction_of_arrival_off_right_section
    (A : F.Arcs) (hcan : L.path 0 = A.crossingBump)
    (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {a b : V} (ha : a ∈ S.Ω.interval (L.right 2) (L.right 1))
    (haf : ∀ i j, Λ.vertex i j ≠ a)
    (hb : b ∈ V(L.path 1)) (hbR : b ∉ V(R.rightSection))
    (hroot' : F.root 2 ∉ S.Ω.interval a (L.right 1))
    (hbridge : Λ.Bridge a b) :
    HasSocietyObstruction S := by
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂v : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < (1 : Fin (k + 1)).val
    omega
  have h₂ : (1 : Fin (k + 1)) < 2 := by
    change (1 : Fin (k + 1)).val < (2 : Fin (k + 1)).val
    omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change (1 : Fin (k + 1)).val < k
    omega
  have hbump (i : Fin (k + 1)) (hi : i ≠ 0) : V(L.path i) ⊆ L.ordinaryFrame :=
    fun _ hz => Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hz⟩)
  have hanot (i : Fin 3) : a ∉ V(F.spoke i) := by
    intro h
    fin_cases i
    · obtain ⟨j,hj⟩ := (hΛ 0).symm ▸ h
      exact haf 0 j hj
    · obtain ⟨j,hj⟩ := (hΛ 1).symm ▸ h
      exact haf 1 j hj
    · obtain ⟨j,hj⟩ := (hΛ 2).symm ▸ h
      exact haf 2 j hj
  have ha₂ : a ≠ F.root 2 := fun e => hanot 2 (e.symm ▸ (F.path 2).1.left_mem)
  have hNested (i : Fin (k + 1)) (hi : 1 < i) :
      S.Ω.IsClockwiseSeq [L.left 1,L.left i,L.right i,L.right 1] := by
    apply clockwise_map_of_increasing L.clockwise (I := [leapLeft 1,leapLeft i,leapRight i,leapRight 1])
    apply List.isChain_iff_pairwise.mp
    have := i.isLt
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
      Leap.left_val,Leap.right_val (h₁.trans hi).ne',Leap.right_val h₁.ne',h₁v] at *
    omega
  have hav : a ∉ V(L.path 1) := by
    have hab : L.left 1 ∈ S.Ω.interval (L.right 1) (L.right 2) := by
      have h := hNested 2 h₂
      exact S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt h
        (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    intro h
    rcases (L.bump 1).2 ⟨h,ha.1.1⟩ with e | e
    · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha (e.symm ▸ hab)
    · exact S.Ω.not_mem_interval_right _ _ (e ▸ ha)
  have haBefore (i : Fin (k + 1)) (hi : 1 < i) :
      a ∈ S.Ω.interval (L.right i) (L.right 1) := by
    rcases eq_or_ne i 2 with rfl | hi₂
    · exact ha
    have hi₂' : (2 : Fin (k + 1)) < i := by
      have h := Fin.val_ne_of_ne hi₂
      simp only [Fin.lt_def,h₂v,h₁v] at hi h ⊢
      omega
    have h : S.Ω.IsClockwiseSeq [L.right i,L.right 2,L.right 1] := by
      apply clockwise_map_of_increasing L.clockwise
        (I := [leapRight i,leapRight 2,leapRight 1])
      apply List.isChain_iff_pairwise.mp
      have := i.isLt
      simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
        Leap.right_val (h₁.trans hi).ne',Leap.right_val (h₁.trans h₂).ne',Leap.right_val h₁.ne',
        h₁v,h₂v] at *
      omega
    exact S.Ω.interval_subset_interval_right
      (S.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)) ha
  have haq (i : Fin (k + 1)) (hi : 1 < i) : a ∉ V(L.path i) := by
    intro h
    have hak := haBefore i hi
    rcases (L.bump i).2 ⟨h,ha.1.1⟩ with e | e
    · have hr := hNested i hi
      have hs : L.left i ∈ S.Ω.interval (L.right 1) (L.right i) :=
        S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hr
          (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
      exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hak (e.symm ▸ hs)
    · exact S.Ω.not_mem_interval_left _ _ (e ▸ hak)
  have hbefore (h : F.root 2 ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1)) :
      F.root 2 ∈ S.Ω.interval (L.right (Fin.last k)) a := by
    rw [S.Ω.interval_eq_union_of_mem (haBefore _ h₁k)] at h
    rcases h with (h | h) | h
    · exact h
    · exact (ha₂ h.symm).elim
    · exact (hroot' h).elim
  obtain ⟨Q,hQ,hQi⟩ := hbridge
  have hcov := R.covers_circuit_frame hΛ
  have hQonly {z : V} (hz : z ∈ V(Q)) (hf : z ∈ Λ.frame) : z = a ∨ z = b := by
    by_contra! h
    exact hQi z hz h.1 h.2 hf
  obtain ⟨U,hU,hUR,hOb⟩ := R.outer_bump_of_bridge_off_right_section hk ha.1.1 hav hb hbR hQ
    (fun _ hp hf => hQonly hp (hcov (Or.inl (Or.inl hf))))
  let O := subgraphUnion S.G U Q
  obtain ⟨T,hT,hTd⟩ := A.outside_ray_to_third_tip hk hno R.right_ray
  obtain ⟨D₁,hD₁,hD₁s⟩ := Society.exists_path_subset_union_of_paths
    (R.right_path.mono (L.bump 1).1.1.le) R.right_ray.path.1.symm
  obtain ⟨D₂,hD₂,hD₂s⟩ := Society.exists_path_subset_union_of_paths hD₁ (hT.mono F.circuit.1)
  obtain ⟨D,hD,hDs⟩ := Society.exists_path_subset_union_of_paths hD₂ (F.path 2).1.symm
  have hDV : V(D) ⊆ ((V(R.rightSection) ∪ V(R.rightRay)) ∪ V(T)) ∪ V(F.spoke 2) :=
    hDs.trans (union_subset_union (hD₂s.trans (union_subset_union hD₁s Subset.rfl)) Subset.rfl)
  have hDf : V(D) ∩ L.ordinaryFrame ⊆ V(R.rightSection) ∪ {F.root 2} := by
    rintro z ⟨hz,hf⟩
    rcases hDV hz with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inl ((R.right_ray.path.eq_right_of_mem_Y h hf).symm ▸ R.right_path.right_mem)
    · obtain ⟨i,rfl⟩ := F.cycle_contact ⟨hT.le.vertexSet_mono h,hf⟩
      fin_cases i
      · exact (Set.disjoint_left.mp hTd h A.crossing_path.left_mem).elim
      · exact (Set.disjoint_left.mp hTd h A.crossing_path.right_mem).elim
      · exact Or.inr ((F.path 2).eq_left_of_mem_X (F.path 2).1.right_mem hf)
    · exact Or.inr ((F.path 2).eq_left_of_mem_X h hf)
  have hDne : L.right 1 ≠ F.root 2 := by
    intro e
    apply Set.disjoint_left.mp (F.spoke_disjoint_outside hk 2) (F.path 2).1.left_mem
    rw [← e]
    exact (L.bump 1).1.1.right_mem
  have hDbar : V(D) ∩ S.Ω.bar ⊆ {L.right 1,F.root 2} := by
    rintro z ⟨hp,hbar⟩
    rcases hDf ⟨hp,Or.inl hbar⟩ with h | h
    · exact Or.inl (((L.bump 1).2 ⟨R.right_path.le.vertexSet_mono h,hbar⟩).resolve_left
        (fun e => Set.disjoint_left.mp R.sections_disjoint (e.symm ▸ R.left_path.left_mem) h))
    · exact Or.inr h
  have hD₀ : Disjoint V(D) V(L.path 0) := by
    rw [hcan, A.crossingBump_vertices]
    apply Disjoint.mono_left hDV
    simp only [disjoint_union_left]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [← A.crossingBump_vertices, ← hcan]
      exact (L.disjoint h₁.ne').mono_left R.right_path.le.vertexSet_mono
    · refine ((R.right_ray.disjoint 0).union_right ?_).union_right (R.right_ray.disjoint 1)
      exact Set.disjoint_left.mpr fun _ h hc => Set.disjoint_left.mp hTd hT.left_mem
        (R.right_ray.path.eq_left_of_mem_X h (A.crossing_path.le.vertexSet_mono hc) ▸ hc)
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
      rw [hcan, A.crossingBump_vertices] at h₀
      rcases h₀ with (h | h) | h
      · exact hcov (Or.inr (mem_iUnion.mpr ⟨0,h⟩))
      · exact hcov (Or.inl (Or.inr (A.crossing_path.le.vertexSet_mono h)))
      · exact hcov (Or.inr (mem_iUnion.mpr ⟨1,h⟩))
    rcases hQonly hp hf with rfl | rfl
    · rcases (L.bump 0).2 ⟨h₀,ha.1.1⟩ with e | e
      · exact hanot 0 ((e.trans F.root_zero.symm).symm ▸ (F.path 0).1.left_mem)
      · exact hanot 1 ((e.trans F.root_one.symm).symm ▸ (F.path 1).1.left_mem)
    · exact Set.disjoint_left.mp (L.disjoint h₁.ne') hb h₀
  have hOD : Disjoint V(O) V(D) := by
    refine Set.disjoint_left.mpr fun z ho hd => ?_
    have hYcontact (hp : z ∈ V(L.path 1)) : z ∈ V(R.rightSection) := by
      exact (hDf ⟨hd,hbump _ h₁.ne' hp⟩).resolve_right fun e =>
        Set.disjoint_left.mp (F.spoke_disjoint_outside hk 2) (F.path 2).1.left_mem
          (show F.root 2 ∈ V(L.path 1) from e ▸ hp)
    rcases ho with ho | ho
    · exact Set.disjoint_left.mp hUR ho (hYcontact (hU.le.vertexSet_mono ho))
    · have hf : z ∈ Λ.frame := by
        rcases hDV hd with ((h | h) | h) | h
        · exact hcov (Or.inl (Or.inl (hbump _ h₁.ne' (R.right_path.le.vertexSet_mono h))))
        · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
        · exact hcov (Or.inl (Or.inr (hT.le.vertexSet_mono h)))
        · exact hcov (Or.inr (mem_iUnion.mpr ⟨2,h⟩))
      rcases hQonly ho hf with rfl | rfl
      · exact (hDf ⟨hd,Or.inl ha.1.1⟩).elim (fun h => hav (R.right_path.le.vertexSet_mono h)) ha₂
      · exact hbR (hYcontact hb)
  have hOi (i : Fin (k + 1)) (hi : 1 < i) : Disjoint V(O) V(L.path i) := by
    refine ((L.disjoint hi.ne).mono_left hU.le.vertexSet_mono).union_left ?_
    refine Set.disjoint_left.mpr fun _ hz h => ?_
    rcases hQonly hz (hcov (Or.inl (Or.inl (hbump _ (h₁.trans hi).ne' h)))) with rfl | rfl
    · exact haq i hi h
    · exact Set.disjoint_left.mp (L.disjoint hi.ne) hb h
  have hDi (i : Fin (k + 1)) (hi : 1 < i) : V(D) ∩ V(L.path i) ⊆ {F.root 2} := by
    rintro z ⟨hz,hm⟩
    exact (hDf ⟨hz,hbump _ (h₁.trans hi).ne' hm⟩).resolve_left fun h =>
      Set.disjoint_left.mp (L.disjoint hi.ne) (R.right_path.le.vertexSet_mono h) hm
  have hDk : Disjoint V(D) V(L.path (Fin.last k)) := by
    refine Set.disjoint_left.mpr fun _ hz h => ?_
    have he := hDi _ h₁k ⟨hz,h⟩
    rcases F.root_two with hm | ⟨i,_,hik,hr⟩
    · exact (L.middle_boundary_not_mem_extremes h₁ h₁k hm).2.2.2 (he ▸ h)
    · exact Set.disjoint_left.mp (L.disjoint hik.ne) hr (he ▸ h)
  have finish (hy : F.root 2 ∈ L.middleBoundary 1 (Fin.last k)) :=
    L.obstruction_of_inner_gap_outer_replacement hk ha (hy.imp_right hbefore) hOb
      ⟨⟨hD,hDne,(L.bump 1).1.2.2.2,hy.elim (fun h => h.1.1) (fun h => h.1.1)⟩,hDbar⟩
      hO₀ hD₀ hOD (hOi _ h₁k) hDk
  rcases F.root_two with hm | ⟨i,hi,hik,hr⟩
  · exact finish hm
  · have hv : S.Ω.IsClockwiseSeq [L.left 1,L.left i,L.left (Fin.last k),
        L.right (Fin.last k),L.right i,L.right 1] := by
      apply clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1,leapLeft i,leapLeft (Fin.last k),leapRight (Fin.last k),leapRight i,leapRight 1])
      apply List.isChain_iff_pairwise.mp
      simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
        Leap.left_val,Leap.right_val h₁.ne',Leap.right_val (h₁.trans hi).ne',
        Leap.right_val (h₁.trans h₁k).ne',Fin.val_last,h₁v] at *
      omega
    by_cases he : F.root 2 = L.right i
    · apply finish
      exact Or.inr (he.symm ▸ S.Ω.mem_interval_of_lt hv
        (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp))
    · obtain ⟨I,J,_,_,hI,hJ,_,hIJ,_⟩ := (L.bump i).1.1.exists_split_at hr
      let N := subgraphUnion S.G D I
      have hN : IsGraphPathWithEnds S.G N (L.right 1) (L.left i) := by
        apply hD.subgraphUnion (hI.symm.mono (L.bump i).1.1.le)
        exact subset_antisymm (fun _ h => hDi i hi ⟨h.1,hI.le.vertexSet_mono h.2⟩)
          (singleton_subset_iff.mpr ⟨hD.right_mem,hI.right_mem⟩)
      have hNb : IsBump S N (L.right 1) (L.left i) := by
        have hNne : L.right 1 ≠ L.left i := by
          intro e
          exact Set.disjoint_left.mp (L.disjoint hi.ne) (L.bump 1).1.1.right_mem
            (by change L.right 1 ∈ V(L.path i); rw [e]; exact (L.bump i).1.1.left_mem)
        refine ⟨⟨hN,hNne,(L.bump 1).1.2.2.2,(L.bump i).1.2.2.1⟩,?_⟩
        rintro z ⟨hz | hz,hbar⟩
        · rcases hDbar ⟨hz,hbar⟩ with e | e
          · exact Or.inl e
          · exact Or.inr (((L.bump i).2 ⟨e ▸ hr,hbar⟩).resolve_right
              (fun h => he ((show z = F.root 2 from e).symm.trans h)))
        · refine Or.inr (((L.bump i).2 ⟨hI.le.vertexSet_mono hz,hbar⟩).resolve_right ?_)
          intro e
          have hh : L.right i ∈ V(I) ∩ V(J) := ⟨(show z = L.right i from e) ▸ hz,hJ.right_mem⟩
          rw [hIJ] at hh
          exact he (show L.right i = F.root 2 from hh).symm
      exact L.obstruction_of_inner_gap_outer_replacement hk ha (Or.inl (S.Ω.mem_interval_of_lt hv
        (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))) hOb hNb hO₀
        (hD₀.union_left ((L.disjoint (h₁.trans hi).ne').mono_left hI.le.vertexSet_mono))
        (hOD.union_right ((hOi i hi).mono_right hI.le.vertexSet_mono)) (hOi _ h₁k)
        (hDk.union_left ((L.disjoint hik.ne).mono_left hI.le.vertexSet_mono))

end Leap.CircuitFrame.RayPair

end Paper2.ExtKNTW18Leaps

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ}

noncomputable def reverseBoundary (S : Society V E) : Society V E :=
  { S with Ω := S.Ω.reverse }

private theorem clockwise_double_reverse (Ω : CyclicPerm V) {L : List V}
    (h : Ω.reverse.reverse.IsClockwiseSeq L) : Ω.IsClockwiseSeq L := by
  have hmap {x : V} (hx : x ∈ Ω.bar) : Ω.reverse.reverse.toFun x = Ω.toFun x := by
    apply Ω.reverse.bijOn.injOn
      (Ω.reverse.reverse.bijOn.mapsTo hx) (Ω.bijOn.mapsTo hx)
    exact (Ω.reverse.toFun_invFunBar hx).trans (Ω.invFunBar_toFun hx).symm
  have hiter {x : V} (hx : x ∈ Ω.bar) (i : ℕ) :
      (Ω.reverse.reverse.toFun^[i]) x = (Ω.toFun^[i]) x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hmap (Ω.iterate_mem _ hx)
  refine ⟨h.1,h.2.1,fun i hi => ?_⟩
  obtain ⟨n,hn,hr,hmem,hmin⟩ := h.2.2 i hi
  have hx := h.2.1 _ (List.getElem_mem hi)
  exact ⟨n,hn,(hiter hx n).symm.trans hr,hmem,fun j hj hjn => hiter hx j ▸ hmin j hj hjn⟩

theorem clockwise_unreverse (Ω : CyclicPerm V) {L : List V}
    (h : Ω.reverse.IsClockwiseSeq L) : Ω.IsClockwiseSeq L.reverse :=
  clockwise_double_reverse Ω (clockwise_reverse Ω.reverse h)

private def reflectFoot (p : Fin (2 * (k + 1))) : Fin (2 * (k + 1)) :=
  ⟨if p.val = 0 then 0 else 2 * (k + 1) - p.val, by have := p.isLt; split <;> omega⟩

private theorem reflectFoot_left_zero :
    reflectFoot (leapLeft (0 : Fin (k + 1))) = leapLeft 0 := by
  apply Fin.ext
  simp [reflectFoot, Leap.left_val]

private theorem reflectFoot_right_zero :
    reflectFoot (leapRight (0 : Fin (k + 1))) = leapRight 0 := by
  apply Fin.ext
  simp [reflectFoot, Leap.right_zero]; omega

private theorem reflectFoot_left {i : Fin (k + 1)} (hi : i ≠ 0) :
    reflectFoot (leapLeft i) = leapRight i := by
  apply Fin.ext
  change (if i.val = 0 then 0 else 2 * (k + 1) - i.val) = (leapRight i).val
  have hv : i.val ≠ 0 := Fin.val_ne_of_ne hi
  rw [ite_eq_right hv, Leap.right_val hi]

private theorem reflectFoot_right {i : Fin (k + 1)} (hi : i ≠ 0) :
    reflectFoot (leapRight i) = leapLeft i := by
  apply Fin.ext
  have := i.isLt
  have hp : (leapRight i).val ≠ 0 := by
    rw [Leap.right_val hi]
    omega
  change (if (leapRight i).val = 0 then 0 else 2 * (k + 1) - (leapRight i).val) = i.val
  rw [ite_eq_right hp, Leap.right_val hi]
  omega

private theorem ofFn_reflectFoot (t : Fin (2 * (k + 1)) → V) :
    List.ofFn (t ∘ reflectFoot) = t 0 :: (List.ofFn t).tail.reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_ofFn]
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Function.comp_apply,List.getElem_cons_succ,List.getElem_reverse,
        List.length_tail,List.length_ofFn,List.getElem_tail,List.getElem_ofFn]
      apply congrArg t
      apply Fin.ext
      simp only [reflectFoot,Nat.succ_ne_zero,ite_false]
      simp only [List.length_ofFn,List.length_cons,List.length_reverse,List.length_tail] at hi hi'
      omega

theorem Leap.reflect_between {U : Society V E} (L : Leap S k)
    (hG : U.G = S.G) (hbar : U.Ω.bar = S.Ω.bar)
    (hc : ∀ {K}, S.Ω.IsClockwiseSeq K → U.Ω.IsClockwiseSeq K.reverse) :
    ∃ M : Leap U k, M.path = L.path ∧
      M.left 0 = L.left 0 ∧ M.right 0 = L.right 0 ∧
      (∀ i, i ≠ 0 → M.left i = L.right i ∧ M.right i = L.left i) ∧
      M.ordinaryFrame = L.ordinaryFrame ∧ M.augmentationSources = L.augmentationSources := by
  let f := L.feet ∘ reflectFoot
  have hL₀ : f (leapLeft 0) = L.left 0 := congrArg L.feet reflectFoot_left_zero
  have hR₀ : f (leapRight 0) = L.right 0 := congrArg L.feet reflectFoot_right_zero
  have hL (i : Fin (k + 1)) (hi : i ≠ 0) : f (leapLeft i) = L.right i :=
    congrArg L.feet (reflectFoot_left hi)
  have hR (i : Fin (k + 1)) (hi : i ≠ 0) : f (leapRight i) = L.left i :=
    congrArg L.feet (reflectFoot_right hi)
  have hC : U.Ω.IsClockwiseSeq (List.ofFn f) := by
    rw [ofFn_reflectFoot]
    have h : List.ofFn L.feet = L.feet 0 :: (List.ofFn L.feet).tail := by rw [List.ofFn_succ]; rfl
    have hr := hc L.clockwise
    rw [h,List.reverse_cons] at hr
    exact (hr.append_comm (L₂ := [L.feet 0]))
  have keep {P : Graph V E} {x y : V} (h : IsBump S P x y) : IsBump U P x y :=
    ⟨⟨hG.symm ▸ h.1.1,h.1.2.1,hbar.symm ▸ h.1.2.2.1,hbar.symm ▸ h.1.2.2.2⟩,hbar.symm ▸ h.2⟩
  let M : Leap U k :=
    { feet := f
      path := L.path
      clockwise := hC
      bump := fun i => by
        rcases eq_or_ne i 0 with rfl | hi
        · rw [hL₀,hR₀]; exact keep (L.bump 0)
        · rw [hL i hi,hR i hi]; exact keep (reverse_bump (L.bump i))
      disjoint := L.disjoint }
  refine ⟨M,rfl,hL₀,hR₀,fun i hi => ⟨hL i hi,hR i hi⟩,?_,?_⟩
  · unfold Leap.ordinaryFrame
    rw [hbar]
  · rw [M.augmentationSources_eq,L.augmentationSources_eq,hbar]

def reflectIndex : Fin 5 ≃ Fin 5 := Equiv.swap 3 4

private theorem reflectIndex_involutive : Function.Involutive reflectIndex := Equiv.swap_apply_self _ _

theorem reflect_ray_pair {U : Society V E} {L : Leap S k} {M : Leap U k}
    {F : L.CircuitFrame} (R : F.RayPair) (hk : 3 ≤ k)
    (hG : U.G = S.G)
    (hinterval : ∀ a b, U.Ω.interval a b = S.Ω.interval b a)
    (hp : M.path = L.path) (hO : M.ordinaryFrame = L.ordinaryFrame)
    (hL₀ : M.left 0 = L.left 0) (hR₀ : M.right 0 = L.right 0)
    (hf : ∀ i, i ≠ 0 → M.left i = L.right i ∧ M.right i = L.left i) :
    ∃ (F' : M.CircuitFrame) (R' : F'.RayPair),
      F'.cycle = F.cycle ∧ F'.spoke = F.spoke ∧ F'.root = F.root ∧ F'.tip = F.tip ∧
      R'.leftRay = R.rightRay ∧ R'.rightRay = R.leftRay ∧
      R'.leftContact = R.rightContact ∧ R'.rightContact = R.leftContact ∧
      R'.targets = R.targets ∧ (∀ i, R'.paths i = R.paths (reflectIndex i)) ∧
      (∀ i, R'.roots i = R.roots (reflectIndex i)) ∧ (∀ i, R'.tips i = R.tips (reflectIndex i)) := by
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    change 1 % (k + 1) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have hk₀ : (Fin.last k : Fin (k + 1)) ≠ 0 := fun e => by
    have he := congrArg Fin.val e
    simp only [Fin.val_last,Fin.val_zero] at he
    omega
  let F' : M.CircuitFrame :=
    { cycle := F.cycle
      spoke := F.spoke
      root := F.root
      tip := F.tip
      circuit := hG.symm ▸ F.circuit
      path := fun i => by rw [hG,hO]; exact F.path i
      disjoint := F.disjoint
      root_zero := F.root_zero.trans hL₀.symm
      root_one := F.root_one.trans hR₀.symm
      root_two := by
        rcases F.root_two with h | ⟨i,hi,hik,hr⟩
        · left
          simpa only [Leap.middleBoundary,(hf 1 h₁).1,(hf 1 h₁).2,(hf _ hk₀).1,
            (hf _ hk₀).2,hinterval,union_comm] using h
        · exact Or.inr ⟨i,hi,hik,by rw [hp]; exact hr⟩
      cycle_contact := by rw [hO]; exact F.cycle_contact }
  have reflect_ray {Q : Graph V E} {c x : V} (h : F.Ray Q c x) : F'.Ray Q c x := by
    refine ⟨?_,h.disjoint,?_⟩
    · change IsFromToPathWithEnds U.G Q V(F.cycle) M.ordinaryFrame c x
      rw [hG,hO]
      exact h.path
    · rw [hp]
      exact h.outside
  let R' : F'.RayPair :=
    { leftRay := R.rightRay
      rightRay := R.leftRay
      leftContact := R.rightContact
      rightContact := R.leftContact
      leftEnd := R.rightEnd
      rightEnd := R.leftEnd
      left_ray := reflect_ray R.right_ray
      right_ray := reflect_ray R.left_ray
      distinct_ends := R.distinct_ends.symm
      leftSection := R.rightSection
      rightSection := R.leftSection
      middleSection := R.middleSection
      left_path := by rw [hp,(hf 1 h₁).1]; exact R.right_path
      right_path := by rw [hp,(hf 1 h₁).2]; exact R.left_path
      middle_path := by rw [hp]; exact R.middle_path.symm
      sections_disjoint := R.sections_disjoint.symm
      left_inter := R.right_inter
      right_inter := R.left_inter }
  refine ⟨F',R',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · change V(F.cycle) ∪ V(R.rightRay) ∪ V(R.leftRay) ∪ V(R.middleSection) =
      V(F.cycle) ∪ V(R.leftRay) ∪ V(R.rightRay) ∪ V(R.middleSection)
    ac_rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact (hf 1 h₁).1
    · exact (hf 1 h₁).2
  · intro i
    fin_cases i <;> rfl

private def reflectLinkage {G : Graph V E} {A B : Set V} (Λ : OrderedLinkage G A B 5) :
    OrderedLinkage G A B 5 where
  length i := Λ.length (reflectIndex i)
  vertex i := Λ.vertex (reflectIndex i)
  mem_graph i := Λ.mem_graph (reflectIndex i)
  mem_source i := Λ.mem_source (reflectIndex i)
  mem_target i := Λ.mem_target (reflectIndex i)

private theorem reflectLinkage_frame {G : Graph V E} {A B : Set V} (Λ : OrderedLinkage G A B 5) :
    (reflectLinkage Λ).frame = Λ.frame := by
  suffices (⋃ i, range ((reflectLinkage Λ).vertex i)) = ⋃ i, range (Λ.vertex i) by
    unfold OrderedLinkage.frame
    rw [this]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨reflectIndex i,hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := reflectIndex.surjective i
    exact ⟨j,hi⟩

private theorem reflectLinkage_back {G : Graph V E} {A B : Set V} (Λ : OrderedLinkage G A B 5)
    {x y : V} : (reflectLinkage Λ).Back x y ↔ Λ.Back x y := by
  constructor
  · rintro ⟨i,p,q,hpq,hp,hq⟩
    exact ⟨reflectIndex i,p,q,hpq,hp,hq⟩
  · rintro ⟨i,p,q,hpq,hp,hq⟩
    obtain ⟨j,rfl⟩ := reflectIndex.surjective i
    exact ⟨j,p,q,hpq,hp,hq⟩

private theorem reflectLinkage_bridge {G : Graph V E} {A B : Set V} (Λ : OrderedLinkage G A B 5)
    {x y : V} : (reflectLinkage Λ).Bridge x y ↔ Λ.Bridge x y := by
  unfold OrderedLinkage.Bridge
  rw [reflectLinkage_frame]

private theorem reflectLinkage_chain {G : Graph V E} {A B : Set V} (Λ : OrderedLinkage G A B 5)
    {x y : V} {l : List (V × V)} : (reflectLinkage Λ).BridgeChain x y l ↔ Λ.BridgeChain x y l := by
  constructor
  · intro h
    exact ⟨h.first,h.last,fun _ hp => (reflectLinkage_bridge Λ).mp (h.paths _ hp),
      h.backwards.imp (fun _ _ => (reflectLinkage_back Λ).mp)⟩
  · intro h
    exact ⟨h.first,h.last,fun _ hp => (reflectLinkage_bridge Λ).mpr (h.paths _ hp),
      h.backwards.imp (fun _ _ => (reflectLinkage_back Λ).mpr)⟩

theorem reflect_ordered_linkage {U : Society V E} {L : Leap S k} {M : Leap U k}
    {F : L.CircuitFrame} {F' : M.CircuitFrame} {R : F.RayPair} {R' : F'.RayPair}
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hG : U.G = S.G) (hA : M.augmentationSources = L.augmentationSources)
    (hB : R'.targets = R.targets) (hp : ∀ i, R'.paths i = R.paths (reflectIndex i))
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (hwalk : ∀ i, ∃ W : GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i))
    {x y : V} (hxf : ∀ i j, Λ.vertex i j ≠ x) (hyf : ∀ i j, Λ.vertex i j ≠ y) :
    ∃ Λ' : OrderedLinkage U.G M.augmentationSources R'.targets 5,
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      (∀ i, ∃ W : GraphWalk U.G (Λ'.vertex i 0) (Λ'.vertex i (Fin.last (Λ'.length i))),
        W.IsSimple ∧ W.support = List.ofFn (Λ'.vertex i)) ∧
      (∀ i j, Λ'.vertex i j ≠ x) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ a b, Λ'.Bridge a b ↔ Λ.Bridge a b) ∧ (∀ a b, Λ'.Back a b ↔ Λ.Back a b) ∧
      (∀ a b l, Λ'.BridgeChain a b l ↔ Λ.BridgeChain a b l) ∧
      ((Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2) →
        Function.Injective fun z : (i : Fin 5) × Fin (Λ'.length i + 1) => Λ'.vertex z.1 z.2) ∧
      ((∀ i, R'.roots i = R.roots (reflectIndex i)) → (∀ i, R'.tips i = R.tips (reflectIndex i)) →
        (∀ i, ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
          W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i)) →
        ∀ i, ∃ W : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
          W.IsSimple ∧ W.support = List.ofFn (Λ'.vertex i)) := by
  rw [hG,hA,hB]
  refine ⟨reflectLinkage Λ,fun i => (hΛ (reflectIndex i)).trans
    (congrArg Graph.vertexSet (hp i)).symm,fun i => hwalk (reflectIndex i),
    fun i => hxf (reflectIndex i),fun i => hyf (reflectIndex i),
    fun a b => reflectLinkage_bridge Λ,fun a b => reflectLinkage_back Λ,
    fun a b l => reflectLinkage_chain Λ,?_,?_⟩
  · intro hinj u v he
    obtain ⟨i,p⟩ := u
    obtain ⟨j,q⟩ := v
    have h : (⟨reflectIndex i,p⟩ : (i : Fin 5) × Fin (Λ.length i + 1)) = ⟨reflectIndex j,q⟩ := hinj he
    have e : i = j := reflectIndex.injective (congrArg Sigma.fst h)
    subst j
    have e' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst q
    rfl
  · intro hr ht hw i
    rw [hp,hr,ht]
    exact hw (reflectIndex i)

def reflect_arcs {U : Society V E} {L : Leap S k} {M : Leap U k} {F : L.CircuitFrame}
    {F' : M.CircuitFrame} (A : F.Arcs) (hC : F'.cycle = F.cycle) (ht : F'.tip = F.tip) : F'.Arcs where
  crossing := A.crossing
  left := A.left
  right := A.right
  crossing_path := by rw [hC,ht]; exact A.crossing_path
  left_path := by rw [hC,ht]; exact A.left_path
  right_path := by rw [hC,ht]; exact A.right_path
  crossing_left := by rw [ht]; exact A.crossing_left
  crossing_right := by rw [ht]; exact A.crossing_right
  left_right := by rw [ht]; exact A.left_right
  cover := hC.symm ▸ A.cover

private theorem separated_of_reverseBoundary (h : HasSeparatedDoublecross (reverseBoundary S)) :
    HasSeparatedDoublecross S := by
  obtain ⟨Ω,u,v,P,Q,a,b,hΩ,hcw,hP,hD,hQ,ha,hb,havoid⟩ := h
  rcases hΩ with hΩ | hΩ
  · exact ⟨Ω,u,v,P,Q,a,b,Or.inr hΩ,hcw,hP,hD,hQ,ha,hb,havoid⟩
  · subst Ω
    have hInt (x y : V) : S.Ω.reverse.reverse.interval x y = S.Ω.interval x y := by
      calc
        S.Ω.reverse.reverse.interval x y = S.Ω.reverse.interval y x :=
          GraphMinor.GM14.interval_reverse S.Ω.reverse _ _
        _ = _ := GraphMinor.GM14.interval_reverse S.Ω _ _
    refine ⟨S.Ω,u,v,P,Q,a,b,Or.inl rfl,clockwise_double_reverse S.Ω hcw,hP,hD,hQ,?_,?_,havoid⟩
    · simpa only [reverseBoundary,closedSocietyInterval,hInt] using ha
    · simpa only [reverseBoundary,closedSocietyInterval,hInt] using hb

namespace Leap.CircuitFrame.RayPair

variable {L : Leap S k} {F : L.CircuitFrame} (R : F.RayPair)

theorem outer_gap_bridge_obstruction_of_arrival_off_right_section
    (A : F.Arcs) (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {a b : V} (ha : a ∈ S.Ω.interval (L.right 1) (L.left 0))
    (haf : ∀ i j, Λ.vertex i j ≠ a)
    (hb : b ∈ V(L.path 1)) (hbR : b ∉ V(R.rightSection))
    (hbridge : Λ.Bridge a b) :
    HasSeparatedDoublecross S :=
  R.outer_gap_bridge_obstruction_with_ray_on_left A hk
    (A.outside_ray_on_left hk hno R.right_ray) hΛ ha haf hb hbR hbridge

/-- Reflect the outer-gap obstruction when the source lies after the
left crossing foot and misses the left section at arrival. -/
theorem outer_gap_bridge_obstruction_of_arrival_off_left_section
    (A : F.Arcs) (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {a b : V} (ha : a ∈ S.Ω.interval (L.left 0) (L.left 1))
    (haf : ∀ i j, Λ.vertex i j ≠ a)
    (hb : b ∈ V(L.path 1)) (hbL : b ∉ V(R.leftSection))
    (hbridge : Λ.Bridge a b) :
    HasSeparatedDoublecross S := by
  let U := reverseBoundary S
  have hG : U.G = S.G := rfl
  have hI (x y : V) : U.Ω.interval x y = S.Ω.interval y x :=
    GraphMinor.GM14.interval_reverse S.Ω x y
  obtain ⟨M,hp,hL,hR,hf,hO,hS⟩ := L.reflect_between (U := U) hG rfl (clockwise_reverse S.Ω)
  obtain ⟨F',R',hC,_,_,ht,_,_,_,hc,hB,hpaths,_,_⟩ :=
    reflect_ray_pair R hk hG hI hp hO hL hR hf
  let Λ' := reflectLinkage Λ
  have hΛ' (i : Fin 5) : range (Λ'.vertex i) = V(R'.paths i) := by
    rw [hpaths]
    exact hΛ _
  let A' := reflect_arcs A hC ht
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    change 1 % (k + 1) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have ha' : a ∈ U.Ω.interval (M.right 1) (M.left 0) := by
    rw [(hf 1 h₁).2,hL,hI]
    exact ha
  apply separated_of_reverseBoundary
  have htransport : ∃ D : OrderedLinkage U.G M.augmentationSources R'.targets 5,
      (∀ i, range (D.vertex i) = V(R'.paths i)) ∧
      (∀ i j, D.vertex i j ≠ a) ∧ D.Bridge a b := by
    rw [hG,hS,hB]
    exact ⟨Λ',hΛ',fun i => haf (reflectIndex i),(reflectLinkage_bridge Λ).mpr hbridge⟩
  obtain ⟨D,hD,haf',hbr⟩ := htransport
  exact R'.outer_gap_bridge_obstruction_with_ray_on_left A' hk
    (hc.symm ▸ A.outside_ray_on_left hk hno R.left_ray) hD ha' haf'
    ((congrFun hp _).symm ▸ hb) (fun h => hbL ((show R'.rightSection = R.leftSection from hpaths 4) ▸ h)) hbr

end Leap.CircuitFrame.RayPair

end Paper2.ExtKNTW18Leaps

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k} {F : L.CircuitFrame}
variable (R : F.RayPair)

/-- A bridge from just after the left crossing foot into the left
section of the outside bump gives a shorter chain at the vacated foot. -/
theorem shorter_chain_of_outer_gap_to_left_section
    (A : F.Arcs) (hcan : L.path 0 = A.crossingBump) (hk : 3 ≤ k)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a b y : V} {l : List (V × V)}
    (ha : a ∈ S.Ω.interval (L.left 0) (L.left 1))
    (haB : a ∉ R.targets) (hy : y ∈ R.targets) (hb : b ∈ V(R.leftSection))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    (hchain : Λ.BridgeChain a y ((a,b) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a,b) :: l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5)
      (c : V) (l' : List (V × V)),
      ((L.left 1,c) :: l').length < ((a,b) :: l).length ∧
      (∀ i, i ≠ 1 → M.path i = L.path i) ∧
      F'.cycle = F.cycle ∧ F'.root = F.root ∧ L.left 1 ∈ M.augmentationSources ∧ y ∈ R'.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (L.left 1) y ((L.left 1,c) :: l') ∧
      (∀ i j, Λ'.vertex i j ≠ L.left 1) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ T : GraphWalk S.G (Λ'.vertex i 0) (Λ'.vertex i (Fin.last (Λ'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) ∧
      ((∀ i, ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i)) →
        ∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
          T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  let U := reverseBoundary S
  have hG : U.G = S.G := rfl
  have hI (x y : V) : U.Ω.interval x y = S.Ω.interval y x :=
    GraphMinor.GM14.interval_reverse S.Ω x y
  obtain ⟨M,hp,hL,hR,hf,hO,hS⟩ := L.reflect_between (U := U) hG rfl (clockwise_reverse S.Ω)
  obtain ⟨F',R',hC,hspokes,hroots,ht,_,_,_,_,hB,hpaths,hactualR,hactualT⟩ :=
    reflect_ray_pair R hk hG hI hp hO hL hR hf
  let A' := reflect_arcs A hC ht
  have hcan' : M.path 0 = A'.crossingBump := by
    rw [hp,hcan]
    unfold Leap.CircuitFrame.Arcs.crossingBump
    rw [hspokes]
    rfl
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    change 1 % (k + 1) = 0 at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have ha' : a ∈ U.Ω.interval (M.right 1) (M.left 0) := by
    rw [(hf 1 h₁).2,hL,hI]
    exact ha
  have hwalk (i : Fin 5) : ∃ T : GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))),
      T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i) := by
    refine ⟨W i,?_,hW i⟩
    change (W i).support.Nodup
    rw [hW i]
    exact List.nodup_ofFn.mpr fun p q e => eq_of_heq ((Sigma.mk.inj_iff.mp
      (hinj (a₁ := ⟨i,p⟩) (a₂ := ⟨i,q⟩) e)).2)
  obtain ⟨D,hD,hwD,haf',hyf',hbridge',hback',hchain',hinj',hactualD⟩ :=
    reflect_ordered_linkage hG hS hB hpaths hΛ hwalk hfa hfy
  choose W' _ hW' using hwD
  have hskip' (l₁ l₂ l₃ : List (V × V)) (u v : V × V)
      (he : (a,b) :: l = l₁ ++ (u :: l₂) ++ (v :: l₃)) : (¬ D.Bridge u.1 v.2) ∧
      (l₂ ≠ [] → ¬ D.Back u.2 v.1) :=
    ⟨fun h => (hskip _ _ _ _ _ he).1 ((hbridge' _ _).mp h),
      fun hl h => (hskip _ _ _ _ _ he).2 hl ((hback' _ _).mp h)⟩
  obtain ⟨N,G,Rₙ,T,c,l',hshort,hPN,hCₙ,hRₙ,hsrc,hyt,hT,hl,hfv,hfyₙ,hwalkₙ,hactualN⟩ :=
    R'.shorter_chain_of_outer_gap_to_right_section A' hcan' hk hD W' hW' (hinj' hinj)
      ha' (hB.symm ▸ haB) (hB.symm ▸ hy) ((show R'.rightSection = R.leftSection from hpaths 4).symm ▸ hb)
      haf' hyf' ((hchain' _ _ _).mpr hchain) hskip'
  obtain ⟨P,hPN',hLP,hRP,hfP,hOP,hSP⟩ :=
    N.reflect_between (U := S) hG.symm rfl (clockwise_unreverse S.Ω)
  obtain ⟨H,Rₚ,hCP,_,hRP',_,_,_,_,_,hBP,hpathP,hrootP,htipP⟩ :=
    reflect_ray_pair Rₙ hk hG.symm (fun p q => (hI q p).symm) hPN' hOP hLP hRP hfP
  obtain ⟨D',hD',hW'',hfv',hfy',_,_,hchain'',_,hactualP⟩ :=
    reflect_ordered_linkage hG.symm hSP hBP hpathP hT hwalkₙ hfv hfyₙ
  have hs : M.right 1 = L.left 1 := (hf 1 h₁).2
  exact ⟨P,H,Rₚ,D',c,l',hs ▸ hshort,fun i hi => (congrFun hPN' i).trans ((hPN i hi).trans (congrFun hp i)),
    hCP.trans (hCₙ.trans hC),hRP'.trans (hRₙ.trans hroots),hSP.symm ▸ hs ▸ hsrc,hBP.symm ▸ hyt,hD',
    hs ▸ (hchain'' _ _ _).mpr hl,fun i j => hs ▸ hfv' i j,hfy',hW'',
    fun hW => hactualP hrootP htipP (hactualN (hactualD hactualR hactualT hW))⟩

/-- A source in the outer boundary gap can be replaced by a vacated
crossing or outer bump foot. The middle root and every other ordinary
bump survive, and the new source avoids each of those bumps. -/
theorem shorter_chain_of_outer_gap_source
    (A : F.Arcs) (hcan : L.path 0 = A.crossingBump) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hActual : ∀ i, ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      T.IsSimple ∧ T.support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a b y : V} {l : List (V × V)}
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (haB : a ∉ R.targets) (hy : y ∈ R.targets) (hy₁ : y ∈ V(L.path 1))
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    (hchain : Λ.BridgeChain a y ((a,b) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a,b) :: l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G M.augmentationSources R'.targets 5)
      (x c : V) (l' : List (V × V)),
      ((x,c) :: l').length < ((a,b) :: l).length ∧
      (∀ i, 1 < i → M.path i = L.path i) ∧
      F'.cycle = F.cycle ∧ F'.root 2 = F.root 2 ∧
      x ∈ M.augmentationSources ∧ x ∈ S.Ω.bar ∧ (∀ i, 1 < i → x ∉ V(M.path i)) ∧
      y ∈ R'.targets ∧ (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain x y ((x,c) :: l') ∧
      (∀ i j, Λ'.vertex i j ≠ x) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ T : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) := by
  cases k with
  | zero => omega
  | succ k =>
    have h₁ : (0 : Fin (k + 1 + 1)) < 1 := by
      change 0 < 1 % (k + 1 + 1)
      rw [Nat.mod_eq_of_lt (by omega)]
      decide
    have hne (i : Fin (k + 1 + 1)) (hi : 1 < i) : i ≠ 0 := (h₁.trans hi).ne'
    have hpos := (R.first_bridge_gap_endpoint A hk hno hΛ hchain hy hy₁ hfa hfy).1 ha
    rcases hpos with hb₁ | hb₀
    · have hclock : S.Ω.IsClockwiseSeq [L.left 0,L.left 1,L.right 1] := by
        apply clockwise_map_of_increasing L.clockwise (I := [leapLeft 0,leapLeft 1,leapRight 1])
        apply List.isChain_iff_pairwise.mp
        simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
          Leap.left_val,Leap.right_val h₁.ne',Fin.val_zero,Fin.val_one]
        omega
      have hmid : L.left 0 ∈ S.Ω.interval (L.right 1) (L.left 1) :=
        S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hclock
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
      have ha' := ha
      rw [S.Ω.interval_eq_union_of_mem hmid] at ha'
      have hbridge := hchain.paths (a,b) List.mem_cons_self
      rcases ha' with (hab | hab) | hab
      · by_cases he : b ∈ V(R.rightSection)
        · obtain ⟨M,F',R',Λ',c,l',hlt,hM,hC,hr,hsrc,hyt,hΛ',hc,hxf,hyf,_,hw⟩ :=
            R.shorter_chain_of_outer_gap_to_right_section A hcan hk hΛ W hW hinj hab haB hy he
              hfa hfy hchain hskip
          refine ⟨M,F',R',Λ',L.right 1,c,l',hlt,fun i hi => hM i hi.ne',hC,congrFun hr 2,
            hsrc,(L.bump 1).1.2.2.2,?_,hyt,hΛ',hc,hxf,hyf,hw hActual⟩
          intro i hi h
          exact Set.disjoint_left.mp (L.disjoint hi.ne) (L.bump 1).1.1.right_mem (hM i hi.ne' ▸ h)
        · exact (hno (Or.inr (Or.inr (Or.inr
            (R.outer_gap_bridge_obstruction_of_arrival_off_right_section A hk hno hΛ hab hfa hb₁ he hbridge))))).elim
      · have hf : Λ.vertex 0 0 = F.root 0 :=
          (R.fromTo hk 0).eq_left_of_mem_X (hΛ 0 ▸ mem_range_self 0) ((Λ.mem_source 0 0).mpr rfl)
        exact (hfa 0 0 (hf.trans (F.root_zero.trans (show a = L.left 0 from hab).symm))).elim
      · by_cases he : b ∈ V(R.leftSection)
        · obtain ⟨M,F',R',Λ',c,l',hlt,hM,hC,hr,hsrc,hyt,hΛ',hc,hxf,hyf,_,hw⟩ :=
            R.shorter_chain_of_outer_gap_to_left_section A hcan hk hΛ W hW hinj hab haB hy he
              hfa hfy hchain hskip
          refine ⟨M,F',R',Λ',L.left 1,c,l',hlt,fun i hi => hM i hi.ne',hC,congrFun hr 2,
            hsrc,(L.bump 1).1.2.2.1,?_,hyt,hΛ',hc,hxf,hyf,hw hActual⟩
          intro i hi h
          exact Set.disjoint_left.mp (L.disjoint hi.ne) (L.bump 1).1.1.left_mem (hM i hi.ne' ▸ h)
        · exact (hno (Or.inr (Or.inr (Or.inr
            (R.outer_gap_bridge_obstruction_of_arrival_off_left_section A hk hno hΛ hab hfa hb₁ he hbridge))))).elim
    · obtain ⟨M,F',R',Λ',c,l',hlt,hC,hr,hM,hsrc,hyt,hΛ',hc,hxf,hyf,_,hw⟩ :=
        R.shorter_chain_of_outer_gap_to_crossing_spoke A hk hΛ W hW hinj
          (L.augmentationSources_eq.symm ▸ Or.inl ha.1.1) haB hy hy₁ ha hb₀ hfa hfy hchain hskip
      refine ⟨M,F',R',Λ',F.root 0,c,l',hlt,fun i hi => hM i (hne i hi),hC,hr,
        hsrc,F.root_zero ▸ (L.bump 0).1.2.2.1,?_,hyt,hΛ',hc,hxf,hyf,hw hActual⟩
      intro i hi h
      have hf : F.root 0 ∈ V(L.path i) := hM i (hne i hi) ▸ h
      exact Set.disjoint_left.mp (L.disjoint (hne i hi).symm)
        (L.bump 0).1.1.left_mem (by change L.left 0 ∈ V(L.path i); rw [← F.root_zero]; exact hf)

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem reverse_interval (Ω : CyclicPerm V) (x y : V) :
    Ω.reverse.interval x y = Ω.interval y x :=
  GraphMinor.GM14.interval_reverse Ω x y

private theorem reverse_closed_interval (Ω : CyclicPerm V) (x y : V) :
    closedSocietyInterval Ω.reverse x y = closedSocietyInterval Ω y x := by
  unfold closedSocietyInterval
  rw [reverse_interval,pair_comm x y]

private theorem reverse_three_crossed (h : HasThreeCrossedPaths (reverseBoundary S)) :
    HasThreeCrossedPaths S := by
  obtain ⟨u,v,P,hc,hP,hD⟩ := h
  let r : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  refine ⟨v ∘ r,u ∘ r,P ∘ r,?_,fun i => reverse_bump (hP (r i)),?_⟩
  · exact clockwise_unreverse S.Ω hc
  · exact fun _ _ h => hD (r.injective.ne h)

private theorem reverse_gridlet (h : HasGridlet (reverseBoundary S)) : HasGridlet S := by
  obtain ⟨u,v,P,hc,hP,hD⟩ := h
  let r : Fin 4 ≃ Fin 4 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  refine ⟨v ∘ r,u ∘ r,P ∘ r,?_,fun i => reverse_bump (hP (r i)),?_⟩
  · rcases hc with hc | hc | ⟨he,hc⟩
    · exact Or.inl (clockwise_unreverse S.Ω hc)
    · exact Or.inr (Or.inl (clockwise_unreverse S.Ω hc))
    · refine Or.inr (Or.inr ⟨he.symm,?_⟩)
      change S.Ω.IsClockwiseSeq [v 2,v 3,v 0,u 3,u 2,u 1,u 0]
      rw [← he]
      exact clockwise_unreverse S.Ω hc
  · intro i j hij z hz
    obtain ⟨h₁,h₃,hor⟩ := hD (r i) (r j) (r.injective.ne hij) z hz
    refine ⟨h₃,h₁,?_⟩
    rcases hor with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact Or.inr ⟨r.injective hi,r.injective hj⟩
    · exact Or.inl ⟨r.injective hi,r.injective hj⟩

private theorem reverse_neck {u v : V} {L : Graph V E} {Z : Set V}
    (h : IsTurtleNeck (reverseBoundary S) u v L Z) : IsTurtleNeck S v u L Z := by
  classical
  rcases h with ⟨hL,hZ⟩ | ⟨x,y,P,Q,hx,hy,hP,hQ,hI,hL,hZ⟩
  · exact Or.inl ⟨reverse_bump hL,hZ⟩
  · have hx' : x ∈ closedSocietyInterval S.Ω v u := reverse_closed_interval S.Ω u v ▸ hx
    have hy' : y ∈ closedSocietyInterval S.Ω v u := reverse_closed_interval S.Ω u v ▸ hy
    have hu : x ≠ u := hP.1.2.1.symm
    have hv : y ≠ v := hQ.1.2.1.symm
    have hc : S.Ω.reverse.IsClockwise3 u x y ↔ S.Ω.IsClockwise3 v y x := by
      constructor
      · intro h
        have hxy := S.Ω.reverse.mem_interval_of_lt h
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
        have hyu : y ≠ u := (S.Ω.reverse.isClockwise3_iff.mp h).2.1.symm
        have ht : y ∈ S.Ω.interval v u :=
          hy'.resolve_left (fun e => e.elim hv hyu)
        exact (S.Ω.mem_interval_left_of_mem_interval_right ht
          (reverse_interval S.Ω u y ▸ hxy)).2
      · intro h
        have hyx := S.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 1) (i₃ := 2)
          (by decide) (by decide) (by simp)
        have hxv : x ≠ v := (S.Ω.isClockwise3_iff.mp h).2.1.symm
        have ht : x ∈ S.Ω.interval v u :=
          hx'.resolve_left (fun e => e.elim hxv hu)
        exact (show x ∈ S.Ω.reverse.interval u y from (reverse_interval S.Ω u y).symm ▸
          S.Ω.mem_interval_right_of_mem_interval_left ht hyx).2
    have hP' : IsBump S P u x := hP
    have hQ' : IsBump S Q v y := hQ
    refine Or.inr ⟨y,x,Q,P,hy',hx',hQ',hP',fun _ hz => (hI ⟨hz.2,hz.1⟩).symm,
      hL.trans (subgraphUnion_comm hP.1.1.le hQ.1.1.le),?_⟩
    dsimp only [reverseBoundary] at hZ
    rw [hZ]
    by_cases he : x = y
    · simp [he]
    · simp only [he,Ne.symm he,hu,hv,or_false,ite_false,reverse_closed_interval,hc]

private theorem reverse_turtle (h : HasTurtle (reverseBoundary S)) : HasTurtle S := by
  obtain ⟨u,v,P,L,Z,a,b,Q,hc,hP,hR,hneck,hD,hPL,hRL,hb,hfoot,hb₀,hb₁,hbody⟩ := h
  have hor : S.Ω.IsClockwiseSeq [v 1,v 0,u 1,u 0,v 2,u 2] := by
    have h : S.Ω.IsClockwiseSeq ([v 2,u 2] ++ [v 1,v 0,u 1,u 0]) :=
      clockwise_unreverse S.Ω hc
    exact h.append_comm
  refine ⟨![v 1,v 0,v 2],![u 1,u 0,u 2],![P 1,P 0],L,Z,a,b,Q,hor,
    reverse_bump hR,reverse_bump hP,reverse_neck hneck,hD.symm,hRL,hPL,hb,?_,?_,?_,?_⟩
  · intro j
    change b j ∈ (V(P 1) ∪ V(P 0) ∪ closedSocietyInterval S.Ω (u 2) (v 2)) \ {v 2,u 2}
    simpa only [reverseBoundary,reverse_closed_interval,union_comm V(P 0) V(P 1),
      pair_comm (u 2) (v 2)] using hfoot j
  · change ¬ ({b 0,b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (u 2) (v 1)
    simpa only [reverseBoundary,reverse_closed_interval] using hb₁
  · change ¬ ({b 0,b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (u 0) (v 2)
    simpa only [reverseBoundary,reverse_closed_interval] using hb₀
  · intro i
    change a i ∈ S.Ω.interval (v 2) (u 2) \ Z ∧ IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
      Disjoint (V(Q i) \ {a i,b i}) (V(P 1) ∪ V(P 0) ∪ V(L) ∪ S.Ω.bar)
    have hbar : S.Ω.reverse.bar = S.Ω.bar := rfl
    simpa only [reverseBoundary,reverse_interval,hbar,union_comm V(P 0) V(P 1)] using hbody i

/-- Reversing the boundary order preserves the four obstructions in
the leap theorem. -/
theorem obstruction_of_reverseBoundary (h : HasSocietyObstruction (reverseBoundary S)) :
    HasSocietyObstruction S :=
  h.imp reverse_turtle (fun h => h.imp reverse_three_crossed
    (fun h => h.imp reverse_gridlet separated_of_reverseBoundary))

end Paper2.ExtKNTW18Leaps
