module

public import Paper2.ExtKNTW18Leaps.CircuitExchange
public import Paper2.ExtKNTW18Leaps.FinalOuterExchange
public import Paper2.ExtKNTW18Leaps.DiverseExit
public import Paper2.ExtKNTW18Leaps.FourCycleCut
public import Paper2.ExtKNTW18Leaps.FirstBridge

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ}

/-- The geometric and ordered data of a five-spoke augmentation. -/
structure Augmentation (S : Society V E) (k : ℕ) where
  leap : Leap S k
  frame : leap.CircuitFrame
  rays : frame.RayPair
  linkage : OrderedLinkage S.G leap.augmentationSources rays.targets 5
  large : 4 ≤ V(frame.cycle).ncard
  vertices : ∀ i, range (linkage.vertex i) = V(rays.paths i)
  walks : ∀ i, ∃ W : GraphWalk (rays.paths i) (rays.roots i) (rays.tips i),
    W.IsSimple ∧ W.support = List.ofFn (linkage.vertex i)
  injective : Function.Injective fun p : (i : Fin 5) × Fin (linkage.length i + 1) =>
    linkage.vertex p.1 p.2
  start : V
  finish : V
  start_source : start ∈ leap.augmentationSources
  finish_target : finish ∈ rays.targets
  start_unused : ∀ i p, linkage.vertex i p ≠ start
  finish_unused : ∀ i p, linkage.vertex i p ≠ finish
  bridges : List (V × V)
  chain : linkage.BridgeChain start finish bridges

namespace Augmentation

/-- A diverse leap supplies the initial five-spoke augmentation. -/
theorem exists_of_diverse {L : Leap S k} (hk : 4 ≤ k) (hs : S.G.Simple)
    (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S) (hD : L.IsDiverse) :
    Nonempty (Augmentation S k) := by
  obtain ⟨M, F, hC, ⟨R⟩⟩ := CircuitFrame.exists_rayPair_of_diverse hk hs hc hno hD
  obtain ⟨Λ, hΛ, hW, hI, x, hx, y, hy, hxf, hyf, z, hwalk, hbridge⟩ :=
    R.exists_augmentation (by omega) hc hC
  obtain ⟨l, hl, _⟩ := OrderedLinkage.exists_chain_without_shortcuts hwalk hbridge
  exact ⟨⟨M, F, R, Λ, hC, hΛ, fun i => (hW i).imp (fun _ h => ⟨h.1, h.2.symm⟩),
    hI, x, y, Or.inl hx, hy, hxf, hyf, l, hl⟩⟩

/-- The number of forward paths attains a minimum over admissible
augmentations. Admissibility is imposed on the leap, circuit frame and unused source
so that shortening the same endpoint list preserves it. -/
theorem exists_shortest {ok : ∀ L : Leap S k, L.CircuitFrame → V → Prop}
    (h : ∃ D : Augmentation S k, ok D.leap D.frame D.start) :
    ∃ D : Augmentation S k, ok D.leap D.frame D.start ∧
      ∀ T : Augmentation S k, ok T.leap T.frame T.start → D.bridges.length ≤ T.bridges.length := by
  classical
  let attainable (n : ℕ) := ∃ D : Augmentation S k,
    ok D.leap D.frame D.start ∧ D.bridges.length = n
  have exists_length : ∃ n, attainable n := by
    obtain ⟨D, hD⟩ := h
    exact ⟨D.bridges.length, D, hD, rfl⟩
  obtain ⟨D, hD, hlen⟩ := Nat.find_spec exists_length
  exact ⟨D, hD, fun T hT => hlen ▸ Nat.find_min' exists_length ⟨T, hT, rfl⟩⟩

variable (D : Augmentation S k)

/-- Put the crossing bump on the circuit without changing the
augmentation, the ordinary bumps or the three roots. -/
theorem exists_with_crossing_on_circuit (hk : 3 ≤ k) :
    ∃ (T : Augmentation S k) (A : T.frame.Arcs),
      T.leap.path 0 = A.crossingBump ∧ T.leap.feet = D.leap.feet ∧
      (∀ i, i ≠ 0 → T.leap.path i = D.leap.path i) ∧
      T.frame.root = D.frame.root ∧ T.start = D.start ∧ T.bridges = D.bridges := by
  obtain ⟨A⟩ := D.frame.exists_arcs
  obtain ⟨M, hf, hzero, hpaths⟩ := A.exists_crossing_reroute
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < 1 % (k + 1)
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  have hP₁ := hpaths 1 h₁.ne'
  have hOrd : M.ordinaryFrame = D.leap.ordinaryFrame := by
    unfold Leap.ordinaryFrame
    have he (i : {i : Fin (k + 1) // i ≠ 0}) : M.path i.val = D.leap.path i.val :=
      hpaths i.val i.property
    simp only [he]
  have hSource : M.augmentationSources = D.leap.augmentationSources := by
    simp only [Leap.augmentationSources, hOrd, hP₁, Leap.left, Leap.right, hf]
  let F : M.CircuitFrame :=
    { D.frame with
      path := fun i => hOrd.symm ▸ D.frame.path i
      root_zero := by simpa only [Leap.left, hf] using D.frame.root_zero
      root_one := by simpa only [Leap.right, hf] using D.frame.root_one
      root_two := by
        rcases D.frame.root_two with h | ⟨i, hi, hik, hw⟩
        · exact Or.inl (by simpa only [Leap.middleBoundary, Leap.left, Leap.right, hf] using h)
        · exact Or.inr ⟨i, hi, hik, (hpaths i (h₁.trans hi).ne').symm ▸ hw⟩
      cycle_contact := hOrd.symm ▸ D.frame.cycle_contact }
  have keepRay {P : Graph V E} {c x : V} (h : D.frame.Ray P c x) : F.Ray P c x :=
    ⟨hOrd.symm ▸ h.path, h.disjoint, hP₁.symm ▸ h.outside⟩
  let R : F.RayPair :=
    { D.rays with
      left_ray := keepRay D.rays.left_ray
      right_ray := keepRay D.rays.right_ray
      left_path := by simpa only [hP₁, Leap.left, hf] using D.rays.left_path
      right_path := by simpa only [hP₁, Leap.right, hf] using D.rays.right_path
      middle_path := hP₁.symm ▸ D.rays.middle_path }
  let A' : F.Arcs := { A with }
  let Λ : OrderedLinkage S.G M.augmentationSources R.targets 5 :=
    hSource.symm ▸ D.linkage
  have hlink : ∃ T : Augmentation S k, T.leap = M ∧ T.frame.root = F.root ∧
      T.start = D.start ∧ T.bridges = D.bridges ∧
      ∃ C : T.frame.Arcs, T.leap.path 0 = C.crossingBump := by
    have lift {B : Set V} (e : B = D.leap.augmentationSources) :
        let Λ' : OrderedLinkage S.G B D.rays.targets 5 := e.symm ▸ D.linkage
        (∀ i, range (Λ'.vertex i) = V(D.rays.paths i)) ∧
        (∀ i, ∃ W : GraphWalk (D.rays.paths i) (D.rays.roots i) (D.rays.tips i),
          W.IsSimple ∧ W.support = List.ofFn (Λ'.vertex i)) ∧
        Function.Injective (fun p : (i : Fin 5) × Fin (Λ'.length i + 1) => Λ'.vertex p.1 p.2) ∧
        (∀ i p, Λ'.vertex i p ≠ D.start) ∧
        (∀ i p, Λ'.vertex i p ≠ D.finish) ∧
        Λ'.BridgeChain D.start D.finish D.bridges := by
      subst B
      exact ⟨D.vertices, D.walks, D.injective, D.start_unused, D.finish_unused, D.chain⟩
    obtain ⟨hΛ, hW, hI, hxf, hyf, hchain⟩ := lift hSource
    have hW' (i : Fin 5) : ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i) := by
      have hr : R.roots i = D.rays.roots i := by
        fin_cases i
        · rfl
        · rfl
        · rfl
        · exact congrFun hf _
        · exact congrFun hf _
      rw [hr]
      exact hW i
    exact ⟨⟨M, F, R, Λ, D.large, hΛ, hW', hI, D.start, D.finish,
      hSource.symm ▸ D.start_source, D.finish_target, hxf, hyf, D.bridges, hchain⟩,
      rfl, rfl, rfl, rfl, A', hzero⟩
  obtain ⟨T, hM, hroot, hstart, hchain, C, hC⟩ := hlink
  exact ⟨T, C, hC, hM ▸ hf, fun i hi => hM ▸ hpaths i hi, hroot, hstart, hchain⟩

/-- A minimum chain contains neither a forward nor a backward shortcut. -/
theorem no_shortcuts
    (hmin : ∀ l, D.linkage.BridgeChain D.start D.finish l → D.bridges.length ≤ l.length)
    {l m r : List (V × V)} {p q : V × V} (he : D.bridges = l ++ (p :: m) ++ (q :: r)) :
    (¬ D.linkage.Bridge p.1 q.2) ∧ (m ≠ [] → ¬ D.linkage.Back p.2 q.1) := by
  constructor
  · intro h
    have hh := hmin _ (OrderedLinkage.paths_of_chain_shortcut (he ▸ D.chain) h)
    rw [he] at hh
    simp only [List.length_append, List.length_cons] at hh
    omega
  · intro hm h
    have hh := hmin _ (OrderedLinkage.paths_of_chain_back_shortcut (he ▸ D.chain) h)
    have hpos := List.length_pos_iff.mpr hm
    rw [he] at hh
    simp only [List.length_append, List.length_cons] at hh
    omega

private theorem ordered_ends (hk : 3 ≤ k) (i : Fin 5) :
    D.linkage.vertex i 0 = D.rays.roots i ∧
      D.linkage.vertex i (Fin.last (D.linkage.length i)) = D.rays.tips i := by
  have mem (p : Fin (D.linkage.length i + 1)) :
      D.linkage.vertex i p ∈ V(D.rays.paths i) := D.vertices i ▸ mem_range_self p
  exact ⟨(D.rays.fromTo hk i).eq_left_of_mem_X (mem 0) ((D.linkage.mem_source i 0).mpr rfl),
    (D.rays.fromTo hk i).eq_right_of_mem_Y (mem _) ((D.linkage.mem_target i _).mpr rfl)⟩

private theorem ordered_host_walks (hk : 3 ≤ k) :
    ∀ i, ∃ W : GraphWalk S.G (D.linkage.vertex i 0)
      (D.linkage.vertex i (Fin.last (D.linkage.length i))),
      W.IsSimple ∧ W.support = List.ofFn (D.linkage.vertex i) := by
  intro i
  rw [(D.ordered_ends hk i).1, (D.ordered_ends hk i).2]
  obtain ⟨W, hW, hs⟩ := D.walks i
  let h := (D.rays.fromTo hk i).1.le
  refine ⟨W.mono h, ?_, (GraphWalk.support_mono h W).trans hs⟩
  change (W.mono h).support.Nodup
  rwa [GraphWalk.support_mono]

/-- The position map of a linkage with disjoint path graphs and simple
ordered walks is injective. -/
private theorem ordered_injective {L : Leap S k} {F : L.CircuitFrame} (R : F.RayPair)
    (hk : 3 ≤ k) (Λ : OrderedLinkage S.G L.augmentationSources R.targets 5)
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (hW : ∀ i, ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i)) :
    Function.Injective (fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  change Λ.vertex i p = Λ.vertex j q at h
  have hi : i = j := by
    by_contra hn
    exact disjoint_left.mp (R.disjoint hk hn) (hΛ i ▸ mem_range_self p)
      (h.symm ▸ (hΛ j ▸ mem_range_self q) : Λ.vertex i p ∈ V(R.paths j))
  subst j
  obtain ⟨W, hs, hw⟩ := hW i
  have hinj := List.nodup_ofFn.mp (hw ▸ (show W.support.Nodup from hs))
  exact congrArg (Sigma.mk i) (hinj h)

local notation "spokeIndex" => Fin.castLE (by decide : 3 ≤ 5)

private theorem spoke_vertices (i : Fin 3) :
    range (D.linkage.vertex (spokeIndex i)) = V(D.frame.spoke i) := by
  fin_cases i <;> exact D.vertices _

/-- A bridge between distinct circuit spokes yields a shorter augmentation
with the same leap and the same unused source. -/
theorem shorter_of_distinct_circuit_spokes (hk : 3 ≤ k) (hs : S.G.Simple)
    (hmin : ∀ l, D.linkage.BridgeChain D.start D.finish l → D.bridges.length ≤ l.length)
    {p : V × V} (hp : p ∈ D.bridges) {i j : Fin 3} (hij : i ≠ j)
    (hi : p.1 ∈ V(D.frame.spoke i)) (hj : p.2 ∈ V(D.frame.spoke j)) :
    ∃ T : Augmentation S k, T.leap = D.leap ∧ T.start = D.start ∧
      T.bridges.length < D.bridges.length := by
  obtain ⟨s, hs'⟩ := (D.spoke_vertices i).symm ▸ hi
  obtain ⟨t, ht⟩ := (D.spoke_vertices j).symm ▸ hj
  obtain ⟨pre, post, he⟩ := List.append_of_mem hp
  rcases pre.eq_nil_or_concat' with rfl | ⟨pre, d, rfl⟩
  · exact (D.start_unused _ s (hs'.trans (by simpa [he] using D.chain.first))).elim
  have hlist : D.bridges = pre ++ d ::
      (D.linkage.vertex (spokeIndex i) s, D.linkage.vertex (spokeIndex j) t) :: post := by
    rw [he, List.append_assoc, List.singleton_append, hs', ht]
  obtain ⟨F, R, Λ, hC, hΛ, hW, hI, _, hxf, z, hz, hzf, l, hl, _, _, hshort⟩ :=
    D.rays.shorten_at_exchange hk hs D.vertices D.walks D.injective hij
      D.start_source D.start_unused (hlist ▸ D.chain)
      (fun _ _ _ _ _ e => (D.no_shortcuts hmin (hlist.trans e)).1)
  exact ⟨⟨D.leap, F, R, Λ, hC, hΛ, hW, hI, D.start, z, D.start_source, hz, hxf, hzf, l, hl⟩,
    rfl, rfl, hlist.symm ▸ hshort⟩

/-- An unused source on the second bump can be moved to one of its feet
when the second bump is omitted. Here the third root is already on the
boundary off that bump. The number of forward paths is unchanged, and
every first forward path avoids the new second bump. -/
theorem omit_second_bump (D : Augmentation S 4)
    (hroot : D.frame.root 2 ∈ D.leap.middleBoundary 1 (Fin.last 4))
    (hrootAvoid : D.frame.root 2 ∉ V(D.leap.path 2))
    (hstart : D.start ∈ V(D.leap.path 2)) :
    ∃ T : Augmentation S 3, T.bridges.length = D.bridges.length ∧
      T.frame.root 2 = D.frame.root 2 ∧ T.start ∈ S.Ω.bar ∧
      T.start ∉ V(T.leap.path 2) := by
  let f : Fin 4 → Fin 5 := ![0, 1, 3, 4]
  have hf : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact ((by decide : ¬ _ < _) hij).elim
      | decide
  obtain ⟨M, hM⟩ := D.leap.restrict f hf rfl
  have hP₁ : M.path 1 = D.leap.path 1 := (hM 1).1
  have hP₂ : M.path 2 = D.leap.path 3 := (hM 2).1
  have hleft₁ : M.left 1 = D.leap.left 1 := (hM 1).2.1
  have hright₁ : M.right 1 = D.leap.right 1 := (hM 1).2.2
  have hOrd : M.ordinaryFrame ⊆ D.leap.ordinaryFrame := by
    rintro z (h | h)
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨⟨f i.val, hf.injective.ne i.property⟩, (hM _).1 ▸ hi⟩)
  have hOrd₂ : V(D.leap.path 2) ∩ M.ordinaryFrame ⊆ {D.leap.left 2, D.leap.right 2} := by
    rintro z ⟨hz, h | h⟩
    · exact (D.leap.bump 2).2 ⟨hz, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      have hne : f i.val ≠ 2 := by
        rcases i with ⟨i, _⟩
        change f i ≠ 2
        exact (by decide : ∀ j : Fin 4, f j ≠ 2) i
      exact (disjoint_left.mp (D.leap.disjoint hne.symm) hz ((hM _).1 ▸ hi)).elim
  have hRoots (i : Fin 3) : D.frame.root i ∈ M.ordinaryFrame := by
    apply Or.inl
    fin_cases i
    · exact D.frame.root_zero.symm ▸ (D.leap.bump 0).1.2.2.1
    · exact D.frame.root_one.symm ▸ (D.leap.bump 0).1.2.2.2
    · exact hroot.elim (fun h => h.1.1) (fun h => h.1.1)
  let F : M.CircuitFrame :=
    { D.frame with
      path := fun i => ⟨(D.frame.path i).1, subset_antisymm
        (fun _ h => (D.frame.path i).eq_left_of_mem_X h.1 (hOrd h.2))
        (singleton_subset_iff.mpr ⟨(D.frame.path i).1.left_mem, hRoots i⟩), (D.frame.path i).2.2⟩
      root_zero := D.frame.root_zero.trans (hM 0).2.1.symm
      root_one := D.frame.root_one.trans (hM 0).2.2.symm
      root_two := Or.inl (by
        have fe : f (Fin.last 3) = Fin.last 4 := rfl
        simpa only [Leap.middleBoundary, hleft₁, hright₁, (hM (Fin.last 3)).2.1,
          (hM (Fin.last 3)).2.2, fe] using hroot)
      cycle_contact := fun _ h => D.frame.cycle_contact ⟨h.1, hOrd h.2⟩ }
  have keepRay {P : Graph V E} {c x : V} (h : D.frame.Ray P c x) : F.Ray P c x := by
    have hx : x ∈ M.ordinaryFrame :=
      Or.inr (mem_iUnion.mpr ⟨⟨1, by decide⟩, hP₁.symm ▸ h.outside⟩)
    exact ⟨⟨h.path.1, h.path.2.1, subset_antisymm
      (fun _ hw => h.path.eq_right_of_mem_Y hw.1 (hOrd hw.2))
      (singleton_subset_iff.mpr ⟨h.path.1.right_mem, hx⟩)⟩, h.disjoint, hP₁.symm ▸ h.outside⟩
  let R : F.RayPair :=
    { D.rays with
      left_ray := keepRay D.rays.left_ray
      right_ray := keepRay D.rays.right_ray
      left_path := by simpa only [hP₁, hleft₁] using D.rays.left_path
      right_path := by simpa only [hP₁, hright₁] using D.rays.right_path
      middle_path := hP₁.symm ▸ D.rays.middle_path }
  have sameRoots (i : Fin 5) : R.roots i = D.rays.roots i := by
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact hleft₁
    · exact hright₁
  have hA : M.augmentationSources ⊆ D.leap.augmentationSources := by
    unfold Leap.augmentationSources
    rw [hP₁, hleft₁, hright₁]
    exact union_subset_union (sdiff_subset_sdiff_left hOrd) Subset.rfl
  have source (i : Fin 5) : D.linkage.vertex i 0 ∈ M.augmentationSources := by
    rw [(D.ordered_ends (by decide) i).1, ← sameRoots]
    exact (R.fromTo (by decide) i).left_mem_X
  let Λ := D.linkage.restrictSources hA source
  have hframe : Λ.frame ⊆ D.linkage.frame :=
    union_subset_union (union_subset_union hA Subset.rfl) Subset.rfl
  have side (i : Fin 3) : Disjoint V(D.frame.spoke i) V(D.leap.path 2) := by
    refine disjoint_left.mpr fun z hz hp => ?_
    have he := (D.frame.path i).eq_left_of_mem_X hz (Or.inr (mem_iUnion.mpr ⟨⟨2, by decide⟩, hp⟩))
    fin_cases i
    · exact disjoint_left.mp (D.leap.disjoint (by decide : (0 : Fin 5) ≠ 2))
        (D.leap.bump 0).1.1.left_mem
        (show D.leap.left 0 ∈ V(D.leap.path 2) from (he.trans D.frame.root_zero) ▸ hp)
    · exact disjoint_left.mp (D.leap.disjoint (by decide : (0 : Fin 5) ≠ 2))
        (D.leap.bump 0).1.1.right_mem
        (show D.leap.right 0 ∈ V(D.leap.path 2) from (he.trans D.frame.root_one) ▸ hp)
    · exact hrootAvoid (he ▸ hp)
  have hSection : Disjoint V(D.leap.path 1) V(D.leap.path 2) :=
    D.leap.disjoint (by decide)
  have hΛ₂ (i : Fin 5) : Disjoint (range (Λ.vertex i)) V(D.leap.path 2) := by
    change Disjoint (range (D.linkage.vertex i)) _
    rw [D.vertices i]
    fin_cases i
    · exact side 0
    · exact side 1
    · exact side 2
    · exact hSection.mono_left D.rays.left_path.le.vertexSet_mono
    · exact hSection.mono_left D.rays.right_path.le.vertexSet_mono
  have hTarget₂ : Disjoint D.rays.targets V(D.leap.path 2) := by
    refine disjoint_left.mpr fun z hz hp => ?_
    have ho : z ∈ D.leap.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨2, by decide⟩, hp⟩)
    rcases hz with ((hz | hz) | hz) | hz
    · obtain ⟨i, rfl⟩ := D.frame.cycle_contact ⟨hz, ho⟩
      exact disjoint_left.mp (side i) (D.frame.path i).1.right_mem hp
    · exact disjoint_left.mp hSection
        ((D.rays.left_ray.path.eq_right_of_mem_Y hz ho).symm ▸ D.rays.left_ray.outside) hp
    · exact disjoint_left.mp hSection
        ((D.rays.right_ray.path.eq_right_of_mem_Y hz ho).symm ▸ D.rays.right_ray.outside) hp
    · exact disjoint_left.mp hSection (D.rays.middle_path.le.vertexSet_mono hz) hp
  have hA₂ : M.augmentationSources ⊆ M.ordinaryFrame := by
    rw [M.ordinaryFrame_eq_sources_union (by decide : (1 : Fin 4) ≠ 0)]
    exact subset_union_left
  have hframe₂ : V(D.leap.path 2) ∩ Λ.frame ⊆ {D.leap.left 2, D.leap.right 2} := by
    rintro z ⟨hz, (h | h) | h⟩
    · exact hOrd₂ ⟨hz, hA₂ h⟩
    · exact (disjoint_left.mp hTarget₂ h hz).elim
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact (disjoint_left.mp (hΛ₂ i) hi hz).elim
  obtain ⟨P, x, hP, hsub, _⟩ := D.leap.exists_jump_stub hstart
  have hx₂ := hsub.vertexSet_mono hP.path.right_mem
  have hxf (i : Fin 5) (p : Fin (Λ.length i + 1)) : Λ.vertex i p ≠ x :=
    fun e => disjoint_left.mp (hΛ₂ i) (show x ∈ range (Λ.vertex i) from ⟨p, e⟩) hx₂
  have hxA : x ∈ M.augmentationSources := by
    rw [M.augmentationSources_eq]
    exact Or.inl hP.foot
  cases hlist : D.bridges with
  | nil => have h := D.chain.first; simp [hlist] at h
  | cons p l =>
    obtain ⟨a, b⟩ := p
    have ha : a = D.start := by simpa only [hlist, List.head?_cons, Option.map_some, Option.some.injEq] using D.chain.first
    subst a
    have hold := hlist ▸ D.chain
    obtain ⟨Q, hQ, hQi⟩ := hold.paths (D.start, b) List.mem_cons_self
    have hit := D.rays.first_bridge_inter_nonouter_bump D.vertices (by decide : (1 : Fin 5) < 2)
      hold D.finish_target D.finish_unused hQi
    have hPQ : V(P) ∩ V(Q) = {D.start} := subset_antisymm
      (fun _ hv => hit ⟨hv.2, hsub.vertexSet_mono hv.1⟩)
      (singleton_subset_iff.mpr ⟨hP.path.left_mem, hQ.left_mem⟩)
    have hJ := hP.path.symm.subgraphUnion hQ hPQ
    have hfirst : Λ.Bridge x b := by
      refine ⟨_, hJ, ?_⟩
      rintro z (h | h) hzx hzb hzF
      · have hzfoot := hframe₂ ⟨hsub.vertexSet_mono h, hzF⟩
        have hzbar : z ∈ S.Ω.bar := hzfoot.elim
          (fun e => e.symm ▸ (D.leap.bump 2).1.2.2.1) (fun e => e.symm ▸ (D.leap.bump 2).1.2.2.2)
        exact hzx (hP.clean ⟨h, hzbar⟩)
      · have hn : z ≠ D.start := by
          intro e
          have hzfoot := hframe₂ ⟨e.symm ▸ hstart, hzF⟩
          have hzbar : z ∈ S.Ω.bar := hzfoot.elim
            (fun w => w.symm ▸ (D.leap.bump 2).1.2.2.1) (fun w => w.symm ▸ (D.leap.bump 2).1.2.2.2)
          exact hzx (hP.clean ⟨e.symm ▸ hP.path.left_mem, hzbar⟩)
        exact hQi z h hn hzb (hframe hzF)
    have hnew := hold.transfer_after_prefixing (T := Λ) (fun _ => ⟨[], rfl⟩) hframe hfirst
    have hW (i : Fin 5) : ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i) := by
      rw [sameRoots]
      exact D.walks i
    refine ⟨⟨M, F, R, Λ, D.large, D.vertices, hW, D.injective, x, D.finish, hxA,
      D.finish_target, hxf, D.finish_unused, (x, b) :: l, hnew⟩, ?_, rfl, hP.foot, ?_⟩
    · rfl
    · rw [hP₂]
      exact disjoint_left.mp (D.leap.disjoint (by decide : (2 : Fin 5) ≠ 3)) hx₂

/-- A first bridge into the third spoke can replace its prefix and
shorten the chain. The remaining ordered paths and terminal data
still form an augmentation. -/
theorem shorter_from_middle_spoke (hk : 3 ≤ k) (hB : D.start ∉ D.rays.targets)
    (hm : D.leap.MiddleContact 1 (Fin.last k) D.start)
    (hmin : ∀ l, D.linkage.BridgeChain D.start D.finish l → D.bridges.length ≤ l.length)
    {p q : Fin (D.linkage.length 2 + 1)} (hpq : p < q)
    {c : V} {l : List (V × V)}
    (he : D.bridges = (D.start, D.linkage.vertex 2 q) :: (D.linkage.vertex 2 p, c) :: l) :
    ∃ T : Augmentation S k, T.leap = D.leap ∧ T.frame.root 2 = D.start ∧
      T.start = D.frame.root 2 ∧ T.bridges.length < D.bridges.length := by
  choose W _ hW using D.ordered_host_walks hk
  obtain ⟨F, R, Λ, hC, _, hr, _, _, _, _, htargets, hΛ, hchain, hxf, hyf, hW'⟩ :=
    D.rays.shorten_by_sliding_middle_root hk D.vertices W hW D.walks D.injective
      D.start_source hB D.finish_target hm D.start_unused D.finish_unused hpq (he ▸ D.chain)
      (fun _ _ _ _ _ e => D.no_shortcuts hmin (he.trans e))
  have hx : D.frame.root 2 ∈ D.leap.augmentationSources := (D.rays.fromTo hk 2).left_mem_X
  exact ⟨⟨D.leap, F, R, Λ, hC.symm ▸ D.large, hΛ, hW', ordered_injective R hk Λ hΛ hW',
    D.frame.root 2, D.finish, hx, htargets.symm ▸ D.finish_target, hxf, hyf, _, hchain⟩,
    rfl, hr, rfl, he.symm ▸ (by simp)⟩

/-- If a slide from a middle boundary point vacates a root on the second
bump, carry the shorter chain to a three-bump leap. The vacated root is
extended along the omitted bump to a boundary source, and the new second
bump is avoided. -/
theorem shorter_from_middle_spoke_omitting_second (D : Augmentation S 4)
    (hB : D.start ∉ D.rays.targets)
    (hm : D.start ∈ D.leap.middleBoundary 1 (Fin.last 4))
    (havoid : D.start ∉ V(D.leap.path 2)) (hr : D.frame.root 2 ∈ V(D.leap.path 2))
    (hmin : ∀ l, D.linkage.BridgeChain D.start D.finish l → D.bridges.length ≤ l.length)
    {p q : Fin (D.linkage.length 2 + 1)} (hpq : p < q)
    {c : V} {l : List (V × V)}
    (he : D.bridges = (D.start, D.linkage.vertex 2 q) :: (D.linkage.vertex 2 p, c) :: l) :
    ∃ T : Augmentation S 3, T.bridges.length < D.bridges.length ∧
      T.frame.root 2 = D.start ∧ T.start ∈ S.Ω.bar ∧ T.start ∉ V(T.leap.path 2) := by
  obtain ⟨U, hL, hroot, hstart, hshort⟩ := D.shorter_from_middle_spoke (by decide) hB
    (Or.inl hm) hmin hpq he
  have hmid : U.frame.root 2 ∈ U.leap.middleBoundary 1 (Fin.last 4) := by rwa [hroot, hL]
  have hnew : U.frame.root 2 ∉ V(U.leap.path 2) := by rwa [hroot, hL]
  have hold : U.start ∈ V(U.leap.path 2) := by rwa [hL, hstart]
  obtain ⟨T, hlen, ht, hs, ha⟩ := U.omit_second_bump hmid hnew hold
  exact ⟨T, hlen ▸ hshort, ht.trans hroot, hs, ha⟩

end Augmentation

end Paper2.ExtKNTW18Leaps.Leap
