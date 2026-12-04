module

public import Paper2.ExtKNTW18Leaps.CircuitExchange
public import Paper2.ExtKNTW18Leaps.FinalOuterExchange
public import Paper2.ExtKNTW18Leaps.DiverseExit
public import Paper2.ExtKNTW18Leaps.FourCycleCut
public import Paper2.ExtKNTW18Leaps.FirstBridge
public import Paper2.ExtKNTW18Leaps.GapSlide
public import Paper2.ExtKNTW18Leaps.OuterSource
public import Paper2.ExtKNTW18Leaps.AlternateOuterSource
import GraphMinor.GM14.AnnulusRural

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

private theorem start_in_frame_off_first_bump (hk : 3 ≤ k) :
    D.start ∈ D.leap.ordinaryFrame \ V(D.leap.path 1) := by
  rcases D.start_source with h | h | h
  · exact h
  · exact (D.start_unused 3 0 ((D.ordered_ends hk 3).1.trans h.symm)).elim
  · exact (D.start_unused 4 0 ((D.ordered_ends hk 4).1.trans h.symm)).elim

private theorem start_off_spokes (i : Fin 3) : D.start ∉ V(D.frame.spoke i) := by
  intro h
  obtain ⟨p, hp⟩ := (D.spoke_vertices i).symm ▸ h
  exact D.start_unused _ p hp

private theorem start_off_cycle (hk : 3 ≤ k) : D.start ∉ V(D.frame.cycle) := by
  intro h
  obtain ⟨i, hi⟩ := D.frame.cycle_contact ⟨h, (D.start_in_frame_off_first_bump hk).1⟩
  exact D.start_off_spokes i (hi ▸ (D.frame.path i).1.right_mem)

theorem start_off_targets (hk : 3 ≤ k) : D.start ∉ D.rays.targets := by
  rintro (((h | h) | h) | h)
  · exact D.start_off_cycle hk h
  · exact (D.start_in_frame_off_first_bump hk).2
      ((D.rays.left_ray.path.eq_right_of_mem_Y h (D.start_in_frame_off_first_bump hk).1).symm ▸
        D.rays.left_ray.outside)
  · exact (D.start_in_frame_off_first_bump hk).2
      ((D.rays.right_ray.path.eq_right_of_mem_Y h (D.start_in_frame_off_first_bump hk).1).symm ▸
        D.rays.right_ray.outside)
  · exact (D.start_in_frame_off_first_bump hk).2 (D.rays.middle_path.le.vertexSet_mono h)

/-- An augmentation in a normalised crossing frame shortens whenever
a forward path has both endpoints on one linkage path. The shortening
preserves the unused source and the third root. -/
theorem shorter_of_same_spoke (hk : 3 ≤ k)
    (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hmin : ∀ l, D.linkage.BridgeChain D.start D.finish l → D.bridges.length ≤ l.length)
    {i : Fin 5} {p q : Fin (D.linkage.length i + 1)}
    (hp : (D.linkage.vertex i p, D.linkage.vertex i q) ∈ D.bridges) :
    ∃ T : Augmentation S k, T.leap.feet = D.leap.feet ∧
      (∀ j, j ≠ 1 → T.leap.path j = D.leap.path j) ∧
      T.frame.root 2 = D.frame.root 2 ∧ T.start = D.start ∧
      T.bridges.length < D.bridges.length := by
  choose W _ hW using D.ordered_host_walks hk
  obtain ⟨Λ, l, hl, hshort, _, _, hI, hxf, hyf, M, F, R, hfeet, hpaths,
    hsource, hC, htargets, hroots, _, hΛ, hW'⟩ :=
    D.rays.shorter_chain_of_same_spoke hk A hzero D.vertices (D.ordered_ends hk)
      W hW D.walks D.injective D.start_source D.finish_target D.start_unused D.finish_unused
      D.chain (fun _ _ _ _ _ => D.no_shortcuts hmin) hp
  have hRoot : F.root 2 = D.frame.root 2 := congrFun hroots 2
  have lift {U B : Set V} (hU : U = M.augmentationSources) (hB : B = R.targets)
      (T : OrderedLinkage S.G U B 5)
      (hs : D.start ∈ U) (ht : D.finish ∈ B)
      (hT : ∀ j, range (T.vertex j) = V(R.paths j))
      (hWalk : ∀ j, ∃ P : GraphWalk (R.paths j) (R.roots j) (R.tips j),
        P.IsSimple ∧ P.support = List.ofFn (T.vertex j))
      (hinj : Function.Injective (fun p : (j : Fin 5) × Fin (T.length j + 1) =>
        T.vertex p.1 p.2))
      (hxf : ∀ j p, T.vertex j p ≠ D.start) (hyf : ∀ j p, T.vertex j p ≠ D.finish)
      (hchain : T.BridgeChain D.start D.finish l) :
      ∃ C : Augmentation S k, C.leap.feet = D.leap.feet ∧
        (∀ j, j ≠ 1 → C.leap.path j = D.leap.path j) ∧
        C.frame.root 2 = D.frame.root 2 ∧ C.start = D.start ∧ C.bridges = l := by
    subst U B
    exact ⟨⟨M, F, R, T, hC.symm ▸ D.large, hT, hWalk, hinj, D.start, D.finish,
      hs, ht, hxf, hyf, l, hchain⟩, hfeet, hpaths, hRoot, rfl, rfl⟩
  obtain ⟨T, hTf, hTp, hTr, hTx, hTl⟩ :=
    lift hsource.symm htargets.symm Λ D.start_source D.finish_target hΛ hW' hI hxf hyf hl
  exact ⟨T, hTf, hTp, hTr, hTx, hTl.symm ▸ (by omega)⟩

/-- A bridge between distinct circuit spokes yields a shorter augmentation
with the same leap and the same unused source. -/
theorem shorter_of_distinct_circuit_spokes (hk : 3 ≤ k) (hs : S.G.Simple)
    (hmin : ∀ l, D.linkage.BridgeChain D.start D.finish l → D.bridges.length ≤ l.length)
    {p : V × V} (hp : p ∈ D.bridges) {i j : Fin 3} (hij : i ≠ j)
    (hi : p.1 ∈ V(D.frame.spoke i)) (hj : p.2 ∈ V(D.frame.spoke j)) :
    ∃ T : Augmentation S k, T.leap = D.leap ∧ T.frame.root 2 = D.frame.root 2 ∧ T.start = D.start ∧
      T.bridges.length < D.bridges.length := by
  obtain ⟨s, hs'⟩ := (D.spoke_vertices i).symm ▸ hi
  obtain ⟨t, ht⟩ := (D.spoke_vertices j).symm ▸ hj
  obtain ⟨pre, post, he⟩ := List.append_of_mem hp
  rcases pre.eq_nil_or_concat' with rfl | ⟨pre, d, rfl⟩
  · exact (D.start_unused _ s (hs'.trans (by simpa [he] using D.chain.first))).elim
  have hlist : D.bridges = pre ++ d ::
      (D.linkage.vertex (spokeIndex i) s, D.linkage.vertex (spokeIndex j) t) :: post := by
    rw [he, List.append_assoc, List.singleton_append, hs', ht]
  obtain ⟨F, R, Λ, hC, hr, hΛ, hW, hI, _, hxf, z, hz, hzf, l, hl, _, _, hshort⟩ :=
    D.rays.shorten_at_exchange hk hs D.vertices D.walks D.injective hij
      D.start_source D.start_unused (hlist ▸ D.chain)
      (fun _ _ _ _ _ e => (D.no_shortcuts hmin (hlist.trans e)).1)
  exact ⟨⟨D.leap, F, R, Λ, hC, hΛ, hW, hI, D.start, z, D.start_source, hz, hxf, hzf, l, hl⟩,
    rfl, hr, rfl, hlist.symm ▸ hshort⟩

/-- The circuit-spoke restriction in Claims (2) and (3) of Lemma 4.16.
The minimisation needs only admit replacements with the same feet,
the same source and third root, and the same bumps other than the
outermost one. -/
theorem no_circuit_spoke_bridge_at_minimum (hk : 3 ≤ k) (hs : S.G.Simple)
    (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hmin : ∀ T : Augmentation S k, T.leap.feet = D.leap.feet →
      (∀ j, j ≠ 1 → T.leap.path j = D.leap.path j) →
      T.frame.root 2 = D.frame.root 2 → T.start = D.start →
      D.bridges.length ≤ T.bridges.length)
    {p : V × V} (hp : p ∈ D.bridges) (i j : Fin 3)
    (hi : p.1 ∈ V(D.frame.spoke i)) (hj : p.2 ∈ V(D.frame.spoke j)) : False := by
  have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
      D.bridges.length ≤ l.length :=
    hmin { D with bridges := l, chain := hl } rfl (fun _ _ => rfl) rfl rfl
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨s, hs⟩ := (D.spoke_vertices i).symm ▸ hi
    obtain ⟨t, ht⟩ := (D.spoke_vertices i).symm ▸ hj
    have hpair : (D.linkage.vertex (spokeIndex i) s, D.linkage.vertex (spokeIndex i) t) = p :=
      Prod.ext hs ht
    obtain ⟨T, hTf, hTp, hTr, hTx, hlt⟩ := D.shorter_of_same_spoke hk A hzero localMin
      (hpair.symm ▸ hp)
    exact (not_lt_of_ge (hmin T hTf hTp hTr hTx)) hlt
  · obtain ⟨T, hL, hR, hx, hl⟩ := D.shorter_of_distinct_circuit_spokes hk hs localMin hp hij hi hj
    exact (not_lt_of_ge (hmin T (congrArg Leap.feet hL) (fun j _ => congrArg (fun L => L.path j) hL)
      hR hx)) hl

/-- With the source minimised over the same ordinary feet and third
root, a bridge cannot connect the two side sections of the first bump. -/
theorem no_outer_sections_bridge_at_minimum (hk : 3 ≤ k)
    (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hmin : ∀ T : Augmentation S k, T.leap.feet = D.leap.feet →
      (∀ j, j ≠ 1 → T.leap.path j = D.leap.path j) →
      T.frame.root 2 = D.frame.root 2 → T.start = D.start →
      D.bridges.length ≤ T.bridges.length)
    {t : V × V} (ht : t ∈ D.bridges)
    {p : Fin (D.linkage.length 3 + 1)} {q : Fin (D.linkage.length 4 + 1)}
    (h : t = (D.linkage.vertex 3 p, D.linkage.vertex 4 q) ∨
      t = (D.linkage.vertex 4 q, D.linkage.vertex 3 p)) : False := by
  have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
      D.bridges.length ≤ l.length :=
    hmin { D with bridges := l, chain := hl } rfl (fun _ _ => rfl) rfl rfl
  obtain ⟨pre, post, he⟩ := List.append_of_mem ht
  rcases pre.eq_nil_or_concat' with rfl | ⟨pre, u, rfl⟩
  · have hstart : t.1 = D.start := by simpa [he] using D.chain.first
    rcases h with rfl | rfl
    · exact D.start_unused 3 p hstart
    · exact D.start_unused 4 q hstart
  have hlist : D.bridges = pre ++ u :: t :: post := by simpa [List.append_assoc] using he
  choose W hs hW using D.walks
  obtain ⟨M, F, R, Λ, z, l, hMf, hMs, hMp, hC, hRoot,
    hΛ, hW', hI, hz, hxf, hzf, hchain, hlt, _⟩ :=
    D.rays.shorter_chain_of_outer_bridge hk A hzero D.vertices (D.ordered_ends hk)
      W hW hs D.injective p q D.start_unused (hlist ▸ D.chain)
      (fun _ _ _ _ _ e => (D.no_shortcuts localMin (hlist.trans e)).1) h
  have mk {U : Set V} (hU : U = M.augmentationSources)
      (T : OrderedLinkage S.G U R.targets 5) (hx : D.start ∈ U)
      (hT : ∀ j, range (T.vertex j) = V(R.paths j))
      (hwalk : ∀ j, ∃ P : GraphWalk (R.paths j) (R.roots j) (R.tips j),
        P.IsSimple ∧ P.support = List.ofFn (T.vertex j))
      (hinj : Function.Injective (fun p : (j : Fin 5) × Fin (T.length j + 1) =>
        T.vertex p.1 p.2))
      (hxf : ∀ j p, T.vertex j p ≠ D.start) (hzf : ∀ j p, T.vertex j p ≠ z)
      (hchain : T.BridgeChain D.start z l) :
      ∃ C : Augmentation S k, C.leap.feet = D.leap.feet ∧
        (∀ j, j ≠ 1 → C.leap.path j = D.leap.path j) ∧
        C.frame.root 2 = D.frame.root 2 ∧ C.start = D.start ∧ C.bridges = l := by
    subst U
    exact ⟨⟨M, F, R, T, hC.symm ▸ D.large, hT, hwalk, hinj, D.start, z,
      hx, hz, hxf, hzf, l, hchain⟩, hMf, hMp, hRoot, rfl, rfl⟩
  obtain ⟨T, hTf, hTp, hTr, hTx, hTl⟩ :=
    mk hMs.symm Λ D.start_source hΛ hW' hI hxf hzf hchain
  exact (not_lt_of_ge (hmin T hTf hTp hTr hTx)) (hTl.symm ▸ hlist.symm ▸ hlt)

/-- The final bridge of a minimum augmentation cannot run from a side
section to the circuit or a ray. Its start and all three circuit roots
survive the shortening. -/
theorem no_final_bridge_from_side_section_at_minimum (hk : 3 ≤ k)
    (hmin : ∀ T : Augmentation S k, T.leap = D.leap →
      T.frame.root 2 = D.frame.root 2 → T.start = D.start →
      D.bridges.length ≤ T.bridges.length)
    {i : Fin 5} (hi : i = 3 ∨ i = 4) (p : Fin (D.linkage.length i + 1))
    {pre : List (V × V)} {u : V × V}
    (he : D.bridges = pre ++ [u, (D.linkage.vertex i p, D.finish)])
    (hy : D.finish ∈ V(D.frame.cycle) ∪ V(D.rays.leftRay) ∪ V(D.rays.rightRay)) : False := by
  have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
      D.bridges.length ≤ l.length :=
    hmin { D with bridges := l, chain := hl } rfl rfl rfl
  choose W hs hW using D.walks
  obtain ⟨R, Λ, z, l, hΛ, hW', hI, hz, hxf, hzf, hl, hlt, _⟩ :=
    D.rays.shorter_chain_after_final_outer_bridge hk D.vertices (D.ordered_ends hk)
      W hW hs D.injective hi p D.start_unused D.finish_unused hy (he ▸ D.chain)
      (fun _ _ _ _ _ e => (D.no_shortcuts localMin (he.trans e)).1)
  let T : Augmentation S k :=
    ⟨D.leap, D.frame, R, Λ, D.large, hΛ, hW', hI, D.start, z, D.start_source, hz, hxf, hzf, l, hl⟩
  exact (not_lt_of_ge (hmin T rfl rfl rfl)) (he.symm ▸ hlt)

/-- All circuit-spoke departures in the last bridge of Claim (1) are
excluded at a minimum with the leap, source and third root fixed. -/
theorem no_final_bridge_from_circuit_spoke_at_minimum (hk : 3 ≤ k) (hs : S.G.Simple)
    (hno : ¬ HasSocietyObstruction S) (hB : D.start ∉ D.rays.targets)
    (hmin : ∀ T : Augmentation S k, T.leap = D.leap →
      T.frame.root 2 = D.frame.root 2 → T.start = D.start →
      D.bridges.length ≤ T.bridges.length)
    {i : Fin 3} {p : Fin (D.linkage.length (spokeIndex i) + 1)}
    (hp : p < Fin.last (D.linkage.length (spokeIndex i)))
    {pre : List (V × V)} {u : V × V}
    (he : D.bridges = pre ++ [u, (D.linkage.vertex (spokeIndex i) p, D.finish)])
    (hy : D.finish ∈ V(D.frame.cycle) ∪ V(D.rays.leftRay) ∪ V(D.rays.rightRay)) : False := by
  have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
      D.bridges.length ≤ l.length :=
    hmin { D with bridges := l, chain := hl } rfl rfl rfl
  have hchain := he ▸ D.chain
  have skip (l m r : List (V × V)) (a b : V × V)
      (h : pre ++ [u, (D.linkage.vertex (spokeIndex i) p, D.finish)] =
        l ++ (a :: m) ++ (b :: r)) : ¬ D.linkage.Bridge a.1 b.2 :=
    (D.no_shortcuts localMin (he.trans h)).1
  let a := D.linkage.vertex (spokeIndex i) p
  have ha : a ∈ V(D.frame.spoke i) := D.spoke_vertices i ▸ mem_range_self p
  have htip : D.rays.tips (spokeIndex i) = D.frame.tip i := by fin_cases i <;> rfl
  have ha' : a ≠ D.frame.tip i := by
    intro h
    have e : D.linkage.vertex (spokeIndex i) p = D.linkage.vertex (spokeIndex i) (Fin.last _) :=
      h.trans ((D.ordered_ends hk _).2.trans htip).symm
    exact hp.ne (eq_of_heq (Sigma.mk.inj_iff.mp (D.injective e)).2)
  obtain ⟨Q, hQ, hQi⟩ := hchain.paths (a, D.finish) (by simp [a])
  obtain ⟨J, c, hcC, hc, hJ, hJsub, horigin⟩ :=
    D.rays.ear_of_final_bridge D.vertices ha ha' hy D.finish_unused hQ hQi
  obtain ⟨A⟩ := D.frame.exists_arcs
  have hloc : c ∈ (![V(A.crossing) ∪ V(A.left), V(A.crossing) ∪ V(A.right),
      V(A.left) ∪ V(A.right)] : Fin 3 → Set V) i ∨
      c ∈ (![V(A.right), V(A.left), V(A.crossing)] : Fin 3 → Set V) i := by
    rw [A.cover] at hcC
    fin_cases i
    · rcases hcC with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rcases hcC with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rcases hcC with h | h
      · exact Or.inr h
      · exact Or.inl h
  rcases hloc with hadj | hopp
  · obtain ⟨K, E', hK, hE', hKE, hcov, hkeep⟩ :=
      A.retaining_arcs_of_adjacent_contact hc hadj
    obtain ⟨F, R, Λ, hC, hroot, hΛ, hW, hI, _, hxf, z, hz, hzf, l, hl, _, _, hlt⟩ :=
      D.rays.shorten_final_ear_with_retained_tips hk hs D.vertices D.walks D.injective
        D.start_source D.start_unused hB D.finish_target hchain skip hQ hQi
        hc hJ hJsub hK hE' hKE hcov hkeep
    let T : Augmentation S k :=
      ⟨D.leap, F, R, Λ, hC, hΛ, hW, hI, D.start, z, D.start_source, hz, hxf, hzf, l, hl⟩
    exact (not_lt_of_ge (hmin T rfl hroot rfl)) (he.symm ▸ hlt)
  · rcases eq_or_ne i 1 with rfl | hi
    · obtain ⟨cut⟩ := D.frame.exists_spokeCut ha
      exact D.rays.no_middle_spoke_left_ear A cut hk hs hno ha' hc hopp hJ
    have hcLeft : c ∉ V(A.left) := by
      intro h
      fin_cases i
      · exact hc ⟨2, (A.left_right ⟨h, hopp⟩).symm⟩
      · exact hi rfl
      · exact hc ⟨0, (A.crossing_left ⟨hopp, h⟩).symm⟩
    obtain ⟨hcy, hJQ⟩ := horigin.resolve_right
      (fun ⟨P, x, hP⟩ => hcLeft (A.outside_ray_on_left hk hno hP))
    subst c J
    have avoidRay {P : Graph V E} {c x : V} (hP : D.frame.Ray P c x)
        (hsub : V(P) ⊆ D.rays.targets) : Disjoint V(P) V(Q) := by
      refine disjoint_left.mpr fun w hwP hwQ => ?_
      by_cases hw : w = a
      · exact disjoint_left.mp (hP.disjoint i) hwP (hw.symm ▸ ha)
      by_cases hwy : w = D.finish
      · have hc' := hP.path.eq_left_of_mem_X hwP (hwy.symm ▸ hcC)
        exact hcLeft (hwy ▸ hc'.symm ▸ A.outside_ray_on_left hk hno hP)
      exact hQi w hwQ hw hwy (Or.inl (Or.inr (hsub hwP)))
    obtain ⟨F, R, Λ, hC, hroot, hΛ, hW, hI, _, hxf, z, hz, hzf, l, hl, _, _, hlt⟩ :=
      D.rays.shorten_final_ear_with_tip_move A hk hs hno D.vertices D.walks D.injective hi
        D.start_source D.start_unused hB D.finish_target hchain skip hQ hQi hc hJ hJsub hopp
        (avoidRay D.rays.left_ray (fun _ h => Or.inl (Or.inl (Or.inr h))))
        (avoidRay D.rays.right_ray (fun _ h => Or.inl (Or.inr h)))
    let T : Augmentation S k :=
      ⟨D.leap, F, R, Λ, hC, hΛ, hW, hI, D.start, z, D.start_source, hz, hxf, hzf, l, hl⟩
    exact (not_lt_of_ge (hmin T rfl hroot rfl)) (he.symm ▸ hlt)

/-- With four ordinary bumps, a single bridge to a circuit or ray
vertex gives a forbidden fourth path from the circuit to the frame. -/
theorem no_single_bridge_to_circuit_or_ray (hk : 4 ≤ k) (hno : ¬ HasSocietyObstruction S)
    (he : D.bridges = [(D.start, D.finish)])
    (hy : D.finish ∈ V(D.frame.cycle) ∪ V(D.rays.leftRay) ∪ V(D.rays.rightRay)) : False := by
  have hk' : 3 ≤ k := by omega
  obtain ⟨Q, hQ, hQi⟩ := (he ▸ D.chain).paths (D.start, D.finish) (by simp)
  obtain ⟨P, c, hP, hD, _⟩ := D.rays.circuit_path_of_last_bridge D.vertices hQ
    (D.start_in_frame_off_first_bump hk').1 (D.start_off_cycle hk') D.start_off_spokes
    hy D.finish_unused hQi
  obtain ⟨A⟩ := D.frame.exists_arcs
  rcases D.frame.extreme_or_boundary_contact hk hno hP hD with hx | hx | hx | hx
  · exact (D.start_in_frame_off_first_bump hk').2 hx
  · exact A.no_opposite_rays hk hno D.rays.left_ray hP hD hx
  · exact hno (A.obstruction_of_outer_boundary_ray hk' hP hD hx)
  · exact hno (A.obstruction_of_inner_boundary_ray hk' hP hD hx)

/-- The singleton case at width three uses the same ray argument, with
the second bump retained away from both the source and the third root. -/
theorem no_single_bridge_to_circuit_or_ray_at_width_three (D : Augmentation S 3)
    (hno : ¬ HasSocietyObstruction S)
    (hstart : D.start ∉ V(D.leap.path 2)) (hroot : D.frame.root 2 ∉ V(D.leap.path 2))
    (he : D.bridges = [(D.start, D.finish)])
    (hy : D.finish ∈ V(D.frame.cycle) ∪ V(D.rays.leftRay) ∪ V(D.rays.rightRay)) : False := by
  obtain ⟨Q, hQ, hQi⟩ := (he ▸ D.chain).paths (D.start, D.finish) (by simp)
  obtain ⟨P, c, hP, hD, _⟩ := D.rays.circuit_path_of_last_bridge D.vertices hQ
    (D.start_in_frame_off_first_bump (by decide)).1 (D.start_off_cycle (by decide))
    D.start_off_spokes hy D.finish_unused hQi
  obtain ⟨A⟩ := D.frame.exists_arcs
  have hmid : ¬ D.leap.MiddleContact 1 (Fin.last 3) D.start :=
    fun h => hno (A.obstruction_of_middle_ray_at_width_three hP hD h hroot hstart)
  rcases D.frame.extreme_or_boundary_contact_of_no_middle (by decide) hP hmid with hx | hx | hx | hx
  · exact (D.start_in_frame_off_first_bump (by decide)).2 hx
  · have htip : D.frame.tip 2 ∉ V(D.leap.path 2) := by
      intro h
      have hF : D.frame.tip 2 ∈ D.leap.ordinaryFrame :=
        Or.inr (mem_iUnion.mpr ⟨⟨2, by decide⟩, h⟩)
      exact hroot (((D.frame.path 2).eq_left_of_mem_X (D.frame.path 2).1.right_mem hF) ▸ h)
    exact A.no_opposite_rays_with_retained_bump (by decide) hno D.rays.left_ray hP hD hx
      (by decide : (1 : Fin 4) < 2) (by decide) htip
  · exact hno (A.obstruction_of_outer_boundary_ray (by decide) hP hD hx)
  · exact hno (A.obstruction_of_inner_boundary_ray (by decide) hP hD hx)

/-- A minimum augmentation of length at least two terminates on the
first bump, as in Claim (1) of Lemma 4.16. The singleton case uses
width four or avoidance of the second bump in width three. -/
theorem finish_on_first_bump_at_minimum (hk : 3 ≤ k) (hs : S.G.Simple)
    (hno : ¬ HasSocietyObstruction S)
    (hone : k = 3 → D.start ∉ V(D.leap.path 2) ∧ D.frame.root 2 ∉ V(D.leap.path 2))
    (hmin : ∀ T : Augmentation S k, T.leap = D.leap →
      T.frame.root 2 = D.frame.root 2 → T.start = D.start →
      D.bridges.length ≤ T.bridges.length) :
    D.finish ∈ V(D.leap.path 1) := by
  by_contra hn
  have hy := D.finish_target.resolve_right (fun h => hn (D.rays.middle_path.le.vertexSet_mono h))
  rcases D.bridges.eq_nil_or_concat' with hnil | ⟨pre, ⟨a, b⟩, h⟩
  · simpa [hnil] using D.chain.first
  have hb : b = D.finish := by
    have hl := D.chain.last
    rw [h, List.getLast?_append_of_ne_nil _ (by simp)] at hl
    simpa using hl
  subst b
  rcases pre.eq_nil_or_concat' with rfl | ⟨pre, u, rfl⟩
  · have ha : a = D.start := by simpa [h] using D.chain.first
    subst a
    by_cases h₄ : 4 ≤ k
    · exact D.no_single_bridge_to_circuit_or_ray h₄ hno h hy
    have h₃ : k = 3 := by omega
    subst k
    exact D.no_single_bridge_to_circuit_or_ray_at_width_three hno
      (hone rfl).1 (hone rfl).2 h hy
  have he : D.bridges = pre ++ [u, (a, D.finish)] := by simpa [List.append_assoc] using h
  have hb := (List.isChain_cons_cons.mp (he ▸ D.chain).backwards.right_of_append).1
  obtain ⟨i, p, q, hpq, _, rfl⟩ := hb
  have hplast := hpq.trans_le (Fin.le_last q)
  by_cases hi : i.val < 3
  · have hj : ∃ j : Fin 3, spokeIndex j = i := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    obtain ⟨j, rfl⟩ := hj
    exact D.no_final_bridge_from_circuit_spoke_at_minimum hk hs hno (D.start_off_targets hk)
      hmin hplast he hy
  · have hside : i = 3 ∨ i = 4 := by
      have hv := i.isLt
      exact (show i.val = 3 ∨ i.val = 4 by omega).imp Fin.ext Fin.ext
    exact D.no_final_bridge_from_side_section_at_minimum hk hmin hside p he hy

private theorem omit_second_bump_using_stubs (D : Augmentation S 4)
    {P K : Graph V E} {x r : V}
    (hP : D.leap.JumpStub P D.start x) (hsub : P ≤ D.leap.path 2)
    (hroot : r ∈ D.leap.middleBoundary 1 (Fin.last 4))
    (hK : IsGraphPathWithEnds S.G K r (D.frame.root 2))
    (hKOrd : V(K) ⊆ D.leap.ordinaryFrame)
    (hK₂ : V(K) ⊆ V(D.leap.path 2) ∪ {r})
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {r}) (hPK : Disjoint V(P) V(K)) :
    ∃ T : Augmentation S 3, T.bridges.length = D.bridges.length ∧
      T.frame.root 2 = r ∧ T.start ∈ S.Ω.bar ∧
      T.start ∉ V(T.leap.path 2) ∧ T.leap.path 2 = D.leap.path 3 ∧
      T.frame.root 2 ∈ T.leap.middleBoundary 1 (Fin.last 3) := by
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
  have hMid : r ∈ M.middleBoundary 1 (Fin.last 3) := by
    have fe : f (Fin.last 3) = Fin.last 4 := rfl
    simpa only [Leap.middleBoundary, hleft₁, hright₁, (hM (Fin.last 3)).2.1,
      (hM (Fin.last 3)).2.2, fe] using hroot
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
  have hrbar : r ∈ S.Ω.bar := hroot.elim (fun h => h.1.1) (fun h => h.1.1)
  have hKnew : V(K) ∩ M.ordinaryFrame ⊆ {r} := by
    intro z hz
    rcases hK₂ hz.1 with hp | hr
    · have hfoot := hOrd₂ ⟨hp, hz.2⟩
      exact hKbar ⟨hz.1, hfoot.elim
        (fun e => e.symm ▸ (D.leap.bump 2).1.2.2.1)
        (fun e => e.symm ▸ (D.leap.bump 2).1.2.2.2)⟩
    · exact hr
  have hKold : V(K) ∩ V(D.frame.spoke 2) = {D.frame.root 2} :=
    subset_antisymm (fun _ h => (D.frame.path 2).eq_left_of_mem_X h.2 (hKOrd h.1))
      (singleton_subset_iff.mpr ⟨hK.right_mem, (D.frame.path 2).1.left_mem⟩)
  let U := subgraphUnion S.G K (D.frame.spoke 2)
  have hU := hK.subgraphUnion (D.frame.path 2).1 hKold
  have hSideContact (i : Fin 3) (hi : i ≠ 2) : D.frame.root i ∉ V(K) := by
    intro h
    have hnot₀ : r ∉ V(D.leap.path 0) :=
      (D.leap.middle_boundary_not_mem_extremes (by decide : (0 : Fin 5) < 1) (by decide) hroot).2.1
    have hx : D.frame.root i ∈ V(D.leap.path 0) := by
      fin_cases i
      · exact D.frame.root_zero.symm ▸ (D.leap.bump 0).1.1.left_mem
      · exact D.frame.root_one.symm ▸ (D.leap.bump 0).1.1.right_mem
      · exact (hi rfl).elim
    exact (hK₂ h).elim (disjoint_left.mp (D.leap.disjoint (by decide : (0 : Fin 5) ≠ 2)) hx)
      (fun e => hnot₀ (e ▸ hx))
  let roots := Function.update D.frame.root 2 r
  let spokes := Function.update D.frame.spoke 2 U
  have hspokes : Pairwise fun i j => Disjoint V(spokes i) V(spokes j) := by
    have away {j : Fin 3} (hj : j ≠ 2) : Disjoint V(U) V(D.frame.spoke j) := by
      refine (disjoint_left.mpr fun z hz hw => ?_).union_left (D.frame.disjoint hj.symm)
      exact hSideContact j hj ((D.frame.path j).eq_left_of_mem_X hw (hKOrd hz) ▸ hz)
    intro i j hij
    rcases eq_or_ne i 2 with rfl | hi
    · simpa only [spokes, Function.update_self, Function.update_of_ne hij.symm] using away hij.symm
    rcases eq_or_ne j 2 with rfl | hj
    · simpa only [spokes, Function.update_self, Function.update_of_ne hi] using (away hi).symm
    simpa only [spokes, Function.update_of_ne hi, Function.update_of_ne hj] using D.frame.disjoint hij
  let F : M.CircuitFrame :=
    { D.frame with
      root := roots
      spoke := spokes
      path := by
        intro i
        rcases eq_or_ne i 2 with rfl | hi
        · simp only [spokes, roots, Function.update_self]
          refine ⟨hU, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.left_mem, Or.inl hrbar⟩),
            subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.right_mem, (D.frame.path 2).right_mem_Y⟩)⟩
          · rintro z ⟨hz | hz, h⟩
            · exact hKnew ⟨hz, h⟩
            · have e := (D.frame.path 2).eq_left_of_mem_X hz (hOrd h)
              exact hKnew ⟨e.symm ▸ hK.right_mem, h⟩
          · rintro z ⟨hz | hz, h⟩
            · obtain ⟨j, rfl⟩ := D.frame.cycle_contact ⟨h, hKOrd hz⟩
              by_cases hj : j = 2
              · exact congrArg D.frame.tip hj
              · have he := (D.frame.path j).eq_left_of_mem_X
                  (D.frame.path j).1.right_mem (hKOrd hz)
                exact (hSideContact j hj (he ▸ hz)).elim
            · exact (D.frame.path 2).eq_right_of_mem_Y hz h
        · simp only [spokes, roots, Function.update_of_ne hi]
          refine ⟨(D.frame.path i).1, subset_antisymm
            (fun _ h => (D.frame.path i).eq_left_of_mem_X h.1 (hOrd h.2))
            (singleton_subset_iff.mpr ⟨(D.frame.path i).1.left_mem, Or.inl ?_⟩), (D.frame.path i).2.2⟩
          fin_cases i
          · exact D.frame.root_zero.symm ▸ (D.leap.bump 0).1.2.2.1
          · exact D.frame.root_one.symm ▸ (D.leap.bump 0).1.2.2.2
          · exact (hi rfl).elim
      disjoint := hspokes
      root_zero := by
        change Function.update D.frame.root 2 r 0 = M.left 0
        rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]
        exact D.frame.root_zero.trans (hM 0).2.1.symm
      root_one := by
        change Function.update D.frame.root 2 r 1 = M.right 0
        rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        exact D.frame.root_one.trans (hM 0).2.2.symm
      root_two := Or.inl (by simpa only [roots, Function.update_self] using hMid)
      cycle_contact := fun _ h => D.frame.cycle_contact ⟨h.1, hOrd h.2⟩ }
  have keepRay {P : Graph V E} {c x : V} (h : D.frame.Ray P c x) : F.Ray P c x := by
    have hx : x ∈ M.ordinaryFrame :=
      Or.inr (mem_iUnion.mpr ⟨⟨1, by decide⟩, hP₁.symm ▸ h.outside⟩)
    have hKd : Disjoint V(P) V(K) := disjoint_left.mpr fun z hz hk => by
      have he := h.path.eq_right_of_mem_Y hz (hKOrd hk)
      have hnot : x ∉ V(D.leap.path 2) :=
        disjoint_left.mp (D.leap.disjoint (by decide : (1 : Fin 5) ≠ 2)) h.outside
      exact (hK₂ hk).elim (fun hp => hnot (he ▸ hp)) (fun hr =>
        (D.leap.middle_boundary_not_mem_extremes (by decide : (0 : Fin 5) < 1) (by decide)
          hroot).2.2.1 ((he.symm.trans hr) ▸ h.outside))
    refine ⟨⟨h.path.1, h.path.2.1, subset_antisymm
      (fun _ hw => h.path.eq_right_of_mem_Y hw.1 (hOrd hw.2))
      (singleton_subset_iff.mpr ⟨h.path.1.right_mem, hx⟩)⟩, ?_, hP₁.symm ▸ h.outside⟩
    intro i
    rcases eq_or_ne i 2 with rfl | hi
    · change Disjoint V(P) V(Function.update D.frame.spoke 2 U 2)
      rw [Function.update_self, vertexSet_subgraphUnion]
      exact hKd.union_right (h.disjoint 2)
    · change Disjoint V(P) V(Function.update D.frame.spoke 2 U i)
      rw [Function.update_of_ne hi]
      exact h.disjoint i
  let R : F.RayPair :=
    { D.rays with
      left_ray := keepRay D.rays.left_ray
      right_ray := keepRay D.rays.right_ray
      left_path := by simpa only [hP₁, hleft₁] using D.rays.left_path
      right_path := by simpa only [hP₁, hright₁] using D.rays.right_path
      middle_path := hP₁.symm ▸ D.rays.middle_path }
  have hA : M.augmentationSources ⊆ D.leap.augmentationSources := by
    unfold Leap.augmentationSources
    rw [hP₁, hleft₁, hright₁]
    exact union_subset_union (sdiff_subset_sdiff_left hOrd) Subset.rfl
  choose W hsW hW using D.walks
  have hKright := hK.right_mem
  obtain ⟨hKle, A, hA', hAV, _⟩ := hK
  let U₁ : GraphWalk U r (D.frame.root 2) :=
    A.mono (le_subgraphUnion_left hKle (D.frame.path 2).1.le)
  let U₂ : GraphWalk U (D.frame.root 2) (D.frame.tip 2) :=
    (W 2).mono (le_subgraphUnion_right hKle (D.frame.path 2).1.le)
  have hU₁V : V(K) = {z | z ∈ U₁.support} := by
    rw [GraphWalk.support_mono]
    exact hAV
  have hU₂V : V(D.frame.spoke 2) = {z | z ∈ U₂.support} := by
    have he : U₂.support = List.ofFn (D.linkage.vertex 2) :=
      (GraphWalk.support_mono _ (W 2)).trans (hW 2)
    rw [he]
    exact (D.vertices 2).symm.trans (Set.ext fun _ => List.mem_ofFn.symm)
  have hshape : (U₁.append U₂).support = U₁.support.dropLast ++ U₂.support := by
    rw [GraphWalk.support_append]
    have e := List.dropLast_concat_getLast U₁.support_ne_nil
    rw [OrderedLinkage.last_support] at e
    calc
      U₁.support ++ U₂.support.tail = (U₁.support.dropLast ++ [D.frame.root 2]) ++ U₂.support.tail :=
        congrArg (· ++ U₂.support.tail) e.symm
      _ = _ := by
        rw [List.append_assoc]
        exact congrArg (U₁.support.dropLast ++ ·) U₂.support_eq_cons.symm
  have hXnodup : U₁.support.Nodup := by rw [GraphWalk.support_mono]; exact hA'
  have hYnodup : U₂.support.Nodup := by
    have he : U₂.support = (W 2).support := GraphWalk.support_mono _ (W 2)
    rw [he]
    exact hsW 2
  have hSimple : (U₁.append U₂).IsSimple := by
    change (U₁.append U₂).support.Nodup
    rw [GraphWalk.support_append]
    refine List.nodup_append.mpr ⟨hXnodup, hYnodup.tail, ?_⟩
    rintro z hz w hw hzw
    subst w
    have hwroot : z ∈ ({D.frame.root 2} : Set V) := hKold ▸
      (show z ∈ V(K) ∩ V(D.frame.spoke 2) from
        ⟨hU₁V.symm ▸ hz, hU₂V.symm ▸ List.mem_of_mem_tail hw⟩)
    apply (List.nodup_cons.mp (U₂.support_eq_cons ▸ hYnodup)).1
    exact hwroot ▸ hw
  have hUwalkV : V(U) = {z | z ∈ (U₁.append U₂).support} := by
    ext z
    rw [vertexSet_subgraphUnion, GraphWalk.support_append, mem_ofPred_eq, List.mem_append, mem_union]
    constructor
    · rintro (hz | hz)
      · rw [hU₁V] at hz
        exact Or.inl hz
      rw [hU₂V] at hz
      have hmem : z ∈ U₂.support := hz
      rw [U₂.support_eq_cons] at hmem
      exact (List.mem_cons.mp hmem).elim
        (fun e => Or.inl (e.symm ▸ U₁.end_mem_support)) Or.inr
    · exact Or.imp (fun h => hU₁V.symm ▸ h) (fun h => hU₂V.symm ▸ List.mem_of_mem_tail h)
  have hWalk (i : Fin 5) : ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      T.IsSimple ∧ V(R.paths i) = {z | z ∈ T.support} ∧
      ∃ pre : List V, T.support = pre ++ List.ofFn (D.linkage.vertex i) := by
    have keep (i : Fin 5) (hp : R.paths i = D.rays.paths i)
        (hr : R.roots i = D.rays.roots i) (ht : R.tips i = D.rays.tips i) :
        ∃ T : GraphWalk (R.paths i) (R.roots i) (R.tips i),
          T.IsSimple ∧ V(R.paths i) = {z | z ∈ T.support} ∧
          ∃ pre : List V, T.support = pre ++ List.ofFn (D.linkage.vertex i) := by
      rw [hp, hr, ht]
      exact ⟨W i, hsW i, by rw [← D.vertices i, hW i]; exact Set.ext fun _ => List.mem_ofFn.symm,
        [], hW i⟩
    fin_cases i
    · apply keep 0 ?_ ?_ rfl
      · change Function.update D.frame.spoke 2 U 0 = D.frame.spoke 0
        exact Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2) _ _
      · change Function.update D.frame.root 2 r 0 = D.frame.root 0
        exact Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2) _ _
    · apply keep 1 ?_ ?_ rfl
      · change Function.update D.frame.spoke 2 U 1 = D.frame.spoke 1
        exact Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2) _ _
      · change Function.update D.frame.root 2 r 1 = D.frame.root 1
        exact Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2) _ _
    · have hp : R.paths 2 = U := by change Function.update D.frame.spoke 2 U 2 = U; simp
      have hr : R.roots 2 = r := by change Function.update D.frame.root 2 r 2 = r; simp
      have ht : R.tips 2 = D.frame.tip 2 := rfl
      change ∃ T : GraphWalk (R.paths 2) (R.roots 2) (R.tips 2),
        T.IsSimple ∧ V(R.paths 2) = {z | z ∈ T.support} ∧
        ∃ pre : List V, T.support = pre ++ List.ofFn (D.linkage.vertex 2)
      rw [hp, hr, ht]
      refine ⟨U₁.append U₂, hSimple, hUwalkV, U₁.support.dropLast, ?_⟩
      rw [hshape]
      exact congrArg (U₁.support.dropLast ++ ·) ((GraphWalk.support_mono _ (W 2)).trans (hW 2))
    · exact keep 3 rfl hleft₁ rfl
    · exact keep 4 rfl hright₁ rfl
  choose W' hsW' hWV' horder using hWalk
  obtain ⟨Λ, hΛ, hWOrder, hI⟩ := OrderedLinkage.of_disjoint_walks W'
    (R.fromTo (by decide)) hsW' hWV' (R.disjoint (by decide))
  have new_paths {i : Fin 5} {z : V} (hz : z ∈ V(R.paths i)) :
      z ∈ V(D.rays.paths i) ∨ z ∈ V(K) := by
    fin_cases i
    · change z ∈ V(Function.update D.frame.spoke 2 U 0) at hz
      rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)] at hz
      exact Or.inl hz
    · exact Or.inl (by
        change z ∈ V(Function.update D.frame.spoke 2 U 1) at hz
        rwa [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] at hz)
    · change z ∈ V(Function.update D.frame.spoke 2 U 2) at hz
      rw [Function.update_self, vertexSet_subgraphUnion] at hz
      exact hz.symm
    · exact Or.inl hz
    · exact Or.inl hz
  have hframe : Λ.frame ⊆ D.linkage.frame :=
    fun z h => by
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (hA h))
      · exact Or.inl (Or.inr h)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        rcases new_paths (hΛ i ▸ hi) with h | h
        · exact Or.inr (mem_iUnion.mpr ⟨i, (D.vertices i).symm ▸ h⟩)
        · exact D.rays.covers_circuit_frame D.vertices (Or.inl (Or.inl (hKOrd h)))
  have side (i : Fin 3) : Disjoint V(D.frame.spoke i) V(P) := by
    refine disjoint_left.mpr fun z hz hp => ?_
    have h₂ := hsub.vertexSet_mono hp
    have he := (D.frame.path i).eq_left_of_mem_X hz (Or.inr (mem_iUnion.mpr ⟨⟨2, by decide⟩, h₂⟩))
    fin_cases i
    · exact disjoint_left.mp (D.leap.disjoint (by decide : (0 : Fin 5) ≠ 2))
        (D.leap.bump 0).1.1.left_mem
        (show D.leap.left 0 ∈ V(D.leap.path 2) from (he.trans D.frame.root_zero) ▸ h₂)
    · exact disjoint_left.mp (D.leap.disjoint (by decide : (0 : Fin 5) ≠ 2))
        (D.leap.bump 0).1.1.right_mem
        (show D.leap.right 0 ∈ V(D.leap.path 2) from (he.trans D.frame.root_one) ▸ h₂)
    · exact disjoint_left.mp hPK hp (he.symm ▸ hKright)
  have hSection : Disjoint V(D.leap.path 1) V(P) :=
    (D.leap.disjoint (by decide : (1 : Fin 5) ≠ 2)).mono_right hsub.vertexSet_mono
  have hΛ₂ (i : Fin 5) : Disjoint (range (Λ.vertex i)) V(P) := by
    refine disjoint_left.mpr fun z hz hp => ?_
    apply (new_paths (hΛ i ▸ hz)).elim ?_ (disjoint_left.mp hPK hp)
    fin_cases i
    · exact fun h => disjoint_left.mp (side 0) h hp
    · exact fun h => disjoint_left.mp (side 1) h hp
    · exact fun h => disjoint_left.mp (side 2) h hp
    · exact fun h => disjoint_left.mp hSection (D.rays.left_path.le.vertexSet_mono h) hp
    · exact fun h => disjoint_left.mp hSection (D.rays.right_path.le.vertexSet_mono h) hp
  have hTarget₂ : Disjoint D.rays.targets V(P) := by
    refine disjoint_left.mpr fun z hz hp => ?_
    have ho : z ∈ D.leap.ordinaryFrame := Or.inr (mem_iUnion.mpr ⟨⟨2, by decide⟩, hsub.vertexSet_mono hp⟩)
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
  have hframe₂ : V(P) ∩ Λ.frame ⊆ {x} := by
    rintro z ⟨hz, (h | h) | h⟩
    · have hfoot := hOrd₂ ⟨hsub.vertexSet_mono hz, hA₂ h⟩
      exact hP.clean ⟨hz, hfoot.elim (fun e => e.symm ▸ (D.leap.bump 2).1.2.2.1)
        (fun e => e.symm ▸ (D.leap.bump 2).1.2.2.2)⟩
    · exact (disjoint_left.mp hTarget₂ h hz).elim
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact (disjoint_left.mp (hΛ₂ i) hi hz).elim
  have hx₂ := hsub.vertexSet_mono hP.path.right_mem
  have hxf (i : Fin 5) (p : Fin (Λ.length i + 1)) : Λ.vertex i p ≠ x :=
    fun e => disjoint_left.mp (hΛ₂ i) (show x ∈ range (Λ.vertex i) from ⟨p, e⟩) hP.path.right_mem
  have hyf (i : Fin 5) (p : Fin (Λ.length i + 1)) : Λ.vertex i p ≠ D.finish := by
    intro e
    have hR := (R.fromTo (by decide) i).eq_right_of_mem_Y
      (hΛ i ▸ (show D.finish ∈ range (Λ.vertex i) from ⟨p, e⟩)) D.finish_target
    have ht : R.tips i = D.rays.tips i := by fin_cases i <;> rfl
    exact D.finish_unused i (Fin.last _) ((D.ordered_ends (by decide) i).2.trans (hR.trans ht).symm)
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
      · exact hzx (hframe₂ ⟨h, hzF⟩)
      · have hn : z ≠ D.start := by
          intro e
          exact hzx (hframe₂ ⟨e.symm ▸ hP.path.left_mem, hzF⟩)
        exact hQi z h hn hzb (hframe hzF)
    have hnew := hold.transfer_after_prefixing (T := Λ)
      (fun i => (horder i).imp (fun _ e => (hWOrder i).trans e)) hframe hfirst
    have hW (i : Fin 5) : ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
        W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i) := by
      exact ⟨W' i, hsW' i, (hWOrder i).symm⟩
    refine ⟨⟨M, F, R, Λ, D.large, hΛ, hW, hI, x, D.finish, hxA,
      D.finish_target, hxf, hyf, (x, b) :: l, hnew⟩, ?_, ?_, hP.foot, ?_, hP₂, ?_⟩
    · rfl
    · change Function.update D.frame.root 2 r 2 = r
      simp
    · rw [hP₂]
      exact disjoint_left.mp (D.leap.disjoint (by decide : (2 : Fin 5) ≠ 3)) hx₂
    · change Function.update D.frame.root 2 r 2 ∈ M.middleBoundary 1 (Fin.last 3)
      simpa only [Function.update_self] using hMid

/-- If the third root is already a boundary point off the omitted bump,
only the unused source has to be extended to a foot. -/
theorem omit_second_bump (D : Augmentation S 4)
    (hroot : D.frame.root 2 ∈ D.leap.middleBoundary 1 (Fin.last 4))
    (hrootAvoid : D.frame.root 2 ∉ V(D.leap.path 2))
    (hstart : D.start ∈ V(D.leap.path 2)) :
    ∃ T : Augmentation S 3, T.bridges.length = D.bridges.length ∧
      T.frame.root 2 = D.frame.root 2 ∧ T.start ∈ S.Ω.bar ∧
      T.start ∉ V(T.leap.path 2) ∧ T.leap.path 2 = D.leap.path 3 ∧
      T.frame.root 2 ∈ T.leap.middleBoundary 1 (Fin.last 3) := by
  obtain ⟨P, x, hP, hsub, _⟩ := D.leap.exists_jump_stub hstart
  let W : GraphWalk S.G (D.frame.root 2) (D.frame.root 2) :=
    .nil ((D.frame.path 2).1.le.vertexSet_mono (D.frame.path 2).1.left_mem)
  have hV : V(walkSubgraph W) = {D.frame.root 2} := by
    rw [vertexSet_walkSubgraph]
    exact Set.ext (by simp [W])
  refine D.omit_second_bump_using_stubs hP hsub hroot
    (isGraphPathWithEnds_walkSubgraph (W := W) (List.nodup_singleton _)) ?_ ?_ ?_ ?_
  · rw [hV, singleton_subset_iff]
    exact (D.frame.path 2).left_mem_X
  · rw [hV]
    exact subset_union_right
  · rw [hV]
    exact inter_subset_left
  · rw [hV, disjoint_singleton_right]
    exact fun h => hrootAvoid (hsub.vertexSet_mono h)

/-- A source on the second bump of a four-bump augmentation can be
transferred to a three-bump leap without increasing the chain length.
If the third root is on the same bump, extend its spoke and the first
forward path to opposite feet along disjoint sections. -/
theorem omit_second_bump_of_source_on_second (D : Augmentation S 4)
    (hno : ¬ HasSocietyObstruction S) (hstart : D.start ∈ V(D.leap.path 2)) :
    ∃ T : Augmentation S 3, T.bridges.length = D.bridges.length ∧
      T.start ∉ V(T.leap.path 2) ∧ T.frame.root 2 ∉ V(T.leap.path 2) ∧
      T.frame.root 2 ∈ T.leap.middleBoundary 1 (Fin.last 3) := by
  have havoid₃ := D.frame.third_root_avoids_later_bumps (by decide) hno
    (by decide : (1 : Fin 5) < 2) (by decide : (2 : Fin 5) < 3) D.rays.left_ray
  by_cases hr : D.frame.root 2 ∈ V(D.leap.path 2)
  · have hneq : D.start ≠ D.frame.root 2 :=
      fun h => D.start_unused 2 0 ((D.ordered_ends (by decide) 2).1.trans h.symm)
    obtain ⟨X, Y, _, a, b, hab, hX, hY, _, hXY, _, _⟩ :=
      path_sections_at_distinct_vertices (D.leap.bump 2).1.1 hstart hr hneq
    have clock : S.Ω.IsClockwiseSeq [D.leap.left 1, D.leap.left 2, D.leap.left (Fin.last 4),
        D.leap.right (Fin.last 4), D.leap.right 2, D.leap.right 1] :=
      clockwise_map_of_increasing D.leap.clockwise
        (I := [1, 2, 4, 6, 8, 9]) (by decide)
    have hleft : D.leap.left 2 ∈ D.leap.middleBoundary 1 (Fin.last 4) :=
      Or.inl (S.Ω.mem_interval_of_lt clock (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
    have hright : D.leap.right 2 ∈ D.leap.middleBoundary 1 (Fin.last 4) :=
      Or.inr (S.Ω.mem_interval_of_lt clock (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp))
    have route {P K : Graph V E} {x r : V}
        (hP : IsGraphPathWithEnds (D.leap.path 2) P x D.start)
        (hK : IsGraphPathWithEnds (D.leap.path 2) K r (D.frame.root 2))
        (hd : Disjoint V(P) V(K))
        (hf : (x = D.leap.left 2 ∧ r = D.leap.right 2) ∨
          (x = D.leap.right 2 ∧ r = D.leap.left 2)) :
        ∃ T : Augmentation S 3, T.bridges.length = D.bridges.length ∧
          T.start ∉ V(T.leap.path 2) ∧ T.frame.root 2 ∉ V(T.leap.path 2) ∧
          T.frame.root 2 ∈ T.leap.middleBoundary 1 (Fin.last 3) := by
      have hfeet : ({x, r} : Set V) = {D.leap.left 2, D.leap.right 2} := by
        rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact pair_comm _ _
      have hx : x ∈ S.Ω.bar := hf.elim
        (fun e => e.1.symm ▸ (D.leap.bump 2).1.2.2.1) (fun e => e.1.symm ▸ (D.leap.bump 2).1.2.2.2)
      have hz : r ∈ D.leap.middleBoundary 1 (Fin.last 4) :=
        hf.elim (fun e => e.2.symm ▸ hright) (fun e => e.2.symm ▸ hleft)
      have stub : D.leap.JumpStub P D.start x := by
        refine ⟨hP.symm.mono (D.leap.bump 2).1.1.le, hx, ?_, ?_⟩
        · intro z hz
          have he : z ∈ ({x, r} : Set V) := hfeet.symm ▸ (D.leap.bump 2).2 ⟨hP.le.vertexSet_mono hz.1, hz.2⟩
          exact he.resolve_right (fun e => disjoint_left.mp hd hz.1 (e.symm ▸ hK.left_mem))
        · intro j hj
          by_cases e : j = 2
          · exact e.symm ▸ hP.le.vertexSet_mono hP.left_mem
          · exact (hj ((D.leap.disjoint (Ne.symm e)).mono_left hP.le.vertexSet_mono)).elim
      have hb : V(K) ∩ S.Ω.bar ⊆ {r} := by
        intro z hz
        have he : z ∈ ({x, r} : Set V) := hfeet.symm ▸ (D.leap.bump 2).2 ⟨hK.le.vertexSet_mono hz.1, hz.2⟩
        exact he.resolve_left (fun e => disjoint_left.mp hd (e.symm ▸ hP.left_mem) hz.1)
      obtain ⟨T, hl, hroot, _, hstart, hPath, hm⟩ := D.omit_second_bump_using_stubs
        stub hP.le hz (hK.mono (D.leap.bump 2).1.1.le)
        (fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨2, by decide⟩, hK.le.vertexSet_mono h⟩))
        (fun _ h => Or.inl (hK.le.vertexSet_mono h)) hb hd
      refine ⟨T, hl, hstart, ?_, hm⟩
      rw [hroot, hPath]
      exact disjoint_left.mp (D.leap.disjoint (by decide : (2 : Fin 5) ≠ 3))
        (hK.le.vertexSet_mono hK.left_mem)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact route hX.symm hY.symm hXY (Or.inl ⟨rfl, rfl⟩)
    · exact route hX.symm hY.symm hXY (Or.inr ⟨rfl, rfl⟩)
  · have hroot : D.frame.root 2 ∈ D.leap.middleBoundary 1 (Fin.last 4) := by
      rcases D.frame.root_two with h | ⟨i, h₁, h₄, h⟩
      · exact h
      · have hi : i = 2 ∨ i = 3 := by
          fin_cases i <;> first
            | exact ((by decide : ¬ _ < _) h₁).elim
            | exact ((by decide : ¬ _ < _) h₄).elim
            | exact Or.inl rfl
            | exact Or.inr rfl
        rcases hi with rfl | rfl
        · exact (hr h).elim
        · exact (havoid₃ h).elim
    obtain ⟨T, hl, hR, _, hstart, hP, hm⟩ := D.omit_second_bump hroot hr hstart
    exact ⟨T, hl, hstart, by rwa [hR, hP], hm⟩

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
  obtain ⟨T, hlen, ht, hs, ha, _, _⟩ := U.omit_second_bump hmid hnew hold
  exact ⟨T, hlen ▸ hshort, ht.trans hroot, hs, ha⟩

/-- Width-four augmentations may be replaced by width-three augmentations
whose source and third root both miss the second bump. The third root of
a width-three augmentation is required to lie on the boundary. -/
def Admissible (D : Augmentation S k) : Prop :=
  (k = 3 ∨ k = 4) ∧ (k = 3 → D.start ∉ V(D.leap.path 2) ∧
    D.frame.root 2 ∉ V(D.leap.path 2) ∧ D.frame.root 2 ∈ D.leap.middleBoundary 1 (Fin.last k))

private theorem middle_boundary_of_contact_off_second {L : Leap S 3} {x : V}
    (h : L.MiddleContact 1 (Fin.last 3) x) (ha : x ∉ V(L.path 2)) :
    x ∈ L.middleBoundary 1 (Fin.last 3) := by
  rcases h with h | ⟨i, hi, hil, hw⟩
  · exact h
  · have he : i = 2 := by
      fin_cases i <;> first | rfl | exact ((by decide : ¬ _ < _) hi).elim |
        exact ((by decide : ¬ _ < _) hil).elim
    exact (ha (he ▸ hw)).elim

private theorem admissible_of_retaining_feet_and_middle_root (D : Augmentation S k)
    (hD : D.Admissible) (T : Augmentation S k)
    (hfeet : T.leap.feet = D.leap.feet) (hpath : T.leap.path 2 = D.leap.path 2)
    (hroot : T.frame.root 2 = D.frame.root 2) (hstart : T.start = D.start) :
    T.Admissible := by
  refine ⟨hD.1, fun hk => ?_⟩
  obtain ⟨hx, hr, hmid⟩ := hD.2 hk
  refine ⟨by rwa [hstart, hpath], by rwa [hroot, hpath], ?_⟩
  simpa only [Leap.middleBoundary, Leap.left, Leap.right, hfeet, hroot] using hmid

/-- Claims (1)–(4) and the final contradiction apply in the same
admissible minimum. In particular its source cannot lie on the
innermost bump. -/
theorem terminal_and_spoke_restrictions_at_minimum (D : Augmentation S k)
    (hD : D.Admissible) (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hs : S.G.Simple) (hno : ¬ HasSocietyObstruction S)
    (hmin : ∀ (j : ℕ) (T : Augmentation S j), T.Admissible → D.bridges.length ≤ T.bridges.length) :
    D.finish ∈ V(D.leap.path 1) ∧ D.start ∉ V(D.leap.path (Fin.last k)) ∧
      (∀ p ∈ D.bridges, ∀ i j : Fin 3, p.1 ∈ V(D.frame.spoke i) → p.2 ∉ V(D.frame.spoke j)) ∧
      (∀ p ∈ D.bridges, ∀ i j : Fin 5, 3 ≤ i.val → 3 ≤ j.val →
        p.1 ∈ V(D.rays.paths i) → p.2 ∉ V(D.rays.paths j)) := by
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  have minFixed (T : Augmentation S k) (hf : T.leap.feet = D.leap.feet)
      (hp : ∀ i, i ≠ 1 → T.leap.path i = D.leap.path i)
      (hr : T.frame.root 2 = D.frame.root 2) (hx : T.start = D.start) :
      D.bridges.length ≤ T.bridges.length := by
    have h₂ : (2 : Fin (k + 1)) ≠ 1 := by
      intro e
      have u := congrArg Fin.val e
      change 2 % (k + 1) = 1 % (k + 1) at u
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at u
      omega
    exact hmin k T (D.admissible_of_retaining_feet_and_middle_root hD T hf (hp 2 h₂) hr hx)
  have hy := D.finish_on_first_bump_at_minimum hk hs hno (fun h => ⟨(hD.2 h).1, (hD.2 h).2.1⟩)
    (fun T hL hr hx => minFixed T (congrArg Leap.feet hL) (fun j _ => congrArg (fun L => L.path j) hL) hr hx)
  have circuit {p : V × V} (hp : p ∈ D.bridges) (i j : Fin 3)
      (hi : p.1 ∈ V(D.frame.spoke i)) : p.2 ∉ V(D.frame.spoke j) :=
    D.no_circuit_spoke_bridge_at_minimum hk hs A hzero minFixed hp i j hi
  refine ⟨hy, fun hx => D.rays.no_chain_of_extreme_terminals hk hno D.vertices D.chain hx hy
    (fun p hp i j => circuit hp i j), fun p hp i j => circuit hp i j, ?_⟩
  intro p hp i j hi hj hpi hpj
  have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
      D.bridges.length ≤ l.length :=
    minFixed { D with bridges := l, chain := hl } rfl (fun _ _ => rfl) rfl rfl
  obtain ⟨p', hp'⟩ := (D.vertices i).symm ▸ hpi
  obtain ⟨q', hq'⟩ := (D.vertices j).symm ▸ hpj
  have hpair : (D.linkage.vertex i p', D.linkage.vertex j q') = p := Prod.ext hp' hq'
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨T, hTf, hTp, hTr, hTx, hlt⟩ := D.shorter_of_same_spoke hk A hzero localMin (hpair.symm ▸ hp)
    exact (not_lt_of_ge (minFixed T hTf hTp hTr hTx)) hlt
  have side (i : Fin 5) (hi : 3 ≤ i.val) : i = 3 ∨ i = 4 := by
    have hb := i.isLt
    exact (show i.val = 3 ∨ i.val = 4 by omega).imp Fin.ext Fin.ext
  rcases side i hi with rfl | rfl <;> rcases side j hj with rfl | rfl
  · exact hij rfl
  · exact D.no_outer_sections_bridge_at_minimum hk A hzero minFixed hp (Or.inl hpair.symm)
  · exact D.no_outer_sections_bridge_at_minimum hk A hzero minFixed hp (Or.inr hpair.symm)
  · exact hij rfl

private theorem first_arrival (D : Augmentation S k)
    (hy : D.finish ∈ V(D.leap.path 1)) {b : V} {l : List (V × V)}
    (he : D.bridges = (D.start, b) :: l) :
    b ∈ V(D.leap.path 1) ∪ V(D.frame.spoke 0) ∪ V(D.frame.spoke 1) ∪ V(D.frame.spoke 2) := by
  have hl := he ▸ D.chain
  cases l with
  | nil =>
    have h : b = D.finish := by simpa using hl.last
    exact Or.inl (Or.inl (Or.inl (h.symm ▸ hy)))
  | cons t l =>
    obtain ⟨i, p, q, _, hq, _⟩ := (List.isChain_cons_cons.mp hl.backwards).1
    change b = D.linkage.vertex i q at hq
    have hb : b ∈ V(D.rays.paths i) := hq.symm ▸ (D.vertices i ▸ mem_range_self q)
    fin_cases i
    · exact Or.inl (Or.inl (Or.inr hb))
    · exact Or.inl (Or.inr hb)
    · exact Or.inr hb
    · exact Or.inl (Or.inl (Or.inl (D.rays.left_path.le.vertexSet_mono hb)))
    · exact Or.inl (Or.inl (Or.inl (D.rays.right_path.le.vertexSet_mono hb)))

/-- A minimum chain from a middle contact reaches the outermost bump
on its first bridge. In width three a middle source and the third root
avoid the second bump, so the source slide stays admissible. -/
theorem middle_source_first_arrival_at_minimum (D : Augmentation S k)
    (hD : D.Admissible) (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S)
    (hmin : ∀ (j : ℕ) (T : Augmentation S j), T.Admissible → D.bridges.length ≤ T.bridges.length)
    (hy : D.finish ∈ V(D.leap.path 1))
    (hm : D.leap.MiddleContact 1 (Fin.last k) D.start)
    {b : V} {l : List (V × V)} (he : D.bridges = (D.start, b) :: l) :
    b ∈ V(D.leap.path 1) := by
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  have hchain := he ▸ D.chain
  obtain ⟨Q, hQ, hQi⟩ := hchain.paths (D.start, b) List.mem_cons_self
  have hclean : Disjoint (V(Q) \ {D.start, b})
      (D.leap.ordinaryFrame ∪ V(D.frame.cycle) ∪ ⋃ i, V(D.frame.spoke i)) :=
    disjoint_left.mpr fun z hz hf => hQi z hz.1 (fun e => hz.2 (Or.inl e))
      (fun e => hz.2 (Or.inr e)) (D.rays.covers_circuit_frame D.vertices hf)
  have hroot : D.start ≠ D.frame.root 2 :=
    fun e => D.start_unused 2 0 ((D.ordered_ends hk 2).1.trans e.symm)
  have hreserve : 4 ≤ k ∨ ∃ j, 1 < j ∧ j < Fin.last k ∧
      D.start ∉ V(D.leap.path j) ∧ D.frame.root 2 ∉ V(D.leap.path j) := by
    rcases hD.1 with h | h
    · subst k
      exact Or.inr ⟨2, by decide, by decide, (hD.2 rfl).1, (hD.2 rfl).2.1⟩
    · exact Or.inl (h.symm ▸ le_rfl)
  have noCrossing (hb : b ∈ V(D.frame.spoke 0) ∨ b ∈ V(D.frame.spoke 1)) : False :=
    A.no_middle_bridge_to_crossing_spoke hk hno hzero hQ hm (D.start_in_frame_off_first_bump hk).1
      D.start_off_spokes hroot hclean hb hreserve
  rcases D.first_arrival hy he with ((h | h) | h) | h
  · exact h
  · exact (noCrossing (Or.inl h)).elim
  · exact (noCrossing (Or.inr h)).elim
  rcases l with _ | ⟨⟨c, d⟩, l⟩
  · have e : b = D.finish := by simpa using hchain.last
    exact (disjoint_left.mp (D.frame.spoke_disjoint_outside hk 2) h (e.symm ▸ hy)).elim
  obtain ⟨i, p, q, hpq, hbq, hcp⟩ := (List.isChain_cons_cons.mp hchain.backwards).1
  change b = D.linkage.vertex i q at hbq
  change c = D.linkage.vertex i p at hcp
  have hbRange : b ∈ range (D.linkage.vertex 2) := (D.vertices 2).symm ▸ h
  obtain ⟨q', hq'⟩ := hbRange
  have hi : i = 2 := congrArg Sigma.fst
    (D.injective (a₁ := ⟨i, q⟩) (a₂ := ⟨2, q'⟩) (hbq.symm.trans hq'.symm))
  subst i
  have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) : D.bridges.length ≤ l.length :=
    hmin k { D with bridges := l, chain := hl } hD
  have he' : D.bridges = (D.start, D.linkage.vertex 2 q) :: (D.linkage.vertex 2 p, d) :: l := by
    rw [he, hbq, hcp]
  obtain ⟨T, hL, hR, hx, hshort⟩ := D.shorter_from_middle_spoke hk (D.start_off_targets hk)
    hm localMin hpq he'
  exfalso
  apply (not_lt_of_ge (hmin k T ?_)) hshort
  refine ⟨hD.1, fun hk => ?_⟩
  subst k
  obtain ⟨ha, hr, _⟩ := hD.2 rfl
  have hbdy := middle_boundary_of_contact_off_second hm ha
  exact ⟨by rwa [hx,hL], by rwa [hR,hL], by rwa [hR,hL]⟩

/-- The inner boundary gap cannot contain the source of an admissible
minimum. The vacated crossing foot is a boundary source off the retained
second bump, and the third root is unchanged. -/
theorem no_inner_gap_source_at_minimum (D : Augmentation S k)
    (hD : D.Admissible) (A : D.frame.Arcs) (hno : ¬ HasSocietyObstruction S)
    (hmin : ∀ (j : ℕ) (T : Augmentation S j), T.Admissible → D.bridges.length ≤ T.bridges.length)
    (hy : D.finish ∈ V(D.leap.path 1))
    (hx : D.start ∈ S.Ω.interval (D.leap.left (Fin.last k)) (D.leap.right (Fin.last k))) : False := by
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  cases k with
  | zero => omega
  | succ k =>
    cases he : D.bridges with
    | nil => simpa [he] using D.chain.first
    | cons p l =>
      obtain ⟨a, b⟩ := p
      have h : a = D.start := by simpa [he] using D.chain.first
      subst a
      have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
          D.bridges.length ≤ l.length := hmin _ { D with bridges := l, chain := hl } hD
      choose W _ hW using D.ordered_host_walks hk
      obtain ⟨M, F, R, Λ, c, m, Q, hshort, hC, hR, hpaths, hsrc, ht, hΛ, hchain, hxf, hyf,
        hQ, _, hQavoid, hw⟩ := D.rays.shorter_chain_of_source_in_inner_gap A hk hno D.vertices
          W hW D.walks D.injective D.start_source (D.start_off_targets hk) D.finish_target hy hx
          D.start_unused D.finish_unused (he ▸ D.chain)
          (fun _ _ _ _ _ e => D.no_shortcuts localMin (he.trans e))
      let T : Augmentation S (k + 1) := ⟨M, F, R, Λ, hC.symm ▸ D.large, hΛ, hw,
        ordered_injective R hk Λ hΛ hw, D.frame.root 1, D.finish, hsrc, ht, hxf, hyf, _, hchain⟩
      apply (not_lt_of_ge (hmin _ T ?_)) (he.symm ▸ hshort)
      refine ⟨hD.1, fun hthree => ?_⟩
      have hk₂ : k = 2 := by omega
      subst k
      have hroot : F.root 2 ∉ V(M.path 2) := by
        rw [hR, hpaths 2 (by decide)]
        exact (hD.2 rfl).2.1
      exact ⟨disjoint_left.mp (hQavoid 2 (by decide)) hQ.left_mem,
        hroot, middle_boundary_of_contact_off_second F.root_two hroot⟩

/-- Once the first bridge from the middle region is known to land on
the first bump, avoidance of the second bump puts the source in one of
the two adjacent boundary gaps. Any deeper contact gives a jump. -/
theorem middle_source_in_adjacent_gap_at_minimum (D : Augmentation S k)
    (hD : D.Admissible) (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S)
    (hmin : ∀ (j : ℕ) (T : Augmentation S j), T.Admissible → D.bridges.length ≤ T.bridges.length)
    (hy : D.finish ∈ V(D.leap.path 1))
    (hm : D.leap.MiddleContact 1 (Fin.last k) D.start)
    (havoid : D.start ∉ V(D.leap.path 2)) :
    D.start ∈ S.Ω.interval (D.leap.left 1) (D.leap.left 2) ∨
      D.start ∈ S.Ω.interval (D.leap.right 2) (D.leap.right 1) := by
  let L := D.leap
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  have h₁ : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂ : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₀₁ : (0 : Fin (k + 1)) < 1 := by simp only [Fin.lt_def, Fin.val_zero, h₁]; decide
  have h₁₂ : (1 : Fin (k + 1)) < 2 := by simp only [Fin.lt_def, h₁, h₂]; decide
  have h₂k : (2 : Fin (k + 1)) < Fin.last k := by
    simp only [Fin.lt_def, h₂, Fin.val_last]; omega
  have h₀₂ := h₀₁.trans h₁₂
  have h₀k := h₀₂.trans h₂k
  cases he : D.bridges with
  | nil => simpa [he] using D.chain.first
  | cons p l =>
    obtain ⟨a, b⟩ := p
    have ha : a = D.start := by simpa [he] using D.chain.first
    subst a
    have hb := D.middle_source_first_arrival_at_minimum hD A hzero hno hmin hy hm he
    obtain ⟨Q, hQ, hQi⟩ := (he ▸ D.chain).paths (D.start, b) List.mem_cons_self
    have hspan : L.frame ⊆ D.linkage.frame := by
      apply Subset.trans ?_ (D.rays.covers_circuit_frame D.vertices)
      rintro z (h | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        rcases eq_or_ne i 0 with rfl | hn
        · rw [hzero, A.crossingBump_vertices] at hi
          rcases hi with (hi | hi) | hi
          · exact Or.inr (mem_iUnion.mpr ⟨0, hi⟩)
          · exact Or.inl (Or.inr (A.crossing_path.le.vertexSet_mono hi))
          · exact Or.inr (mem_iUnion.mpr ⟨1, hi⟩)
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)))
    have hQi' : Disjoint (V(Q) \ {b, D.start}) L.frame :=
      disjoint_left.mpr fun z hz hf => hQi z hz.1 (fun h => hz.2 (Or.inr h))
        (fun h => hz.2 (Or.inl h)) (hspan hf)
    rcases hm with hmiddle | ⟨i, hi, _, h⟩
    swap
    · have hi₂ : (2 : Fin (k + 1)) < i := by
        have hne : i.val ≠ 2 := fun e => havoid ((Fin.ext (e.trans h₂.symm) : i = 2) ▸ h)
        simp only [Fin.lt_def, h₁, h₂] at hi ⊢
        omega
      exact (hno (L.obstruction_of_bridge_skipping_bump h₀₁ h₁₂ hi₂ hb h hQ.symm hQi')).elim
    have order : S.Ω.IsClockwiseSeq [L.left 1, L.left 2, L.left (Fin.last k),
        L.right (Fin.last k), L.right 2, L.right 1] := by
      apply clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1, leapLeft 2, leapLeft (Fin.last k), leapRight (Fin.last k),
          leapRight 2, leapRight 1])
      apply List.isChain_iff_pairwise.mp
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
        Leap.left_val, Leap.right_val h₀₁.ne', Leap.right_val h₀₂.ne',
        Leap.right_val h₀k.ne', Fin.val_last, h₁, h₂]
      omega
    have noInside (h : D.start ∈ S.Ω.interval (L.left 2) (L.right 2)) : False := by
      obtain ⟨U, u, hU, hUB, hu⟩ := L.exists_jump_stub hb
      obtain ⟨W, hW, hWV⟩ := L.jump_stub_at_boundary h.1.1
      have hUout : u ∈ S.Ω.interval (L.right 2) (L.left 2) := by
        rcases hu with rfl | rfl
        · exact S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt order
            (i₁ := 0) (i₂ := 1) (i₃ := 4) (by decide) (by decide) (by simp))
        · exact S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt order
            (i₁ := 1) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp))
      have hWA : Disjoint V(W) V(L.path 0) :=
        hWV.symm ▸ disjoint_singleton_left.mpr
          (L.middle_boundary_not_mem_extremes h₀₁ (h₁₂.trans h₂k) hmiddle).2.1
      exact hno (L.obstruction_of_frame_bridge (by omega) h₀₂.ne' hQ.symm hQi' hU hW
        ((L.disjoint h₀₁.ne').mono_left hUB.vertexSet_mono) hWA
        ((L.disjoint h₁₂.ne).mono_left hUB.vertexSet_mono)
        (hWV.symm ▸ disjoint_singleton_left.mpr havoid)
        (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨h, hUout⟩)))
    rcases hmiddle with hu | hv
    · have hcut : L.left 2 ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) :=
        S.Ω.mem_interval_of_lt order (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by simp)
      change D.start ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) at hu
      rw [S.Ω.interval_eq_union_of_mem hcut] at hu
      rcases hu with (hu | e) | hu
      · exact Or.inl hu
      · exact (havoid (e.symm ▸ (L.bump 2).1.1.left_mem)).elim
      · apply (noInside ?_).elim
        have hcut' : L.left (Fin.last k) ∈ S.Ω.interval (L.left 2) (L.right 2) :=
          S.Ω.mem_interval_of_lt order (i₁ := 1) (i₂ := 2) (i₃ := 4) (by decide) (by decide) (by simp)
        rw [S.Ω.interval_eq_union_of_mem hcut']
        exact Or.inl (Or.inl hu)
    · have hcut : L.right 2 ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1) :=
        S.Ω.mem_interval_of_lt order (i₁ := 3) (i₂ := 4) (i₃ := 5)
        (by decide) (by decide) (by simp)
      change D.start ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1) at hv
      rw [S.Ω.interval_eq_union_of_mem hcut] at hv
      rcases hv with (hv | e) | hv
      · apply (noInside ?_).elim
        have hcut' : L.right (Fin.last k) ∈ S.Ω.interval (L.left 2) (L.right 2) :=
          S.Ω.mem_interval_of_lt order (i₁ := 1) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp)
        rw [S.Ω.interval_eq_union_of_mem hcut']
        exact Or.inr hv
      · exact (havoid (e.symm ▸ (L.bump 2).1.1.right_mem)).elim
      · exact Or.inr hv

/-- The outer-gap shortening keeps the minimum's admissibility
conditions, so a minimum cannot start there. -/
theorem no_outer_gap_source_at_minimum (D : Augmentation S k)
    (hD : D.Admissible) (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S)
    (hmin : ∀ (j : ℕ) (T : Augmentation S j), T.Admissible → D.bridges.length ≤ T.bridges.length)
    (hy : D.finish ∈ V(D.leap.path 1))
    (hx : D.start ∈ S.Ω.interval (D.leap.right 1) (D.leap.left 1)) : False := by
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  cases he : D.bridges with
  | nil => simpa [he] using D.chain.first
  | cons p l =>
    obtain ⟨a, b⟩ := p
    have h : a = D.start := by simpa [he] using D.chain.first
    subst a
    have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
        D.bridges.length ≤ l.length := hmin _ { D with bridges := l, chain := hl } hD
    choose W _ hW using D.ordered_host_walks hk
    obtain ⟨M, F, R, Λ, x, c, m, hshort, hpaths, hC, hR, hsrc, _, hxavoid, ht,
      hΛ, hchain, hxf, hyf, hw⟩ := D.rays.shorter_chain_of_outer_gap_source A hzero hk hno D.vertices
        W hW D.walks D.injective hx (D.start_off_targets hk) D.finish_target hy D.start_unused
        D.finish_unused (he ▸ D.chain) (fun _ _ _ _ _ e => D.no_shortcuts localMin (he.trans e))
    let T : Augmentation S k := ⟨M, F, R, Λ, hC.symm ▸ D.large, hΛ, hw,
      ordered_injective R hk Λ hΛ hw, x, D.finish, hsrc, ht, hxf, hyf, (x, c) :: m, hchain⟩
    apply (not_lt_of_ge (hmin _ T ?_)) (he.symm ▸ hshort)
    refine ⟨hD.1, fun hthree => ?_⟩
    subst k
    have hroot : F.root 2 ∉ V(M.path 2) := by
      rw [hR, hpaths 2 (by decide)]
      exact (hD.2 rfl).2.1
    exact ⟨hxavoid 2 (by decide), hroot, middle_boundary_of_contact_off_second F.root_two hroot⟩

/-- In the right adjacent gap, a minimum can survive only if the third
root lies between its source and the right foot of the first bump. -/
theorem root_in_right_gap_after_middle_source_at_minimum (D : Augmentation S k)
    (hD : D.Admissible) (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S)
    (hmin : ∀ (j : ℕ) (T : Augmentation S j), T.Admissible → D.bridges.length ≤ T.bridges.length)
    (hy : D.finish ∈ V(D.leap.path 1))
    (hx : D.start ∈ S.Ω.interval (D.leap.right 2) (D.leap.right 1)) :
    D.frame.root 2 ∈ S.Ω.interval D.start (D.leap.right 1) := by
  by_contra hRoot
  let L := D.leap
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  have h₁ : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂ : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₀₁ : (0 : Fin (k + 1)) < 1 := by simp only [Fin.lt_def, Fin.val_zero, h₁]; decide
  have h₀₂ : (0 : Fin (k + 1)) < 2 := by simp only [Fin.lt_def, Fin.val_zero, h₂]; decide
  have h₀k : (0 : Fin (k + 1)) < Fin.last k := by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega
  have order : S.Ω.IsClockwiseSeq [L.left 0, L.left 2, L.right (Fin.last k), L.right 2, L.right 1] := by
    apply clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0, leapLeft 2, leapRight (Fin.last k), leapRight 2, leapRight 1])
    apply List.isChain_iff_pairwise.mp
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
      Leap.left_val, Leap.right_val h₀₁.ne', Leap.right_val h₀₂.ne',
      Leap.right_val h₀k.ne', Fin.val_last, h₁, h₂]
    omega
  have hi₀ : L.right 1 ∈ S.Ω.interval (L.right 2) (L.left 0) :=
    S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt order
      (i₁ := 0) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp))
  have hx₀ : D.start ∈ S.Ω.interval (L.right 2) (L.left 0) := by
    rw [S.Ω.interval_eq_union_of_mem hi₀]
    exact Or.inl (Or.inl hx)
  have hi₂ : L.right 1 ∈ S.Ω.interval (L.right 2) (L.left 2) :=
    S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt order
      (i₁ := 1) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp))
  have hx₂ : D.start ∈ S.Ω.interval (L.right 2) (L.left 2) := by
    rw [S.Ω.interval_eq_union_of_mem hi₂]
    exact Or.inl (Or.inl hx)
  have hiMid : L.right 2 ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1) :=
    S.Ω.mem_interval_of_lt order (i₁ := 2) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp)
  have hmid : D.start ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1) := by
    rw [S.Ω.interval_eq_union_of_mem hiMid]
    exact Or.inr hx
  have avoid (i : Fin (k + 1)) (h₀ : i ≠ 0) (h₁' : i ≠ 1) : D.start ∉ V(L.path i) := by
    intro h
    by_cases he : i = 2
    · subst i
      rcases (L.bump 2).2 ⟨h, hx.1.1⟩ with h | h
      · exact S.Ω.not_mem_interval_right _ _ (h ▸ hx₂)
      · exact S.Ω.not_mem_interval_left _ _ (h ▸ hx₂)
    have hi : (2 : Fin (k + 1)) < i := by
      have u := Fin.val_ne_of_ne h₀
      have v := Fin.val_ne_of_ne h₁'
      have w := Fin.val_ne_of_ne he
      simp only [Fin.lt_def, Fin.val_zero, h₁, h₂] at *
      omega
    exact L.inside_bump_excludes_outer_region h₀₂ hi h (Or.inr (Or.inr hx₂))
  have hroot : D.frame.root 2 ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
      S.Ω.interval (L.right (Fin.last k)) D.start ∨
        ∃ i, 1 < i ∧ i < Fin.last k ∧ D.frame.root 2 ∈ V(L.path i) := by
    rcases D.frame.root_two with (h | h) | h
    · exact Or.inl (Or.inl h)
    · change D.frame.root 2 ∈ S.Ω.interval (L.right (Fin.last k)) (L.right 1) at h
      rw [S.Ω.interval_eq_union_of_mem hmid] at h
      rcases h with (h | h) | h
      · exact Or.inl (Or.inr h)
      · exact (D.start_unused 2 0 ((D.ordered_ends hk 2).1.trans h)).elim
      · exact (hRoot h).elim
    · exact Or.inr h
  cases he : D.bridges with
  | nil => simpa [he] using D.chain.first
  | cons p l =>
    obtain ⟨a,b⟩ := p
    have ha : a = D.start := by simpa [he] using D.chain.first
    subst a
    have hb := D.middle_source_first_arrival_at_minimum hD A hzero hno hmin hy
      (Or.inl (Or.inr hmid)) he
    have hc := he ▸ D.chain
    by_cases hs : b ∈ V(D.rays.rightSection)
    · rcases l with _ | ⟨⟨u,c⟩, l⟩
      · have hb : b = D.finish := by simpa using hc.last
        obtain ⟨j, hj⟩ : D.finish ∈ range (D.linkage.vertex 4) := (D.vertices 4).symm ▸ (hb ▸ hs)
        exact D.finish_unused 4 j hj
      obtain ⟨i, p, q, hpq, hbq, hup⟩ := (List.isChain_cons_cons.mp hc.backwards).1
      change b = D.linkage.vertex i q at hbq
      change u = D.linkage.vertex i p at hup
      obtain ⟨q', hq'⟩ : b ∈ range (D.linkage.vertex 4) := (D.vertices 4).symm ▸ hs
      have hi : i = 4 := congrArg Sigma.fst
        (D.injective (a₁ := ⟨i,q⟩) (a₂ := ⟨4,q'⟩) (hbq.symm.trans hq'.symm))
      subst i
      have he' : D.bridges = (D.start, D.linkage.vertex 4 q) :: (D.linkage.vertex 4 p,c) :: l := by
        rw [he, hbq, hup]
      have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
          D.bridges.length ≤ l.length := hmin _ { D with bridges := l, chain := hl } hD
      choose W _ hW using D.ordered_host_walks hk
      obtain ⟨M, F, R, Λ, hpaths, hSource, hC, hR, hTargets, hΛ, hChain, hxf, hyf, _, hw⟩ :=
        D.rays.shorten_by_sliding_right_outer_section A hzero hk D.vertices W hW D.injective hx₀
          (D.start_off_targets hk) D.finish_target avoid hroot D.start_unused D.finish_unused hpq
          (he' ▸ D.chain) (fun _ _ _ _ _ e => D.no_shortcuts localMin (he'.trans e))
      have hW' := hw D.walks
      have hstart : L.right 1 ∈ M.augmentationSources := by
        rw [M.augmentationSources_eq]
        exact Or.inl (L.bump 1).1.2.2.2
      let T : Augmentation S k := ⟨M, F, R, Λ, hC.symm ▸ D.large, hΛ, hW',
        ordered_injective R hk Λ hΛ hW', L.right 1, D.finish, hstart, hTargets.symm ▸ D.finish_target,
        hxf, hyf, (L.right 1,c) :: l, hChain⟩
      have hlt : T.bridges.length < D.bridges.length := by rw [he']; simp [T]
      apply (not_lt_of_ge (hmin _ T ?_)) hlt
      refine ⟨hD.1, fun hthree => ?_⟩
      subst k
      have hs : L.right 1 ∉ V(M.path 2) := by
        rw [hpaths 2 (by decide)]
        exact disjoint_left.mp (L.disjoint (by decide : (1 : Fin 4) ≠ 2)) (L.bump 1).1.1.right_mem
      have hr : F.root 2 ∉ V(M.path 2) := by
        rw [congrFun hR 2, hpaths 2 (by decide)]
        exact (hD.2 rfl).2.1
      exact ⟨hs, hr, middle_boundary_of_contact_off_second F.root_two hr⟩
    · exact hno (D.rays.inner_gap_bridge_obstruction_of_arrival_off_right_section A hzero hk hno
        D.vertices hx D.start_unused hb hs hRoot (hc.paths (D.start,b) List.mem_cons_self))

/-- Claim (8) in the right adjacent gap. If the third root follows the
source in that gap, either the first bridge gives a gridlet or the
alternate leap gives a shorter admissible augmentation. -/
theorem no_right_adjacent_gap_source_at_minimum (D : Augmentation S k)
    (hD : D.Admissible) (A : D.frame.Arcs) (hzero : D.leap.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S)
    (hmin : ∀ (j : ℕ) (T : Augmentation S j), T.Admissible → D.bridges.length ≤ T.bridges.length)
    (hy : D.finish ∈ V(D.leap.path 1))
    (hx : D.start ∈ S.Ω.interval (D.leap.right 2) (D.leap.right 1)) : False := by
  have hRoot := D.root_in_right_gap_after_middle_source_at_minimum hD A hzero hno hmin hy hx
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  have h₁ : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂ : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₀₁ : (0 : Fin (k + 1)) < 1 := by simp only [Fin.lt_def, Fin.val_zero, h₁]; decide
  have h₀₂ : (0 : Fin (k + 1)) < 2 := by simp only [Fin.lt_def, Fin.val_zero, h₂]; decide
  have h₀k : (0 : Fin (k + 1)) < Fin.last k := by simp only [Fin.lt_def, Fin.val_zero, Fin.val_last]; omega
  have clock : S.Ω.IsClockwiseSeq [D.leap.right (Fin.last k), D.leap.right 2, D.leap.right 1] := by
    apply clockwise_map_of_increasing D.leap.clockwise
      (I := [leapRight (Fin.last k), leapRight 2, leapRight 1])
    apply List.isChain_iff_pairwise.mp
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, Fin.lt_def,
      Leap.right_val h₀₁.ne', Leap.right_val h₀₂.ne', Leap.right_val h₀k.ne', Fin.val_last, h₁, h₂]
    omega
  have hi : D.leap.right 2 ∈ S.Ω.interval (D.leap.right (Fin.last k)) (D.leap.right 1) :=
    S.Ω.mem_interval_of_lt clock (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
  have hm : D.leap.MiddleContact 1 (Fin.last k) D.start := by
    refine Or.inl (Or.inr ?_)
    rw [S.Ω.interval_eq_union_of_mem hi]
    exact Or.inr hx
  cases he : D.bridges with
  | nil => simpa [he] using D.chain.first
  | cons p l =>
    obtain ⟨a, b⟩ := p
    have ha : a = D.start := by simpa [he] using D.chain.first
    subst a
    have hb := D.middle_source_first_arrival_at_minimum hD A hzero hno hmin hy hm he
    by_cases hbL : b ∈ V(D.rays.leftSection)
    · have localMin (l) (hl : D.linkage.BridgeChain D.start D.finish l) :
          D.bridges.length ≤ l.length := hmin _ { D with bridges := l, chain := hl } hD
      choose W _ hW using D.ordered_host_walks hk
      obtain ⟨M, F, R, Λ, c, m, hshort, hpaths, hC, hR, hsrc, ht, hΛ, hchain, hxf, hyf, hw⟩ :=
        D.rays.shorter_chain_in_alternate_outer_leap A hk D.vertices W hW D.walks D.injective
          hx hRoot (D.start_off_targets hk) D.finish_target hbL D.start_unused D.finish_unused
          (he ▸ D.chain) (fun _ _ _ _ _ e => D.no_shortcuts localMin (he.trans e))
      let T : Augmentation S k := ⟨M, F, R, Λ, hC.symm ▸ D.large, hΛ, hw,
        ordered_injective R hk Λ hΛ hw, D.leap.left 1, D.finish, hsrc, ht, hxf, hyf, (D.leap.left 1,c) :: m, hchain⟩
      apply (not_lt_of_ge (hmin _ T ?_)) (he.symm ▸ hshort)
      refine ⟨hD.1, fun hthree => ?_⟩
      subst k
      have hx' : D.leap.left 1 ∉ V(M.path 2) := by
        rw [hpaths 2 (by decide)]
        exact disjoint_left.mp (D.leap.disjoint (by decide : (1 : Fin 4) ≠ 2)) (D.leap.bump 1).1.1.left_mem
      have hr : F.root 2 ∉ V(M.path 2) := by
        rw [hR, hpaths 2 (by decide)]
        exact disjoint_left.mp (D.leap.disjoint (by decide : (0 : Fin 4) ≠ 2)) (D.leap.bump 0).1.1.left_mem
      exact ⟨hx', hr, middle_boundary_of_contact_off_second F.root_two hr⟩
    · exact hno (Or.inr (Or.inr (Or.inl (D.rays.alternate_outer_bridge_gridlet A hzero hk hno
        D.vertices hx hRoot hb hbL ((he ▸ D.chain).paths (D.start,b) List.mem_cons_self)))))

/-- There is a minimum admissible augmentation whose first bridge
avoids the second bump, and its crossing bump can be put on the circuit. -/
theorem exists_minimum_avoiding_second (h : Nonempty (Augmentation S 4))
    (hno : ¬ HasSocietyObstruction S) :
    ∃ (j : ℕ) (D : Augmentation S j) (A : D.frame.Arcs),
      D.Admissible ∧ D.start ∉ V(D.leap.path 2) ∧ D.leap.path 0 = A.crossingBump ∧
      ∀ (k : ℕ) (T : Augmentation S k), T.Admissible → D.bridges.length ≤ T.bridges.length := by
  classical
  let feasible (n : ℕ) := ∃ (j : ℕ) (D : Augmentation S j), D.Admissible ∧ D.bridges.length = n
  have hfeasible : ∃ n, feasible n := by
    obtain ⟨D⟩ := h
    exact ⟨D.bridges.length, 4, D, ⟨Or.inr rfl, fun h => (by decide : (4 : ℕ) ≠ 3) h |>.elim⟩, rfl⟩
  obtain ⟨j, D, hD, hlen⟩ := Nat.find_spec hfeasible
  have least (k : ℕ) (T : Augmentation S k) (hT : T.Admissible) :
      Nat.find hfeasible ≤ T.bridges.length := Nat.find_min' hfeasible ⟨k, T, hT, rfl⟩
  suffices finish : ∀ (m : ℕ) (M : Augmentation S m), M.Admissible →
      M.start ∉ V(M.leap.path 2) → M.bridges.length = Nat.find hfeasible →
      ∃ (j : ℕ) (D : Augmentation S j) (A : D.frame.Arcs),
        D.Admissible ∧ D.start ∉ V(D.leap.path 2) ∧ D.leap.path 0 = A.crossingBump ∧
        ∀ (k : ℕ) (T : Augmentation S k), T.Admissible → D.bridges.length ≤ T.bridges.length by
    by_cases hx : D.start ∈ V(D.leap.path 2)
    · rcases hD.1 with rfl | rfl
      · exact ((hD.2 rfl).1 hx).elim
      · obtain ⟨T, hl, hstart, hroot, hm⟩ := D.omit_second_bump_of_source_on_second hno hx
        exact finish 3 T ⟨Or.inl rfl, fun _ => ⟨hstart, hroot, hm⟩⟩ hstart (hl.trans hlen)
    · exact finish j D hD hx hlen
  intro m M hM havoid hMlen
  have hm : 3 ≤ m := by rcases hM.1 with e | e <;> omega
  obtain ⟨T, A, hzero, hfeet, hpaths, hroots, hx, hchain⟩ := M.exists_with_crossing_on_circuit hm
  have htwo := hpaths 2 (fun e => by
    have he := congrArg Fin.val e
    change 2 % (m + 1) = 0 at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega)
  have hroot : T.frame.root 2 = M.frame.root 2 := congrFun hroots 2
  have hstart : T.start ∉ V(T.leap.path 2) := by rwa [hx, htwo]
  refine ⟨m, T, A, ⟨hM.1, ?_⟩, hstart, hzero, fun k D hD =>
    ((congrArg List.length hchain).trans hMlen).trans_le (least k D hD)⟩
  intro h
  obtain ⟨_, hr, hrootM⟩ := hM.2 h
  refine ⟨hstart, by rwa [hroot, htwo], ?_⟩
  simpa only [Leap.middleBoundary, Leap.left, Leap.right, hfeet, hroot] using hrootM

/-- In an obstruction-free society the diverse case gives a normalised
minimum whose source is in the left gap between the first two bumps. -/
theorem exists_minimum_with_source_in_left_adjacent_gap {L : Leap S 4}
    (hs : S.G.Simple) (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S) (hdiv : L.IsDiverse) :
    ∃ (k : ℕ) (D : Augmentation S k) (A : D.frame.Arcs),
      D.Admissible ∧ D.start ∉ V(D.leap.path 2) ∧ D.leap.path 0 = A.crossingBump ∧
      (∀ (j : ℕ) (T : Augmentation S j), T.Admissible → D.bridges.length ≤ T.bridges.length) ∧
      D.finish ∈ V(D.leap.path 1) ∧
      D.start ∈ S.Ω.interval (D.leap.left 1) (D.leap.left 2) := by
  obtain ⟨k, D, A, hD, havoid, hzero, hmin⟩ :=
    exists_minimum_avoiding_second (exists_of_diverse (by decide) hs hc hno hdiv) hno
  obtain ⟨hy, hlast, _, _⟩ := D.terminal_and_spoke_restrictions_at_minimum hD A hzero hs hno hmin
  refine ⟨k, D, A, hD, havoid, hzero, hmin, hy, ?_⟩
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  by_cases hm : D.leap.MiddleContact 1 (Fin.last k) D.start
  · exact (D.middle_source_in_adjacent_gap_at_minimum hD A hzero hno hmin hy hm havoid).resolve_right
      (D.no_right_adjacent_gap_source_at_minimum hD A hzero hno hmin hy)
  · obtain ⟨hx, h₁⟩ := D.start_in_frame_off_first_bump hk
    rcases D.leap.extreme_or_boundary_vertex_of_no_middle hk hx hm with h | h | h | h
    · exact (h₁ h).elim
    · exact (hlast h).elim
    · exact (D.no_outer_gap_source_at_minimum hD A hzero hno hmin hy h).elim
    · exact (D.no_inner_gap_source_at_minimum hD A hno hmin hy h).elim

/-- Reflection of the boundary reverses the ordinary feet while
preserving the chain, including the avoidance conditions. -/
private theorem reflect_augmentation_between {U : Society V E}
    (D : Augmentation S k) (hD : D.Admissible) (A : D.frame.Arcs)
    (hG : U.G = S.G) (hbar : U.Ω.bar = S.Ω.bar)
    (hI : ∀ a b, U.Ω.interval a b = S.Ω.interval b a)
    (hclock : ∀ {K}, S.Ω.IsClockwiseSeq K → U.Ω.IsClockwiseSeq K.reverse) :
    ∃ (T : Augmentation U k) (C : T.frame.Arcs),
      T.Admissible ∧ T.start = D.start ∧ T.finish = D.finish ∧
      T.leap.path = D.leap.path ∧ T.bridges = D.bridges ∧
      (∀ i, i ≠ 0 → T.leap.left i = D.leap.right i ∧ T.leap.right i = D.leap.left i) ∧
      C.crossingBump = A.crossingBump := by
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  obtain ⟨M, hp, hL, hR, hf, hO, hS⟩ := D.leap.reflect_between hG hbar hclock
  obtain ⟨F, R, hC, hSp, hRoots, hTip, _, _, _, _, hB, hpaths, hroots, htips⟩ :=
    reflect_ray_pair D.rays hk hG hI hp hO hL hR hf
  obtain ⟨T, hT, _, hxf, hyf, _, _, hchain, hinj, hW⟩ :=
    reflect_ordered_linkage hG hS hB hpaths D.vertices (D.ordered_host_walks hk)
      D.start_unused D.finish_unused
  let C := reflect_arcs (F' := F) A hC hTip
  have hCross : C.crossingBump = A.crossingBump := by
    change subgraphUnion U.G (subgraphUnion U.G (F.spoke 0) A.crossing) (F.spoke 1) =
      subgraphUnion S.G (subgraphUnion S.G (D.frame.spoke 0) A.crossing) (D.frame.spoke 1)
    rw [hG, hSp]
  refine ⟨⟨M, F, R, T, hC.symm ▸ D.large, hT, hW hroots htips D.walks, hinj D.injective,
    D.start, D.finish, hS.symm ▸ D.start_source, hB.symm ▸ D.finish_target, hxf, hyf,
    D.bridges, (hchain _ _ _).mpr D.chain⟩, C, ⟨hD.1, ?_⟩, rfl, rfl, hp, rfl, hf, hCross⟩
  intro h
  subst k
  obtain ⟨hs, hr, hm⟩ := hD.2 rfl
  refine ⟨by rwa [hp], by rwa [hRoots, hp], ?_⟩
  simp only [Leap.middleBoundary, hRoots, (hf 1 (by decide)).1, (hf 1 (by decide)).2,
    (hf (Fin.last 3) (by decide)).1, (hf (Fin.last 3) (by decide)).2, hI]
  exact hm.elim Or.inr Or.inl

/-- The reversal of the remaining adjacent gap reduces it to the
right-gap exclusion. -/
theorem no_diverse_leap_of_four_of_reversed_obstruction_free {L : Leap S 4}
    (hs : S.G.Simple) (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S)
    (hReverse : ¬ HasSocietyObstruction (reverseBoundary S)) : ¬ L.IsDiverse := by
  intro hdiv
  obtain ⟨k, D, A, hD, _, hZero, hmin, hy, hx⟩ :=
    exists_minimum_with_source_in_left_adjacent_gap hs hc hno hdiv
  let U := reverseBoundary S
  have hG : U.G = S.G := rfl
  have hI (a b : V) : U.Ω.interval a b = S.Ω.interval b a :=
    GraphMinor.GM14.interval_reverse S.Ω a b
  obtain ⟨T, C, hT, hstart, hfinish, hpaths, hbridges, hfeet, hCross⟩ :=
    D.reflect_augmentation_between hD A hG rfl hI (clockwise_reverse S.Ω)
  have minimises (j : ℕ) (B : Augmentation U j) (hB : B.Admissible) :
      T.bridges.length ≤ B.bridges.length := by
    obtain ⟨B₀⟩ := B.frame.exists_arcs
    obtain ⟨X, _, hX, _, _, _, he, _, _⟩ := B.reflect_augmentation_between hB B₀
      hG.symm rfl (fun a b => (hI b a).symm) (clockwise_unreverse S.Ω)
    rw [hbridges, ← he]
    exact hmin j X hX
  have hk : 3 ≤ k := by rcases hD.1 with e | e <;> omega
  have hi (i : Fin (k + 1)) (h : i.val ≠ 0) : i ≠ 0 :=
    fun e => h (congrArg Fin.val e)
  have h₁ : (1 : Fin (k + 1)).val ≠ 0 := by
    change 1 % (k + 1) ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  have h₂ : (2 : Fin (k + 1)).val ≠ 0 := by
    change 2 % (k + 1) ≠ 0
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  exact T.no_right_adjacent_gap_source_at_minimum hT C
    (by rwa [hpaths, hCross]) hReverse minimises (by rwa [hpaths, hfinish])
    (by rwa [(hfeet 2 (hi 2 h₂)).2, (hfeet 1 (hi 1 h₁)).2, hI, hstart])

/-- The shortest-augmentation argument excludes a diverse leap of
length four in a simple 6-connected society without an obstruction. -/
theorem no_diverse_leap_of_four {L : Leap S 4}
    (hs : S.G.Simple) (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S) : ¬ L.IsDiverse :=
  no_diverse_leap_of_four_of_reversed_obstruction_free hs hc hno
    (fun h => hno (obstruction_of_reverseBoundary h))

end Augmentation

end Paper2.ExtKNTW18Leaps.Leap
