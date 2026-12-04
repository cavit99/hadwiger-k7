module

public import Paper2.ExtKNTW18Leaps.TerminalExchange
import GraphMinor.GM09.Section3c
import GraphMinor.GM11.Forest

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k}

theorem Leap.augmentationSources_eq (L : Leap S k) :
    L.augmentationSources = S.Ω.bar ∪ ⋃ i : {i : Fin (k + 1) // i ≠ 0 ∧ i ≠ 1}, V(L.path i) := by
  ext v
  constructor
  · rintro (⟨hv | hv, havo⟩ | h)
    · exact Or.inl hv
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      have hh : i.val ≠ 1 := fun e => havo (e ▸ hi)
      exact Or.inr (mem_iUnion.mpr ⟨⟨i.val, i.property, hh⟩, hi⟩)
    · exact Or.inl (h.elim (fun e => e.symm ▸ (L.bump 1).1.2.2.1)
        (fun e => e.symm ▸ (L.bump 1).1.2.2.2))
  · rintro (h | h)
    · by_cases hv : v ∈ V(L.path 1)
      · exact Or.inr ((L.bump 1).2 ⟨hv, h⟩)
      · exact Or.inl ⟨Or.inl h, hv⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨⟨i.val, i.property.1⟩, hi⟩),
        Set.disjoint_left.mp (L.disjoint i.property.2) hi⟩

theorem Leap.ordinaryFrame_eq_sources_union (L : Leap S k) (h₁ : (1 : Fin (k + 1)) ≠ 0) :
    L.ordinaryFrame = L.augmentationSources ∪ V(L.path 1) := by
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · intro z hz
    by_cases hp : z ∈ V(L.path 1)
    · exact Or.inr hp
    · exact Or.inl (Or.inl ⟨hz, hp⟩)
  · rintro z (h | h | h)
    · exact h.1
    · exact Or.inl (h.symm ▸ (L.bump 1).1.2.2.1)
    · exact Or.inl (h.symm ▸ (L.bump 1).1.2.2.2)
  · exact fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1, h₁⟩, h⟩)

namespace Leap.CircuitFrame.RayPair

variable {F : L.CircuitFrame} (R : F.RayPair)

local notation "firstThree" => Fin.castLE (by decide : 3 ≤ 5)

private theorem oldRoot (i : Fin 3) : R.roots (firstThree i) = F.root i := by fin_cases i <;> rfl

private theorem oldTip (i : Fin 3) : R.tips (firstThree i) = F.tip i := by fin_cases i <;> rfl

private theorem ordered_range_disjoint {G : Graph V E} {U T : Set V}
    {Λ : OrderedLinkage G U T 5}
    (hinj : Function.Injective fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2)
    {i j : Fin 5} (hij : i ≠ j) : Disjoint (range (Λ.vertex i)) (range (Λ.vertex j)) :=
  Set.disjoint_left.mpr fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    hij (congrArg Sigma.fst (hinj (a₁ := ⟨i, p⟩) (a₂ := ⟨j, q⟩) (hp.trans hq.symm)))

private theorem ordered_walk_on_walkSubgraph {a b a' b' : V} (W : GraphWalk S.G a b)
    (hW : W.IsSimple) (ha : a = a') (hb : b = b') :
    ∃ T : GraphWalk (walkSubgraph W) a' b', T.IsSimple ∧ T.support = W.support := by
  subst a' b'
  obtain ⟨T, hs, _⟩ := exists_walk_walkSubgraph W
  refine ⟨T, ?_, hs⟩
  change T.support.Nodup
  rwa [hs]

/-- An ordered rerouting of the three circuit spokes with their ends
fixed is again a circuit frame. The rays and all three sections of the
outer bump can be kept because their vertices are covered by the terminal
sets and the two fixed paths. -/
theorem exists_frame_of_rerouted_spokes
    (hk : 3 ≤ k)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hends : ∀ i, Λ.vertex i 0 = R.roots i ∧ Λ.vertex i (Fin.last (Λ.length i)) = R.tips i)
    (hwalk : ∀ i, ∃ W : GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2)
    (hleft : range (Λ.vertex 3) = V(R.leftSection))
    (hright : range (Λ.vertex 4) = V(R.rightSection))
    (hSideWalks : ∀ i : Fin 5, 3 ≤ i.val → ∃ U : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      U.IsSimple ∧ U.support = List.ofFn (Λ.vertex i)) :
    ∃ (F' : L.CircuitFrame) (R' : F'.RayPair),
      F'.cycle = F.cycle ∧ F'.root = F.root ∧ F'.tip = F.tip ∧
      R'.targets = R.targets ∧ R'.roots = R.roots ∧ R'.tips = R.tips ∧
      (∀ i, range (Λ.vertex i) = V(R'.paths i)) ∧
      (∀ i, ∃ U : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        U.IsSimple ∧ U.support = List.ofFn (Λ.vertex i)) := by
  choose W hWs hW using hwalk
  let P (i : Fin 3) := walkSubgraph (W (firstThree i))
  have hPV (i : Fin 3) : V(P i) = range (Λ.vertex (firstThree i)) := by
    rw [vertexSet_walkSubgraph, hW]
    ext z
    exact List.mem_ofFn
  have hP (i : Fin 3) :
      IsGraphPathWithEnds S.G (P i) (F.root i) (F.tip i) := by
    rw [← R.oldRoot i, ← R.oldTip i, ← (hends _).1, ← (hends _).2]
    exact isGraphPathWithEnds_walkSubgraph (hWs _)
  have avoids {i j : Fin 5} (hij : i ≠ j) := ordered_range_disjoint hinj hij
  have hf {i : Fin 3} {z : V} (hz : z ∈ V(P i)) (hf : z ∈ R.targets) : z = F.tip i := by
    obtain ⟨p, rfl⟩ := (hPV i) ▸ hz
    have hp := (Λ.mem_target _ _).mp hf
    rw [hp, (hends _).2, R.oldTip]
  have hp₁ (i : Fin 3) : Disjoint V(P i) V(L.path 1) := by
    have hd₀ : Disjoint V(P i) V(R.leftSection) := by
      rw [hPV, ← hleft]
      exact avoids (fun e => by have hi := i.isLt; have hv := congrArg Fin.val e; change i.val = 3 at hv; omega)
    have hd₁ : Disjoint V(P i) V(R.rightSection) := by
      rw [hPV, ← hright]
      exact avoids (fun e => by have hi := i.isLt; have hv := congrArg Fin.val e; change i.val = 4 at hv; omega)
    have hd₂ : Disjoint V(P i) V(R.middleSection) := by
      refine Set.disjoint_left.mpr fun z hz hm => ?_
      have h := hf hz (Or.inr hm)
      exact Set.disjoint_left.mp (F.cycle_disjoint_outside hk)
        (F.path i).right_mem_Y (h ▸ R.middle_path.le.vertexSet_mono hm)
    rw [R.section_cover]
    exact (hd₀.union_right hd₂).union_right hd₁
  have hfrom (i : Fin 3) : IsFromToPathWithEnds S.G (P i) L.ordinaryFrame V(F.cycle) (F.root i) (F.tip i) := by
    refine ⟨hP i, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨(hP i).left_mem, (F.path i).left_mem_X⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨(hP i).right_mem, (F.path i).right_mem_Y⟩)⟩
    · rintro z ⟨hz, hf⟩
      have hs : z ∈ L.augmentationSources := Or.inl ⟨hf, Set.disjoint_left.mp (hp₁ i) hz⟩
      obtain ⟨p, rfl⟩ := (hPV i) ▸ hz
      rw [(Λ.mem_source _ _).mp hs, (hends _).1, R.oldRoot]
      exact mem_singleton _
    · exact fun _ hz => hf hz.1 (Or.inl (Or.inl (Or.inl hz.2)))
  let F' : L.CircuitFrame :=
    { F with
      spoke := P
      path := hfrom
      disjoint := fun i j hij => by
        change Disjoint V(P i) V(P j)
        rw [hPV, hPV]
        exact avoids ((Fin.castLE_injective (by decide : 3 ≤ 5)).ne hij) }
  have keepRay {Q : Graph V E} {c x : V} (h : F.Ray Q c x)
      (hQ : V(Q) ⊆ R.targets) : F'.Ray Q c x := by
    refine ⟨h.path, ?_, h.outside⟩
    intro i
    exact Set.disjoint_left.mpr fun z hz hzi => Set.disjoint_left.mp (h.disjoint i) hz
      ((hf hzi (hQ hz)).symm ▸ (F.path i).1.right_mem)
  let R' : F'.RayPair :=
    { leftRay := R.leftRay
      rightRay := R.rightRay
      leftContact := R.leftContact
      rightContact := R.rightContact
      leftEnd := R.leftEnd
      rightEnd := R.rightEnd
      left_ray := keepRay R.left_ray (fun _ h => Or.inl (Or.inl (Or.inr h)))
      right_ray := keepRay R.right_ray (fun _ h => Or.inl (Or.inr h))
      distinct_ends := R.distinct_ends
      leftSection := R.leftSection
      rightSection := R.rightSection
      middleSection := R.middleSection
      left_path := R.left_path
      right_path := R.right_path
      middle_path := R.middle_path
      sections_disjoint := R.sections_disjoint
      left_inter := R.left_inter
      right_inter := R.right_inter }
  refine ⟨F', R', rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hPV 0).symm
    · exact (hPV 1).symm
    · exact (hPV 2).symm
    · exact hleft
    · exact hright
  · have new (i : Fin 3) : ∃ U : GraphWalk (P i) (R.roots (firstThree i)) (R.tips (firstThree i)),
        U.IsSimple ∧ U.support = List.ofFn (Λ.vertex (firstThree i)) := by
      obtain ⟨U, hs, hw⟩ := ordered_walk_on_walkSubgraph (W (firstThree i))
        (hWs _) (hends _).1 (hends _).2
      exact ⟨U, hs, hw.trans (hW _)⟩
    intro i
    fin_cases i
    · exact new 0
    · exact new 1
    · exact new 2
    · exact hSideWalks 3 (by decide)
    · exact hSideWalks 4 (by decide)

/-- Rerouting the side sections changes the outermost bump by joining
the new sections along the original middle section. For the crossing
bump through the circuit, the new leap preserves both terminal sets. -/
theorem exists_frame_of_rerouted_outer_sections
    (hk : 3 ≤ k) (A : F.Arcs) (hcross : L.path 0 = A.crossingBump)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hends : ∀ i, Λ.vertex i 0 = R.roots i ∧ Λ.vertex i (Fin.last (Λ.length i)) = R.tips i)
    (hwalk : ∀ i, ∃ W : GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2)
    (hfixed : ∀ i : Fin 3, range (Λ.vertex (firstThree i)) = V(F.spoke i))
    (hSpokeWalks : ∀ i : Fin 5, i.val < 3 → ∃ U : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      U.IsSimple ∧ U.support = List.ofFn (Λ.vertex i)) :
    ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair),
      M.feet = L.feet ∧ (∀ i, i ≠ 1 → M.path i = L.path i) ∧
      M.augmentationSources = L.augmentationSources ∧ F'.cycle = F.cycle ∧
      R'.targets = R.targets ∧ R'.roots = R.roots ∧ R'.tips = R.tips ∧
      (∀ i, range (Λ.vertex i) = V(R'.paths i)) ∧
      (∀ i, ∃ U : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        U.IsSimple ∧ U.support = List.ofFn (Λ.vertex i)) := by
  classical
  have h01 : (0 : Fin (k + 1)) < 1 := by
    change 0 < 1 % (k + 1)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  choose W hWs hW using hwalk
  let P (i : Fin 5) := walkSubgraph (W i)
  have hPV (i : Fin 5) : V(P i) = range (Λ.vertex i) := by
    rw [vertexSet_walkSubgraph, hW]
    ext z
    exact List.mem_ofFn
  have hP (i : Fin 5) :
      IsGraphPathWithEnds S.G (P i) (R.roots i) (R.tips i) := by
    rw [← (hends i).1, ← (hends i).2]
    exact isGraphPathWithEnds_walkSubgraph (hWs i)
  have hPS {i : Fin 5} {v : V} (h : v ∈ V(P i)) (hs : v ∈ L.augmentationSources) :
      v = R.roots i := by
    obtain ⟨p, rfl⟩ := hPV i ▸ h
    rw [(Λ.mem_source _ _).mp hs, (hends i).1]
  have hPT {i : Fin 5} {v : V} (h : v ∈ V(P i)) (ht : v ∈ R.targets) :
      v = R.tips i := by
    obtain ⟨p, rfl⟩ := hPV i ▸ h
    rw [(Λ.mem_target _ _).mp ht, (hends i).2]
  have hd {i j : Fin 5} (hij : i ≠ j) : Disjoint V(P i) V(P j) := by
    rw [hPV, hPV]
    exact ordered_range_disjoint hinj hij
  have ds {i : Fin 5} {j : Fin 3} (hij : i ≠ firstThree j) : Disjoint V(P i) V(F.spoke j) := by
    rw [← hfixed, hPV]
    exact ordered_range_disjoint hinj hij
  have h₃ : IsGraphPathWithEnds S.G (P 3) (L.left 1) R.leftEnd := hP 3
  have h₄ : IsGraphPathWithEnds S.G (P 4) (L.right 1) R.rightEnd := hP 4
  have hmid := R.middle_path.mono (L.bump 1).1.1.le
  let I := subgraphUnion S.G (P 3) R.middleSection
  have hI : IsGraphPathWithEnds S.G I (L.left 1) R.rightEnd := by
    apply h₃.subgraphUnion hmid
    exact subset_antisymm (fun v h => show v = R.leftEnd from hPT h.1 (Or.inr h.2))
      (singleton_subset_iff.mpr ⟨h₃.right_mem, hmid.left_mem⟩)
  let O := subgraphUnion S.G I (P 4)
  have hO : IsGraphPathWithEnds S.G O (L.left 1) (L.right 1) := by
    apply hI.subgraphUnion h₄.symm
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hI.right_mem, h₄.right_mem⟩)
    rintro v ⟨(h | h), hv⟩
    · exact (Set.disjoint_left.mp (hd (by decide : (3 : Fin 5) ≠ 4)) h hv).elim
    · exact hPT hv (Or.inr h)
  have hV : V(O) = V(P 3) ∪ V(R.middleSection) ∪ V(P 4) := rfl
  have no_cycle_contact {i : Fin 5} (ht : R.tips i ∈ V(L.path 1)) :
      Disjoint V(F.cycle) V(P i) :=
    Set.disjoint_left.mpr fun z hc hp => Set.disjoint_left.mp
      (F.cycle_disjoint_outside hk) ((hPT hp (Or.inl (Or.inl (Or.inl hc)))) ▸ hc) ht
  have hOM : V(O) ∩ L.augmentationSources ⊆ {L.left 1, L.right 1} := by
    rw [hV]
    rintro v ⟨(h | h) | h, hs⟩
    · exact Or.inl (hPS h hs)
    · exact hs.elim (fun hs => (hs.2 (R.middle_path.le.vertexSet_mono h)).elim) id
    · exact Or.inr (hPS h hs)
  have hOD {i : Fin (k + 1)} (hi : i ≠ 1) : Disjoint V(O) V(L.path i) := by
    refine Set.disjoint_left.mpr fun v hv hp => ?_
    by_cases he : i = 0
    · subst i
      rw [hcross, A.crossingBump_vertices] at hp
      rw [hV] at hv
      rcases hv with (hv | hv) | hv
      · rcases hp with (hp | hp) | hp
        · exact Set.disjoint_left.mp (ds (by decide : (3 : Fin 5) ≠ firstThree 0)) hv hp
        · exact Set.disjoint_left.mp (no_cycle_contact (i := 3) R.left_ray.outside)
            (A.crossing_path.le.vertexSet_mono hp) hv
        · exact Set.disjoint_left.mp (ds (by decide : (3 : Fin 5) ≠ firstThree 1)) hv hp
      · exact Set.disjoint_left.mp (L.disjoint h01.ne)
          (hcross.symm ▸ hp) (R.middle_path.le.vertexSet_mono hv)
      · rcases hp with (hp | hp) | hp
        · exact Set.disjoint_left.mp (ds (by decide : (4 : Fin 5) ≠ firstThree 0)) hv hp
        · exact Set.disjoint_left.mp (no_cycle_contact (i := 4) R.right_ray.outside)
            (A.crossing_path.le.vertexSet_mono hp) hv
        · exact Set.disjoint_left.mp (ds (by decide : (4 : Fin 5) ≠ firstThree 1)) hv hp
    · have hpS : v ∈ L.augmentationSources :=
        Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨⟨i, he⟩, hp⟩), Set.disjoint_left.mp (L.disjoint hi) hp⟩
      rcases hOM ⟨hv, hpS⟩ with rfl | rfl
      · exact Set.disjoint_left.mp (L.disjoint hi) hp (L.bump 1).1.1.left_mem
      · exact Set.disjoint_left.mp (L.disjoint hi) hp (L.bump 1).1.1.right_mem
  have hbar : S.Ω.bar ⊆ L.augmentationSources := by
    intro v hv
    by_cases h : v ∈ V(L.path 1)
    · exact Or.inr ((L.bump 1).2 ⟨h, hv⟩)
    · exact Or.inl ⟨Or.inl hv, h⟩
  have hB : Paper2.ExtKNTW18.IsBump S O (L.left 1) (L.right 1) :=
    ⟨⟨hO, (L.bump 1).1.2⟩, fun _ h => hOM ⟨h.1, hbar h.2⟩⟩
  let M : Leap S k :=
    { L with
      path := Function.update L.path 1 O
      bump := fun i => by
        by_cases hi : i = 1
        · subst i
          simpa only [Function.update_self] using hB
        · simpa only [Function.update_of_ne hi] using L.bump i
      disjoint := fun i j hij => by
        change Disjoint V(Function.update L.path 1 O i) V(Function.update L.path 1 O j)
        rcases eq_or_ne i 1 with rfl | hi
        · simpa only [Function.update_self, Function.update_of_ne hij.symm] using hOD hij.symm
        rcases eq_or_ne j 1 with rfl | hj
        · simpa only [Function.update_self, Function.update_of_ne hi] using (hOD hi).symm
        simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using L.disjoint hij }
  have hM₁ : M.path 1 = O := Function.update_self _ _ _
  have hMos {i : Fin (k + 1)} (hi : i ≠ 1) : M.path i = L.path i :=
    Function.update_of_ne hi _ _
  have source_eq : M.augmentationSources = L.augmentationSources := by
    rw [M.augmentationSources_eq, L.augmentationSources_eq]
    congr 1
    exact iUnion_congr fun i => congrArg Graph.vertexSet (hMos i.property.2)
  have hFsub : M.ordinaryFrame ⊆ L.ordinaryFrame ∪ V(O) := by
    rintro v (h | h)
    · exact Or.inl (Or.inl h)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      by_cases e : i.val = 1
      · exact Or.inr (hM₁ ▸ (e ▸ hi : v ∈ V(M.path 1)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hMos e ▸ hi⟩))
  have hFkeep : L.ordinaryFrame \ V(L.path 1) ⊆ M.ordinaryFrame := by
    rintro v ⟨h | h, ho⟩
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      have e : i.val ≠ 1 := fun e => ho (e ▸ hi)
      exact Or.inr (mem_iUnion.mpr ⟨i, (hMos e).symm ▸ hi⟩)
  have O_in_frame : V(O) ⊆ M.ordinaryFrame :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1, h01.ne'⟩, hM₁.symm ▸ h⟩)
  have oldOut_in_frame : V(L.path 1) ⊆ L.ordinaryFrame :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨1, h01.ne'⟩, h⟩)
  have hSO (i : Fin 3) : Disjoint V(F.spoke i) V(O) := by
    rw [hV]
    exact (((ds (by fin_cases i <;> decide : (3 : Fin 5) ≠ firstThree i)).symm.union_right
      ((F.spoke_disjoint_outside hk i).mono_right R.middle_path.le.vertexSet_mono)).union_right
      (ds (by fin_cases i <;> decide : (4 : Fin 5) ≠ firstThree i)).symm)
  have hCO : Disjoint V(F.cycle) V(O) := by
    rw [hV]
    exact ((no_cycle_contact (i := 3) R.left_ray.outside).union_right
      ((F.cycle_disjoint_outside hk).mono_right R.middle_path.le.vertexSet_mono)).union_right
      (no_cycle_contact (i := 4) R.right_ray.outside)
  let F' : M.CircuitFrame :=
    { cycle := F.cycle
      spoke := F.spoke
      root := F.root
      tip := F.tip
      circuit := F.circuit
      path := fun i => by
        have h := F.path i
        refine ⟨h.1, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h.1.left_mem, hFkeep
          ⟨h.left_mem_X, Set.disjoint_left.mp (F.spoke_disjoint_outside hk i) h.1.left_mem⟩⟩), h.2.2⟩
        exact fun _ hz => (hFsub hz.2).elim (h.eq_left_of_mem_X hz.1)
          (fun ho => (Set.disjoint_left.mp (hSO i) hz.1 ho).elim)
      disjoint := F.disjoint
      root_zero := F.root_zero
      root_one := F.root_one
      root_two := by
        rcases F.root_two with h | ⟨i, hi, hil, hm⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, hi, hil, (hMos hi.ne.symm).symm ▸ hm⟩
      cycle_contact := fun _ hz => (hFsub hz.2).elim (fun h => F.cycle_contact ⟨hz.1, h⟩)
        (fun h => (Set.disjoint_left.mp hCO hz.1 h).elim) }
  have preserve_ray {Q : Graph V E} {c x : V} (h : F.Ray Q c x)
      (hQ : V(Q) ⊆ R.targets) (hx : x ∈ V(O)) : F'.Ray Q c x := by
    refine ⟨⟨h.path.1, h.path.2.1, subset_antisymm ?_
      (singleton_subset_iff.mpr ⟨h.path.1.right_mem, O_in_frame hx⟩)⟩, h.disjoint, hM₁.symm ▸ hx⟩
    rintro z ⟨hz, hf⟩
    apply h.path.eq_right_of_mem_Y hz
    rcases hFsub hf with ho | ho
    · exact ho
    rw [hV] at ho
    refine oldOut_in_frame ?_
    rcases ho with (h₃v | hm) | h₄v
    · exact (show z = R.leftEnd from hPT h₃v (hQ hz)).symm ▸ R.left_ray.outside
    · exact R.middle_path.le.vertexSet_mono hm
    · exact (show z = R.rightEnd from hPT h₄v (hQ hz)).symm ▸ R.right_ray.outside
  have left_new : IsGraphPathWithEnds (M.path 1) (P 3) (M.left 1) R.leftEnd := by
    rw [hM₁]
    obtain ⟨hle, W₃, hs, hv, he⟩ := h₃
    exact ⟨(le_subgraphUnion_left hle hmid.le).trans (le_subgraphUnion_left hI.le h₄.le), W₃, hs, hv, he⟩
  have right_new : IsGraphPathWithEnds (M.path 1) (P 4) (M.right 1) R.rightEnd := by
    rw [hM₁]
    obtain ⟨hle, W₄, hs, hv, he⟩ := h₄
    exact ⟨le_subgraphUnion_right hI.le hle, W₄, hs, hv, he⟩
  have middle_new : IsGraphPathWithEnds (M.path 1) R.middleSection R.leftEnd R.rightEnd := by
    rw [hM₁]
    obtain ⟨_, Wm, hs, hv, he⟩ := R.middle_path
    exact ⟨(le_subgraphUnion_right h₃.le hmid.le).trans (le_subgraphUnion_left hI.le h₄.le), Wm, hs, hv, he⟩
  let R' : F'.RayPair :=
    { leftRay := R.leftRay
      rightRay := R.rightRay
      leftContact := R.leftContact
      rightContact := R.rightContact
      leftEnd := R.leftEnd
      rightEnd := R.rightEnd
      left_ray := preserve_ray R.left_ray (fun _ h => Or.inl (Or.inl (Or.inr h)))
        (Or.inl (Or.inr R.middle_path.left_mem))
      right_ray := preserve_ray R.right_ray (fun _ h => Or.inl (Or.inr h))
        (Or.inl (Or.inr R.middle_path.right_mem))
      distinct_ends := R.distinct_ends
      leftSection := P 3
      rightSection := P 4
      middleSection := R.middleSection
      left_path := left_new
      right_path := right_new
      middle_path := middle_new
      sections_disjoint := hd (by decide)
      left_inter := fun _ h => hPT h.2 (Or.inr h.1)
      right_inter := fun _ h => hPT h.2 (Or.inr h.1) }
  refine ⟨M, F', R', rfl, fun _ => hMos, source_eq, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hfixed 0
    · exact hfixed 1
    · exact hfixed 2
    · exact (hPV 3).symm
    · exact (hPV 4).symm
  · have new (i : Fin 5) : ∃ U : GraphWalk (P i) (R.roots i) (R.tips i),
        U.IsSimple ∧ U.support = List.ofFn (Λ.vertex i) := by
      obtain ⟨U, hs, hw⟩ := ordered_walk_on_walkSubgraph (W i)
        (hWs i) (hends i).1 (hends i).2
      exact ⟨U, hs, hw.trans (hW i)⟩
    intro i
    fin_cases i
    · exact hSpokeWalks 0 (by decide)
    · exact hSpokeWalks 1 (by decide)
    · exact hSpokeWalks 2 (by decide)
    · exact new 3
    · exact new 4

/-- Claim (2) of KNTW Lemma 4.16 for a crossing bump through the
circuit. Removing a same-spoke bridge shortens the chain by two while
preserving a geometric frame and both terminal sets. -/
theorem shorter_chain_of_same_spoke (hk : 3 ≤ k) (A : F.Arcs) (hcross : L.path 0 = A.crossingBump)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hrange : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (hends : ∀ i, Λ.vertex i 0 = R.roots i ∧ Λ.vertex i (Fin.last (Λ.length i)) = R.tips i)
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hOldWalk : ∀ i, ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun p : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex p.1 p.2)
    {x y : V} (hxS : x ∈ L.augmentationSources) (hyT : y ∈ R.targets)
    (hx : ∀ i j, Λ.vertex i j ≠ x) (hy : ∀ i j, Λ.vertex i j ≠ y)
    {l : List (V × V)} (hl : Λ.BridgeChain x y l)
    (hskip : ∀ l₁ l₂ l₃ a b, l = l₁ ++ (a :: l₂) ++ (b :: l₃) →
      (¬ Λ.Bridge a.1 b.2) ∧ (l₂ ≠ [] → ¬ Λ.Back a.2 b.1))
    {i : Fin 5} {p q : Fin (Λ.length i + 1)} (hmem : (Λ.vertex i p, Λ.vertex i q) ∈ l) :
    ∃ (Λ' : OrderedLinkage S.G L.augmentationSources R.targets 5) (m : List (V × V)),
      Λ'.BridgeChain x y m ∧ m.length + 2 = l.length ∧
      (∀ i, Λ'.vertex i 0 = R.roots i ∧ Λ'.vertex i (Fin.last (Λ'.length i)) = R.tips i) ∧
      (∀ i, ∃ T : GraphWalk S.G (Λ'.vertex i 0) (Λ'.vertex i (Fin.last (Λ'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (Λ'.vertex i)) ∧
      Function.Injective (fun p : (i : Fin 5) × Fin (Λ'.length i + 1) => Λ'.vertex p.1 p.2) ∧
      (∀ i j, Λ'.vertex i j ≠ x) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      ∃ (M : Leap S k) (F' : M.CircuitFrame) (R' : F'.RayPair),
        M.feet = L.feet ∧ (∀ i, i ≠ 1 → M.path i = L.path i) ∧
        M.augmentationSources = L.augmentationSources ∧ F'.cycle = F.cycle ∧
        R'.targets = R.targets ∧ R'.roots = R.roots ∧ R'.tips = R.tips ∧
        (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
        (∀ i, ∃ U : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
          U.IsSimple ∧ U.support = List.ofFn (Λ'.vertex i)) := by
  obtain ⟨Λ', m, hm, hshort, hother, hends', hwalk, hinj'⟩ :=
    OrderedLinkage.shorter_chain_of_same_spoke_bridge W hW hinj hx hy hl hskip hmem
  have hend (j : Fin 5) := And.intro ((hends' j).1.trans (hends j).1) ((hends' j).2.trans (hends j).2)
  have same (j : Fin 5) (hji : j ≠ i) : range (Λ'.vertex j) = V(R.paths j) := by
    rw [← hrange]
    ext z
    exact List.mem_ofFn.symm.trans (by rw [hother j hji]; exact List.mem_ofFn)
  have sameWalk (j : Fin 5) (hji : j ≠ i) :
      ∃ U : GraphWalk (R.paths j) (R.roots j) (R.tips j),
        U.IsSimple ∧ U.support = List.ofFn (Λ'.vertex j) := by
    rw [hother j hji]
    exact hOldWalk j
  have hx' (i : Fin 5) (j : Fin (Λ'.length i + 1)) : Λ'.vertex i j ≠ x := by
    intro he
    have hj := (Λ'.mem_source i j).mp (he.symm ▸ hxS)
    exact hx i 0 ((hends' i).1.symm.trans (hj ▸ he))
  have hy' (i : Fin 5) (j : Fin (Λ'.length i + 1)) : Λ'.vertex i j ≠ y := by
    intro he
    have hj := (Λ'.mem_target i j).mp (he.symm ▸ hyT)
    exact hy i (Fin.last (Λ.length i)) ((hends' i).2.symm.trans (hj ▸ he))
  refine ⟨Λ', m, hm, hshort, hend, hwalk, hinj', hx', hy', ?_⟩
  by_cases hi : i.val < 3
  · obtain ⟨F', R', hC, _, _, hT, hR, hE, hP, hWalk⟩ := R.exists_frame_of_rerouted_spokes hk hend hwalk hinj'
      (same 3 (fun e => by rw [← e] at hi; omega)) (same 4 (fun e => by rw [← e] at hi; omega))
      (fun j hj => sameWalk j (fun e => by have := congrArg Fin.val e; omega))
    exact ⟨L, F', R', rfl, fun _ _ => rfl, rfl, hC, hT, hR, hE, hP, hWalk⟩
  · apply R.exists_frame_of_rerouted_outer_sections hk A hcross hend hwalk hinj'
    · intro j
      have hji : firstThree j ≠ i := by
        intro e
        exact hi (e ▸ j.isLt : _)
      have h := same (firstThree j) hji
      fin_cases j <;> exact h
    · exact fun j hj => sameWalk j (fun e => hi ((congrArg Fin.val e) ▸ hj))

end Leap.CircuitFrame.RayPair

end Paper2.ExtKNTW18Leaps
