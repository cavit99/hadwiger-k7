module

public import Paper2.ExtKNTW18.Fans
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM02.DeletedComponents
import GraphMinor.GM09.Section10
import GraphMinor.GM09.Section10f
import GraphMinor.GM09.Section10g
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S : Society V E}

private theorem circuit_component_bound {m : ℕ} {C : Graph V E} (hc : IsGraphCircuit S.G C)
    {Z : Set V} (hZ : Z.Finite) (D : Fin m → Set V)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (havoid : ∀ i, Disjoint (D i) Z)
    (hstep : ∀ i {x y}, x ∈ D i → S.G.Adj x y → y ∉ Z → y ∈ D i) :
    {i | (V(C) ∩ D i).Nonempty}.ncard ≤ Z.ncard + 2 := by
  classical
  let seen (L : List V) := Finset.univ.filter fun i => ∃ z ∈ L, z ∈ D i
  let marked (L : List V) := (L.filter fun z => decide (z ∈ Z)).length
  have cons_seen (a : V) (L : List V) :
      seen (a :: L) = (seen [a]) ∪ seen L := by
    ext i
    simp only [seen, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨z, rfl | hz, h⟩
      · exact Or.inl ⟨z, rfl, h⟩
      · exact Or.inr ⟨z, hz, h⟩
    · rintro (⟨z, rfl, h⟩ | ⟨z, hz, h⟩)
      · exact ⟨z, Or.inl rfl, h⟩
      · exact ⟨z, Or.inr hz, h⟩
  have single (a : V) : (seen [a]).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hm (k : Fin m) : k ∈ seen [a] ↔ a ∈ D k := by simp [seen]
    by_contra hne
    exact Set.disjoint_left.mp (hdis hne) ((hm _).mp hi) ((hm _).mp hj)
  have empty {a : V} (ha : a ∈ Z) : seen [a] = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact Set.disjoint_left.mp (havoid i) (by simpa [seen] using hi) ha
  obtain ⟨hC, u, W, hs, _, hV, _⟩ := hc
  have walk_bound {a b : V} (T : GraphWalk C a b) :
      (seen T.support).card ≤ marked T.support + (if a ∈ Z then 0 else 1) := by
    induction T with
    | @nil v _ =>
      by_cases hv : v ∈ Z
      · simp [GraphWalk.support, empty hv]
      · simpa [GraphWalk.support, marked, hv] using single v
    | @cons a b c e he T ih =>
      rw [GraphWalk.support_cons, cons_seen]
      by_cases ha : a ∈ Z
      · rw [empty ha, Finset.empty_union]
        simp only [marked, List.filter_cons, ha, decide_true, List.length_cons, ↓reduceIte]
        dsimp only [marked] at ih
        exact ih.trans (by split_ifs <;> omega)
      · simp only [marked, List.filter_cons, ha, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hb : b ∈ Z
        · have hcard := Finset.card_union_le (seen [a]) (seen T.support)
          rw [ite_eq_left hb] at ih
          have ha' := single a
          dsimp only [marked] at ih
          omega
        · have hsub : seen [a] ⊆ seen T.support := by
            intro i hi
            have hai : a ∈ D i := by simpa [seen] using hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, T.start_mem_support,
              hstep i hai ⟨e, he.mono hC⟩ hb⟩
          rw [Finset.union_eq_right.mpr hsub]
          simpa [marked, hb] using ih
  have hcount : ((W.support.tail.filter fun z => decide (z ∈ Z))).length ≤ Z.ncard := by
    let L := W.support.tail.filter fun z => decide (z ∈ Z)
    have hnd : L.Nodup := hs.1.filter _
    have hsub : L.toFinset ⊆ hZ.toFinset := by
      intro z hz
      have hz' : z ∈ L := List.mem_toFinset.mp hz
      exact hZ.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp hz').2)
    have hle := Finset.card_le_card hsub
    rw [List.card_toFinset, List.dedup_eq_self.mpr hnd, ← ncard_coe_finset, Finite.coe_toFinset] at hle
    exact hle
  have hfull : marked W.support ≤ Z.ncard + 1 := by
    cases h : W.support with
    | nil => simp [marked]
    | cons v L =>
      simp only [h, List.tail_cons] at hcount
      by_cases hv : v ∈ Z
      · simpa [marked, hv] using Nat.succ_le_succ hcount
      · simpa [marked, hv] using hcount.trans (Nat.le_succ Z.ncard)
  have hseen : (↑(seen W.support) : Set (Fin m)) = {i | (V(C) ∩ D i).Nonempty} := by
    ext i
    simp [seen, hV, Set.nonempty_def]
  rw [← hseen, ncard_coe_finset]
  exact (walk_bound W).trans (by split_ifs <;> omega)

private theorem cross_of_fan_blades {m : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (hf : IsFan S x y u v P Q)
    (J : Finset (Fin m)) (hJ : 4 ≤ J.card) :
    ∃ i ∈ J, ∃ j ∈ J, ∃ R T : Graph V E, S.IsCross R T ∧ V(R) = V(P i) ∪ V(P j) := by
  classical
  let e := J.orderEmbOfCardLe hJ
  have he (i : Fin 4) : e i ∈ J := J.orderEmbOfCardLe_mem hJ i
  let f (i : Fin m) := if i = e 1 ∨ i = e 3 then v i else u i
  have hF := hf.2.1 f (fun i => by dsimp [f]; split_ifs <;> simp)
  have horder : S.Ω.IsClockwiseSeq [u (e 0), v (e 1), u (e 2), v (e 3)] := by
    have h01 := e.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have h03 := e.injective.ne (by decide : (0 : Fin 4) ≠ 3)
    have h21 := e.injective.ne (by decide : (2 : Fin 4) ≠ 1)
    have h23 := e.injective.ne (by decide : (2 : Fin 4) ≠ 3)
    have h' : S.Ω.IsClockwiseSeq [f (e 0), f (e 1), f (e 2), f (e 3)] :=
      clockwise_sublist_of_strictMono hF e.strictMono
    simpa [f, h01, h03, h21, h23] using h'
  have hU := hf.2.1 u (fun _ => Or.inl rfl)
  have hV := hf.2.1 v (fun _ => Or.inr rfl)
  have hUi : Function.Injective u := List.nodup_ofFn.mp hU.1
  have hVi : Function.Injective v := List.nodup_ofFn.mp hV.1
  have hu (i : Fin m) : u i ∈ S.Ω.bar := hU.2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hv (i : Fin m) : v i ∈ S.Ω.bar := hV.2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
  have h13 : e 1 ≠ e 3 := e.injective.ne (by decide)
  let R := subgraphUnion S.G (P (e 0)) (P (e 2))
  let T := subgraphUnion S.G (Q (e 1)) (Q (e 3))
  have hP := (hf.2.2.1 (e 0)).1.symm.subgraphUnion (hf.2.2.1 (e 2)).1
    (fan_arms_intersect_at_hub hf h02).1
  have hQ := (hf.2.2.1 (e 1)).2.1.symm.subgraphUnion (hf.2.2.1 (e 3)).2.1
    (fan_arms_intersect_at_hub hf h13).2
  have hdis : Disjoint V(R) V(T) := by
    rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, disjoint_union_left]
    exact ⟨disjoint_union_right.mpr ⟨fan_arms_disjoint hf (e.injective.ne (by decide : (0 : Fin 4) ≠ 1)),
        fan_arms_disjoint hf (e.injective.ne (by decide : (0 : Fin 4) ≠ 3))⟩,
      disjoint_union_right.mpr ⟨fan_arms_disjoint hf (e.injective.ne (by decide : (2 : Fin 4) ≠ 1)),
        fan_arms_disjoint hf (e.injective.ne (by decide : (2 : Fin 4) ≠ 3))⟩⟩
  exact ⟨e 0, he 0, e 2, he 2, R, T, ⟨hdis, _, _, _, _,
    ⟨hP, hUi.ne h02, hu _, hu _⟩, ⟨hQ, hVi.ne h13, hv _, hv _⟩, Or.inl horder⟩, rfl⟩

/-- For either hub of a fan, at most three of its arms can miss a specified
ring. Four such arms would give a cross with one path missing that ring. -/
theorem fan_arms_avoiding_ring_bound {U : Society V E} {N : Neighborhood V E}
    (hc : S.IsComposition U N) (hr : N.IsRural) {F : Presentation N}
    {s : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest F C) (i : Fin s)
    {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (hf : IsFan S x y u v P Q) : {k | Disjoint V(P k) V(C i)}.ncard ≤ 3 := by
  classical
  let J := Finset.univ.filter fun k : Fin m => Disjoint V(P k) V(C i)
  have hset : (↑J : Set (Fin m)) = {k | Disjoint V(P k) V(C i)} := by ext k; simp [J]
  rw [← hset, ncard_coe_finset]
  by_contra! hmany
  obtain ⟨k, hk, l, hl, R, T, hcross, hR⟩ := cross_of_fan_blades hf J hmany
  obtain ⟨z, hzR, hzC⟩ := (cross_meets_each_ring hcross hc hr hC i).1
  rw [hR] at hzR
  exact hzR.elim (fun hp => Set.disjoint_left.mp (Finset.mem_filter.mp hk).2 hp hzC)
    (fun hp => Set.disjoint_left.mp (Finset.mem_filter.mp hl).2 hp hzC)

private theorem cross_avoiding_boundary_fan_hubs_left {s m : ℕ} (hs : 7 ≤ s) (hm : 15 ≤ m)
    (hn : IsNestedSociety S s) {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (hf : IsFan S x y u v P Q) (hx : x ∈ S.Ω.bar) :
    ∃ A B, S.IsCross A B ∧ Disjoint (V(A) ∪ V(B)) (({x, y} : Set V) ∩ S.Ω.bar) := by
  classical
  obtain ⟨U, N, hc, hr, hn, hbar⟩ := (hn.mono hs).exists_composition_disjoint_bar (by decide)
  let bad := Finset.univ.filter fun i : Fin m => Disjoint V(P i) V(U.G)
  have hbad : bad.card ≤ 3 := by
    by_contra! hm
    obtain ⟨i, hi, j, hj, A, B, hab, hV⟩ := cross_of_fan_blades hf bad hm
    obtain ⟨z, hz, hzc⟩ := (cross_meets_core hab hc hr).1
    rw [hV] at hz
    exact hz.elim (fun h => Set.disjoint_left.mp (Finset.mem_filter.mp hi).2 h hzc)
      (fun h => Set.disjoint_left.mp (Finset.mem_filter.mp hj).2 h hzc)
  let good := Finset.univ \ bad
  have hgood : 12 ≤ good.card := by
    simp only [good, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let e := good.orderEmbOfCardLe hgood
  let X := Set.range (u ∘ e)
  have hu := hf.2.1 u (fun _ => Or.inl rfl)
  have hXcard : X.ncard = 12 := by
    rw [ncard_range_of_injective ((List.nodup_ofFn.mp hu.1).comp e.injective), Nat.card_fin]
  have hfeet (i : Fin 12) : u (e i) ∈ N.Ω.bar :=
    hc.2.1.symm ▸ hu.2.1 _ (List.mem_ofFn.mpr ⟨e i, rfl⟩)
  have tail (i : Fin 12) : ∃ L : Graph V E, ∃ z ∈ N.Ω₀.bar,
      V(L) ⊆ V(P (e i)) \ {x, y} ∧
      IsFromToPathWithEnds N.G L N.Ω.bar N.Ω₀.bar (u (e i)) z := by
    have hi := (Finset.mem_sdiff.mp (good.orderEmbOfCardLe_mem hgood i)).2
    have hhit : ¬ Disjoint V(P (e i)) V(U.G) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨z, hz, hzU⟩ := Set.not_disjoint_iff.mp hhit
    have hzx : z ≠ x := fun he => Set.disjoint_left.mp hbar (he ▸ hzU) hx
    have hp := (hf.2.2.1 (e i)).1
    obtain ⟨L, R, hLP, _, hl, hR, _, hinter, _⟩ := hp.symm.exists_split_at hz
    have hxl : x ∉ V(L) := by
      intro hh
      have h := show x ∈ V(L) ∩ V(R) from ⟨hh, hR.right_mem⟩
      exact hzx (mem_singleton_iff.mp (hinter ▸ h)).symm
    obtain ⟨a, ha, b, hb, T, hTL, ht⟩ := (hl.mono hp.le).exists_isFromToPathWithEnds
      (hfeet i) hzU
    have ha' : a = u (e i) := by
      have h := (hf.2.2.1 (e i)).2.2.2.2.1
        ⟨hLP.vertexSet_mono (hTL.vertexSet_mono ht.1.left_mem), hc.2.1 ▸ ha⟩
      exact h.resolve_left (fun he => hxl (he ▸ hTL.vertexSet_mono ht.1.left_mem))
    subst a
    have hb' : b ∈ V(N.G) := by
      obtain ⟨w, hwT, hwN, hwU⟩ := exists_mem_inter_of_isGraphPathWithEnds
        (IsGraphSeparation.symm hc.1.1) ht.1 (N.bar_subset (hfeet i)) hb
      have he : w = b := mem_singleton_iff.mp
        (ht.2.2 ▸ (show w ∈ V(T) ∩ V(U.G) from ⟨hwT, hwU⟩))
      exact he ▸ hwN
    have htN : T ≤ N.G := ht.1.le_right_of_inter_subset hc.1.1
      (fun w hw => ht.2.2 ▸ (show w ∈ V(T) ∩ V(U.G) from ⟨hw.1, hw.2.1⟩))
      (N.bar_subset (hfeet i)) hb'
    have hb₀ : b ∈ N.Ω₀.bar := hc.2.2.1.symm ▸ (hc.2.2.2.symm ▸ ⟨hb, hb'⟩)
    have hinner : V(T) ∩ N.Ω₀.bar = {b} := by
      refine Subset.antisymm (fun w hw => ht.2.2 ▸ ?_) (singleton_subset_iff.mpr ⟨ht.1.right_mem, hb₀⟩)
      exact ⟨hw.1, U.bar_subset (hc.2.2.1 ▸ hw.2)⟩
    have hTp : V(T) ⊆ V(P (e i)) := hTL.vertexSet_mono.trans hLP.vertexSet_mono
    refine ⟨T, b, hb₀, fun w hw => ?_, ht.1.of_le htN, ht.2.1, hinner⟩
    exact ⟨hTp hw, ((hf.2.2.1 (e i)).2.2.1 ⟨hTp hw, fun he => hxl (he ▸ hTL.vertexSet_mono hw)⟩).2⟩
  choose L z hz hsub hL using tail
  have hX : N.IsLinked X := by
    refine ⟨range_subset_iff.mpr hfeet, fun i => L (Fin.cast hXcard i), ?_, ?_⟩
    · intro i
      exact ⟨_, mem_range_self (Fin.cast hXcard i), _, hz _, hL _⟩
    · intro i j hij
      have he : e (Fin.cast hXcard i) ≠ e (Fin.cast hXcard j) :=
        e.injective.ne ((Fin.cast_injective hXcard).ne hij)
      exact (hf.2.2.2 he).mono
        ((hsub _).trans (sdiff_subset_sdiff_left subset_union_left))
        ((hsub _).trans (sdiff_subset_sdiff_left subset_union_left))
  obtain ⟨_, _, _, _, A, B, hab, _⟩ :=
    cross_of_fan_blades hf Finset.univ (by simpa using (show 4 ≤ m by omega))
  obtain ⟨C, D, hcd, hsub⟩ := cross_with_boundary_in_linked_set hab hc hn hX hXcard.ge
  refine ⟨C, D, hcd, Set.disjoint_left.mpr ?_⟩
  rintro w hw ⟨wh, hwb⟩
  obtain ⟨i, rfl⟩ := hsub ⟨hw, hwb⟩
  exact (hf.2.2.1 (e i)).2.2.2.2.2.2.1 wh

/-- The feet of a large boundary-hub fan can support a cross avoiding
every boundary hub. The two paths can still meet an interior hub. -/
theorem cross_avoiding_boundary_fan_hubs {s m : ℕ} (hs : 7 ≤ s) (hm : 15 ≤ m)
    (hn : IsNestedSociety S s) {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (hf : IsFan S x y u v P Q) (hxy : x ∈ S.Ω.bar ∨ y ∈ S.Ω.bar) :
    ∃ A B, S.IsCross A B ∧ Disjoint (V(A) ∪ V(B)) (({x, y} : Set V) ∩ S.Ω.bar) := by
  rcases hxy with hx | hy
  · exact cross_avoiding_boundary_fan_hubs_left hs hm hn hf hx
  · have hf' : IsFan S y x v u Q P := by
      refine ⟨hf.1.symm, fun a ha => hf.2.1 a (fun i => (ha i).symm), ?_, ?_⟩
      · intro i
        obtain ⟨hp, hq, hpv, hqv, hpb, hqb, hu, hv⟩ := hf.2.2.1 i
        simpa only [pair_comm y x] using And.intro hq ⟨hp, hqv, hpv, hqb, hpb, hv, hu⟩
      · intro i j hij
        simpa only [union_comm (V(Q i)) (V(P i)), union_comm (V(Q j)) (V(P j)), pair_comm y x]
          using hf.2.2.2 hij
    simpa only [pair_comm y x] using cross_avoiding_boundary_fan_hubs_left hs hm hn hf' hy

/-- A sufficiently large fan with a common foot on each blade cannot have its
blades in distinct components off `Z` if the society has at least three rings.
Choose a ring missing both hubs. At most `|Z| + 2` blades meet it, and four of
the remaining blades yield a cross with a path avoiding that ring. -/
theorem no_large_component_fan_of_isNested {m s : ℕ} (hs : 3 ≤ s) (hn : IsNestedSociety S s)
    {x y : V} {a : Fin m → V} {P Q : Fin m → Graph V E} (hf : IsFan S x y a a P Q)
    {Z : Set V} (hZ : Z.Finite) (hm : Z.ncard + 5 < m) (D : Fin m → Set V)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) (havoid : ∀ i, Disjoint (D i) Z)
    (hstep : ∀ i {u v}, u ∈ D i → S.G.Adj u v → v ∉ Z → v ∈ D i)
    (hD : ∀ i, (V(P i) ∪ V(Q i)) \ {x, y} ⊆ D i) : False := by
  classical
  obtain ⟨U, N, hc, hr, F, C, hC⟩ := hn.exists_composition
  have hex : ∃ i, Disjoint V(C i) ({x, y} : Set V) := by
    by_contra! hnone
    have hpick (i : Fin s) : ∃ z, z ∈ V(C i) ∧ z ∈ ({x, y} : Set V) :=
      not_disjoint_iff.mp (hnone i)
    choose z hzC hz using hpick
    have hinj : Function.Injective z := by
      intro i j he
      by_contra hne
      exact Set.disjoint_left.mp (hC.2.1 hne) (hzC i) (he.symm ▸ hzC j)
    have hcard := ncard_le_ncard (range_subset_iff.mpr hz) ((finite_singleton y).insert x)
    rw [ncard_range_of_injective hinj, Nat.card_fin, ncard_pair hf.1] at hcard
    omega
  obtain ⟨i, hring⟩ := hex
  let B := Finset.univ.filter fun k : Fin m => (V(C i) ∩ D k).Nonempty
  let J := Finset.univ \ B
  have hB : B.card ≤ Z.ncard + 2 := by
    have hset : (↑B : Set (Fin m)) = {k | (V(C i) ∩ D k).Nonempty} := by ext k; simp [B]
    rw [← ncard_coe_finset, hset]
    exact circuit_component_bound ⟨(hC.1 i).1.trans hc.1.1.2.1, (hC.1 i).2⟩ hZ D hdis havoid hstep
  have hJ : 4 ≤ J.card := by
    simp only [J, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have miss {k : Fin m} (hk : k ∈ J) {z : V} (hz : z ∈ V(C i))
      (hmem : z ∈ V(P k) ∪ V(Q k)) : False :=
    (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz,
      hD k ⟨hmem, Set.disjoint_left.mp hring hz⟩⟩)
  obtain ⟨k, hk, l, hl, R, T, hcross, hR⟩ := cross_of_fan_blades hf J hJ
  obtain ⟨z, hmem, hz⟩ := (cross_meets_each_ring hcross hc hr hC i).1
  rw [hR] at hmem
  exact hmem.elim (fun hp => miss hk hz (Or.inl hp)) (fun hp => miss hl hz (Or.inl hp))

/-- In a nested society, a set meeting every bump bounds the number of
boundary vertices with at least two distinct neighbours other than themselves. -/
theorem nested_bump_transversal_degree_bound {s n : ℕ} (hs : 3 ≤ s)
    (hn : IsNestedSociety S s) (hc : S.IsKConnected 3)
    {t : Fin n → V} {X : Fin n → Graph V E} (h : S.IsLinearDecomposition t X)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hhit : ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty) :
    (boundaryWithTwoNeighbours S).ncard ≤ Z.ncard + (Z.ncard + 5) * (Z.ncard * Z.ncard) := by
  by_contra! hmany
  let m := Z.ncard + 6
  have hm : Z.ncard + 5 < m := by omega
  have hcount : Z.ncard + (m - 1) * (Z.ncard * Z.ncard) < (boundaryWithTwoNeighbours S).ncard := hmany
  obtain ⟨x, y, a, P, Q, hf, hD, hdis⟩ :=
    component_fan_of_bump_transversal (by omega) h hZ hc hhit hcount
  let D (i : Fin m) := GM02.deletedComponent S.G Z (a i)
  have hav (i : Fin m) : Disjoint (D i) Z := Set.disjoint_left.mpr fun _ hv => hv.1.2
  have hstep (i : Fin m) {u v : V} (hu : u ∈ D i) (huv : S.G.Adj u v) (hv : v ∉ Z) : v ∈ D i := by
    obtain ⟨e, he⟩ := huv
    exact ⟨⟨he.right_mem, hv⟩, hu.2.tail ⟨e, he, hu.1, he.right_mem, hv⟩⟩
  exact no_large_component_fan_of_isNested hs hn hf (S.finite_V.subset hZ) hm D hdis hav hstep hD

/-- In a nested society, bounded-depth packing gives a turtle or ordered
regions in the cross-free vertex deletion. The degree bound excludes the
small-transversal case without a fan case analysis. -/
theorem turtle_or_cross_free_bump_regions_packing_of_isNested {s d r N q k p : ℕ}
    (hs : 3 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 3) (hcos : IsCosmopolitan S k)
    (hd : S.HasLinearDecompositionOfDepthLE d)
    (hq : 8 * d + p ≤ q) (hpos : 0 < q) (hN : intersectionSelectionBound (4 * d) (2 * r) ≤ N)
    (hk : let z := 4 * d + (N * q - 1) * (4 * d); z + (z + 5) * (z * z) < k) :
    HasTurtle S ∨
      ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧ ∃ U : Society V E,
        U.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ U.Ω ∧
        U.HasLinearDecompositionOfDepthLE (2 * d) ∧
        (¬ ∃ P Q, U.IsCross P Q) ∧ HasDisjointBumpRegionsPacking U (4 * d) r p := by
  dsimp only at hk
  have hcount := hk.trans_le (hcos.le_boundaryWithTwoNeighbours (by omega))
  have hpack (U : Society V E) (hU : U.HasLinearDecompositionOfDepthLE (2 * d)) :
      HasDisjointBumpRegionsPacking U (4 * d) r p ∨
        ∃ Z ⊆ V(U.G), Z.ncard ≤ (N * q - 1) * (4 * d) ∧
          ∀ P a b, IsBump U P a b → (V(P) ∩ Z).Nonempty := by
    have hN' : intersectionSelectionBound (2 * (2 * d)) (2 * r) ≤ N := by
      rwa [show 2 * (2 * d) = 4 * d by omega]
    simpa only [show 2 * (2 * d) = 4 * d by omega] using
      disjoint_ordered_bump_regions_packing_or_small_transversal hU
        (by omega : 4 * (2 * d) + p ≤ q) hpos hN'
  rcases turtle_or_transversal_or_cross_free_from_bumps hd (by omega) hpack with ht | hZ | hU
  · exact Or.inl ht
  · obtain ⟨Z, hZG, hZcard, hhit⟩ := hZ
    obtain ⟨n, t, X, hlin, _⟩ := hd
    have hb := nested_bump_transversal_degree_bound hs hn hc hlin hZG hhit
    have hle := Nat.add_le_add hZcard
      (Nat.mul_le_mul (Nat.add_le_add_right hZcard 5) (Nat.mul_le_mul hZcard hZcard))
    exact (hcount.not_ge (hb.trans hle)).elim
  · exact Or.inr hU

/-- The nested packing with a single bump in each region. -/
theorem turtle_or_cross_free_bump_regions_of_isNested {s d r N q k : ℕ}
    (hs : 3 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 3) (hcos : IsCosmopolitan S k)
    (hd : S.HasLinearDecompositionOfDepthLE d)
    (hq : 8 * d < q) (hN : intersectionSelectionBound (4 * d) (2 * r) ≤ N)
    (hk : let z := 4 * d + (N * q - 1) * (4 * d); z + (z + 5) * (z * z) < k) :
    HasTurtle S ∨
      ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧ ∃ U : Society V E,
        U.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ U.Ω ∧
        U.HasLinearDecompositionOfDepthLE (2 * d) ∧
        (¬ ∃ P Q, U.IsCross P Q) ∧ HasDisjointBumpRegions U (4 * d) r := by
  rcases turtle_or_cross_free_bump_regions_packing_of_isNested (q := q) hs hn hc hcos hd
      (p := 1) (by omega) (by omega) hN hk with ht | hU
  · exact Or.inl ht
  · obtain ⟨Z, hZ, hcard, U, hUG, hΩ, hd, hcross, hp⟩ := hU
    exact Or.inr ⟨Z, hZ, hcard, U, hUG, hΩ, hd, hcross, hp.one⟩

end Paper2.ExtKNTW18
