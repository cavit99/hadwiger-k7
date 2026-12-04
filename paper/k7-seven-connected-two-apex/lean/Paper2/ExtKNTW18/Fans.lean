module

public import Paper2.ExtKNTW18.CrossCover
public import Paper2.ExtKNTW18.BumpRegions
public import GraphMinor.GM02.BranchRegions
import Paper2.ExtKNTW18.ConsecutiveCrosses
import Paper2.ExtKNTW18.Cosmopolitan
import Paper2.ExtKNTW18.BoundaryLoops
import GraphMinor.GM01.GraphSeparators
import GraphMinor.GM01.SubdivisionConnected
import GraphMinor.GM02.DeletedComponents
import GraphMinor.GM02.Separation
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section6
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10e
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph Relation GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {S : Society V E}

/-- The two arms of each blade of a fan, with their hubs and boundary feet. -/
def IsFan (S : Society V E) {m : ℕ} (x y : V) (u v : Fin m → V) (P Q : Fin m → Graph V E) : Prop :=
  x ≠ y ∧
  (∀ a : Fin m → V, (∀ i, a i = u i ∨ a i = v i) → S.Ω.IsClockwiseSeq (List.ofFn a)) ∧
  (∀ i, IsGraphPathWithEnds S.G (P i) x (u i) ∧ IsGraphPathWithEnds S.G (Q i) y (v i) ∧
    V(P i) \ {x} ⊆ V(S.G) \ {x, y} ∧ V(Q i) \ {y} ⊆ V(S.G) \ {x, y} ∧
    V(P i) ∩ S.Ω.bar ⊆ {x, u i} ∧ V(Q i) ∩ S.Ω.bar ⊆ {y, v i} ∧
    u i ∉ ({x, y} : Set V) ∧ v i ∉ ({x, y} : Set V)) ∧
  Pairwise (fun i j => Disjoint ((V(P i) ∪ V(Q i)) \ {x, y}) ((V(P j) ∪ V(Q j)) \ {x, y}))

/-- A fan with the specified number of blades. -/
def HasFan (S : Society V E) (m : ℕ) : Prop :=
  ∃ (x y : V) (u v : Fin m → V) (P Q : Fin m → Graph V E), IsFan S x y u v P Q

private def componentNeighbours (G : Graph V E) (Z : Set V) (a : V) : Set V :=
  {z ∈ Z | ∃ w ∈ GM02.deletedComponent G Z a, G.Adj w z}

private theorem component_boundary_unique {Z : Set V}
    (hhit : ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty)
    {a : V} (ha : a ∈ S.Ω.bar \ Z) :
    S.Ω.bar ∩ GM02.deletedComponent S.G Z a ⊆ {a} := by
  rintro b ⟨hb, hbc⟩
  by_contra hne
  obtain ⟨P, hP⟩ := GM01.exists_path_of_adj_reachable (show a ∈ V(S.G) \ Z from
    ⟨S.bar_subset ha.1, ha.2⟩) hbc.2
  let Y := S.Ω.bar ∩ V(P)
  let U : Society V E := ⟨P, S.Ω.restrict Y inter_subset_left,
    S.finite_V.subset (hP.le.trans (deleteVertices_le S.G Z)).vertexSet_mono,
    S.finite_E.subset (hP.le.trans (deleteVertices_le S.G Z)).edgeSet_mono,
    by rw [S.Ω.restrict_bar]; exact inter_subset_right⟩
  have hUY : U.Ω.bar = Y := S.Ω.restrict_bar (inter_subset_left : Y ⊆ S.Ω.bar)
  have hcard : 2 ≤ U.Ω.bar.ncard := by
    rw [hUY]
    have hp : ({a, b} : Set V) ⊆ Y :=
      pair_subset ⟨ha.1, hP.left_mem⟩ ⟨hb, hP.right_mem⟩
    simpa only [ncard_pair (Ne.symm hne)] using
      ncard_le_ncard hp (S.Ω.finite_bar.subset inter_subset_left)
  obtain ⟨u, hu, v, hv, huv, Q, hQ, havoid⟩ :=
    exists_path_avoiding_bar_diff U hP.isGraphConnected hcard
  have hbump : IsBump S Q u v := by
    refine ⟨⟨hQ.mono (hP.le.trans (deleteVertices_le S.G Z)), huv,
      (hUY ▸ hu).1, (hUY ▸ hv).1⟩, ?_⟩
    rintro x ⟨hxQ, hxS⟩
    by_contra hn
    exact Set.disjoint_left.mp havoid
      ⟨hUY.symm ▸ And.intro hxS (hQ.le.vertexSet_mono hxQ), hn⟩ hxQ
  obtain ⟨z, hzQ, hzZ⟩ := hhit Q u v hbump
  exact (hP.le.vertexSet_mono (hQ.le.vertexSet_mono hzQ)).2 hzZ

private theorem component_adj_closed {G : Graph V E} {Z : Set V} {a x y : V}
    (hx : x ∈ GM02.deletedComponent G Z a) (hxy : G.Adj x y) (hy : y ∉ Z) :
    y ∈ GM02.deletedComponent G Z a := by
  obtain ⟨e, he⟩ := hxy
  exact ⟨⟨he.right_mem, hy⟩, hx.2.tail ⟨e, he, hx.1, he.right_mem, hy⟩⟩

private theorem two_component_neighbours {Z : Set V} (hZS : Z ⊆ V(S.G))
    (hc : S.IsKConnected 3) (hhit : ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty)
    {a : V} (ha : a ∈ S.Ω.bar \ Z) (hdeg : 2 ≤ {w | S.G.Adj a w ∧ w ≠ a}.ncard) :
    2 ≤ (componentNeighbours S.G Z a).ncard := by
  let C := GM02.deletedComponent S.G Z a
  let N := componentNeighbours S.G Z a
  have haC : a ∈ C := ⟨⟨S.bar_subset ha.1, ha.2⟩, .refl⟩
  have hCN : Disjoint C N := Set.disjoint_left.mpr fun _ hC hN => hC.1.2 hN.1
  by_cases he : C ⊆ {a}
  · apply hdeg.trans
    apply ncard_le_ncard _ (S.finite_V.subset (fun _ h => hZS h.1))
    rintro w ⟨hw, hwa⟩
    refine ⟨?_, a, haC, hw⟩
    by_contra hn
    exact hwa (he (component_adj_closed haC hw hn))
  · obtain ⟨w, hwC, hwa⟩ := Set.not_subset.mp he
    let B := N ∪ {a}
    let A := C \ {a}
    let D := (V(S.G) \ B) \ A
    have hBG : B ⊆ V(S.G) := union_subset (fun _ h => hZS h.1) (singleton_subset_iff.mpr
      (S.bar_subset ha.1))
    have hAsub : A ⊆ V(S.G) \ B := fun _ hx =>
      ⟨hx.1.1.1, fun hn => hn.elim (Set.disjoint_left.mp hCN hx.1) hx.2⟩
    have hcover : A ∪ D = V(S.G) \ B := union_sdiff_cancel hAsub
    have stay {u v : V} (hreach : ReflTransGen (S.G.induce (V(S.G) \ B)).Adj u v)
        (hu : u ∈ A) : v ∈ A := by
      induction hreach with
      | refl => exact hu
      | @tail b c _ hbc ih =>
        obtain ⟨e, hl, _, hc⟩ := hbc
        by_cases hcZ : c ∈ Z
        · exact (hc.2 (Or.inl ⟨hcZ, b, ih.1, e, hl⟩)).elim
        · exact ⟨component_adj_closed ih.1 ⟨e, hl⟩ hcZ, fun he => hc.2 (Or.inr he)⟩
    have hsep : GM02.Separates S.G B A D :=
      fun _ hu _ hv _ _ hreach => hv.2 (stay hreach hu)
    obtain ⟨L, R, hLR, hL, hR⟩ := GM02.exists_separation_of_partition hBG hcover hsep
    have hVR : S.Ω.bar ⊆ V(R) := by
      intro v hv
      rw [hR]
      by_cases hvB : v ∈ B
      · exact Or.inl hvB
      · refine Or.inr ⟨⟨S.bar_subset hv, hvB⟩, fun hvA => ?_⟩
        exact hvA.2 (component_boundary_unique hhit ha ⟨hv, hvA.1⟩)
    have horder : (V(L) ∩ V(R)).ncard = B.ncard := by
      rw [hL, hR, ← union_inter_distrib_left]
      simp [D]
    by_contra! hsmall
    change N.ncard < 2 at hsmall
    apply hc 2 (by decide) L R
    refine ⟨⟨hLR, hVR⟩, ?_, ?_⟩
    · rw [horder]
      exact (ncard_union_le _ _).trans (by rw [ncard_singleton]; omega)
    · intro hEq
      have hwR : w ∈ V(R) := hEq ▸ hwC.1.1
      rw [hR] at hwR
      exact hwR.elim (fun hn => (hn.elim (Set.disjoint_left.mp hCN hwC) hwa))
        (fun hn => hn.2 ⟨hwC, hwa⟩)

private theorem hub_path {Z : Set V} {a z : V} (ha : a ∈ V(S.G) \ Z)
    (hz : z ∈ componentNeighbours S.G Z a) :
    ∃ P, IsGraphPathWithEnds S.G P z a ∧ V(P) \ {z} ⊆ GM02.deletedComponent S.G Z a := by
  obtain ⟨hzZ, w, hw, e, he⟩ := hz
  obtain ⟨P, hP⟩ := GM01.exists_path_of_adj_reachable ha hw.2
  have hsub : V(P) ⊆ GM02.deletedComponent S.G Z a := by
    intro b hb
    refine ⟨hP.le.vertexSet_mono hb, ?_⟩
    exact ReflTransGen.mono (fun _ _ h => by
      obtain ⟨e, he⟩ := h
      exact ⟨e, he.mono hP.le⟩) a b
      ((GM01.graphConnected_of_isGraphPath hP).2 a hP.left_mem b hb)
  obtain ⟨W, hW, hVP, _⟩ := hP.2
  obtain ⟨W', hW'⟩ := exists_walk_up_of_le (hP.le.trans (deleteVertices_le S.G Z)) W
  let R := GraphWalk.cons he.symm W'.reverse
  have hr : R.IsSimple := by
    change (z :: W'.reverse.support).Nodup
    rw [GraphWalk.support_reverse, hW'.1, List.nodup_cons, List.nodup_reverse, List.mem_reverse]
    exact ⟨fun hzW => (hsub (hVP.symm ▸ hzW)).1.2 hzZ, hW⟩
  refine ⟨walkSubgraph R, isGraphPathWithEnds_walkSubgraph hr, ?_⟩
  intro b hb
  have hmem : b ∈ z :: W'.reverse.support := by
    have hb' := hb.1
    rw [vertexSet_walkSubgraph] at hb'
    exact hb'
  rcases List.mem_cons.mp hmem with he | hbW
  · exact (hb.2 he).elim
  · rw [GraphWalk.support_reverse, hW'.1, List.mem_reverse] at hbW
    exact hsub (hVP.symm ▸ hbW)

private theorem distinct_boundary_components {Z : Set V}
    (hhit : ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty)
    {a b : V} (ha : a ∈ S.Ω.bar \ Z) (hb : b ∈ S.Ω.bar \ Z) (hne : a ≠ b) :
    Disjoint (GM02.deletedComponent S.G Z a) (GM02.deletedComponent S.G Z b) := by
  apply Set.disjoint_left.mpr
  intro w hw₁ hw₂
  have he := (GM02.deletedComponent_eq_of_reachable hw₁.2).trans
    (GM02.deletedComponent_eq_of_reachable hw₂.2).symm
  have hbC : b ∈ GM02.deletedComponent S.G Z b := ⟨⟨S.bar_subset hb.1, hb.2⟩, .refl⟩
  exact hne (component_boundary_unique hhit ha ⟨hb.1, he.symm ▸ hbC⟩).symm

/-- Boundary vertices with two distinct neighbours other than themselves. -/
def boundaryWithTwoNeighbours (S : Society V E) : Set V :=
  {v ∈ S.Ω.bar | 2 ≤ {w | S.G.Adj v w ∧ w ≠ v}.ncard}

/-- The fan extracted from a bump transversal has a common foot in each
blade. Its arms, apart from the hubs, lie in distinct deleted components. -/
theorem component_fan_of_bump_transversal {m : ℕ} (hm : 1 ≤ m)
    {n : ℕ} {t : Fin n → V} {X : Fin n → Graph V E} (h : S.IsLinearDecomposition t X)
    {Z : Set V} (hZS : Z ⊆ V(S.G)) (hc : S.IsKConnected 3)
    (hhit : ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty)
    (hmany : Z.ncard + (m - 1) * (Z.ncard * Z.ncard) < (boundaryWithTwoNeighbours S).ncard) :
    ∃ (x y : V) (a : Fin m → V) (P Q : Fin m → Graph V E), IsFan S x y a a P Q ∧
      (∀ i, (V(P i) ∪ V(Q i)) \ {x, y} ⊆ GM02.deletedComponent S.G Z (a i)) ∧
      Pairwise (fun i j => Disjoint (GM02.deletedComponent S.G Z (a i))
        (GM02.deletedComponent S.G Z (a j))) := by
  classical
  let A := boundaryWithTwoNeighbours S
  change Z.ncard + (m - 1) * (Z.ncard * Z.ncard) < A.ncard at hmany
  have hAf : A.Finite := S.finite_V.subset (fun _ h => S.bar_subset h.1)
  have hfZ := S.finite_V.subset hZS
  have hsum := ncard_inter_add_ncard_sdiff_eq_ncard A Z hAf
  have hinter := ncard_le_ncard (inter_subset_right : A ∩ Z ⊆ Z) hfZ
  have hcount : (m - 1) * (Z.ncard * Z.ncard) < (A \ Z).ncard := by omega
  let I := Finset.univ.filter fun i : Fin n => t i ∈ A \ Z
  have hmI (i : Fin n) : i ∈ I ↔ t i ∈ A \ Z := by simp [I]
  have hcardI : I.card = (A \ Z).ncard := by
    have he : (↑(I.image t) : Set V) = A \ Z := by
      ext a
      constructor
      · intro ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact (hmI i).mp hi
      · intro ha
        obtain ⟨i, rfl⟩ := h.range_t.symm ▸ ha.1.1
        exact Finset.mem_image.mpr ⟨i, (hmI i).mpr ha, rfl⟩
    rw [← he, ncard_coe_finset, Finset.card_image_of_injective I h.injective_t]
  have good (i : I) : t (i : Fin n) ∈ S.Ω.bar \ Z :=
    ⟨((hmI i).mp i.property).1.1, ((hmI i).mp i.property).2⟩
  have pick (i : I) : ∃ x y : V, x ∈ componentNeighbours S.G Z (t i) ∧
      y ∈ componentNeighbours S.G Z (t i) ∧ x ≠ y := by
    have hge := two_component_neighbours hZS hc hhit (good i) ((hmI i).mp i.property).1.2
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (by omega : (componentNeighbours S.G Z (t i)).ncard ≠ 0)
    obtain ⟨y, hy, hne⟩ := exists_ne_of_one_lt_ncard (by omega : 1 < (componentNeighbours S.G Z (t i)).ncard) x
    exact ⟨x, y, hx, hy, hne.symm⟩
  choose z₁ z₂ hz₁ hz₂ hz using pick
  let f (i : I) := (z₁ i, z₂ i)
  let K := hfZ.toFinset ×ˢ hfZ.toFinset
  have hmaps (i : I) (_ : i ∈ Finset.univ) : f i ∈ K :=
    Finset.mem_product.mpr ⟨hfZ.mem_toFinset.mpr (hz₁ i).1, hfZ.mem_toFinset.mpr (hz₂ i).1⟩
  have hlt : K.card * (m - 1) < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ, Fintype.card_coe, hcardI, Finset.card_product, ← ncard_coe_finset,
      Finite.coe_toFinset, mul_comm]
    exact hcount
  obtain ⟨xy, _, hfiber⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  let J := ((Finset.univ : Finset I).filter fun i => f i = xy).image Subtype.val
  have hJ : m ≤ J.card := by
    dsimp only [J]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    omega
  let e := J.orderEmbOfCardLe hJ
  have hb (i : Fin m) : ∃ j : I, j.val = e i ∧ f j = xy := by
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp (J.orderEmbOfCardLe_mem hJ i)
    exact ⟨j, hje, (Finset.mem_filter.mp hj).2⟩
  choose j hje hj using hb
  have hxy : xy.1 ≠ xy.2 := hj ⟨0, by omega⟩ ▸ hz (j ⟨0, by omega⟩)
  let a (i : Fin m) := t (e i)
  have ha (i : Fin m) : a i ∈ S.Ω.bar \ Z := by
    simpa only [a, ← hje i] using good (j i)
  have hx (i : Fin m) : xy.1 ∈ componentNeighbours S.G Z (a i) := by
    dsimp only [a]
    rw [← hje i, ← hj i]
    exact hz₁ (j i)
  have hy (i : Fin m) : xy.2 ∈ componentNeighbours S.G Z (a i) := by
    dsimp only [a]
    rw [← hje i, ← hj i]
    exact hz₂ (j i)
  have arm {z : V} {i : Fin m} (hz : z ∈ componentNeighbours S.G Z (a i)) :=
    hub_path ⟨S.bar_subset (ha i).1, (ha i).2⟩ hz
  choose P hP hPs using fun i => arm (hx i)
  choose Q hQ hQs using fun i => arm (hy i)
  have hsub (i : Fin m) : (V(P i) ∪ V(Q i)) \ {xy.1, xy.2} ⊆
      GM02.deletedComponent S.G Z (a i) := by
    rintro w ⟨hw | hw, hz⟩
    · exact hPs i ⟨hw, fun he => hz (Or.inl he)⟩
    · exact hQs i ⟨hw, fun he => hz (Or.inr he)⟩
  have hdis : Pairwise (fun i j => Disjoint (GM02.deletedComponent S.G Z (a i))
      (GM02.deletedComponent S.G Z (a j))) := fun i j hij =>
    distinct_boundary_components hhit (ha i) (ha j) ((h.injective_t.comp e.injective).ne hij)
  refine ⟨xy.1, xy.2, a, P, Q, ⟨hxy, ?_, ?_, fun _ _ hij => (hdis hij).mono (hsub _) (hsub _)⟩,
    hsub, hdis⟩
  · intro b hb
    have he : b = a := funext fun i => (hb i).elim id id
    rw [he]
    apply h.clockwise_t.sublist
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    let e' : Fin (List.ofFn a).length ↪o Fin (List.ofFn t).length :=
      (Fin.castOrderIso (List.length_ofFn (f := a))).toOrderEmbedding.trans
        (e.trans (Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding)
    exact ⟨e', fun i => by simp only [List.get_ofFn]; rfl⟩
  · intro i
    have hloc : GM02.deletedComponent S.G Z (a i) ⊆ V(S.G) \ {xy.1, xy.2} := by
      intro v hv
      exact ⟨hv.1.1, fun h => hv.1.2 (h.elim (fun he => he ▸ (hx i).1) (fun he => he ▸ (hy i).1))⟩
    have hbar {z : V} {R : Graph V E} (hs : V(R) \ {z} ⊆ GM02.deletedComponent S.G Z (a i)) :
        V(R) ∩ S.Ω.bar ⊆ {z, a i} := by
      rintro w ⟨hwR, hwb⟩
      by_cases hwz : w = z
      · exact Or.inl hwz
      · exact Or.inr (component_boundary_unique hhit (ha i) ⟨hwb, hs ⟨hwR, hwz⟩⟩)
    have ha' : a i ∉ ({xy.1, xy.2} : Set V) :=
      (hloc ⟨⟨S.bar_subset (ha i).1, (ha i).2⟩, .refl⟩).2
    exact ⟨hP i, hQ i, (hPs i).trans hloc, (hQs i).trans hloc,
      hbar (hPs i), hbar (hQs i), ha', ha'⟩

private theorem fan_of_bump_transversal {m : ℕ} (hm : 1 ≤ m)
    {n : ℕ} {t : Fin n → V} {X : Fin n → Graph V E} (h : S.IsLinearDecomposition t X)
    {Z : Set V} (hZS : Z ⊆ V(S.G)) (hc : S.IsKConnected 3)
    (hhit : ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty)
    (hmany : Z.ncard + (m - 1) * (Z.ncard * Z.ncard) < (boundaryWithTwoNeighbours S).ncard) :
    HasFan S m := by
  obtain ⟨x, y, a, P, Q, hf, _, _⟩ := component_fan_of_bump_transversal hm h hZS hc hhit hmany
  exact ⟨x, y, a, a, P, Q, hf⟩

/-- Many boundary vertices with two distinct neighbours other than
themselves force a fan or a goose bump. This is the bounded-depth
pigeonhole argument of KNTW Lemma 6.3 with the two-cut bound. -/
theorem fan_or_goose_bump {b m d : ℕ} (hm : 1 ≤ m) (hc : S.IsKConnected 3)
    (hd : S.HasLinearDecompositionOfDepthLE d)
    (hmany : let z := (b - 1) * (2 * d)
      z + (m - 1) * (z * z) < (boundaryWithTwoNeighbours S).ncard) :
    HasFan S m ∨ HasGooseBump S b := by
  rcases goose_bump_or_small_transversal (m := b) hd with hob | ⟨Z, hZ, hcard, hhit⟩
  · exact Or.inr hob
  · obtain ⟨n, t, X, h, _⟩ := hd
    have hle := Nat.add_le_add hcard
      (Nat.mul_le_mul_left (m - 1) (Nat.mul_le_mul hcard hcard))
    exact Or.inl (fan_of_bump_transversal hm h hZ hc hhit (hle.trans_lt hmany))

/-- A packing in the cross-free vertex deletion either succeeds there or
lifts its transversal to a bump transversal of the original society. -/
theorem turtle_or_transversal_or_cross_free_from_bumps {d c : ℕ} {J : Society V E → Prop}
    (hd : S.HasLinearDecompositionOfDepthLE d)
    (hmany : 4 * d < (boundaryWithTwoNeighbours S).ncard)
    (hpack : ∀ U : Society V E, U.HasLinearDecompositionOfDepthLE (2 * d) →
      J U ∨ ∃ Z ⊆ V(U.G), Z.ncard ≤ c ∧ ∀ P a b, IsBump U P a b → (V(P) ∩ Z).Nonempty) :
    HasTurtle S ∨
      (∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d + c ∧ ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty) ∨
      ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧ ∃ U : Society V E,
        U.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ U.Ω ∧
        U.HasLinearDecompositionOfDepthLE (2 * d) ∧
        (¬ ∃ P Q, U.IsCross P Q) ∧ J U := by
  rcases turtle_or_cross_transversal hd with ht | ⟨Z, hZG, hZcard, hZ⟩
  · exact Or.inl ht
  let U : Society V E := ⟨deleteVertices S.G Z, S.Ω.restrict (S.Ω.bar \ Z) sdiff_subset,
    S.finite_V.subset sdiff_subset,
    S.finite_E.subset (deleteVertices_le S.G Z).edgeSet_mono, by
      rw [S.Ω.restrict_bar]
      exact fun v hv => ⟨S.bar_subset hv.1, hv.2⟩⟩
  have hbar : U.Ω.bar = S.Ω.bar \ Z := S.Ω.restrict_bar sdiff_subset
  have hsub : U.Ω.bar ⊆ S.Ω.bar := fun _ h => (hbar ▸ h).1
  have hΩ : S.Ω.IsRestriction Zᶜ U.Ω :=
    ⟨hbar, (S.Ω.isRestriction_restrict (sdiff_subset : S.Ω.bar \ Z ⊆ S.Ω.bar)).2⟩
  have hne : U.Ω.bar.Nonempty := by
    rw [hbar]
    by_contra! he
    have hsubZ : S.Ω.bar ⊆ Z := by
      intro v hv
      by_contra hvZ
      exact (he ▸ (show v ∈ S.Ω.bar \ Z from ⟨hv, hvZ⟩) : v ∈ (∅ : Set V)).elim
    have hle := ncard_le_ncard
      (show boundaryWithTwoNeighbours S ⊆ Z from fun _ h => hsubZ h.1)
      (S.finite_V.subset hZG)
    omega
  have hdepth : U.HasLinearDecompositionOfDepthLE (2 * d) :=
    depth_of_subgraph_with_restricted_boundary hd (deleteVertices_le _ _)
      ⟨(inter_eq_right.mpr hsub).symm, hΩ.2⟩ (Or.inl hne)
  have hcross : ¬ ∃ P Q, U.IsCross P Q := by
    rintro ⟨P, Q, hdis, a, b, c, d, hP, hQ, hC⟩
    have lift {R : Graph V E} {x y : V} (hR : U.IsOmegaPathWithEnds R x y) :
        S.IsOmegaPathWithEnds R x y :=
      ⟨hR.1.mono (deleteVertices_le _ _), hR.2.1, hsub hR.2.2.1, hsub hR.2.2.2⟩
    obtain ⟨v, hv, hvZ⟩ := hZ P Q
      ⟨hdis, a, b, c, d, lift hP, lift hQ, (hΩ.crosses_iff.mp hC).2.2.2.2⟩
    exact hv.elim (fun hp => (hP.1.le.vertexSet_mono hp).2 hvZ)
      (fun hq => (hQ.1.le.vertexSet_mono hq).2 hvZ)
  rcases hpack U hdepth with hg | ⟨W, hWU, hWcard, hW⟩
  · exact Or.inr (Or.inr ⟨Z, hZG, hZcard, U, rfl, hΩ, hdepth, hcross, hg⟩)
  have hhit (P : Graph V E) (a b : V) (hP : IsBump S P a b) :
      (V(P) ∩ (Z ∪ W)).Nonempty := by
    by_contra hnone
    have avoid {v : V} (hv : v ∈ V(P)) : v ∉ Z ∪ W := fun he => hnone ⟨v, hv, he⟩
    have hp : P ≤ U.G := by
      refine ⟨fun v hv => ⟨hP.1.1.le.vertexSet_mono hv, fun he => avoid hv (Or.inl he)⟩, ?_⟩
      intro e x y hxy
      exact (deleteVertices_isLink _ _).mpr ⟨hxy.mono hP.1.1.le,
        fun he => avoid hxy.left_mem (Or.inl he), fun he => avoid hxy.right_mem (Or.inl he)⟩
    have hpU : IsBump U P a b := ⟨⟨⟨hp, hP.1.1.2⟩, hP.1.2.1,
      hbar.symm ▸ And.intro hP.1.2.2.1 (fun he => avoid hP.1.1.left_mem (Or.inl he)),
      hbar.symm ▸ And.intro hP.1.2.2.2 (fun he => avoid hP.1.1.right_mem (Or.inl he))⟩,
      fun _ h => hP.2 ⟨h.1, hsub h.2⟩⟩
    obtain ⟨v, hv, hvW⟩ := hW P a b hpU
    exact avoid hv (Or.inr hvW)
  have hZG' : Z ∪ W ⊆ V(S.G) := union_subset hZG (hWU.trans sdiff_subset)
  have hZW : (Z ∪ W).ncard ≤ 4 * d + c :=
    (ncard_union_le _ _).trans (Nat.add_le_add hZcard hWcard)
  exact Or.inr (Or.inl ⟨Z ∪ W, hZG', hZW, hhit⟩)

private theorem turtle_or_fan_or_cross_free_from_bumps {m d c : ℕ} {J : Society V E → Prop}
    (hm : 1 ≤ m)
    (hc : S.IsKConnected 3) (hd : S.HasLinearDecompositionOfDepthLE d)
    (hmany : let q := 4 * d + c; q + (m - 1) * (q * q) < (boundaryWithTwoNeighbours S).ncard)
    (hpack : ∀ U : Society V E, U.HasLinearDecompositionOfDepthLE (2 * d) →
      J U ∨ ∃ Z ⊆ V(U.G), Z.ncard ≤ c ∧ ∀ P a b, IsBump U P a b → (V(P) ∩ Z).Nonempty) :
    HasTurtle S ∨ HasFan S m ∨
      ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧ ∃ U : Society V E,
        U.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ U.Ω ∧
        U.HasLinearDecompositionOfDepthLE (2 * d) ∧
        (¬ ∃ P Q, U.IsCross P Q) ∧ J U := by
  dsimp only at hmany
  rcases turtle_or_transversal_or_cross_free_from_bumps hd (by omega) hpack with hT | hZ | hU
  · exact Or.inl hT
  · obtain ⟨Z, hZG, hZcard, hhit⟩ := hZ
    obtain ⟨n, t, X, hlin, _⟩ := hd
    exact Or.inr (Or.inl (fan_of_bump_transversal hm hlin hZG hc hhit
      ((Nat.add_le_add hZcard (Nat.mul_le_mul_left (m - 1) (Nat.mul_le_mul hZcard hZcard))).trans_lt hmany)))
  · exact Or.inr (Or.inr hU)

/-- The bounded-depth packing reduces configuration production to the
cross-free society left by a small vertex deletion. If that society
has too few consecutive bumps, the original society already has a fan. -/
theorem turtle_or_fan_or_cross_free_goose_bump {b m d : ℕ} (hm : 1 ≤ m)
    (hc : S.IsKConnected 3) (hd : S.HasLinearDecompositionOfDepthLE d)
    (hmany : let q := 4 * d + (b - 1) * (4 * d)
      q + (m - 1) * (q * q) < (boundaryWithTwoNeighbours S).ncard) :
    HasTurtle S ∨ HasFan S m ∨
      ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧ ∃ U : Society V E,
        U.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ U.Ω ∧
        U.HasLinearDecompositionOfDepthLE (2 * d) ∧
        (¬ ∃ P Q, U.IsCross P Q) ∧ HasGooseBump U b := by
  apply turtle_or_fan_or_cross_free_from_bumps hm hc hd hmany
  intro U hU
  simpa only [show 2 * (2 * d) = 4 * d by omega] using goose_bump_or_small_transversal (m := b) hU

/-- A sufficiently large degree count gives a turtle, a fan, or a
cross-free vertex deletion with ordered disjoint bump regions. -/
theorem turtle_or_fan_or_cross_free_bump_regions {m d r N q : ℕ} (hm : 1 ≤ m)
    (hc : S.IsKConnected 3) (hd : S.HasLinearDecompositionOfDepthLE d)
    (hq : 8 * d < q) (hN : intersectionSelectionBound (4 * d) (2 * r) ≤ N)
    (hmany : let s := 4 * d + (N * q - 1) * (4 * d)
      s + (m - 1) * (s * s) < (boundaryWithTwoNeighbours S).ncard) :
    HasTurtle S ∨ HasFan S m ∨
      ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧ ∃ U : Society V E,
        U.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ U.Ω ∧
        U.HasLinearDecompositionOfDepthLE (2 * d) ∧
        (¬ ∃ P Q, U.IsCross P Q) ∧ HasDisjointBumpRegions U (4 * d) r := by
  apply turtle_or_fan_or_cross_free_from_bumps hm hc hd hmany
  intro U hU
  have hN' : intersectionSelectionBound (2 * (2 * d)) (2 * r) ≤ N := by
    rwa [show 2 * (2 * d) = 4 * d by omega]
  simpa only [show 2 * (2 * d) = 4 * d by omega] using
    disjoint_ordered_bump_regions_or_small_transversal hU (by omega : 4 * (2 * d) < q) hN'

private theorem cosmopolitan_degree_count_of_boundary_loopless {k : ℕ} (hcos : IsCosmopolitan S k)
    (hloop : ∀ v ∈ S.Ω.bar, ¬ S.G.Adj v v) : k ≤ (boundaryWithTwoNeighbours S).ncard := by
  have hdegree := hcos.boundary_degree_count
  have he : {v ∈ S.Ω.bar | 2 ≤ {w | S.G.Adj v w}.ncard} = boundaryWithTwoNeighbours S := by
    ext v
    refine and_congr_right fun hv => ?_
    have he' : {w | S.G.Adj v w} = {w | S.G.Adj v w ∧ w ≠ v} := by
      ext w
      exact ⟨fun hw => ⟨hw, fun he => hloop v hv (he ▸ hw)⟩, And.left⟩
    rw [he']
  exact he ▸ hdegree

/-- Cosmopolitanity bounds the number of boundary vertices with two distinct
other neighbours. Measure degrees in the loopless truncation and lift the
count to the original boundary. -/
theorem IsCosmopolitan.le_boundaryWithTwoNeighbours {k : ℕ} (hcos : IsCosmopolitan S k)
    (hk : 1 ≤ k) : k ≤ (boundaryWithTwoNeighbours S).ncard := by
  obtain ⟨U, N, htr, _, hΩ, hloop⟩ := exists_boundary_loopless_truncation S
  apply (cosmopolitan_degree_count_of_boundary_loopless (hcos.truncation hk htr) hloop).trans
  apply ncard_le_ncard _ (S.Ω.finite_bar.subset (fun _ h => h.1))
  rintro v ⟨hv, hdeg⟩
  refine ⟨hΩ ▸ hv, hdeg.trans (ncard_le_ncard (fun w hw => ⟨hw.1.mono htr.1, hw.2⟩) ?_)⟩
  exact S.finite_V.subset (fun _ hw => hw.1.right_mem)

/-- For a society with no boundary loops, cosmopolitanity supplies the
degree bound in the initial reduction to a fan or a cross-free goose bump. -/
theorem cosmopolitan_turtle_or_fan_or_cross_free_goose_bump {b m d k : ℕ} (hm : 1 ≤ m)
    (hc : S.IsKConnected 3) (hd : S.HasLinearDecompositionOfDepthLE d)
    (hcos : IsCosmopolitan S k) (hloop : ∀ v ∈ S.Ω.bar, ¬ S.G.Adj v v)
    (hk : let q := 4 * d + (b - 1) * (4 * d); q + (m - 1) * (q * q) < k) :
    HasTurtle S ∨ HasFan S m ∨
      ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧ ∃ U : Society V E,
        U.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ U.Ω ∧
        U.HasLinearDecompositionOfDepthLE (2 * d) ∧
        (¬ ∃ P Q, U.IsCross P Q) ∧ HasGooseBump U b :=
  turtle_or_fan_or_cross_free_goose_bump hm hc hd
    (hk.trans_le (cosmopolitan_degree_count_of_boundary_loopless hcos hloop))

/-- Arms from the same hub in different blades meet exactly at their hub. -/
theorem fan_arms_intersect_at_hub {m : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsFan S x y u v P Q) {i j : Fin m} (hij : i ≠ j) :
    V(P i) ∩ V(P j) = {x} ∧ V(Q i) ∩ V(Q j) = {y} := by
  have prove {z : V} {R : Fin m → Graph V E} {f : Fin m → V}
      (hr : ∀ i, IsGraphPathWithEnds S.G (R i) z (f i))
      (hpart : ∀ i, V(R i) ⊆ V(P i) ∪ V(Q i))
      (havoid : ∀ i, V(R i) \ {z} ⊆ V(S.G) \ {x, y}) : V(R i) ∩ V(R j) = {z} := by
    have hz : z ∈ V(R i) ∩ V(R j) := ⟨(hr i).left_mem, (hr j).left_mem⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr hz)
    rintro b ⟨hb₁, hb₂⟩
    by_contra hne
    have avoid := (havoid i ⟨hb₁, hne⟩).2
    exact Set.disjoint_left.mp (h.2.2.2 hij) ⟨hpart i hb₁, avoid⟩ ⟨hpart j hb₂, avoid⟩
  exact ⟨prove (fun i => (h.2.2.1 i).1) (fun _ => subset_union_left)
      (fun i => (h.2.2.1 i).2.2.1),
    prove (fun i => (h.2.2.1 i).2.1) (fun _ => subset_union_right)
      (fun i => (h.2.2.1 i).2.2.2.1)⟩

/-- Arms from opposite hubs in different blades are disjoint. -/
theorem fan_arms_disjoint {m : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsFan S x y u v P Q) {i j : Fin m} (hij : i ≠ j) :
    Disjoint V(P i) V(Q j) := by
  apply Set.disjoint_left.mpr
  intro w hwP hwQ
  have hny : w ≠ y := fun he => (h.2.2.1 i).2.2.1
    ⟨hwP, fun h' => h.1 (h'.symm.trans he)⟩ |>.2 (Or.inr he)
  have hnx : w ≠ x := fun he => (h.2.2.1 j).2.2.2.1
    ⟨hwQ, fun h' => h.1 (he.symm.trans h')⟩ |>.2 (Or.inl he)
  have hn : w ∉ ({x, y} : Set V) := fun hw => hw.elim hnx hny
  exact Set.disjoint_left.mp (h.2.2.2 hij) ⟨Or.inl hwP, hn⟩ ⟨Or.inr hwQ, hn⟩

/-- A fan with five blades, interior hubs, and an exterior clean cross
contains a turtle. The middle blade supplies both starts of the body. -/
theorem hasTurtle_of_fan_with_clean_cross {x y : V} {u v : Fin 5 → V} {P Q : Fin 5 → Graph V E}
    (h : IsFan S x y u v P Q) (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    {A B : Graph V E} {a b c d : V}
    (hA : ExtLinkages.IsCleanBoundaryPath S A a c) (hB : ExtLinkages.IsCleanBoundaryPath S B b d)
    (hAB : Disjoint V(A) V(B))
    (hcross : ∀ i, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)))
    (hcw : S.Ω.IsClockwiseSeq [v 0, u 1, v 2, u 3, v 4, a, b, c, d]) : HasTurtle S := by
  let L := subgraphUnion S.G (P 1) (P 3)
  let R (j : Fin 5) := subgraphUnion S.G (Q 2) (Q j)
  have hL : IsGraphPathWithEnds S.G L (u 1) (u 3) :=
    (h.2.2.1 1).1.symm.subgraphUnion (h.2.2.1 3).1 (fan_arms_intersect_at_hub h (by decide)).1
  have hLbar : V(L) ∩ S.Ω.bar ⊆ {u 1, u 3} := by
    rw [show V(L) = V(P 1) ∪ V(P 3) from vertexSet_subgraphUnion S.G _ _]
    rintro w ⟨hw | hw, hwbar⟩
    · exact Or.inl (((h.2.2.1 1).2.2.2.2.1 ⟨hw, hwbar⟩).resolve_left (fun he => hx (he ▸ hwbar)))
    · exact Or.inr (((h.2.2.1 3).2.2.2.2.1 ⟨hw, hwbar⟩).resolve_left (fun he => hx (he ▸ hwbar)))
  have body {j : Fin 5} (hj₂ : j ≠ 2) (hj₁ : j ≠ 1) (hj₃ : j ≠ 3) :
      IsGraphPathWithEnds S.G (R j) (v 2) (v j) ∧
      Disjoint (V(R j) \ {v 2, v j}) (V(A) ∪ V(B) ∪ V(L) ∪ S.Ω.bar) := by
    refine ⟨(h.2.2.1 2).2.1.symm.subgraphUnion (h.2.2.1 j).2.1
      (fan_arms_intersect_at_hub h hj₂.symm).2, ?_⟩
    have limb {i : Fin 5} (hi₁ : i ≠ 1) (hi₃ : i ≠ 3) :
        Disjoint V(Q i) (V(A) ∪ V(B) ∪ V(L)) := by
      refine disjoint_union_right.mpr ⟨(hcross i).symm.mono_left subset_union_right, ?_⟩
      change Disjoint V(Q i) V(subgraphUnion S.G (P 1) (P 3))
      rw [vertexSet_subgraphUnion]
      exact disjoint_union_right.mpr ⟨(fan_arms_disjoint h hi₁.symm).symm,
        (fan_arms_disjoint h hi₃.symm).symm⟩
    apply Set.disjoint_left.mpr
    rintro w ⟨hwR, hwind⟩ (hw | hwbar)
    change w ∈ V(Q 2) ∪ V(Q j) at hwR
    · exact (hwR.elim (fun hwR => Set.disjoint_left.mp (limb (by decide) (by decide)) hwR hw)
        (fun hwR => Set.disjoint_left.mp (limb hj₁ hj₃) hwR hw))
    · exact hwR.elim
        (fun hwR => ((h.2.2.1 2).2.2.2.2.2.1 ⟨hwR, hwbar⟩).elim
          (fun he => hy (he ▸ hwbar)) (fun he => hwind (Or.inl he)))
        (fun hwR => ((h.2.2.1 j).2.2.2.2.2.1 ⟨hwR, hwbar⟩).elim
          (fun he => hy (he ▸ hwbar)) (fun he => hwind (Or.inr he)))
  have hAL : Disjoint V(A) V(L) := by
    change Disjoint V(A) V(subgraphUnion S.G (P 1) (P 3))
    rw [vertexSet_subgraphUnion]
    exact disjoint_union_right.mpr ⟨(hcross 1).mono subset_union_left subset_union_left,
      (hcross 3).mono subset_union_left subset_union_left⟩
  have hBL : Disjoint V(B) V(L) := by
    change Disjoint V(B) V(subgraphUnion S.G (P 1) (P 3))
    rw [vertexSet_subgraphUnion]
    exact disjoint_union_right.mpr ⟨(hcross 1).mono subset_union_right subset_union_left,
      (hcross 3).mono subset_union_right subset_union_left⟩
  have hv : u 1 ≠ u 3 := by
    have hn := hcw.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    exact hn.2.1.2.1
  have hn : IsBump S L (u 1) (u 3) :=
    ⟨⟨hL, hv, hcw.2.1 _ (by simp), hcw.2.1 _ (by simp)⟩, hLbar⟩
  have hpA : v 0 ∉ V(A) := fun hp => Set.disjoint_left.mp (hcross 0)
    (Or.inl hp) (Or.inr (h.2.2.1 0).2.1.right_mem)
  have hrB : v 4 ∉ V(B) := fun hp => Set.disjoint_left.mp (hcross 4)
    (Or.inr hp) (Or.inr (h.2.2.1 4).2.1.right_mem)
  obtain ⟨h₀, hd₀⟩ := body (j := 0) (by decide) (by decide) (by decide)
  obtain ⟨h₁, hd₁⟩ := body (j := 4) (by decide) (by decide) (by decide)
  exact hasTurtle_of_cross_neck_and_body hcw ⟨hA.1, hA.2.subset⟩ ⟨hB.1, hB.2.subset⟩
    hn hAB hAL hBL hpA hrB h₀ h₁ hd₀ hd₁

end Paper2.ExtKNTW18
