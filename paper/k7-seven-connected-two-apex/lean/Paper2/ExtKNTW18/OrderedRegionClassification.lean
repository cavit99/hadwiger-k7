module

public import Paper2.ExtKNTW18.RegionConnectivity
public import Paper2.ExtKNTW18.NestedFans
public import Paper2.ExtKNTW18.FanExterior
public import Paper2.ExtKNTW18.Reduction
public import Paper2.ExtKNTW18.PoorRuralTruncations
public import GraphMinor.GM09.Section6b
import Paper2.ExtKNTW18.BoundaryHubFans
import Paper2.ExtKNTW18.FanRegions
import Paper2.ExtKNTW18.FanPlacement
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.WindmillPlacement
import Paper2.ExtKNTW18.PoorRuralWindmills
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Restriction

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S U : Society V E}

private theorem deleteVertices_twice (G : Graph V E) (X Y : Set V) :
    deleteVertices (deleteVertices G X) Y = deleteVertices G (X ∪ Y) := by
  apply (Compatible.of_le_le ((deleteVertices_le _ _).trans (deleteVertices_le _ _))
    (deleteVertices_le _ _)).ext
  · exact sdiff_sdiff G.vertexSet X Y
  · ext e
    constructor
    · intro he
      obtain ⟨a, b, hl⟩ := (deleteVertices (deleteVertices G X) Y).exists_isLink_of_mem_edgeSet he
      obtain ⟨hl, haY, hbY⟩ := (deleteVertices_isLink _ _).mp hl
      obtain ⟨hl, haX, hbX⟩ := (deleteVertices_isLink _ _).mp hl
      exact ((deleteVertices_isLink _ _).mpr ⟨hl, not_or_intro haX haY, not_or_intro hbX hbY⟩).edge_mem
    · intro he
      obtain ⟨a, b, hl⟩ := (deleteVertices G (X ∪ Y)).exists_isLink_of_mem_edgeSet he
      obtain ⟨hl, ha, hb⟩ := (deleteVertices_isLink _ _).mp hl
      exact ((deleteVertices_isLink _ _).mpr ⟨(deleteVertices_isLink _ _).mpr
        ⟨hl, fun h => ha (Or.inl h), fun h => hb (Or.inl h)⟩,
        fun h => ha (Or.inr h), fun h => hb (Or.inr h)⟩).edge_mem

private theorem ordered_minimum_bump_regions_of_cross_free_packing {d r : ℕ}
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hZcard : Z.ncard ≤ 4 * d)
    (hUG : U.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ U.Ω)
    (hnc : ¬ ∃ P Q, U.IsCross P Q) (hR : HasDisjointBumpRegionsPacking U (4 * d) r (4 * d + 1)) :
    ∃ Z ⊆ V(S.G), Z.ncard ≤ 8 * d ∧ ∃ T : Society V E,
      T.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ T.Ω ∧
      (¬ ∃ P Q, T.IsCross P Q) ∧ Nonempty (OrderedMinimumBumpRegions T (4 * d) r) := by
  obtain ⟨W, hW, hWcard, T, hTG, hTΩ, hmin⟩ := ordered_minimum_bump_regions_of_packing hR
  have hle : T.G ≤ U.G := hTG ▸ deleteVertices_le _ _
  have hV : Z ∪ W ⊆ V(S.G) := union_subset hZ (hW.trans (hUG ▸ sdiff_subset))
  have hcount : (Z ∪ W).ncard ≤ 8 * d := (ncard_union_le _ _).trans (by omega)
  have hG : T.G = deleteVertices S.G (Z ∪ W) := by
    rw [hTG, hUG, deleteVertices_twice]
  have horder : S.Ω.IsRestriction (Z ∪ W)ᶜ T.Ω := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hTΩ.1, hΩ.1, inter_assoc, compl_union]
    · exact CyclicPerm.firstHitIn_of_forall_firstHitIn hΩ.2 hTΩ.bar_subset
        (hTΩ.bar_subset hx) (hTΩ.2 x hx)
  refine ⟨Z ∪ W, hV, hcount, T, hG, horder, ?_, hmin⟩
  rintro ⟨P, Q, hdis, a, b, c, d, hP, hQ, hcr⟩
  have lift {L : Graph V E} {x y : V} (h : T.IsOmegaPathWithEnds L x y) :
      U.IsOmegaPathWithEnds L x y :=
    ⟨h.1.mono hle, h.2.1, hTΩ.bar_subset h.2.2.1, hTΩ.bar_subset h.2.2.2⟩
  exact hnc ⟨P, Q, hdis, a, b, c, d, lift hP, lift hQ, (hTΩ.crosses_iff.mp hcr).2.2.2.2⟩

/-- After the two bounded deletions, choose minimum regions while keeping
an interior bump in each of their disjoint ordered boundary blocks. -/
theorem turtle_or_cross_free_minimum_bump_regions_of_isNested {s d r N q k : ℕ}
    (hs : 3 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 3) (hcos : IsCosmopolitan S k)
    (hd : S.HasLinearDecompositionOfDepthLE d)
    (hq : 12 * d + 1 ≤ q) (hN : intersectionSelectionBound (4 * d) (2 * r) ≤ N)
    (hk : let z := 4 * d + (N * q - 1) * (4 * d); z + (z + 5) * (z * z) < k) :
    HasTurtle S ∨ ∃ Z ⊆ V(S.G), Z.ncard ≤ 8 * d ∧ ∃ T : Society V E,
      T.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ T.Ω ∧
      (¬ ∃ P Q, T.IsCross P Q) ∧ Nonempty (OrderedMinimumBumpRegions T (4 * d) r) := by
  rcases turtle_or_cross_free_bump_regions_packing_of_isNested (q := q) (p := 4 * d + 1)
      hs hn hc hcos hd (by omega) (by omega) hN hk with ht | ⟨_, hZ, hZcard, _, hUG, hΩ, _, hnc, hR⟩
  · exact Or.inl ht
  · exact Or.inr (ordered_minimum_bump_regions_of_cross_free_packing hZ hZcard hUG hΩ hnc hR)

/-- A small bump transversal yields a large fan. Otherwise the cross-free
deletion retains the requested number of bumps per ordered region. -/
theorem turtle_or_fan_or_cross_free_bump_regions_packing_of_cosmopolitan {m d r N q k p : ℕ}
    (hm : 1 ≤ m) (hc : S.IsKConnected 3) (hcos : IsCosmopolitan S k)
    (hd : S.HasLinearDecompositionOfDepthLE d)
    (hp : 1 ≤ p) (hq : 8 * d + p ≤ q) (hN : intersectionSelectionBound (4 * d) (2 * r) ≤ N)
    (hk : let z := 4 * d + (N * q - 1) * (4 * d); z + (m - 1) * (z * z) < k) :
    HasTurtle S ∨ HasFan S m ∨ ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧ ∃ T : Society V E,
      T.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ T.Ω ∧
      (¬ ∃ P Q, T.IsCross P Q) ∧ HasDisjointBumpRegionsPacking T (4 * d) r p := by
  dsimp only at hk
  have hcount := hk.trans_le (hcos.le_boundaryWithTwoNeighbours (by omega))
  have hpack (T : Society V E) (hT : T.HasLinearDecompositionOfDepthLE (2 * d)) :
      HasDisjointBumpRegionsPacking T (4 * d) r p ∨
        ∃ Z ⊆ V(T.G), Z.ncard ≤ (N * q - 1) * (4 * d) ∧
          ∀ P a b, IsBump T P a b → (V(P) ∩ Z).Nonempty := by
    have hN' : intersectionSelectionBound (2 * (2 * d)) (2 * r) ≤ N := by
      rwa [show 2 * (2 * d) = 4 * d by omega]
    simpa only [show 2 * (2 * d) = 4 * d by omega] using
      disjoint_ordered_bump_regions_packing_or_small_transversal hT
        (by omega : 4 * (2 * d) + p ≤ q) (by omega : 0 < q) hN'
  rcases turtle_or_transversal_or_cross_free_from_bumps hd (by omega) hpack with ht | hZ | hU
  · exact Or.inl ht
  · obtain ⟨Z, hZG, hZcard, hhit⟩ := hZ
    obtain ⟨n, t, X, hlin, _⟩ := hd
    have hle := Nat.add_le_add hZcard (Nat.mul_le_mul_left (m - 1) (Nat.mul_le_mul hZcard hZcard))
    obtain ⟨x, y, a, P, Q, hf, _, _⟩ :=
      component_fan_of_bump_transversal hm hlin hZG hc hhit (hle.trans_lt hcount)
    exact Or.inr (Or.inl ⟨x, y, a, a, P, Q, hf⟩)
  · obtain ⟨Z, hZ, hZcard, T, hTG, hΩ, _, hnc, hR⟩ := hU
    exact Or.inr (Or.inr ⟨Z, hZ, hZcard, T, hTG, hΩ, hnc, hR⟩)

/-- A small bump transversal in a cosmopolitan society of bounded depth
produces a large fan. The alternative packing retains a strict-interior
bump in every region after taking minimum separations. -/
theorem turtle_or_fan_or_cross_free_minimum_bump_regions {m d r N q k : ℕ}
    (hm : 1 ≤ m) (hc : S.IsKConnected 3) (hcos : IsCosmopolitan S k)
    (hd : S.HasLinearDecompositionOfDepthLE d)
    (hq : 12 * d + 1 ≤ q) (hN : intersectionSelectionBound (4 * d) (2 * r) ≤ N)
    (hk : let z := 4 * d + (N * q - 1) * (4 * d); z + (m - 1) * (z * z) < k) :
    HasTurtle S ∨ HasFan S m ∨ ∃ Z ⊆ V(S.G), Z.ncard ≤ 8 * d ∧ ∃ T : Society V E,
      T.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ T.Ω ∧
      (¬ ∃ P Q, T.IsCross P Q) ∧ Nonempty (OrderedMinimumBumpRegions T (4 * d) r) := by
  rcases turtle_or_fan_or_cross_free_bump_regions_packing_of_cosmopolitan hm hc hcos hd
    (p := 4 * d + 1) (by omega) (by omega : 8 * d + (4 * d + 1) ≤ q) hN hk with
    ht | hf | ⟨Z, hZ, hZcard, T, hTG, hΩ, hnc, hR⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr (ordered_minimum_bump_regions_of_cross_free_packing hZ hZcard hTG hΩ hnc hR))

/-- The initial packing can force the interval corners and retain a
prescribed number of strict bumps in each cornered region. -/
theorem turtle_or_fan_or_cross_free_cornered_minimum_bump_regions {m d r N q k p : ℕ}
    (hm : 1 ≤ m) (hr : 2 ≤ r) (hc : S.IsKConnected 3) (hcos : IsCosmopolitan S k)
    (hd : S.HasLinearDecompositionOfDepthLE d)
    (hq : 12 * d + 2 + p ≤ q) (hN : intersectionSelectionBound (4 * d) (2 * r) ≤ N)
    (hk : let z := 4 * d + (N * q - 1) * (4 * d); z + (m - 1) * (z * z) < k) :
    HasTurtle S ∨ HasFan S m ∨ ∃ Z ⊆ V(S.G), Z.ncard ≤ 8 * d ∧ ∃ T : Society V E,
      T.G = deleteVertices S.G Z ∧ S.Ω.IsRestriction Zᶜ T.Ω ∧
      (¬ ∃ P Q, T.IsCross P Q) ∧ Nonempty (CorneredMinimumBumpRegions T (4 * d + 2) r p) := by
  rcases turtle_or_fan_or_cross_free_bump_regions_packing_of_cosmopolitan hm hc hcos hd
    (p := 4 * d + 2 + p) (by omega) (by omega : 8 * d + (4 * d + 2 + p) ≤ q) hN hk with
    ht | hf | ⟨Z, hZ, hZcard, U, hUG, hΩ, hnc, hR⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl hf)
  · obtain ⟨W, hW, hWcard, T, hTG, hTΩ, hmin⟩ := cornered_minimum_bump_regions_of_packing hr le_rfl hR
    have hle : T.G ≤ U.G := hTG ▸ deleteVertices_le _ _
    have hV : Z ∪ W ⊆ V(S.G) := union_subset hZ (hW.trans (hUG ▸ sdiff_subset))
    have hcount : (Z ∪ W).ncard ≤ 8 * d := (ncard_union_le _ _).trans (by omega)
    have hG : T.G = deleteVertices S.G (Z ∪ W) := by rw [hTG, hUG, deleteVertices_twice]
    have horder : S.Ω.IsRestriction (Z ∪ W)ᶜ T.Ω := by
      refine ⟨?_, fun x hx => ?_⟩
      · rw [hTΩ.1, hΩ.1, inter_assoc, compl_union]
      · exact CyclicPerm.firstHitIn_of_forall_firstHitIn hΩ.2 hTΩ.bar_subset
          (hTΩ.bar_subset hx) (hTΩ.2 x hx)
    refine Or.inr (Or.inr ⟨Z ∪ W, hV, hcount, T, hG, horder, ?_, hmin⟩)
    rintro ⟨P, Q, hdis, a, b, c, d, hP, hQ, hcr⟩
    have lift {L : Graph V E} {x y : V} (h : T.IsOmegaPathWithEnds L x y) :
        U.IsOmegaPathWithEnds L x y :=
      ⟨h.1.mono hle, h.2.1, hTΩ.bar_subset h.2.2.1, hTΩ.bar_subset h.2.2.2⟩
    exact hnc ⟨P, Q, hdis, a, b, c, d, lift hP, lift hQ, (hTΩ.crosses_iff.mp hcr).2.2.2.2⟩

/-- In the cross-free deletion, a minimum region with at most two strict
attachments is rural with the original roots and the full interface on
the drawing boundary. -/
theorem OrderedMinimumBumpRegions.rural_of_two_attachments {k r : ℕ}
    (R : OrderedMinimumBumpRegions U k r) (i : Fin r)
    (hc : S.IsKConnected 6) {Z : Set V} (hZ : Z ⊆ V(S.G))
    (hUG : U.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ U.Ω)
    (hnc : ¬ ∃ P Q, U.IsCross P Q)
    (hattach : (regionInteriorAttachments S (R.left i) (R.right i) Z).ncard ≤ 2) :
    ∃ A : Society V E, A.G = R.left i ∧ A.Ω.bar = V(R.left i) ∩ (V(R.right i) ∪ U.Ω.bar) ∧
      A.IsRuralSociety := by
  exact rural_region_of_minimum_separation_and_two_attachments hc hZ hUG hΩ.1.symm
    (R.separation i) (R.roots_left i) (R.complement_right i) sdiff_subset (R.minimum i) hattach hnc

/-- An attachment in the strict interior reaches an outer root without
meeting a simultaneous linkage from the interface to the outer roots. -/
theorem OrderedMinimumBumpRegions.spoke_and_interface_linkage {k r : ℕ}
    (R : OrderedMinimumBumpRegions U k r) (i : Fin r)
    {Z : Set V} (hUG : U.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ U.Ω)
    {z : V} (hz : z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z) :
    ∃ (a : V) (L : Graph V E) (P : V → Graph V E),
      a ∈ R.roots i ∧ IsGraphPathWithEnds S.G L z a ∧ V(L) ∩ S.Ω.bar ⊆ {z, a} ∧
      V(L) \ {z} ⊆ V(R.left i) \ V(R.right i) ∧
      (∀ w ∈ V(R.left i) ∩ V(R.right i), (∃ b ∈ R.roots i,
        IsFromToPathWithEnds (R.left i) (P w) (R.roots i) (V(R.left i) ∩ V(R.right i)) b w) ∧
        Disjoint V(L) V(P w)) ∧
      (V(R.left i) ∩ V(R.right i)).Pairwise fun w v => Disjoint V(P w) V(P v) := by
  classical
  obtain ⟨hzZ, v, hv, e, he⟩ := hz
  let A := R.left i
  let B := R.right i
  let K := V(A) ∩ V(B)
  let J := insert v K
  have hvK : v ∉ K := fun h => hv.2 h.2
  have hA : A ≤ S.G := (R.separation i).1.trans (hUG ▸ deleteVertices_le _ _)
  have hAZ : V(A) ⊆ V(S.G) \ Z := (R.separation i).1.vertexSet_mono.trans (by rw [hUG]; rfl)
  obtain ⟨P, hd, hp⟩ := interior_linkage_of_minimal_region
    (R.separation i) (R.roots_left i) (R.complement_right i) (R.minimum i) (R.minimal_left i) hv
  choose a b hab using hp
  have ha (j : Fin (K.ncard + 1)) := (hab j).left_mem_X
  have hb (j : Fin (K.ncard + 1)) : b j ∈ J := (hab j).right_mem_Y
  have hbinj : Function.Injective b := by
    intro p q h
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (hab p).1.right_mem (h ▸ (hab q).1.right_mem)
  have hKfinite : K.Finite := S.finite_V.subset (inter_subset_left.trans hA.vertexSet_mono)
  have hrange : Set.range b = J := by
    apply eq_of_subset_of_ncard_le (range_subset_iff.mpr hb) _ (hKfinite.insert _)
    rw [ncard_range_of_injective hbinj, Nat.card_fin, show J.ncard = K.ncard + 1 from
      ncard_insert_of_notMem hvK hKfinite]
  let idx (w : V) (hw : w ∈ J) := (show w ∈ Set.range b from hrange.symm ▸ hw).choose
  have hidx (w : V) (hw : w ∈ J) : b (idx w hw) = w :=
    (show w ∈ Set.range b from hrange.symm ▸ hw).choose_spec
  let j := idx v (mem_insert v K)
  have hj : b j = v := hidx v (mem_insert v K)
  have hpath : IsGraphPathWithEnds A (P j) (a j) v := hj ▸ (hab j).1
  have hmeet : V(P j) ∩ J = {v} := hj ▸ (hab j).2.2
  have hstrict : V(P j) ⊆ V(A) \ V(B) := by
    intro w hw
    refine ⟨hpath.le.vertexSet_mono hw, fun hwB => ?_⟩
    have hwJ : w ∈ J := Or.inr ⟨hpath.le.vertexSet_mono hw, hwB⟩
    have hwv := mem_singleton_iff.mp (hmeet ▸ (show w ∈ V(P j) ∩ J from ⟨hw, hwJ⟩))
    exact hv.2 (hwv ▸ hwB)
  let D := walkSubgraph (GraphWalk.cons he.symm (GraphWalk.nil he.left_mem))
  have hD : IsGraphPathWithEnds S.G D z v := by
    apply isGraphPathWithEnds_walkSubgraph
    change [z, v].Nodup
    simpa [GraphWalk.support, ne_comm] using (show v ≠ z from fun h => (hAZ hv.1).2 (h ▸ hzZ))
  have hDV : V(D) = {z, v} := by
    ext w
    simp [D, vertexSet_walkSubgraph, GraphWalk.support]
  have hDP : V(D) ∩ V(P j) = {v} := by
    rw [hDV]
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr rfl, hpath.right_mem⟩)
    rintro w ⟨rfl | rfl, hw⟩
    · exact ((hAZ (hstrict hw).1).2 hzZ).elim
    · rfl
  let L := subgraphUnion S.G D (P j)
  have hL : IsGraphPathWithEnds S.G L z (a j) := hD.subgraphUnion (hpath.mono hA).symm hDP
  have hLV : V(L) = insert z V(P j) := by
    rw [vertexSet_subgraphUnion, hDV, insert_union, singleton_union, insert_eq_of_mem hpath.right_mem]
  let Q (w : V) := if hw : w ∈ K then P (idx w (Or.inr hw)) else A
  have hQ (w : V) (hw : w ∈ K) : Q w = P (idx w (Or.inr hw)) := dite_eq_left hw
  have hjne {w : V} (hw : w ∈ K) : j ≠ idx w (Or.inr hw) := by
    intro h
    exact hvK ((hj.symm.trans ((congrArg b h).trans (hidx w (Or.inr hw)))).symm ▸ hw)
  refine ⟨a j, L, Q, ha j, hL, ?_, ?_, ?_, ?_⟩
  · rw [hLV]
    rintro w ⟨rfl | hw, hwbar⟩
    · exact Or.inl rfl
    · have hwU : w ∈ U.Ω.bar := hΩ.1.symm ▸ ⟨hwbar, (hAZ (hstrict hw).1).2⟩
      have hwX : w ∈ R.roots i := by
        by_contra hx
        exact (hstrict hw).2 (R.complement_right i ⟨hwU, hx⟩)
      exact Or.inr ((hab j).eq_left_of_mem_X hw hwX)
  · rw [hLV]
    exact fun _ h => hstrict (h.1.resolve_left h.2)
  · intro w hw
    rw [hQ w hw]
    let l := idx w (Or.inr hw)
    have hwl : b l = w := hidx w (Or.inr hw)
    have hlw := (congrArg (fun q => IsGraphPathWithEnds A (P l) (a l) q) hwl).mp (hab l).1
    have hset : V(P l) ∩ J = {w} := (hab l).2.2.trans (congrArg singleton hwl)
    refine ⟨⟨a l, ha l, hlw, (hab l).2.1, ?_⟩, ?_⟩
    · refine Subset.antisymm (fun t ht => hset ▸ ?_)
        (singleton_subset_iff.mpr ⟨hlw.right_mem, hw⟩)
      exact ⟨ht.1, Or.inr ht.2⟩
    · rw [hLV]
      refine Set.disjoint_left.mpr fun t ht htl => ?_
      rcases ht with rfl | ht
      · exact (hAZ ((hab l).1.le.vertexSet_mono htl)).2 hzZ
      · exact Set.disjoint_left.mp (hd (hjne hw)) ht htl
  · intro w hw t ht hwt
    rw [hQ w hw, hQ t ht]
    exact hd (fun h => hwt ((hidx w (Or.inr hw)).symm.trans
      ((congrArg b h).trans (hidx t (Or.inr ht)))))

/-- Two attachments in each of sufficiently many minimum regions give a
fan whose blades stay in distinct strict interiors, apart from the hubs. -/
theorem OrderedMinimumBumpRegions.fan_of_two_attachments {k r m : ℕ}
    (R : OrderedMinimumBumpRegions U k r) (hm : 1 ≤ m)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hUG : U.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ U.Ω) (hmany : (m - 1) * (Z.ncard * Z.ncard) < r)
    (hattach : ∀ i, 2 ≤ (regionInteriorAttachments S (R.left i) (R.right i) Z).ncard) :
    ∃ (e : Fin m ↪o Fin r) (x y : V) (u v : Fin m → V) (P Q : Fin m → Graph V E),
      x ∈ Z ∧ y ∈ Z ∧ IsFan S x y u v P Q ∧
      ∀ i, (V(P i) ∪ V(Q i)) \ {x, y} ⊆ V(R.left (e i)) \ V(R.right (e i)) := by
  let A (i : Fin r) := (R.left i).induce (V(R.left i) \ V(R.right i))
  have hAU (i : Fin r) : A i ≤ U.G := (induce_le sdiff_subset).trans (R.separation i).1
  have hA (i : Fin r) : A i ≤ S.G := (hAU i).trans (hUG ▸ deleteVertices_le _ _)
  have hav (i : Fin r) : Disjoint V(A i) Z := Set.disjoint_left.mpr fun v hv =>
    (show v ∈ V(deleteVertices S.G Z) from hUG ▸ (hAU i).vertexSet_mono hv).2
  have hbar (i : Fin r) : (S.Ω.bar ∩ V(A i)).Nonempty := by
    obtain ⟨P, a, b, hb, hPA, hPB⟩ := R.interior_bump i
    exact ⟨a, hΩ.bar_subset hb.1.2.2.1, hPA.vertexSet_mono hb.1.1.left_mem,
      Set.disjoint_left.mp hPB hb.1.1.left_mem⟩
  have hreach (i : Fin r) (a : V) (ha : a ∈ V(A i)) :
      ∃ b ∈ S.Ω.bar, Nonempty (GraphWalk (A i) a b) := by
    obtain ⟨b, hb, hW⟩ := R.reaches_root i a ha
    exact ⟨b, hΩ.bar_subset (R.roots_boundary i hb), hW⟩
  have horder (f : Fin r → V) (hf : ∀ i, f i ∈ S.Ω.bar ∩ V(A i)) :
      S.Ω.IsClockwiseSeq (List.ofFn f) := by
    have hroot (i : Fin r) : f i ∈ R.roots i := by
      by_contra hn
      have hb : f i ∈ U.Ω.bar := hΩ.1.symm ▸
        And.intro (hf i).1 (Set.disjoint_left.mp (hav i) (hf i).2)
      exact (hf i).2.2 (R.complement_right i ⟨hb, hn⟩)
    exact (hΩ.isClockwiseSeq_iff.mp (R.clockwise f hroot)).2
  have hpick (i : Fin r) : ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧
      (∃ a ∈ V(A i), S.G.Adj a x) ∧ ∃ b ∈ V(A i), S.G.Adj b y := by
    let C := regionInteriorAttachments S (R.left i) (R.right i) Z
    have hC : 2 ≤ C.ncard := hattach i
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (show C.ncard ≠ 0 by omega)
    obtain ⟨y, hy, hne⟩ := exists_ne_of_one_lt_ncard hC x
    exact ⟨x, hx.1, y, hy.1, hne.symm, hx.2, hy.2⟩
  exact fan_in_many_disjoint_rooted_regions hm A (S.finite_V.subset hZ) hmany hA hreach hav
    R.disjoint_interiors hbar horder hpick

/-- Restrict a family of minimum regions to an ordered subfamily. -/
noncomputable def OrderedMinimumBumpRegions.select {k n r : ℕ}
    (R : OrderedMinimumBumpRegions U k r) (e : Fin n ↪o Fin r) : OrderedMinimumBumpRegions U k n where
  roots := R.roots ∘ e
  left := R.left ∘ e
  right := R.right ∘ e
  roots_boundary i := R.roots_boundary (e i)
  clockwise f hf := by
    classical
    have hroot (i : Fin r) : (R.roots i).Nonempty := by
      obtain ⟨P, a, b, hb, hPA, hPB⟩ := R.interior_bump i
      refine ⟨a, ?_⟩
      by_contra h
      exact Set.disjoint_left.mp hPB hb.1.1.left_mem (R.complement_right i ⟨hb.1.2.2.1, h⟩)
    choose g hg using hroot
    let w := Function.extend e f g
    have hw (i : Fin n) : w (e i) = f i := e.injective.extend_apply f g i
    have hwsub (j : Fin r) : w j ∈ R.roots j := by
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [hw]
        exact hf i
      · rw [show w j = g j from Function.extend_apply' f g j hj]
        exact hg j
    have hcw := clockwise_sublist_of_strictMono (R.clockwise w hwsub) e.strictMono
    rwa [show w ∘ e = f from funext hw] at hcw
  separation i := R.separation (e i)
  roots_left i := R.roots_left (e i)
  complement_right i := R.complement_right (e i)
  order_le i := R.order_le (e i)
  minimum i := R.minimum (e i)
  reaches_root i := R.reaches_root (e i)
  minimal_left i := R.minimal_left (e i)
  disjoint_interiors _ _ h := R.disjoint_interiors (e.injective.ne h)
  interior_bump i := R.interior_bump (e i)
  roots_fence i := R.roots_fence (e i)

/-- A common pair of attachments to many minimum regions gives a turtle or
a fan with a boundary hub or a rural two-hub deletion. Otherwise many
regions have at most one attachment and have rural drawings. -/
theorem OrderedMinimumBumpRegions.turtle_or_fan_or_rural_regions {k r m n : ℕ}
    (R : OrderedMinimumBumpRegions U k r) (hm : 45 ≤ m) (hc : S.IsKConnected 6)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hUG : U.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ U.Ω) (hnc : ¬ ∃ P Q, U.IsCross P Q)
    (hr : (m - 1) * (Z.ncard * Z.ncard) + n ≤ r) :
    HasTurtle S ∨ (∃ (e : Fin m ↪o Fin r) (x y : V) (u v : Fin m → V) (P Q : Fin m → Graph V E),
      x ∈ Z ∧ y ∈ Z ∧ IsFan S x y u v P Q ∧
      (∀ i, (V(P i) ∪ V(Q i)) \ {x, y} ⊆ V(R.left (e i)) \ V(R.right (e i))) ∧
      (x ∈ S.Ω.bar ∨ y ∈ S.Ω.bar ∨ ((S.deleteBarVertex x).deleteBarVertex y).IsRuralSociety)) ∨
    ∃ e : Fin n ↪o Fin r, ∀ i,
      (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard ≤ 1 ∧
      ∃ A : Society V E, A.G = R.left (e i) ∧
        A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ U.Ω.bar) ∧ A.IsRuralSociety := by
  classical
  let rich := Finset.univ.filter fun i : Fin r =>
    2 ≤ (regionInteriorAttachments S (R.left i) (R.right i) Z).ncard
  by_cases hrich : (m - 1) * (Z.ncard * Z.ncard) < rich.card
  · let e := rich.orderEmbOfCardLe (le_rfl : rich.card ≤ rich.card)
    have hrich' (i : Fin rich.card) :
        2 ≤ (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard :=
      (Finset.mem_filter.mp (rich.orderEmbOfCardLe_mem le_rfl i)).2
    obtain ⟨f, x, y, u, v, P, Q, hx, hy, hf, hloc⟩ :=
      (R.select e).fan_of_two_attachments (by omega) hZ hUG hΩ hrich hrich'
    by_cases hxbar : x ∈ S.Ω.bar
    · exact Or.inr (Or.inl ⟨f.trans e, x, y, u, v, P, Q, hx, hy, hf, hloc, Or.inl hxbar⟩)
    by_cases hybar : y ∈ S.Ω.bar
    · exact Or.inr (Or.inl ⟨f.trans e, x, y, u, v, P, Q, hx, hy, hf, hloc, Or.inr (Or.inl hybar)⟩)
    by_cases hcross : ∃ A B, ((S.deleteBarVertex x).deleteBarVertex y).IsCross A B
    · exact Or.inl (hasTurtle_of_large_interior_fan_of_cross_avoiding_hubs hf hm hxbar hybar hcross)
    · have hrural := rural_of_no_cross
        (connected_after_deleting_vertex (show y ∈ V((S.deleteBarVertex x).G) from ⟨hZ hy, hf.1.symm⟩)
          (connected_after_deleting_vertex (hZ hx) hc)) hcross
      exact Or.inr (Or.inl ⟨f.trans e, x, y, u, v, P, Q, hx, hy, hf, hloc, Or.inr (Or.inr hrural)⟩)
  · let poor := Finset.univ \ rich
    have hpoor : n ≤ poor.card := by
      simp only [poor, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    let e := poor.orderEmbOfCardLe hpoor
    refine Or.inr (Or.inr ⟨e, fun i => ?_⟩)
    have hni := (Finset.mem_sdiff.mp (poor.orderEmbOfCardLe_mem hpoor i)).2
    have ha : (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard ≤ 1 := by
      by_contra! ha
      exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    exact ⟨ha, R.rural_of_two_attachments (e i) hc hZ hUG hΩ hnc (ha.trans (by decide))⟩

/-- In a nested society the fan cases give near-rurality or an obstruction.
The remaining case consists of many rural regions with at most one attachment. -/
theorem OrderedMinimumBumpRegions.nearlyRural_or_obstruction_or_rural_regions
    {s k r m n : ℕ} (R : OrderedMinimumBumpRegions U k r) (hm : 102 ≤ m)
    (hs : 8 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 6)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hUG : U.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ U.Ω) (hnc : ¬ ∃ P Q, U.IsCross P Q)
    (hr : (m - 1) * (Z.ncard * Z.ncard) + n ≤ r) :
    (IsNearlyRural S ∨ HasSocietyObstruction S) ∨
    ∃ e : Fin n ↪o Fin r, ∀ i,
      (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard ≤ 1 ∧
      ∃ A : Society V E, A.G = R.left (e i) ∧
        A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ U.Ω.bar) ∧ A.IsRuralSociety := by
  rcases R.turtle_or_fan_or_rural_regions (by omega : 45 ≤ m) hc hZ hUG hΩ hnc hr with
    ht | ⟨_, x, y, _, _, _, _, _, _, hf, _, hres⟩ | hpoor
  · exact Or.inl (Or.inr (Or.inl ht))
  · by_cases hxy : x ∈ S.Ω.bar ∨ y ∈ S.Ω.bar
    · exact Or.inl (nearlyRural_or_obstruction_of_large_boundary_hub_fan hs (by omega)
        (fun j hj => hc j (by omega)) hn hf hxy)
    · have hx : x ∉ S.Ω.bar := fun hx => hxy (Or.inl hx)
      have hy : y ∉ S.Ω.bar := fun hy => hxy (Or.inr hy)
      exact Or.inl ((nearlyRural_or_turtle_of_large_interior_fan hf hc hm hx hy
        ((hres.resolve_left hx).resolve_left hy)).imp_right Or.inl)
  · exact Or.inr hpoor

/-- To discharge the bounded-depth input it suffices to classify societies
carrying the minimum regions in the cross-free deletion. The number of
regions and the cosmopolitan threshold may depend on the original depth. -/
theorem bounded_depth_classification_of_ordered_minimum_regions
    (classify : ∀ d : ℕ, ∃ r k₀ : ℕ, ∀ {V E : Type} {s : ℕ} (S T : Society V E) (Z : Set V),
      25 ≤ s → S.IsKConnected 6 → IsNestedSociety S s → IsCosmopolitan S k₀ →
      S.HasLinearDecompositionOfDepthLE d →
      Z ⊆ V(S.G) → Z.ncard ≤ 8 * d → T.G = deleteVertices S.G Z → S.Ω.IsRestriction Zᶜ T.Ω →
      (¬ ∃ P Q, T.IsCross P Q) → OrderedMinimumBumpRegions T (4 * d) r →
      IsNearlyRural S ∨ HasSocietyObstruction S) : BoundedDepthCosmopolitanClassification := by
  intro d
  obtain ⟨r, k₀, hregion⟩ := classify d
  let q := 12 * d + 1
  let N := intersectionSelectionBound (4 * d) (2 * r)
  let z := 4 * d + (N * q - 1) * (4 * d)
  let k := z + (z + 5) * (z * z) + 1
  refine ⟨max k₀ k, Nat.le_trans (show 1 ≤ k from Nat.succ_pos _) (le_max_right _ _), ?_⟩
  intro V E s S hs hc hcos hn hd
  have hcos' : IsCosmopolitan S k := fun U N ht => (le_max_right _ _).trans (hcos U N ht)
  have hcos₀ : IsCosmopolitan S k₀ := fun U N ht => (le_max_left _ _).trans (hcos U N ht)
  rcases turtle_or_cross_free_minimum_bump_regions_of_isNested (q := q) (N := N)
      (by omega) hn (fun j hj => hc j (by omega)) hcos' hd le_rfl le_rfl (Nat.lt_succ_self _) with ht | hR
  · exact Or.inr (Or.inl ht)
  · obtain ⟨Z, hZ, hcard, T, hTG, hΩ, hnc, ⟨R⟩⟩ := hR
    exact hregion S T Z hs hc hn hcos₀ hd hZ hcard hTG hΩ hnc R

/-- The boundary and interior fan cases reduce bounded-depth classification
to minimum regions admitting rural drawings and at most one strict attachment. -/
theorem bounded_depth_classification_of_poor_rural_regions
    (classify : ∀ d : ℕ, ∃ n k₀ : ℕ, ∀ {V E : Type} {s : ℕ} (S T : Society V E) (Z : Set V),
      25 ≤ s → S.IsKConnected 6 → IsNestedSociety S s → IsCosmopolitan S k₀ →
      S.HasLinearDecompositionOfDepthLE d →
      Z ⊆ V(S.G) → Z.ncard ≤ 8 * d → T.G = deleteVertices S.G Z → S.Ω.IsRestriction Zᶜ T.Ω →
      (¬ ∃ P Q, T.IsCross P Q) → ∀ R : OrderedMinimumBumpRegions T (4 * d) n,
      (∀ i, (regionInteriorAttachments S (R.left i) (R.right i) Z).ncard ≤ 1 ∧
        ∃ A : Society V E, A.G = R.left i ∧
          A.Ω.bar = V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar) ∧ A.IsRuralSociety) →
      IsNearlyRural S ∨ HasSocietyObstruction S) : BoundedDepthCosmopolitanClassification := by
  apply bounded_depth_classification_of_ordered_minimum_regions
  intro d
  obtain ⟨n, k₀, hclassify⟩ := classify d
  refine ⟨(102 - 1) * ((8 * d) * (8 * d)) + n, k₀, ?_⟩
  intro V E s S T Z hs hc hn hcos hd hZ hz hTG hΩ hnc R
  have hcount := Nat.add_le_add_right (Nat.mul_le_mul_left (102 - 1) (Nat.mul_le_mul hz hz)) n
  rcases R.nearlyRural_or_obstruction_or_rural_regions (m := 102)
    le_rfl (by omega : 8 ≤ s) hn hc hZ hTG hΩ hnc hcount with h | ⟨e, he⟩
  · exact h
  · exact hclassify S T Z hs hc hn hcos hd hZ hz hTG hΩ hnc (R.select e) he

/-- It suffices to classify the poor rural regions of a minimum ordered
linked truncation. Turtle and fan configurations lift to the original
society, where the given nest is available for the fan case. -/
theorem bounded_depth_classification_of_vertex_edge_minimum_linked_poor_rural_regions
    (classify : ∀ d : ℕ, ∃ n k₀ : ℕ, ∀ {V E : Type} {s : ℕ}
      (S U T : Society V E) (N : Neighborhood V E) (Z : Set V),
      25 ≤ s → S.IsKConnected 6 → IsNestedSociety S s →
      IsPlanarTruncation S U N → HasOrderedTruncationLinkage S U →
      U.IsKConnected 6 → IsCosmopolitan U k₀ → U.HasLinearDecompositionOfDepthLE d →
      (∀ (W : Society V E) (I : Neighborhood V E), IsPlanarTruncation U W I →
        HasOrderedTruncationLinkage U W → V(U.G).ncard ≤ V(W.G).ncard ∧
          (V(U.G).ncard = V(W.G).ncard → E(U.G).ncard ≤ E(W.G).ncard)) →
      Z ⊆ V(U.G) → Z.ncard ≤ 8 * d → T.G = deleteVertices U.G Z → U.Ω.IsRestriction Zᶜ T.Ω →
      (¬ ∃ P Q, T.IsCross P Q) → ∀ R : OrderedMinimumBumpRegions T (4 * d) n,
      (∀ i, (regionInteriorAttachments U (R.left i) (R.right i) Z).ncard ≤ 1 ∧
        ∃ A : Society V E, A.G = R.left i ∧
          A.Ω.bar = V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar) ∧ A.IsRuralSociety) →
      IsNearlyRural S ∨ HasSocietyObstruction S) : BoundedDepthCosmopolitanClassification := by
  intro d
  let D := 2 * d
  obtain ⟨n, k₀, hclassify⟩ := classify D
  let r := 101 * ((8 * D) * (8 * D)) + n
  let q := 12 * D + 1
  let b := intersectionSelectionBound (4 * D) (2 * r)
  let z := 4 * D + (b * q - 1) * (4 * D)
  let k := z + 101 * (z * z) + 1
  have hk : 1 ≤ max k₀ k := (show 1 ≤ k from Nat.succ_pos _).trans (le_max_right _ _)
  refine ⟨max k₀ k, hk, ?_⟩
  intro V E s S hs hc hcos hn hd
  obtain ⟨U, N, htr, hlink, hmin⟩ := exists_vertex_edge_minimum_ordered_linked_planarTruncation hcos hk
  have hcU := htr.connected hc
  have hcosU := hcos.truncation hk htr
  have hcos₀ : IsCosmopolitan U k₀ := fun W I hWI => (le_max_left _ _).trans (hcosU W I hWI)
  have hcos' : IsCosmopolitan U k := fun W I hWI => (le_max_right _ _).trans (hcosU W I hWI)
  have hdU : U.HasLinearDecompositionOfDepthLE D := hlink.depth htr hcos hk hd
  have ht (h : HasTurtle U) : IsNearlyRural S ∨ HasSocietyObstruction S :=
    Or.inr (Or.inl (hlink.lift_turtle htr h))
  have hf (h : HasFan U 102) : IsNearlyRural S ∨ HasSocietyObstruction S := by
    obtain ⟨x, y, u, v, P, Q, hf⟩ := hlink.lift_fan htr h
    exact nearlyRural_or_obstruction_of_large_nested_fan (by omega) hn hc hf
  rcases turtle_or_fan_or_cross_free_minimum_bump_regions (m := 102) (r := r) (q := q) (N := b)
      (by decide) (fun j hj => hcU j (by omega)) hcos' hdU le_rfl le_rfl (Nat.lt_succ_self _) with
    h | h | ⟨Z, hZ, hz, T, hTG, hΩ, hnc, ⟨R⟩⟩
  · exact ht h
  · exact hf h
  · have hr : (102 - 1) * (Z.ncard * Z.ncard) + n ≤ r :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (102 - 1) (Nat.mul_le_mul hz hz)) n
    rcases R.turtle_or_fan_or_rural_regions (m := 102) (by decide) hcU hZ hTG hΩ hnc hr with
      h | ⟨_, x, y, u, v, P, Q, _, _, hfan, _, _⟩ | ⟨e, he⟩
    · exact ht h
    · exact hf ⟨x, y, u, v, P, Q, hfan⟩
    · exact hclassify S U T N Z hs hc hn htr hlink hcU hcos₀ hdU hmin hZ hz hTG hΩ hnc (R.select e) he

/-- The same reduction when the closing argument uses only vertex minimality. -/
theorem bounded_depth_classification_of_minimum_linked_poor_rural_regions
    (classify : ∀ d : ℕ, ∃ n k₀ : ℕ, ∀ {V E : Type} {s : ℕ}
      (S U T : Society V E) (N : Neighborhood V E) (Z : Set V),
      25 ≤ s → S.IsKConnected 6 → IsNestedSociety S s →
      IsPlanarTruncation S U N → HasOrderedTruncationLinkage S U →
      U.IsKConnected 6 → IsCosmopolitan U k₀ → U.HasLinearDecompositionOfDepthLE d →
      (∀ (W : Society V E) (I : Neighborhood V E), IsPlanarTruncation U W I →
        HasOrderedTruncationLinkage U W → V(U.G).ncard ≤ V(W.G).ncard) →
      Z ⊆ V(U.G) → Z.ncard ≤ 8 * d → T.G = deleteVertices U.G Z → U.Ω.IsRestriction Zᶜ T.Ω →
      (¬ ∃ P Q, T.IsCross P Q) → ∀ R : OrderedMinimumBumpRegions T (4 * d) n,
      (∀ i, (regionInteriorAttachments U (R.left i) (R.right i) Z).ncard ≤ 1 ∧
        ∃ A : Society V E, A.G = R.left i ∧
          A.Ω.bar = V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar) ∧ A.IsRuralSociety) →
      IsNearlyRural S ∨ HasSocietyObstruction S) : BoundedDepthCosmopolitanClassification := by
  apply bounded_depth_classification_of_vertex_edge_minimum_linked_poor_rural_regions
  intro d
  obtain ⟨n, k₀, h⟩ := classify d
  refine ⟨n, k₀, ?_⟩
  intro V E s S U T N Z hs hc hn htr hlink hcU hcos hd hmin hZ hz hTG hΩ hnc R hpoor
  exact h S U T N Z hs hc hn htr hlink hcU hcos hd
    (fun W I ht hl => (hmin W I ht hl).1) hZ hz hTG hΩ hnc R hpoor

end Paper2.ExtKNTW18
