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
import Paper2.ExtKNTW18.PoorRuralCaps
import Paper2.ExtKNTW18.PoorRuralRegions
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.WindmillPlacement
import Paper2.ExtKNTW18.PoorRuralWindmills
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Restriction
import Mathlib.Combinatorics.Pigeonhole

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

/-- Bounded-depth classification reduces to disjoint normalized caps with
the same sole attachment. Each cap retains its two boundary corners and
a packing of strict bumps larger than its interface. -/
theorem bounded_depth_classification_of_attached_normalized_caps
    (classify : ∀ d : ℕ, ∃ m k₀ : ℕ, ∀ {V E : Type} {s n : ℕ}
      (S U T : Society V E) (N : Neighborhood V E) (Z : Set V)
      (t : Fin n → V) (X : Fin n → Graph V E),
      25 ≤ s → S.IsKConnected 6 → IsNestedSociety S s →
      IsPlanarTruncation S U N → HasOrderedTruncationLinkage S U →
      IsCosmopolitan U k₀ → U.IsLinearDecomposition t X →
      (∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d) →
      (∀ (W : Society V E) (I : Neighborhood V E), IsPlanarTruncation U W I →
        HasOrderedTruncationLinkage U W → V(U.G).ncard ≤ V(W.G).ncard ∧
          (V(U.G).ncard = V(W.G).ncard → E(U.G).ncard ≤ E(W.G).ncard)) →
      Z ⊆ V(U.G) → Z.ncard ≤ 8 * d + (4 * d + 2) + (4 * d + 2) →
      T.G = deleteVertices U.G Z → U.Ω.IsRestriction Zᶜ T.Ω → (¬ ∃ P Q, T.IsCross P Q) →
      ∀ R : NormalizedClosedIntervalCaps U T Z t (4 * d + 2) m,
      ∀ z ∈ Z, (∀ i, regionInteriorAttachments U (R.left i) (R.right i) Z = {z}) →
      (∀ i, HasStrictBumpPacking T (R.left i) (R.right i) (4 * d + 4)) →
      (∀ i v, v ∈ V(R.left i) \ V(R.right i) → ∃ x ∈ T.Ω.bar,
        Nonempty (GraphWalk ((R.left i).induce (V(R.left i) \ V(R.right i))) v x)) →
      IsNearlyRural S ∨ HasSocietyObstruction S) : BoundedDepthCosmopolitanClassification := by
  classical
  intro d
  let D := 2 * d
  obtain ⟨m, k₀, hclassify⟩ := classify D
  let c := 4 * D + 2
  let z₀ := 8 * D
  let z := z₀ + c + c
  let q₁ := z * (m - 1) + 1
  let a := 101 * (z * z) + q₁
  let r₄ := z₀ + c + a + 2
  let r₃ := intersectionSelectionBound c ((r₄ - 1) * 2 ^ c + 1)
  let r₂ := (r₃ - 1) * (2 * D + 1) + 1
  let r₁ := r₂ + 1
  let p := c + r₁
  let r := max 2 (intersectionSelectionBound c ((p - 1) * 2 ^ c + 1))
  let bumps := 4 * D + 4
  let reserve := (bumps - 1) * 2 ^ c + 1
  let q := 12 * D + 2 + reserve
  let b := intersectionSelectionBound (4 * D) (2 * r)
  let w := 4 * D + (b * q - 1) * (4 * D)
  let k := w + 101 * (w * w) + 1
  have hk : 1 ≤ max k₀ k := (show 1 ≤ k from Nat.succ_pos _).trans (le_max_right _ _)
  refine ⟨max k₀ k, hk, ?_⟩
  intro V E s S hs hc hcos hn hd
  obtain ⟨U, N, htr, hlink, hmin⟩ := exists_vertex_edge_minimum_ordered_linked_planarTruncation hcos hk
  have hcU := htr.connected hc
  have hcosU := hcos.truncation hk htr
  have hcos₀ : IsCosmopolitan U k₀ := fun W I hWI => (le_max_left _ _).trans (hcosU W I hWI)
  have hcos' : IsCosmopolitan U k := fun W I hWI => (le_max_right _ _).trans (hcosU W I hWI)
  have hdU : U.HasLinearDecompositionOfDepthLE D := hlink.depth htr hcos hk hd
  have finishFan (h : HasFan U 102) : IsNearlyRural S ∨ HasSocietyObstruction S := by
    obtain ⟨x, y, u, v, P, Q, hf⟩ := hlink.lift_fan htr h
    exact nearlyRural_or_obstruction_of_large_nested_fan (by omega) hn hc hf
  rcases turtle_or_fan_or_cross_free_cornered_minimum_bump_regions
      (m := 102) (r := r) (q := q) (N := b) (p := reserve) (by decide) (le_max_left _ _)
      (fun j hj => hcU j (by omega)) hcos' hdU le_rfl le_rfl (Nat.lt_succ_self _) with
    h | h | ⟨Z₀, hZ₀, hZ₀n, T₀, hT₀, hΩ₀, hnc₀, ⟨R₀⟩⟩
  · exact Or.inr (Or.inl (hlink.lift_turtle htr h))
  · exact finishFan h
  obtain ⟨n, t, X, ht, hXd⟩ := hdU
  have hbumps : 0 < bumps := by dsimp [bumps]; omega
  obtain ⟨Z, hZ, hZn, T, hTG, hΩ, hnc, R, hRp⟩ :=
    R₀.disjoint_normalized_caps_with_bumps
      (p := p) (r₁ := r₁) (r₂ := r₂) (r₃ := r₃) (r₄ := r₄) (m := a)
      hZ₀ hT₀ hΩ₀ hnc₀ ht hXd (Nat.succ_pos _) (by dsimp [p, r₁]; omega) le_rfl
      (le_max_right _ _) le_rfl (Nat.lt_succ_self _) le_rfl (by dsimp [r₄]; omega)
      (by dsimp [r₄, z₀]; omega) hbumps le_rfl
  have hz : Z.ncard ≤ z := by dsimp [z, z₀, c]; omega
  have hfam : (102 - 1) * (Z.ncard * Z.ncard) + q₁ ≤ a :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 101 (Nat.mul_le_mul hz hz)) q₁
  rcases R.fan_or_poor_caps_with_bumps hZ hTG hΩ ht.clockwise_t ht.range_t (by decide) hfam
      hbumps hRp with hf | ⟨R', hpoor, hpack, hreach⟩
  · exact finishFan hf
  by_cases hu : ∃ i, regionInteriorAttachments U (R'.left i) (R'.right i) Z = ∅
  · obtain ⟨i, hi⟩ := hu
    obtain ⟨W, I, hWI, hWlink, hlt⟩ := R'.strict_truncation_of_unattached_cap i hcU hZ hTG hΩ hnc hi
    exact (not_lt_of_ge (hmin W I hWI hWlink).1 hlt).elim
  have hZfin := U.finite_V.subset hZ
  have sole (i : Fin q₁) : ∃ u, regionInteriorAttachments U (R'.left i) (R'.right i) Z = {u} := by
    have hfin := hZfin.subset
      (show regionInteriorAttachments U (R'.left i) (R'.right i) Z ⊆ Z from fun _ h => h.1)
    exact Set.ncard_eq_one.mp ((hpoor i).antisymm
      ((Set.ncard_pos hfin).mpr (Set.nonempty_iff_ne_empty.mpr fun hi => hu ⟨i, hi⟩)))
  choose u hu' using sole
  have huZ (i : Fin q₁) : u i ∈ Z :=
    (show u i ∈ regionInteriorAttachments U (R'.left i) (R'.right i) Z from
      (hu' i).symm ▸ mem_singleton _).1
  have hp : hZfin.toFinset.card * (m - 1) < (Finset.univ : Finset (Fin q₁)).card := by
    rw [← Set.ncard_eq_toFinset_card Z hZfin, Finset.card_univ, Fintype.card_fin]
    exact (Nat.mul_le_mul_right (m - 1) hz).trans_lt (Nat.lt_succ_self _)
  obtain ⟨v, hv, hvcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i _ => hZfin.mem_toFinset.mpr (huZ i)) hp
  let J := (Finset.univ : Finset (Fin q₁)).filter fun i => u i = v
  have hJ : m ≤ J.card := by change m - 1 < J.card at hvcard; omega
  let e := J.orderEmbOfCardLe hJ
  refine hclassify S U T N Z t X hs hc hn htr hlink hcos₀ ht hXd hmin hZ hz hTG hΩ hnc
    (R'.select e) v (hZfin.mem_toFinset.mp hv) ?_ (fun i => hpack (e i)) (fun i => hreach (e i))
  intro i
  have hue := (Finset.mem_filter.mp (J.orderEmbOfCardLe_mem hJ i)).2
  exact (hu' (e i)).trans (congrArg singleton hue)

/-- A sufficiently cosmopolitan nested society of bounded depth is
nearly rural or contains a society obstruction. -/
theorem bounded_depth_classification : BoundedDepthCosmopolitanClassification := by
  apply bounded_depth_classification_of_attached_normalized_caps
  intro d
  refine ⟨18 + 36 * d + 6 * (102 * (36 * d + 101 * (2 * d)) + 1), 0, ?_⟩
  intro V E s n S U T N Z t X hs hc hn htr hlink _hcos ht hd hmin hZ _hZn hTG hΩ hnc
    R z hz ha hpack hreach
  rcases R.windmill_or_fan_of_sole_attachment (htr.connected hc) hmin hZ hTG hΩ hnc ht hd le_rfl
      hz ha hpack (by omega) (by omega) hreach with ⟨m, hm, a, c, b, P, Q, hw⟩ | hf
  · exact nearlyRural_or_obstruction_of_windmill_in_linked_truncation hlink htr
      (fun j hj => hc j (by omega)) hw hm
  · obtain ⟨_, _, _, _, _, _, hf'⟩ := hlink.lift_fan htr hf
    exact nearlyRural_or_obstruction_of_large_nested_fan (by omega) hn hc hf'

end Paper2.ExtKNTW18
