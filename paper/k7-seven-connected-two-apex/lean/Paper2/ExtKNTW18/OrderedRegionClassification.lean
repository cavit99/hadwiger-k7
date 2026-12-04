module

public import Paper2.ExtKNTW18.RegionConnectivity
public import Paper2.ExtKNTW18.NestedFans
public import Paper2.ExtKNTW18.FanExterior
public import Paper2.ExtKNTW18.Reduction
public import GraphMinor.GM09.Section6b
import Paper2.ExtKNTW18.FanRegions
import Paper2.ExtKNTW18.FanPlacement
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.WindmillPlacement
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
      hs hn hc hcos hd (by omega) (by omega) hN hk with ht | hU
  · exact Or.inl ht
  obtain ⟨Z, hZ, hZcard, U, hUG, hΩ, _, hnc, hR⟩ := hU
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
  refine Or.inr ⟨Z ∪ W, hV, hcount, T, hG, horder, ?_, hmin⟩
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

private noncomputable def OrderedMinimumBumpRegions.select {k n r : ℕ}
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
  disjoint_interiors _ _ h := R.disjoint_interiors (e.injective.ne h)
  interior_bump i := R.interior_bump (e i)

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

/-- With enough rich regions, the interior-hub fan case reduces to two
intersecting exterior chords in a society made rural by deleting the hubs.
The other cases retain the boundary-hub fan or the small-attachment regions. -/
theorem OrderedMinimumBumpRegions.classification_or_exterior_jumps_or_rural_regions
    {k r m n : ℕ} (R : OrderedMinimumBumpRegions U k r) (hm : 102 ≤ m) (hc : S.IsKConnected 6)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hUG : U.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ U.Ω) (hnc : ¬ ∃ P Q, U.IsCross P Q)
    (hr : (m - 1) * (Z.ncard * Z.ncard) + n ≤ r) :
    (IsNearlyRural S ∨ HasTurtle S) ∨
    (∃ (e : Fin m ↪o Fin r) (x y : V) (u v : Fin m → V) (P Q : Fin m → Graph V E),
      x ∈ Z ∧ y ∈ Z ∧ IsFan S x y u v P Q ∧
      (∀ i, (V(P i) ∪ V(Q i)) \ {x, y} ⊆ V(R.left (e i)) \ V(R.right (e i))) ∧
      (x ∈ S.Ω.bar ∨ y ∈ S.Ω.bar)) ∨
    (∃ (e : Fin 4 ↪o Fin r) (x y a b : V) (u v : Fin 4 → V) (P Q : Fin 4 → Graph V E),
      x ∈ Z ∧ y ∈ Z ∧ x ∉ S.Ω.bar ∧ y ∉ S.Ω.bar ∧
      ((S.deleteBarVertex x).deleteBarVertex y).IsRuralSociety ∧ IsFan S x y u v P Q ∧
      (∀ i, (V(P i) ∪ V(Q i)) \ {x, y} ⊆ V(R.left (e i)) \ V(R.right (e i))) ∧
      (∀ f : Fin 4 → V, (∀ j, f j = u j ∨ f j = v j) →
        S.Ω.IsClockwiseSeq ([a] ++ List.ofFn f ++ [b])) ∧
      ∃ (J : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
        (K : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j))),
        (V(J.chord) ∩ V(K.chord)).Nonempty) ∨
    ∃ e : Fin n ↪o Fin r, ∀ i,
      (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard ≤ 1 ∧
      ∃ A : Society V E, A.G = R.left (e i) ∧
        A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ U.Ω.bar) ∧ A.IsRuralSociety := by
  rcases R.turtle_or_fan_or_rural_regions (by omega : 45 ≤ m) hc hZ hUG hΩ hnc hr with
    ht | ⟨e, x, y, u, v, P, Q, hx, hy, hf, hloc, hres⟩ | hpoor
  · exact Or.inl (Or.inr ht)
  · by_cases hx' : x ∈ S.Ω.bar
    · exact Or.inr (Or.inl ⟨e, x, y, u, v, P, Q, hx, hy, hf, hloc, Or.inl hx'⟩)
    by_cases hy' : y ∈ S.Ω.bar
    · exact Or.inr (Or.inl ⟨e, x, y, u, v, P, Q, hx, hy, hf, hloc, Or.inr hy'⟩)
    have hR := (hres.resolve_left hx').resolve_left hy'
    rcases nearlyRural_or_turtle_or_intersecting_exterior_fan_jumps hf hc hm hx' hy' hR with
      hnr | ht | ⟨f, a, b, hf', ho, J, K, hmeet⟩
    · exact Or.inl (Or.inl hnr)
    · exact Or.inl (Or.inr ht)
    · exact Or.inr (Or.inr (Or.inl ⟨f.trans e, x, y, a, b, u ∘ f, v ∘ f, P ∘ f, Q ∘ f,
        hx, hy, hx', hy', hR, hf', fun j => hloc (f j), ho, J, K, hmeet⟩))
  · exact Or.inr (Or.inr (Or.inr hpoor))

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

end Paper2.ExtKNTW18
