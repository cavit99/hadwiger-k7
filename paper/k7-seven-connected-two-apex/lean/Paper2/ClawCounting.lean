module

public import Paper2.ClawStability
public import Paper2.Elementary

/-! The graph and edge counts for the three actual pages of an isolated claw. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a < b}

namespace IsolatedRailClaw

variable (C : IsolatedRailClaw D hab)

/-- Distinct real pages share only their common spine. -/
theorem page_inter_eq_spine {i j : Fin 3} (hij : i ≠ j) :
    C.page i ∩ C.page j = C.spine := by
  apply Set.Subset.antisymm _ (Set.subset_inter (C.spine_subset_page i) (C.spine_subset_page j))
  intro x hx
  rcases hx.1 with (hs | hl) | ho
  · exact hs
  · exact (C.leaf_outside_page hij.symm hl hx.2).elim
  · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
    obtain ⟨hi, u, hu, rfl⟩ := mem_iUnion.mp hB
    rcases hx.2 with (hs | hl) | ho
    · exact hs
    · exact (D.outside_on_rail hab.le u.property (C.label j.succ) hl).elim
    · obtain ⟨B', hB'⟩ := mem_iUnion.mp ho
      obtain ⟨hj, v, hv, he⟩ := mem_iUnion.mp hB'
      have hsame : B = B' := ConnectedComponent.eq_of_common_vertex hu (Subtype.ext he ▸ hv)
      exact (C.independent hij (RailDecomp.SlabBridge.bridgeAdjacent hi (hsame.symm ▸ hj)
        (fun e => hij (Fin.succ_injective _ (C.label.injective e))))).elim

/-- Stability places every off-rail bridge of the claw in one of its
real pages. -/
theorem carrier_eq_iUnion_pages (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    C.carrier = ⋃ i, C.page i := by
  apply Set.Subset.antisymm _ (iUnion_subset C.page_subset_carrier)
  intro x hx
  rcases hx with hr | ho
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hr
    revert hj
    refine Fin.cases (fun h => ?_) (fun j h => ?_) j
    · exact mem_iUnion.mpr ⟨0, C.spine_subset_page 0 h⟩
    · exact mem_iUnion.mpr ⟨j, C.leaf_subset_page j h⟩
  · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
    obtain ⟨⟨j, hj⟩, u, hu, rfl⟩ := mem_iUnion.mp hB
    revert hj
    refine Fin.cases (fun h => ?_) (fun j h => ?_) j
    · obtain ⟨j, hj⟩ := C.spine_bridge_has_leaf stable B h
      exact mem_iUnion.mpr ⟨j, C.mem_offRail_page hj hu⟩
    · exact mem_iUnion.mpr ⟨j, C.mem_offRail_page h hu⟩

theorem page_interiors_disjoint :
    Pairwise (fun i j : Fin 3 => Disjoint (C.page i \ C.spine) (C.page j \ C.spine)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact hi.2 (C.page_inter_eq_spine hij ▸ show x ∈ C.page i ∩ C.page j from ⟨hi.1, hj.1⟩)

/-- Distinct page interiors have no edges between them in the host. -/
theorem page_interiors_nonadjacent {i j : Fin 3} (hij : i ≠ j) {x y : V}
    (hx : x ∈ C.page i \ C.spine) (hy : y ∈ C.page j \ C.spine) :
    ¬ G.Adj x y := by
  intro h
  have hy' := C.page_contains_neighbour_of_not_spine hx.1 hx.2 (C.page_subset_carrier j hy.1) h
  exact hy.2 (C.page_inter_eq_spine hij ▸ show y ∈ C.page i ∩ C.page j from ⟨hy',hy.1⟩)

theorem carrier_eq_spine_union_interiors (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    C.carrier = C.spine ∪ ⋃ i, (C.page i \ C.spine) := by
  rw [C.carrier_eq_iUnion_pages stable]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    by_cases hs : x ∈ C.spine
    · exact Or.inl hs
    · exact Or.inr (mem_iUnion.mpr ⟨i, hi, hs⟩)
  · rintro x (hs | ho)
    · exact mem_iUnion.mpr ⟨0, C.spine_subset_page 0 hs⟩
    · obtain ⟨i, hi, _⟩ := mem_iUnion.mp ho
      exact mem_iUnion.mpr ⟨i, hi⟩

theorem carrier_order [Finite V] (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    C.carrier.ncard = C.spine.ncard + ∑ i : Fin 3, (C.page i \ C.spine).ncard := by
  have disj : Disjoint C.spine (⋃ i, C.page i \ C.spine) := by
    apply Set.disjoint_left.mpr
    intro x hx hh
    obtain ⟨_, _, hn⟩ := mem_iUnion.mp hh
    exact hn hx
  rw [C.carrier_eq_spine_union_interiors stable, Set.ncard_union_eq disj,
    Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) C.page_interiors_disjoint,
    finsum_eq_sum_of_fintype]

/-- The union graph is exactly the union of the three real page graphs. -/
theorem carrier_graph_union (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    (railSection G C.carrier).edgeSet = ⋃ i, (railSection G (C.page i)).edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [Set.mem_iUnion]
    change (x ∈ C.carrier ∧ y ∈ C.carrier ∧ G.Adj x y) ↔
      ∃ i, x ∈ C.page i ∧ y ∈ C.page i ∧ G.Adj x y
    constructor
    · intro ⟨hx, hy, he⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (C.carrier_eq_iUnion_pages stable ▸ hx)
      by_cases xs : x ∈ C.spine
      · obtain ⟨j, hj⟩ := mem_iUnion.mp (C.carrier_eq_iUnion_pages stable ▸ hy)
        exact ⟨j, C.spine_subset_page j xs, hj, he⟩
      · exact ⟨i, hi, C.page_contains_neighbour_of_not_spine hi xs hy he, he⟩
    · rintro ⟨i, hx, hy, he⟩
      exact ⟨C.page_subset_carrier i hx, C.page_subset_carrier i hy, he⟩

theorem page_edges_share_spine {i j : Fin 3} (hij : i ≠ j) :
    (railSection G (C.page i)).edgeSet ∩ (railSection G (C.page j)).edgeSet =
      (railSection G C.spine).edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    change (x ∈ C.page i ∧ y ∈ C.page i ∧ G.Adj x y) ∧
      (x ∈ C.page j ∧ y ∈ C.page j ∧ G.Adj x y) ↔ x ∈ C.spine ∧ y ∈ C.spine ∧ G.Adj x y
    constructor
    · intro ⟨⟨hx, hy, he⟩, ⟨hx', hy', _⟩⟩
      exact ⟨C.page_inter_eq_spine hij ▸ show x ∈ C.page i ∩ C.page j from ⟨hx, hx'⟩,
        C.page_inter_eq_spine hij ▸ show y ∈ C.page i ∩ C.page j from ⟨hy, hy'⟩, he⟩
    · intro ⟨hx, hy, he⟩
      exact ⟨⟨C.spine_subset_page i hx, C.spine_subset_page i hy, he⟩,
        ⟨C.spine_subset_page j hx, C.spine_subset_page j hy, he⟩⟩

/-- The shared spine is an induced path. -/
theorem spine_graph_edges (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    (railSection G C.spine).edgeSet = (D.route hab.le (C.label 0)).edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    change (x ∈ C.spine ∧ y ∈ C.spine ∧ G.Adj x y) ↔ s(x,y) ∈ (D.route hab.le (C.label 0)).edgeSet
    exact ⟨fun ⟨hx, hy, he⟩ => C.hostBoundary.same_rail_edge_used_of_stable stable (i := 0) hx hy he,
      fun he => ⟨(D.route hab.le (C.label 0)).fst_mem_support_of_mem_edges he,
        (D.route hab.le (C.label 0)).snd_mem_support_of_mem_edges he,
        (D.route hab.le (C.label 0)).adj_of_mem_edges he⟩⟩

theorem spine_edge_count (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    edgeCount (railSection G C.spine) = C.spine.ncard - 1 := by
  classical
  let p := D.route hab.le (C.label 0)
  have hp : p.IsPath := D.route_isPath hab.le (C.label 0)
  have edges : (↑p.edges.toFinset : Set (Sym2 V)) = p.edgeSet := by
    ext x
    simp [Walk.edgeSet]
  have verts : (↑p.support.toFinset : Set V) = C.spine := by
    ext x
    simp [p, walkVertices]
  rw [edgeCount, C.spine_graph_edges stable, ← edges, ← verts, Set.ncard_coe_finset,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
    List.toFinset_card_of_nodup hp.support_nodup, Walk.length_edges, Walk.length_support]
  omega

theorem carrier_edge_count [Finite V] (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    edgeCount (railSection G C.carrier) + 2 * (C.spine.ncard - 1) =
      ∑ i : Fin 3, edgeCount (railSection G (C.page i)) := by
  let U := (railSection G C.carrier).edgeSet
  let A (i : Fin 3) := (railSection G (C.page i)).edgeSet
  let S := (railSection G C.spine).edgeSet
  have subA (i : Fin 3) : S ⊆ A i :=
    edgeSet_mono (fun _ _ h => ⟨C.spine_subset_page i h.1, C.spine_subset_page i h.2.1, h.2.2⟩)
  have subU : S ⊆ U :=
    edgeSet_mono (fun _ _ h =>
      ⟨C.page_subset_carrier 0 (C.spine_subset_page 0 h.1),
        C.page_subset_carrier 0 (C.spine_subset_page 0 h.2.1), h.2.2⟩)
  have hU : U = ⋃ i, A i := C.carrier_graph_union stable
  have hd : Pairwise (fun i j => Disjoint (A i \ S) (A j \ S)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro e hi hj
    apply hi.2
    change e ∈ (railSection G C.spine).edgeSet
    exact C.page_edges_share_spine hij ▸ show e ∈ A i ∩ A j from ⟨hi.1, hj.1⟩
  have hpart : U \ S = ⋃ i, A i \ S := by
    rw [hU, Set.iUnion_sdiff]
  have hcard : (U \ S).ncard = ∑ i, (A i \ S).ncard := by
    rw [hpart, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd, finsum_eq_sum_of_fintype]
  have hpage (i : Fin 3) : (A i \ S).ncard + S.ncard = (A i).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (subA i)
  have hcarrier : (U \ S).ncard + S.ncard = U.ncard := Set.ncard_sdiff_add_ncard_of_subset subU
  have hspine : S.ncard = C.spine.ncard - 1 := C.spine_edge_count stable
  have h₀ := hpage 0
  have h₁ := hpage 1
  have h₂ := hpage 2
  change U.ncard + 2 * (C.spine.ncard - 1) = ∑ i, (A i).ncard
  simp only [Fin.sum_univ_three] at hcard ⊢
  omega

theorem carrier_contains_neighbour {x y : V} (hx : x ∈ C.carrier)
    (hp : x ∉ C.hostBoundary.portals) (e : G.Adj x y) : y ∈ C.carrier := by
  have h := D.advancingSection_closed hab.le C.label C.label.injective C.advancing
    (fun j r h => Or.inl (C.isolated j r h)) hx hp e
  exact h.resolve_right (by
    rintro ⟨r, hrs, _, j, hj⟩
    obtain ⟨l, rfl⟩ := C.isolated j r hj
    exact C.advancing l ((hrs a).trans (hrs b).symm))

private theorem sevenConnected_degree [Finite V] (hG : IsSevenConnected G) (x : V) :
    7 ≤ Paper2.degree G x := by
  let N := G.neighborSet x
  let H : Set V := {x}
  let B := (H ∪ N)ᶜ
  have hn : Disjoint H N := Set.disjoint_left.mpr (fun _ h h' => G.irrefl ((Set.mem_singleton_iff.mp h) ▸ h'))
  change 7 ≤ N.ncard
  by_cases hb : B.Nonempty
  · have hsep := hG.2 H B ⟨x, rfl⟩ hb
      (Set.disjoint_left.mpr (fun _ h h' => h' (Or.inl h)))
      (fun u hu v hv he => hv (Or.inr (show G.Adj x v from (Set.mem_singleton_iff.mp hu) ▸ he)))
    have hset : (H ∪ B)ᶜ = N := by
      ext y
      by_cases h : y ∈ H
      · have hn' : y ∉ N := Set.disjoint_left.mp hn h
        simp [B, h, hn']
      · simp [B, h]
    exact hset ▸ hsep
  · have hset : H ∪ N = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      by_contra hy
      exact hb ⟨y, hy⟩
    have h := Set.ncard_union_eq hn
    rw [hset, Set.ncard_univ, Set.ncard_singleton] at h
    have horder : 7 < Nat.card V := hG.1
    omega

theorem carrier_degree [Finite V] (hG : IsSevenConnected G) (x : V)
    (hx : x ∈ C.carrier \ C.hostBoundary.portals) :
    7 ≤ Paper2.degree (railSection G C.carrier) x := by
  have hn : (railSection G C.carrier).neighborSet x = G.neighborSet x := by
    ext y
    change x ∈ C.carrier ∧ y ∈ C.carrier ∧ G.Adj x y ↔ G.Adj x y
    exact ⟨fun h => h.2.2, fun e => ⟨hx.1, C.carrier_contains_neighbour hx.1 hx.2 e, e⟩⟩
  change 7 ≤ ((railSection G C.carrier).neighborSet x).ncard
  rw [hn]
  exact sevenConnected_degree hG x

/-- All but the eight portal vertices keep their full host degrees. -/
theorem carrier_degree_sum [Finite V] (hG : IsSevenConnected G)
    (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    7 * (C.spine.ncard + ∑ i : Fin 3, (C.page i \ C.spine).ncard) ≤
      2 * edgeCount (railSection G C.carrier) + 56 := by
  classical
  let := Fintype.ofFinite V
  let A := (C.carrier \ C.hostBoundary.portals).toFinset
  let U := railSection G C.carrier
  have hcard := Set.ncard_sdiff_add_ncard_of_subset C.hostBoundary.portals_subset_vertices
  rw [C.hostBoundary.ncard_portals] at hcard
  have ha : A.card = (C.carrier \ C.hostBoundary.portals).ncard := by
    exact (Set.ncard_eq_toFinset_card' _).symm
  have hdeg : 7 * A.card ≤ 2 * edgeCount U := by
    rw [← Paper2.sum_degree U]
    calc
      7 * A.card = ∑ _ ∈ A, 7 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ A, Paper2.degree U x :=
        Finset.sum_le_sum (fun x hx => C.carrier_degree hG x (Set.mem_toFinset.mp hx))
      _ ≤ ∑ x, Paper2.degree U x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [← C.carrier_order stable]
  change 7 * C.carrier.ncard ≤ 2 * edgeCount U + 56
  change (C.carrier \ C.hostBoundary.portals).ncard + 2 * 4 = C.carrier.ncard at hcard
  omega

/-- The edges joining the spine to the interior of one page. -/
def crossEdges (i : Fin 3) : Set (Sym2 V) :=
  {e | ∃ x ∈ C.spine, ∃ y ∈ C.page i \ C.spine, G.Adj x y ∧ s(x,y) = e}

def crossNeighbours (i : Fin 3) (x : V) : Set V :=
  {y | x ∈ C.spine ∧ y ∈ C.page i \ C.spine ∧ G.Adj x y}

theorem crossEdges_ncard [Fintype V] (i : Fin 3) :
    (C.crossEdges i).ncard = ∑ x : V, (C.crossNeighbours i x).ncard := by
  let fiber (x : V) := (fun y => s(x,y)) '' C.crossNeighbours i x
  have union : C.crossEdges i = ⋃ x, fiber x := by
    ext e
    rw [mem_iUnion]
    exact ⟨fun ⟨x, hx, y, hy, h, he⟩ => ⟨x, y, ⟨hx,hy,h⟩, he⟩,
      fun ⟨x, y, ⟨hx, hy, h⟩, he⟩ => ⟨x, hx, y, hy, h, he⟩⟩
  have hd : Pairwise (fun x y => Disjoint (fiber x) (fiber y)) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    rintro e ⟨u, ⟨hx, hu, _⟩, rfl⟩ ⟨v, ⟨hy, hv, _⟩, he⟩
    rcases Sym2.eq_iff.mp he with h | h
    · exact hxy h.1.symm
    · exact hu.2 (h.1 ▸ hy)
  rw [union, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd, finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro x _
  exact Set.ncard_image_of_injective _ (fun _ _ h => (Sym2.congr_right.mp h))

theorem spine_portals :
    C.spine ∩ C.hostBoundary.portals = {C.hostBoundary.left 0, C.hostBoundary.right 0} := by
  let R := C.hostBoundary
  apply Set.Subset.antisymm
  · rintro x ⟨hx, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
    · have h : j = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp (R.disjoint hn) (R.left_mem_rail j) hx
      exact Or.inl (congrArg R.left h)
    · have h : j = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp (R.disjoint hn) (R.right_mem_rail j) hx
      exact Or.inr (congrArg R.right h)
  · rintro x (rfl | hx)
    · exact ⟨R.left_mem_rail 0, R.left_mem_portal 0⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨R.right_mem_rail 0, R.right_mem_portal 0⟩

/-- Counting the degrees on the spine counts spine edges twice and
each edge to a page interior once. -/
theorem spine_degree_sum [Finite V] (hG : IsSevenConnected G)
    (stable : C.hostBoundary.inducedLinkage.StableBridges) :
    7 * C.spine.ncard ≤
      2 * (C.spine.ncard - 1) + (∑ i : Fin 3, (C.crossEdges i).ncard) + 14 := by
  classical
  let := Fintype.ofFinite V
  let A := (C.spine \ C.hostBoundary.portals).toFinset
  let U := railSection G C.carrier
  let S := railSection G C.spine
  let N (x : V) : Set V := {y | x ∈ C.spine ∧ U.Adj x y}
  have neighbours (x : V) :
      N x = S.neighborSet x ∪ ⋃ i, C.crossNeighbours i x := by
    ext y
    have ds := C.carrier_eq_spine_union_interiors stable
    constructor
    · rintro ⟨hx, _, hy, e⟩
      rcases ds ▸ hy with hs | ho
      · exact Or.inl ⟨hx, hs, e⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp ho
        exact Or.inr (mem_iUnion.mpr ⟨i, hx, hi, e⟩)
    · rintro (⟨hx, hy, e⟩ | ho)
      · exact ⟨hx, ds.symm ▸ Or.inl hx, ds.symm ▸ Or.inl hy, e⟩
      · obtain ⟨i, hx, hy, e⟩ := mem_iUnion.mp ho
        exact ⟨hx, ds.symm ▸ Or.inl hx, ds.symm ▸ Or.inr (mem_iUnion.mpr ⟨i, hy⟩), e⟩
  have sep (x : V) : Disjoint (S.neighborSet x) (⋃ i, C.crossNeighbours i x) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨_, hy, _⟩ h
    obtain ⟨i, _, hp, _⟩ := mem_iUnion.mp h
    exact hp.2 hy
  have pairwise (x : V) : Pairwise (fun i j => Disjoint (C.crossNeighbours i x) (C.crossNeighbours j x)) :=
    fun i j h => (C.page_interiors_disjoint h).mono (fun _ h => h.2.1) (fun _ h => h.2.1)
  have counts (x : V) : (N x).ncard = Paper2.degree S x + ∑ i, (C.crossNeighbours i x).ncard := by
    rw [neighbours, Set.ncard_union_eq (sep x), Set.ncard_iUnion_of_finite
      (fun _ => Set.toFinite _) (pairwise x), finsum_eq_sum_of_fintype]
    rfl
  have total : (∑ x, (N x).ncard) = 2 * (C.spine.ncard - 1) + ∑ i, (C.crossEdges i).ncard := by
    simp_rw [counts, Finset.sum_add_distrib, Paper2.sum_degree S, C.crossEdges_ncard]
    change 2 * edgeCount (railSection G C.spine) + (∑ x, ∑ i, (C.crossNeighbours i x).ncard) = _
    rw [C.spine_edge_count stable, Finset.sum_comm]
  have lower : 7 * A.card ≤ ∑ x, (N x).ncard := by
    calc
      7 * A.card = ∑ _ ∈ A, 7 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ A, (N x).ncard := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' := Set.mem_toFinset.mp hx
        have hN : N x = U.neighborSet x := by
          ext y
          exact ⟨fun h => h.2, fun h => ⟨hx'.1, h⟩⟩
        rw [hN]
        exact C.carrier_degree hG x ⟨C.page_subset_carrier 0 (C.spine_subset_page 0 hx'.1), hx'.2⟩
      _ ≤ ∑ x, (N x).ncard :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have ha : A.card + 2 = C.spine.ncard := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (show C.spine ∩ C.hostBoundary.portals ⊆ C.spine from
      inter_subset_left)
    have hcard : (C.spine ∩ C.hostBoundary.portals).ncard = 2 :=
      C.spine_portals.symm ▸ Set.ncard_pair (C.hostBoundary.advances 0)
    have hset : C.spine \ (C.spine ∩ C.hostBoundary.portals) = C.spine \ C.hostBoundary.portals := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hcard, hset, Set.ncard_eq_toFinset_card'] at h
    exact h
  omega

/-- The isolated claw count on the actual pages. The hypotheses are
the two geometric edge bounds proved by the page drawing argument. -/
theorem leaf_order_of_page_bounds [Finite V] (hG : IsSevenConnected G)
    (stable : C.hostBoundary.inducedLinkage.StableBridges)
    (pageBound : ∀ i, edgeCount (railSection G (C.page i)) + (C.leaf i).ncard + 3 ≤
      2 * C.spine.ncard + 3 * (C.page i \ C.spine).ncard)
    (crossBound : ∀ i, (C.crossEdges i).ncard + 2 ≤
      C.spine.ncard + 2 * (C.page i \ C.spine).ncard) :
    (∑ i : Fin 3, (C.leaf i).ncard) ≤ 22 := by
  have hs : 1 ≤ C.spine.ncard := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨_, (D.route hab.le (C.label 0)).start_mem_support⟩
  exact isolated_claw_leaf_order hs pageBound (C.carrier_edge_count stable) (C.carrier_degree_sum hG stable)
    crossBound (C.spine_degree_sum hG stable)

/-- Eight consecutive portal contacts on a moving leaf already exceed
the total allowed by the three-page count. -/
theorem leaf_order_ge_eight [Finite V] (hD : D.Homogeneous)
    (hlen : a.val + 7 ≤ b.val) (i : Fin 3) : 8 ≤ (C.leaf i).ncard := by
  let cut (j : Fin 8) : Fin (n + 1) := ⟨a.val + j.val, by have := j.isLt; have := b.isLt; omega⟩
  have hstat : ¬ D.Stationary (C.label i.succ) :=
    fun h => C.advancing i.succ ((h a).trans (h b).symm)
  let f (j : Fin 8) : V := D.contact (cut j) (C.label i.succ)
  have hf : Function.Injective f := by
    intro j k h
    apply le_antisymm
    · by_contra hjk
      have hcut : cut k < cut j := by
        change a.val + k.val < a.val + j.val
        exact Nat.add_lt_add_left (Nat.lt_of_not_ge hjk) _
      exact RailDecomp.neq_of_not_stationary hD hcut hstat h.symm
    · by_contra hkj
      have hcut : cut j < cut k := by
        change a.val + j.val < a.val + k.val
        exact Nat.add_lt_add_left (Nat.lt_of_not_ge hkj) _
      exact RailDecomp.neq_of_not_stationary hD hcut hstat h
  have hle : range f ⊆ C.leaf i := by
    rintro _ ⟨j, rfl⟩
    have ha : a ≤ cut j := Nat.le_add_right ..
    have hb : cut j ≤ b := by change a.val + j.val ≤ b.val; have := j.isLt; omega
    exact D.contact_mem_route ha hb (C.label i.succ)
  have card := Set.ncard_le_ncard hle
  rwa [Set.ncard_range_of_injective hf, Nat.card_fin] at card

theorem no_long_claw_of_page_bounds [Finite V] (hG : IsSevenConnected G) (hD : D.Homogeneous)
    (stable : C.hostBoundary.inducedLinkage.StableBridges) (hlen : a.val + 7 ≤ b.val)
    (pageBound : ∀ i, edgeCount (railSection G (C.page i)) + (C.leaf i).ncard + 3 ≤
      2 * C.spine.ncard + 3 * (C.page i \ C.spine).ncard)
    (crossBound : ∀ i, (C.crossEdges i).ncard + 2 ≤
      C.spine.ncard + 2 * (C.page i \ C.spine).ncard) : False := by
  have h := C.leaf_order_of_page_bounds hG stable pageBound crossBound
  have h₀ := C.leaf_order_ge_eight hD hlen 0
  have h₁ := C.leaf_order_ge_eight hD hlen 1
  have h₂ := C.leaf_order_ge_eight hD hlen 2
  simp only [Fin.sum_univ_three] at h
  omega

end IsolatedRailClaw

end Paper2
