module

public import Paper2.ExtKNTW18
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section9
import GraphMinor.GM11.Forest

/-! # A multigraph counterexample to the leap upgrade

Take the triangulated lattice on `{0, …, 72}²`, with steps ±(1,0),
±(0,1) and ±(1,−1), and the square perimeter in clockwise order as the
boundary. Add the three edges of a triangle on a = (30,36), c = (36,36)
and b = (42,36). Replace each edge, including the lattice edges, by four
parallel copies. Let the base consist of the lattice copies alone.

* From any interior lattice vertex the six straight lattice rays meet
  the perimeter and have no other common vertex. Every separation
  isolating this vertex from the boundary therefore has order at least
  six.
* Use the squares `[i,72-i]²` for i = 25, …, 1 as rings. The portion of
  the lattice outside the open square `(26,46)²` is a rural
  neighbourhood with that square as its inner cuff. The core contains
  the lattice inside the cuff and the three added pairs. Parallel copies
  can be placed in narrow strips around the lattice segments. Offsets
  proportional to t(1−t) in an edge parameter t keep the copies in
  disjoint angular sectors at each endpoint. At either cuff choose
  offsets towards the neighbourhood, and keep one straight copy of each
  ring edge.
* The west arm to a, the edge ab and the east arm from b form the crossing
  bump. The five columns 31 through 35 give the ordinary bumps.
* The path using the west arm to a, the edge ac and the north arm from c
  crosses column 33. The path using the south arm to c, the edge cb and
  the east arm from b crosses column 39. These two crosses have just c in
  common. The crossing bump through ab and column 33 give a cross avoiding
  c. Thus no vertex deletion makes the society rural.
* Deleting the edges of any triangle removes only three labels. Every
  adjacency, and hence every cross, survives.
* Every path using an edge outside the base contains two of a, b, c.
  Two such paths therefore meet at an interior vertex. The base is
  cross-free by its plane drawing. Three crossed paths, a gridlet and a
  separated doublecross each force two paths with disjoint interiors to
  use edges outside the base. For the gridlet the crossing pairs, with
  indices starting at zero, are (0,3) and (1,2). Its optional common foot
  lies on the perimeter. For a turtle, one crossed leg uses an added
  edge, so the other leg and the neck lie in the base. Some body path
  avoids the exceptional leg and thus also lies in the base. Its far end
  is outside the neck interval or lies on the other leg, which can be
  followed to the boundary. The resulting path crosses a neck bump in
  the base. For a split neck, use the neck bump whose open interval
  contains the body's initial vertex, which lies outside the closed
  interval between the neck's inner feet.

The Lean lemmas certify the parallel-edge and cross-transversal arguments.
The lattice and its nested drawing are specified by the construction
above. Their graph and drawing witnesses are not encoded here.
-/

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S U T : Society V E}

/-- Give each edge four distinct labels with the same ends. -/
def fourParallelCopies (G : Graph V E) : Graph V (E × Fin 4) where
  vertexSet := V(G)
  edgeSet := Prod.fst ⁻¹' E(G)
  IsLink e x y := G.IsLink e.1 x y
  isLink_symm _e _ := ⟨fun _ _ h => h.symm⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h h' => h.left_eq_or_eq h'
  edge_mem_iff_exists_isLink e := G.edge_mem_iff_exists_isLink e.1
  left_mem_of_isLink := fun _ _ _ h => h.left_mem

/-- Every adjacent pair in the four-copy graph has at least four labels. -/
theorem four_parallel_labels {G : Graph V E} (hG : E(G).Finite) {x y : V}
    (h : (fourParallelCopies G).Adj x y) :
    4 ≤ {e | (fourParallelCopies G).IsLink e x y}.ncard := by
  obtain ⟨e, he⟩ := h
  have hsub : range (fun i : Fin 4 => (e.1, i)) ⊆ {e | (fourParallelCopies G).IsLink e x y} := by
    rintro _ ⟨i, rfl⟩
    exact he
  have hfin : {e | (fourParallelCopies G).IsLink e x y}.Finite :=
    (hG.prod (finite_univ : (univ : Set (Fin 4)).Finite)).subset
      (fun _ he' => ⟨IsLink.edge_mem he', mem_univ _⟩)
  have hb := ncard_le_ncard hsub hfin
  rw [ncard_range_of_injective (fun _ _ heq => congrArg Prod.snd heq), Nat.card_fin] at hb
  exact hb

/-- Deleting at most three labels from the four-copy graph preserves
every adjacency of the original graph. -/
theorem adj_survives_four_parallel_copies {G : Graph V E} {F : Set (E × Fin 4)}
    (hF : F.Finite) (hcard : F.ncard ≤ 3) {x y : V} (h : G.Adj x y) :
    ((fourParallelCopies G).deleteEdges F).Adj x y := by
  obtain ⟨e, he⟩ := h
  by_contra hn
  have hsub : range (fun i : Fin 4 => (e, i)) ⊆ F := by
    rintro _ ⟨i, rfl⟩
    by_contra hi
    exact hn ⟨(e, i), he, hi⟩
  have hinj : Function.Injective (fun i : Fin 4 => (e, i)) :=
    fun _ _ heq => congrArg Prod.snd heq
  have hbound := ncard_le_ncard hsub hF
  rw [ncard_range_of_injective hinj, Nat.card_fin] at hbound
  omega

private theorem walk_transfer_adj {E' : Type} {G : Graph V E} {H : Graph V E'}
    (hV : V(G) ⊆ V(H)) (hadj : ∀ {x y}, G.Adj x y → H.Adj x y)
    {a b : V} (W : GraphWalk G a b) :
    ∃ W' : GraphWalk H a b, W'.support = W.support := by
  induction W with
  | nil h => exact ⟨.nil (hV h), rfl⟩
  | cons h W ih =>
    obtain ⟨e, he⟩ := hadj ⟨_, h⟩
    obtain ⟨W', hW'⟩ := ih
    exact ⟨.cons he W', congrArg (List.cons _) hW'⟩

/-- A cross depends only on adjacency and the boundary order. The
transferred paths have exactly the same vertex sets. -/
theorem cross_of_adj_inclusion {E' : Type} {U : Society V E'}
    (hV : V(S.G) ⊆ V(U.G)) (hadj : ∀ {x y}, S.G.Adj x y → U.G.Adj x y)
    (hΩ : U.Ω = S.Ω) {P Q : Graph V E} (h : S.IsCross P Q) :
    ∃ P' Q', U.IsCross P' Q' ∧ V(P') = V(P) ∧ V(Q') = V(Q) := by
  obtain ⟨hd, a, b, c, d, hP, hQ, hc⟩ := h
  have lift {P : Graph V E} {a b : V} (hp : S.IsOmegaPathWithEnds P a b) :
      ∃ P' : Graph V E', U.IsOmegaPathWithEnds P' a b ∧ V(P') = V(P) := by
    obtain ⟨⟨hle, W, hs, hWP, _⟩, hab, ha, hb⟩ := hp
    obtain ⟨W', hW'⟩ := walk_transfer_adj (hle.vertexSet_mono.trans hV)
      (fun h => hadj (Adj.mono hle h)) W
    have hs' : W'.IsSimple := by change W'.support.Nodup; rwa [hW']
    exact ⟨walkSubgraph W', ⟨isGraphPathWithEnds_walkSubgraph hs', hab, hΩ.symm ▸ ha,
      hΩ.symm ▸ hb⟩, (vertexSet_walkSubgraph W').trans (hW' ▸ hWP.symm)⟩
  obtain ⟨P', hP', hPV⟩ := lift hP
  obtain ⟨Q', hQ', hQV⟩ := lift hQ
  exact ⟨P', Q', ⟨hPV.symm ▸ hQV.symm ▸ hd, a, b, c, d, hP', hQ', hΩ.symm ▸ hc⟩,
    hPV, hQV⟩

/-- If deleting any three edge labels preserves adjacency, a single
cross excludes the triangle-deletion conclusion. -/
theorem triangle_deletion_exit_false
    (hfour : ∀ {x y}, S.G.Adj x y → 4 ≤ {e | S.G.IsLink e x y}.ncard)
    (hcross : ∃ P Q, S.IsCross P Q) :
    ¬ ∃ (C : Graph V E) (U : Society V E), IsTriangle S.G C ∧
      U.G = S.G.deleteEdges E(C) ∧ U.Ω = S.Ω ∧ U.IsRuralSociety := by
  rintro ⟨C, U, hC, hG, hΩ, ⟨_, _, _, hr⟩⟩
  have hfin := S.finite_E.subset hC.1.1.edgeSet_mono
  have hadj {x y} (h : S.G.Adj x y) : U.G.Adj x y := by
    rw [hG]
    by_contra hn
    have hsub : {e | S.G.IsLink e x y} ⊆ E(C) :=
      fun e he => Classical.byContradiction fun hh => hn ⟨e, he, hh⟩
    have hb := ncard_le_ncard hsub hfin
    have hc := hC.2
    have h4 := hfour h
    omega
  obtain ⟨P, Q, hPQ⟩ := hcross
  obtain ⟨P', Q', hPQ', _, _⟩ := cross_of_adj_inclusion
    (show V(S.G) ⊆ V(U.G) by rw [hG]; exact Subset.rfl) hadj hΩ hPQ
  exact not_omegaPathsCross_of_isRural hr hPQ'

/-- A family of crosses with empty common vertex intersection excludes
near-rurality in a 5-connected society. -/
theorem nearly_rural_exit_false {ι : Type} {P Q : ι → Graph V E}
    (hc : S.IsKConnected 5) (hx : ∀ i, S.IsCross (P i) (Q i))
    (hmeet : (⋂ i, V(P i) ∪ V(Q i)) = ∅) :
    ¬ IsNearlyRural S := by
  intro hr
  obtain ⟨v, _, hv⟩ := (nearlyRural_iff_has_cross_transversal hc).mp hr
  have hv' : v ∈ ⋂ i, V(P i) ∪ V(Q i) := mem_iInter.mpr fun i => hv (P i) (Q i) (hx i)
  exact notMem_empty v (hmeet ▸ hv')

/-- Two paths that use edges outside a spanning base must meet away from
the boundary when every added edge joins distinct vertices among the same
three interior hubs. -/
theorem interior_meeting_of_three_hubs {a b c : V}
    (hT : T.G ≤ S.G) (hV : V(T.G) = V(S.G))
    (hhab : Disjoint ({a, b, c} : Set V) S.Ω.bar)
    (hextra : ∀ {e x y}, S.G.IsLink e x y → e ∉ E(T.G) →
      x ∈ ({a, b, c} : Set V) ∧ y ∈ ({a, b, c} : Set V) ∧ x ≠ y)
    {P Q : Graph V E} (hP : P ≤ S.G) (hQ : Q ≤ S.G) (hp : ¬ P ≤ T.G) (hq : ¬ Q ≤ T.G) :
    ¬ Disjoint (V(P) \ S.Ω.bar) (V(Q) \ S.Ω.bar) := by
  have ends {P : Graph V E} (hle : P ≤ S.G) (hn : ¬ P ≤ T.G) :
      ∃ x y, ({x, y} : Set V) ⊆ V(P) \ S.Ω.bar ∧
        ({x, y} : Set V) ⊆ {a, b, c} ∧ x ≠ y := by
    have hE : ¬ E(P) ⊆ E(T.G) := fun he => hn
      (le_iff_compatible_subset_subset.mpr
        ⟨Compatible.of_le_le hle hT, hV.symm ▸ hle.vertexSet_mono, he⟩)
    obtain ⟨e, he, he'⟩ := not_subset.mp hE
    obtain ⟨x, y, hl⟩ := P.exists_isLink_of_mem_edgeSet he
    obtain ⟨hx, hy, hne⟩ := hextra (hl.mono hle) he'
    exact ⟨x, y, insert_subset ⟨hl.left_mem, Set.disjoint_left.mp hhab hx⟩
      (singleton_subset_iff.mpr ⟨hl.right_mem, Set.disjoint_left.mp hhab hy⟩),
      insert_subset hx (singleton_subset_iff.mpr hy), hne⟩
  obtain ⟨x, y, hxy, hxh, hne⟩ := ends hP hp
  obtain ⟨u, v, huv, huh, hne'⟩ := ends hQ hq
  intro hd
  have hxyuv := hd.mono hxy huv
  have hc := ncard_le_ncard (union_subset hxh huh)
    (show ({a, b, c} : Set V).Finite by simp)
  rw [ncard_union_eq hxyuv, ncard_pair hne, ncard_pair hne'] at hc
  have hle : ({a, b, c} : Set V).ncard ≤ 3 := by
    have hbc := ncard_insert_le b ({c} : Set V)
    have habc := ncard_insert_le a ({b, c} : Set V)
    rw [ncard_singleton] at hbc
    omega
  omega

end Paper2.ExtKNTW18Leaps
