module

public import Paper2.HighTangle.ReceiverObstructions
public import Paper2.HighTangle.CycleSplice
public import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section7

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor GraphMinor.GM09 GraphMinor.Surface Graph SimpleGraph

variable {V E : Type}

private theorem host_walk_of_graph_walk {G P : Graph V E} (hle : P ≤ G) {a b : V}
    (W : GraphWalk P a b) (hW : W.IsSimple) (ha : a ∈ G.vertexSet) (hb : b ∈ G.vertexSet) :
    ∃ p : G.toSimpleGraph.Walk ⟨a, ha⟩ ⟨b, hb⟩,
      p.IsPath ∧ p.support.map Subtype.val = W.support := by
  induction W with
  | nil hi => exact ⟨.nil, Walk.IsPath.nil, rfl⟩
  | @cons u v w e link rest ih =>
    have hN := List.nodup_cons.1 hW
    let z : G.vertexSet := ⟨v, hle.vertexSet_mono link.right_mem⟩
    obtain ⟨p, hp, he⟩ := ih hN.2 z.2 hb
    have hne : (⟨_, ha⟩ : G.vertexSet) ≠ z := by
      intro h
      have hz : z.val ∈ rest.support := he ▸ List.mem_map.2 ⟨z, p.start_mem_support, rfl⟩
      have heq : u = z.val := congrArg Subtype.val h
      exact hN.1 (heq.symm ▸ hz)
    have euv : G.toSimpleGraph.Adj ⟨u, ha⟩ z := ⟨hne, e, link.mono hle⟩
    refine ⟨.cons euv p, hp.cons ?_, by simp only [Walk.support_cons, List.map_cons, he, GraphWalk.support]⟩
    exact fun h => hN.1 (he ▸ List.mem_map.2 ⟨_, h, rfl⟩)

/-- A multigraph path is an actual walk in the host's underlying simple
graph with its original support preserved. -/
theorem receiver_simple_path_of_graph_path {G P : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds G P a b) :
    ∃ p : G.toSimpleGraph.Walk ⟨a, hP.1.vertexSet_mono (IsGraphPathWithEnds.left_mem hP)⟩
        ⟨b, hP.1.vertexSet_mono (IsGraphPathWithEnds.right_mem hP)⟩,
      p.IsPath ∧ Subtype.val '' walkVertices p = P.vertexSet := by
  have ha := hP.1.vertexSet_mono (IsGraphPathWithEnds.left_mem hP)
  have hb := hP.1.vertexSet_mono (IsGraphPathWithEnds.right_mem hP)
  obtain ⟨hle, W, hW, hV, _⟩ := hP
  obtain ⟨p, hp, he⟩ := host_walk_of_graph_walk hle W hW ha hb
  have htrace : Subtype.val '' walkVertices p = {x | x ∈ W.support} := by
    ext v
    constructor
    · intro hv
      exact he ▸ List.mem_map.2 hv
    · intro hv
      exact List.mem_map.1 (he.symm ▸ hv)
  exact ⟨p, hp, htrace.trans hV.symm⟩

/-- The disjoint bumps of three crossed paths or an unshared gridlet
yield literal simple paths with distinct toes and unchanged cyclic order.
The paths are edge-disjoint as well as vertex-disjoint. -/
theorem receiver_simple_paths_of_disjoint_bumps {m : ℕ} (S : Society V E) (u v : Fin m → V)
    (P : Fin m → Graph V E) (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hdis : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet) :
    let a (i : Fin m) : S.G.vertexSet := ⟨u i, S.bar_subset (hP i).1.2.2.1⟩
    let b (i : Fin m) : S.G.vertexSet := ⟨v i, S.bar_subset (hP i).1.2.2.2⟩
    ∃ p : ∀ i, S.G.toSimpleGraph.Walk (a i) (b i),
      (∀ i, (p i).IsPath ∧ a i ≠ b i) ∧
      (∀ i, Subtype.val '' walkVertices (p i) = (P i).vertexSet) ∧
      (Pairwise fun i j => Disjoint (walkVertices (p i)) (walkVertices (p j))) ∧
      Pairwise fun i j => Disjoint {e | e ∈ (p i).edges} {e | e ∈ (p j).edges} := by
  classical
  dsimp only
  choose p hp hs using fun i => receiver_simple_path_of_graph_path (hP i).1.1
  have hsep : Pairwise fun i j => Disjoint (walkVertices (p i)) (walkVertices (p j)) := by
    intro i j hn
    refine Set.disjoint_left.2 fun x hx hy => Set.disjoint_left.1 (hdis hn)
      ((hs i) ▸ mem_image_of_mem Subtype.val hx) ((hs j) ▸ mem_image_of_mem Subtype.val hy)
  refine ⟨p, fun i => ⟨hp i, fun h => (hP i).1.2.1 (congrArg Subtype.val h)⟩, hs, hsep, ?_⟩
  intro i j hn
  refine Set.disjoint_left.2 ?_
  intro e hei hej
  induction e using Sym2.inductionOn with
  | _ x y =>
    exact Set.disjoint_left.1 (hsep hn)
      (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, hei, Sym2.mem_mk_left _ _⟩))
      (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, hej, Sym2.mem_mk_left _ _⟩))

/-- An unshared gridlet gives four disjoint bumps. A shared foot is instead
removed from the boundary and its incident bumps concatenate. -/
theorem receiver_normalize_gridlet (S : Society V E) (h : HasGridlet S) :
    (∃ U : Society V E, U.G = S.G ∧ (∃ x, S.Ω.IsRestriction ({x}ᶜ : Set V) U.Ω) ∧
      HasThreeCrossedPaths U) ∨
    ∃ (u v : Fin 4 → V) (P : Fin 4 → Graph V E),
      (S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, u 3, v 0, v 3, v 2] ∨
        S.Ω.IsClockwiseSeq [u 0, u 1, u 2, u 3, v 1, v 0, v 3, v 2]) ∧
      (∀ i, IsBump S (P i) (u i) (v i)) ∧ Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet := by
  obtain ⟨u, v, P, horder, hP, hm⟩ := h
  have distinct (h : S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, u 3, v 0, v 3, v 2] ∨
      S.Ω.IsClockwiseSeq [u 0, u 1, u 2, u 3, v 1, v 0, v 3, v 2]) : v 1 ≠ u 3 := by
    intro eq
    rcases h with h | h
    · exact (by decide : (3 : ℕ) ≠ 4) (h.1.eq_of_getElem_eq (i := 3) (j := 4) (by simp) (by simp) eq)
    · exact (by decide : (4 : ℕ) ≠ 3) (h.1.eq_of_getElem_eq (i := 4) (j := 3) (by simp) (by simp) eq)
  rcases horder with h | h | ⟨eq, h⟩
  · exact Or.inr ⟨u, v, P, Or.inl h, hP, fun i j hn => Set.disjoint_left.2 fun x hx hx' =>
      distinct (Or.inl h) ((hm i j hn x ⟨hx, hx'⟩).1.symm.trans (hm i j hn x ⟨hx, hx'⟩).2.1)⟩
  · exact Or.inr ⟨u, v, P, Or.inr h, hP, fun i j hn => Set.disjoint_left.2 fun x hx hx' =>
      distinct (Or.inr h) ((hm i j hn x ⟨hx, hx'⟩).1.symm.trans (hm i j hn x ⟨hx, hx'⟩).2.1)⟩
  · obtain ⟨U, hG, hΩ, hU⟩ := shared_gridlet_yields_crossed_paths S u v P eq h hP hm
    exact Or.inl ⟨U, hG, ⟨v 1, hΩ⟩, hU⟩

/-- In the reversed-order doublecross, the third bump's first toe lies
in both permitted endpoint sets. A connector with just that vertex is
a witness, so the four bumps themselves contain the whole configuration. -/
theorem receiver_reverse_doublecross_connector (S : Society V E) (u v : Fin 4 → V)
    (P : Fin 4 → Graph V E) (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet)
    (horder : S.Ω.IsClockwiseSeq [v 3, v 2, u 3, u 2, v 1, v 0, u 1, u 0]) :
    IsGraphPathWithEnds S.G (Graph.noEdge {u 2} E) (u 2) (u 2) ∧
      u 2 ∈ ((P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 3) (u 1)) \ {u 1, v 0, v 3} ∧
      u 2 ∈ ((P 2).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 3)) \ {v 1, v 2, u 3} := by
  have hu : u 2 ∈ (P 2).vertexSet := (hP 2).1.1.left_mem
  have hΩ : u 2 ∈ S.Ω.bar := (hP 2).1.2.2.1
  have ne (j : Fin 4) (hj : j ≠ 2) : u 2 ≠ u j ∧ u 2 ≠ v j :=
    ⟨fun h => Set.disjoint_left.1 (apart hj.symm) hu (h.symm ▸ (hP j).1.1.left_mem),
     fun h => Set.disjoint_left.1 (apart hj.symm) hu (h.symm ▸ (hP j).1.1.right_mem)⟩
  have htriple : S.Ω.IsClockwiseSeq [v 3, u 2, u 1] := by
    apply horder.of_isBoundedSubseq (lo := 0) (hi := 8)
    refine ⟨Nat.zero_le _, fun i => 3 * i, ?_, ?_⟩
    · intro i hi
      change i < 3 at hi
      interval_cases i <;> refine ⟨by simp, Nat.zero_le _, by simp, rfl⟩
    · intro i j hij _
      change 3 * i < 3 * j
      omega
  have hi : u 2 ∈ S.Ω.interval (v 3) (u 1) :=
    ⟨⟨hΩ, fun h => h.elim (ne 3 (by decide)).2 (ne 1 (by decide)).1⟩, htriple⟩
  refine ⟨?_, ⟨Or.inr (Or.inr hi), ?_⟩, ⟨Or.inl hu, ?_⟩⟩
  · refine ⟨?_, GraphWalk.nil rfl, by simp [GraphWalk.IsSimple, GraphWalk.support],
      by ext; simp [GraphWalk.support],
      by simp [GraphWalk.edges]⟩
    rw [Graph.noEdge_le_iff]
    exact singleton_subset_iff.2 (S.bar_subset hΩ)
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨(ne 1 (by decide)).1, (ne 0 (by decide)).2, (ne 3 (by decide)).2⟩
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨(ne 1 (by decide)).2, (hP 2).1.2.1, (ne 3 (by decide)).1⟩

end Paper2.HighTangle
