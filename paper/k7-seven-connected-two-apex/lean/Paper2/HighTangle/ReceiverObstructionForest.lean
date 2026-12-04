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

/-- Read a separated doublecross in the orientation of its toes and
connector, leaving the underlying graph and all five witness paths intact. -/
theorem receiver_orient_doublecross (S : Society V E) (obstruction : HasSeparatedDoublecross S) :
    ∃ U : Society V E, U.G = S.G ∧ (U.Ω = S.Ω ∨ U.Ω = S.Ω.reverse) ∧
      ∃ (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V),
        U.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] ∧
        (∀ i, IsBump U (P i) (u i) (v i)) ∧
        (Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet) ∧
        IsGraphPathWithEnds U.G Q a b ∧
        a ∈ ((P 0).vertexSet ∪ closedSocietyInterval U.Ω (v 3) (u 1)) \ {u 1, v 0, v 3} ∧
        b ∈ ((P 2).vertexSet ∪ closedSocietyInterval U.Ω (v 1) (u 3)) \ {v 1, v 2, u 3} ∧
        Disjoint (Q.vertexSet \ {a, b}) (⋃ i, (P i).vertexSet) := by
  obtain ⟨u, v, P, Q, a, b, Ω, orientation, order, paths, apart, qpath, ha, hb, away⟩ := obstruction
  have bar : Ω.bar = S.Ω.bar := orientation.elim (fun h => h ▸ rfl) (fun h => h ▸ rfl)
  let U : Society V E := {S with Ω := Ω, bar_subset := bar.symm ▸ S.bar_subset}
  refine ⟨U, rfl, orientation, u, v, P, Q, a, b, order, ?_, apart, qpath, ha, hb, away⟩
  intro i
  have path := paths i
  exact ⟨⟨path.1.1, path.1.2.1, bar.symm ▸ path.1.2.2.1, bar.symm ▸ path.1.2.2.2⟩,
    fun _ h => path.2 ⟨h.1, bar ▸ h.2⟩⟩

end Paper2.HighTangle
