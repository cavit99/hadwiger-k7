module

public import Paper2.HighTangle.ReceiverAcyclicJoin
public import Paper2.HighTangle.ReceiverDoublecrossForward
public import Paper2.HighTangle.ReceiverObstructionForest
public import GraphMinor.GM09.Basic

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor GraphMinor.GM09 Graph SimpleGraph

variable {V E : Type}

/-- The four clockwise doublecross bumps and their connector form an
acyclic host subgraph. The five paths keep their original ends and
vertex sets. -/
theorem receiver_clockwise_doublecross_is_forest (S : Society V E) (u v : Fin 4 → V)
    (P : Fin 4 → Graph V E) (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (Q : Graph V E) (a b : V) (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ ((P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 3) (u 1)) \ {u 1, v 0, v 3})
    (hb : b ∈ ((P 2).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 3)) \ {v 1, v 2, u 3})
    (otherwise : Disjoint (Q.vertexSet \ {a, b}) (⋃ i, (P i).vertexSet)) :
    let left (i : Fin 4) : S.G.vertexSet := ⟨u i, S.bar_subset (hP i).1.2.2.1⟩
    let right (i : Fin 4) : S.G.vertexSet := ⟨v i, S.bar_subset (hP i).1.2.2.2⟩
    let α : S.G.vertexSet := ⟨a, hQ.1.vertexSet_mono (IsGraphPathWithEnds.left_mem hQ)⟩
    let β : S.G.vertexSet := ⟨b, hQ.1.vertexSet_mono (IsGraphPathWithEnds.right_mem hQ)⟩
    ∃ (p : ∀ i, S.G.toSimpleGraph.Walk (left i) (right i)) (q : S.G.toSimpleGraph.Walk α β),
      (∀ i, (p i).IsPath ∧ Subtype.val '' walkVertices (p i) = (P i).vertexSet) ∧
      q.IsPath ∧ Subtype.val '' walkVertices q = Q.vertexSet ∧
      ((fromEdgeSet {e | ∃ i, e ∈ (p i).edges}) ⊔ walkEdgeGraph q).IsAcyclic := by
  classical
  dsimp only
  obtain ⟨p, hp, hs, hdis, _⟩ := receiver_simple_paths_of_disjoint_bumps S u v P hP apart
  obtain ⟨q, hq, hqs⟩ := receiver_simple_path_of_graph_path hQ
  obtain ⟨hab, hleft, hright⟩ := receiver_clockwise_doublecross_contacts S u v P hP apart order a b ha hb
  let α : S.G.vertexSet := ⟨a, hQ.1.vertexSet_mono (IsGraphPathWithEnds.left_mem hQ)⟩
  let β : S.G.vertexSet := ⟨b, hQ.1.vertexSet_mono (IsGraphPathWithEnds.right_mem hQ)⟩
  let B : SimpleGraph S.G.vertexSet := fromEdgeSet {e | ∃ i, e ∈ (p i).edges}
  let D := walkVertices (p 2) ∪ {β}
  have hB : B.IsAcyclic := disjoint_paths_form_acyclic_graph p (fun i => (hp i).1) hdis
  have noMiddle {x : S.G.vertexSet} (hx : x ∈ q.support) (hxa : x ≠ α) (hxb : x ≠ β)
      (i : Fin 4) : x ∉ walkVertices (p i) := by
    intro h
    have xQ : x.val ∈ Q.vertexSet := hqs ▸ mem_image_of_mem _ hx
    have xP : x.val ∈ (P i).vertexSet := hs i ▸ mem_image_of_mem _ h
    exact Set.disjoint_left.1 otherwise
      ⟨xQ, fun h => h.elim (fun e => hxa (Subtype.ext e)) (fun e => hxb (Subtype.ext e))⟩
      (mem_iUnion.2 ⟨i, xP⟩)
  have side (x : S.G.vertexSet) (hx : x ∈ D) (y : S.G.vertexSet) (e : B.Adj x y) : y ∈ D := by
    change (fromEdgeSet {e | ∃ i, e ∈ (p i).edges}).Adj x y at e
    obtain ⟨i, he⟩ := ((fromEdgeSet_adj _).1 e).1
    have xP : x ∈ walkVertices (p i) := Walk.mem_support_iff_exists_mem_edges.2
      (Or.inr ⟨_, he, Sym2.mem_mk_left _ _⟩)
    have hi : i = 2 := by
      rcases hx with hx | rfl
      · by_contra hn
        exact Set.disjoint_left.1 (hdis hn) xP hx
      · exact hright i (hs i ▸ mem_image_of_mem _ xP)
    subst i
    exact Or.inl (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, he, Sym2.mem_mk_right _ _⟩))
  have qside (x : S.G.vertexSet) (hx : x ∈ q.support) (hxb : x ≠ β) : x ∉ D := by
    rintro (hxP | rfl)
    · by_cases he : x = α
      · subst x
        exact (by decide : (2 : Fin 4) ≠ 0) (hleft 2 (hs 2 ▸ mem_image_of_mem _ hxP))
      · exact noMiddle hx he hxb 2 hxP
    · exact hxb rfl
  have notTouch (x : S.G.vertexSet) (hx : x ∈ q.support) (hxa : x ≠ α) (hxb : x ≠ β)
      (y : S.G.vertexSet) (e : B.Adj x y) : False := by
    change (fromEdgeSet {e | ∃ i, e ∈ (p i).edges}).Adj x y at e
    obtain ⟨i, he⟩ := ((fromEdgeSet_adj _).1 e).1
    exact noMiddle hx hxa hxb i (Walk.mem_support_iff_exists_mem_edges.2
      (Or.inr ⟨_, he, Sym2.mem_mk_left _ _⟩))
  refine ⟨p, q, fun i => ⟨(hp i).1, hs i⟩, hq, hqs, ?_⟩
  exact acyclic_sup_walk_between_separated_sides q hq (fun h => hab (congrArg Subtype.val h)) hB
    D (Or.inr rfl) side qside notTouch

end Paper2.HighTangle
