module

public import Paper2.HighTangle.ReceiverPathPieces
public import Paper2.HighTangle.ReceiverDoublecrossForest
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09
open SimpleGraph

variable {V E I : Type}

/-- The chains of a family of witness paths, with the original path of
each chain and the exact extent of every original path retained. -/
structure ReceiverWitnessChains [Fintype I] (P : I → Graph V E) (a b : I → V)
    (marks : I → Set V) where
  index : Type
  finiteIndex : Finite index
  parent : index → I
  chain : index → Graph V E
  first : index → V
  last : index → V
  path : ∀ j, IsGraphPathWithEnds (P (parent j)) (chain j) (first j) (last j)
  nontrivial : ∀ j, first j ≠ last j
  endLabels : ∀ j, first j ∈ marks (parent j) ∪ {a (parent j), b (parent j)} ∧
    last j ∈ marks (parent j) ∪ {a (parent j), b (parent j)}
  inside : ∀ j, (chain j).vertexSet ∩ (marks (parent j) ∪ {a (parent j), b (parent j)}) ⊆
    {first j, last j}
  meetings : ∀ j k, j ≠ k → (chain j).vertexSet ∩ (chain k).vertexSet ⊆
    {first j, last j} ∩ {first k, last k}
  edgeApartWithinParent : ∀ j k, j ≠ k → parent j = parent k → Disjoint (chain j).edgeSet (chain k).edgeSet
  vertices : ∀ i, (⋃ j, ⋃ (_ : parent j = i), (chain j).vertexSet) = (P i).vertexSet
  edges : ∀ i, (⋃ j, ⋃ (_ : parent j = i), (chain j).edgeSet) = (P i).edgeSet
  count : Nat.card index ≤ ∑ i, ((marks i).ncard + 1)
  replay : ∀ {W F : Type} (H : Graph W F) (f : V → W)
    (_ : InjOn f (⋃ i, marks i ∪ {a i, b i})) (Q : index → Graph W F),
    (∀ j, IsGraphPathWithEnds H (Q j) (f (first j)) (f (last j))) →
    (∀ j k, j ≠ k → (Q j).vertexSet ∩ (Q k).vertexSet ⊆
      {f (first j), f (last j)} ∩ {f (first k), f (last k)}) →
    ∀ i, ∃ R, IsGraphPathWithEnds H R (f (a i)) (f (b i)) ∧
      R.vertexSet = ⋃ j, ⋃ (_ : parent j = i), (Q j).vertexSet ∧
      R.edgeSet = ⋃ j, ⋃ (_ : parent j = i), (Q j).edgeSet

/-- Split the original witness paths at their specified contacts.
Vertex and edge ownership are exact for each original path. -/
theorem receiver_witness_chains [Finite V] [Fintype I] {G : Graph V E}
    (P : I → Graph V E) (a b : I → V) (marks : I → Set V)
    (paths : ∀ i, IsGraphPathWithEnds G (P i) (a i) (b i)) (ends : ∀ i, a i ≠ b i)
    (meet : ∀ i j, i ≠ j → (P i).vertexSet ∩ (P j).vertexSet ⊆
      (marks i ∪ {a i, b i}) ∩ (marks j ∪ {a j, b j})) :
    Nonempty (ReceiverWitnessChains P a b marks) := by
  classical
  let R (i : I) : ReceiverPathPieces (P i) (a i) (b i) (marks i) :=
    Classical.choice (receiver_split_path_at_marks (paths i) (ends i) (marks i))
  let _ (i : I) : Finite (R i).index := (R i).finiteIndex
  let J := Σ i, (R i).index
  let chain (j : J) := (R j.1).piece j.2
  have hc (j : J) : (chain j).vertexSet ⊆ (P j.1).vertexSet := ((R j.1).path j.2).le.vertexSet_mono
  have union {W : Type} (S : J → Set W) (i : I) :
      (⋃ j, ⋃ (_ : j.1 = i), S j) = ⋃ j : (R i).index, S ⟨i, j⟩ := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨k, j⟩, hm⟩ := mem_iUnion.1 hx
      have h : x ∈ ⋃ (_ : k = i), S ⟨k, j⟩ := hm
      obtain ⟨eq, hj⟩ : ∃ (_ : k = i), x ∈ S ⟨k, j⟩ := mem_iUnion.1 h
      subst k
      exact mem_iUnion.2 ⟨j, hj⟩
    · intro hx
      obtain ⟨j, hx⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨⟨i, j⟩, mem_iUnion.2 ⟨rfl, hx⟩⟩
  refine ⟨⟨J, inferInstance, Sigma.fst, chain, (fun j => (R j.1).first j.2),
    (fun j => (R j.1).last j.2), (fun j => (R j.1).path j.2),
    (fun j => (R j.1).nontrivial j.2), (fun j => (R j.1).end_labels j.2),
    (fun j => (R j.1).inside j.2), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨i, j⟩ ⟨k, l⟩ h x ⟨hx, hx'⟩
    by_cases eq : i = k
    · subst k
      exact (R i).meetings j l (fun e => h (congrArg (Sigma.mk i) e)) ⟨hx, hx'⟩
    · obtain ⟨hleft, hright⟩ := meet i k eq ⟨hc ⟨i, j⟩ hx, hc ⟨k, l⟩ hx'⟩
      exact ⟨(R i).inside j ⟨hx, hleft⟩, (R k).inside l ⟨hx', hright⟩⟩
  · rintro ⟨i, j⟩ ⟨k, l⟩ h (eq : i = k)
    subst k
    exact (R i).edgeApart (fun e => h (congrArg (Sigma.mk i) e))
  · intro i
    exact (union (fun j => (chain j).vertexSet) i).trans (R i).vertices
  · intro i
    exact (union (fun j => (chain j).edgeSet) i).trans (R i).edges
  · change Nat.card (Σ i, (R i).index) ≤ _
    rw [Nat.card_sigma]
    exact Finset.sum_le_sum (fun i _ => (R i).count)
  · intro W F H f inj Q path meet i
    obtain ⟨C, hp, hv, he⟩ := (R i).replay H f (inj.mono (subset_iUnion (fun j => marks j ∪ {a j, b j}) i))
      (fun j => Q ⟨i, j⟩) (fun j => path ⟨i, j⟩)
      (fun j k ne => meet ⟨i, j⟩ ⟨i, k⟩ (fun h => ne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)))
    exact ⟨C, hp, hv.trans (union (fun j => (Q j).vertexSet) i).symm,
      he.trans (union (fun j => (Q j).edgeSet) i).symm⟩

/-- Each of the disjoint bumps in a crossed transaction or an unshared
gridlet is already a chain. -/
theorem receiver_disjoint_bump_chains [Finite V] [Fintype I] (S : Society V E)
    (u v : I → V) (P : I → Graph V E) (bumps : ∀ i, IsBump S (P i) (u i) (v i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet) :
    ∃ C : ReceiverWitnessChains P u v (fun _ => ∅), Nat.card C.index ≤ Nat.card I := by
  obtain ⟨C⟩ := receiver_witness_chains P u v (fun _ => ∅) (fun i => (bumps i).1.1)
    (fun i => (bumps i).1.2.1) (fun _ _ h _ hx => (disjoint_left.1 (apart h) hx.1 hx.2).elim)
  exact ⟨C, C.count.trans (by simp [Nat.card_eq_fintype_card])⟩

/-- A registered doublecross has at most thirteen witness chains. The
pieces of each of its five paths retain the path's labelled vertices and edges. -/
theorem receiver_clockwise_doublecross_chains [Finite V] (S : Society V E)
    (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet)
    (order : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (Q : Graph V E) (a b : V) (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ ((P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 3) (u 1)) \ {u 1, v 0, v 3})
    (hb : b ∈ ((P 2).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 3)) \ {v 1, v 2, u 3})
    (otherwise : Disjoint (Q.vertexSet \ {a, b}) (⋃ i, (P i).vertexSet)) :
    let paths : Fin 4 ⊕ Unit → Graph V E := Sum.elim P (fun _ => Q)
    let left : Fin 4 ⊕ Unit → V := Sum.elim u (fun _ => a)
    let right : Fin 4 ⊕ Unit → V := Sum.elim v (fun _ => b)
    let marks : Fin 4 ⊕ Unit → Set V := Sum.elim (fun _ => {a, b}) (fun _ => ∅)
    ∃ C : ReceiverWitnessChains paths left right marks, Nat.card C.index ≤ 13 := by
  intro paths left right marks
  obtain ⟨hab, _, _⟩ := receiver_clockwise_doublecross_contacts S u v P hP apart order a b ha hb
  have hp (i : Fin 4 ⊕ Unit) : IsGraphPathWithEnds S.G (paths i) (left i) (right i) := by
    cases i with
    | inl i => exact (hP i).1.1
    | inr _ => exact hQ
  have ends (i : Fin 4 ⊕ Unit) : left i ≠ right i := by
    cases i with
    | inl i => exact (hP i).1.2.1
    | inr _ => exact hab
  have join (i : Fin 4) {z : V} (hz : z ∈ (P i).vertexSet) (hq : z ∈ Q.vertexSet) :
      z ∈ ({a, b} : Set V) := by
    by_contra hn
    exact disjoint_left.1 otherwise ⟨hq, hn⟩ (mem_iUnion.2 ⟨i, hz⟩)
  have meet : ∀ i j, i ≠ j → (paths i).vertexSet ∩ (paths j).vertexSet ⊆
      (marks i ∪ {left i, right i}) ∩ (marks j ∪ {left j, right j}) := by
    rintro (i | i) (j | j) h z ⟨hi, hj⟩
    · exact (disjoint_left.1 (apart (fun e => h (congrArg Sum.inl e))) hi hj).elim
    · have hz := join i hi hj
      exact ⟨Or.inl hz, Or.inr hz⟩
    · have hz := join j hj hi
      exact ⟨Or.inr hz, Or.inl hz⟩
    · exact (h (congrArg Sum.inr (Subsingleton.elim i j))).elim
  obtain ⟨C⟩ := receiver_witness_chains paths left right marks hp ends meet
  refine ⟨C, C.count.trans ?_⟩
  have card : ({a, b} : Set V).ncard = 2 := ncard_pair hab
  simp [marks, Fintype.sum_sum_type, card]

/-- A graph path whose edges have their literal unordered-pair labels
becomes a simple graph walk with exactly the same vertices and edges. -/
theorem receiver_literal_chain_walk {G : SimpleGraph V} {P : Graph V (Sym2 V)} {a b : V}
    (h : IsGraphPathWithEnds (Graph.ofSimpleGraph G) P a b) :
    ∃ Q : G.Walk a b, Q.IsPath ∧
      {x | x ∈ Q.support} = P.vertexSet ∧ {e | e ∈ Q.edges} = P.edgeSet := by
  obtain ⟨below, W, simple, vertices, edges⟩ := h
  have convert {x y : V} (A : Surface.GraphWalk P x y) :
      ∃ B : G.Walk x y, B.support = A.support ∧ B.edges = A.edges := by
    induction A with
    | nil hx => exact ⟨.nil, rfl, rfl⟩
    | @cons u v w e link tail ih =>
      obtain ⟨B, bv, be⟩ := ih
      have connected := link.mono below
      rw [Graph.ofSimpleGraph_isLink] at connected
      refine ⟨.cons (G.mem_edgeSet.1 (connected.1 ▸ connected.2)) B, ?_, ?_⟩
      · exact congrArg (List.cons u) bv
      · change s(u, v) :: B.edges = e :: tail.edges
        rw [connected.1, be]
  obtain ⟨Q, hs, he⟩ := convert W
  exact ⟨Q, (Walk.isPath_def Q).2 (hs.symm ▸ simple), (congrArg (fun l => {x | x ∈ l}) hs).trans vertices.symm,
    (congrArg (fun l => {e | e ∈ l}) he).trans edges.symm⟩

/-- In the union of edge-disjoint nontrivial paths, a leaf must be an
end of one path and cannot belong to any other path. -/
theorem receiver_leaf_is_unshared_end [Finite V] {G : SimpleGraph V} {a b : I → V}
    (P : ∀ i, G.Walk (a i) (b i)) (paths : ∀ i, (P i).IsPath) (ends : ∀ i, a i ≠ b i)
    (apart : Pairwise fun i j => Disjoint {e | e ∈ (P i).edges} {e | e ∈ (P j).edges}) :
    let H : SimpleGraph V := fromEdgeSet {e | ∃ i, e ∈ (P i).edges}
    ∀ x, Paper2.degree H x = 1 → ∃ i, (x = a i ∨ x = b i) ∧
      ∀ j, i ≠ j → x ∉ (P j).support := by
  intro H x hdeg
  have neighbors : (H.neighborSet x).ncard = 1 := hdeg
  obtain ⟨y, adj⟩ := (ncard_pos (Set.toFinite _)).1 (neighbors.symm ▸ Nat.zero_lt_one)
  have he := ((fromEdgeSet_adj _).1 adj).1
  obtain ⟨i, e⟩ := he
  refine ⟨i, ?_, ?_⟩
  · by_contra hn
    have hx : x ∈ (P i).support := Walk.mem_support_iff_exists_mem_edges.2
      (Or.inr ⟨_, e, Sym2.mem_mk_left _ _⟩)
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hx
    have hj' : j ≤ (P i).length := by rw [(P i).length_support] at hj; omega
    have eq := ((P i).getVert_eq_support_getElem hj').trans e
    have h₀ : j ≠ 0 := fun h => hn (Or.inl (eq.symm.trans (h.symm ▸ (P i).getVert_zero)))
    have hn' : j ≠ (P i).length := fun h => hn (Or.inr (eq.symm.trans (h.symm ▸ (P i).getVert_length)))
    have card := (paths i).ncard_neighborSet_toSubgraph_internal_eq_two h₀ (lt_of_le_of_ne hj' hn')
    rw [eq] at card
    have hsub : (P i).toSubgraph.neighborSet x ⊆ H.neighborSet x := by
      intro z hz
      have hz' := Walk.adj_toSubgraph_iff_mem_edges.1 hz
      exact (fromEdgeSet_adj _).2 ⟨⟨i, hz'⟩, (G.mem_edgeSet.1 ((P i).edges_subset_edgeSet hz')).ne⟩
    have two := ncard_le_ncard hsub
    omega
  · intro j hij hx
    obtain ⟨f, hf, hxf⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      ((P j).not_nil_of_ne (ends j))).1 hx
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hxf
    have other : z ∈ H.neighborSet x := (fromEdgeSet_adj _).2
      ⟨⟨j, hf⟩, (G.mem_edgeSet.1 ((P j).edges_subset_edgeSet hf)).ne⟩
    have same := (ncard_le_one (Set.toFinite _)).1 neighbors.le z other y adj
    exact disjoint_left.1 (apart hij) e (same ▸ hf)

end Paper2.HighTangle
