module

public import Paper2.HighTangle.Combing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem carrier_member {X Y : Set V} (L : SourceLinkage G X Y) (i : X) {w : V}
    (hw : w ∈ (L.walk i).support) : w ∈ L.carrier.verts :=
  (Subgraph.verts_mono (le_iSup (fun x : X => (L.walk x).toSubgraph) i))
    ((L.walk i).mem_verts_toSubgraph.2 hw)

/-- Apply annular combing to the chains after stripping their junction
edges. Neither the junctions nor any frozen chains disjoint from the
compass can meet a new path. Reattaching the saved edges restores the
original junction pairs, with no new intersections between chains. An
edge of the restored path off the junctions still belongs to the
corresponding combed chain. -/
theorem receiver_comb_stripped_chains (gst : GST2022_middleFive) (k : ℕ) :
    ∃ p₀ q₀ : ℕ, ∃ hp₀ : 5 ≤ p₀, 3 ≤ q₀ ∧
      ∀ {V : Type} [Finite V] {G : SimpleGraph V} {p q : ℕ}
        (hp : p₀ ≤ p) (_hq : q₀ ≤ q) (A : RailedAnnulus G p q)
        {X Y : Set V} (L : SourceLinkage G X Y) (_size : X.ncard ≤ k)
        (_apart : Disjoint X Y) (_outside : Disjoint (X ∪ Y) A.compass.verts)
        (J F : Set V) (_avoidCompass : Disjoint (J ∪ F) A.compass.verts)
        (_avoidOld : Disjoint (J ∪ F) L.carrier.verts)
        (first last : X → V)
        (_firstJ : ∀ i, first i ∈ J) (_lastJ : ∀ i, last i ∈ J)
        (_distinct : ∀ i, first i ≠ last i)
        (_firstEdge : ∀ i, G.Adj (first i) i.val)
        (_lastEdge : ∀ i, G.Adj (L.finish i) (last i)),
        ∃ R : SourceLinkage G X Y, ∃ Q : ∀ i : X, G.Walk (first i) (last i),
          R.finish = L.finish ∧
          R.carrier.edgeSet \ A.compass.edgeSet ⊆ L.carrier.edgeSet \ A.compass.edgeSet ∧
          A.image R.carrier ∩ A.middleFive (hp₀.trans hp) ⊆ ⋃ j, A.image (A.rail j).toSubgraph ∧
          (∀ i, (Q i).IsPath) ∧
          (∀ i w, w ∈ (Q i).support ↔
            w = first i ∨ w = last i ∨ w ∈ (R.walk i).support) ∧
          (∀ i w, w ∈ (R.walk i).support → w ∉ J ∪ F) ∧
          (∀ i j, i ≠ j → ∀ w, w ∈ (Q i).support → w ∈ (Q j).support →
            (w = first i ∨ w = last i) ∧ (w = first j ∨ w = last j)) ∧
          (∀ i ⦃u v⦄, (Q i).toSubgraph.Adj u v → u ∉ J → v ∉ J →
            (R.walk i).toSubgraph.Adj u v) ∧
          ∀ i e, e ∈ (Q i).edgeSet →
            e ∈ (R.walk i).edgeSet ∨ e = s(first i, i.val) ∨ e = s(L.finish i, last i) := by
  obtain ⟨p₀, q₀, hp₀, hq₀, hcomb⟩ := gst k
  refine ⟨p₀, q₀, hp₀, hq₀, ?_⟩
  intro V _ G p q hp hq A X Y L size apart outside J F avoidCompass avoidOld first last firstJ lastJ
    distinct firstEdge lastEdge
  obtain ⟨R, hr, hverts, hedges, hbelt⟩ := hcomb hp hq A L size apart outside
  have avoids (i : X) (w : V) (hw : w ∈ (R.walk i).support) : w ∉ J ∪ F := by
    intro hJF
    have hR := carrier_member R i hw
    have hc := fun h => disjoint_left.1 avoidCompass hJF h
    exact disjoint_left.1 avoidOld hJF (hverts ⟨hR, hc⟩).1
  let tailEdge (i : X) : G.Adj (R.finish i) (last i) := (congrFun hr i).symm ▸ lastEdge i
  let Q (i : X) := (Walk.cons (firstEdge i) (R.walk i)).concat (tailEdge i)
  have simple (i : X) : (Q i).IsPath := by
    apply ((R.isPath i).cons (fun h => avoids i _ h (Or.inl (firstJ i)))).concat
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact distinct i h.symm
    · exact avoids i _ h (Or.inl (lastJ i))
  have support (i : X) (w : V) : w ∈ (Q i).support ↔
      w = first i ∨ w = last i ∨ w ∈ (R.walk i).support := by
    change w ∈ ((Walk.cons (firstEdge i) (R.walk i)).concat (tailEdge i)).support ↔ _
    rw [Walk.support_concat, List.mem_append, Walk.support_cons, List.mem_cons, List.mem_singleton]
    tauto
  refine ⟨R, Q, hr, hedges, hbelt, simple, support, avoids, ?_, ?_, ?_⟩
  · intro i j h w hi hj
    have step {i j : X} (h : i ≠ j) (hi : w ∈ (Q i).support) (hj : w ∈ (Q j).support) :
        w = first i ∨ w = last i := by
      rcases (support i w).1 hi with rfl | rfl | hi'
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases (support j w).1 hj with rfl | rfl | hj'
        · exact (avoids i _ hi' (Or.inl (firstJ j))).elim
        · exact (avoids i _ hi' (Or.inl (lastJ j))).elim
        · exact (disjoint_left.1 (R.disjoint h) hi' hj').elim
    exact ⟨step h hi hj, step h.symm hj hi⟩
  · intro i u v edge hu hv
    change ((Walk.cons (firstEdge i) (R.walk i)).concat (tailEdge i)).toSubgraph.Adj u v at edge
    rw [Walk.concat_eq_append, Walk.toSubgraph_append, Walk.toSubgraph_cons_nil_eq_subgraphOfAdj] at edge
    simp only [Walk.toSubgraph, Subgraph.sup_adj, subgraphOfAdj_adj] at edge
    rcases edge with (start | edge) | finish
    · rcases Sym2.eq_iff.1 start with ⟨eq, _⟩ | ⟨eq, _⟩
      · exact (hu (eq ▸ firstJ i)).elim
      · exact (hv (eq ▸ firstJ i)).elim
    · exact edge
    · rcases Sym2.eq_iff.1 finish with ⟨_, eq⟩ | ⟨_, eq⟩
      · exact (hv (eq ▸ lastJ i)).elim
      · exact (hu (eq ▸ lastJ i)).elim
  · intro i e he
    change e ∈ ((Walk.cons (firstEdge i) (R.walk i)).concat (tailEdge i)).edges at he
    rw [Walk.edges_concat, Walk.edges_cons, List.concat_eq_append, List.mem_append,
      List.mem_cons, List.mem_singleton] at he
    rcases he with (h | h) | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (h.trans (congrArg (fun v => s(v, last i)) (congrFun hr i))))

end Paper2.HighTangle
