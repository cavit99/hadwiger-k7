module

public import Paper2.HighTangle.ReceiverDoublecross
public import Paper2.HighTangle.ReceiverPathPieces

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

/-- Split the four bumps of a separated doublecross at the connector
ends. Each bump needs at most three pieces. Distinct bumps stay
disjoint, and the connector meets each piece only at a registered
endpoint of that piece and of the connector. -/
theorem receiver_split_doublecross_bumps [Finite V] (S : Society V E)
    (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V)
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (apart : Pairwise fun i j => Disjoint V(P i) V(P j))
    (otherwise : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))) :
    ∃ pieces : ∀ i, ReceiverPathPieces (P i) (u i) (v i) {a, b},
      (∀ i, Nat.card (pieces i).index ≤ 3) ∧
      (∀ i (j : (pieces i).index),
        V(Q) ∩ V((pieces i).piece j) ⊆ {a, b} ∩ {(pieces i).first j, (pieces i).last j}) ∧
      ∀ i j, i ≠ j → ∀ (s : (pieces i).index) (t : (pieces j).index),
        Disjoint V((pieces i).piece s) V((pieces j).piece t) := by
  classical
  let W (i : Fin 4) : ReceiverPathPieces (P i) (u i) (v i) {a, b} :=
    Classical.choice (receiver_split_path_at_marks (hP i).1.1 (hP i).1.2.1 {a, b})
  have htwo : ({a, b} : Set V).ncard ≤ 2 := by
    simpa only [ncard_singleton] using ncard_insert_le a ({b} : Set V)
  refine ⟨W, (fun i => (W i).count.trans (Nat.add_le_add_right htwo 1)), ?_, ?_⟩
  · rintro i j z ⟨hzQ, hzP⟩
    have old : z ∈ V(P i) := ((W i).path j).1.vertexSet_mono hzP
    have mark : z ∈ ({a, b} : Set V) := by
      by_contra hn
      exact disjoint_left.1 otherwise ⟨hzQ, hn⟩ (mem_iUnion.2 ⟨i, old⟩)
    exact ⟨mark, (W i).inside j ⟨hzP, Or.inl mark⟩⟩
  · intro i j ne s t
    exact (apart ne).mono ((W i).path s).1.vertexSet_mono ((W j).path t).1.vertexSet_mono

end Paper2.HighTangle
