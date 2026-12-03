module

public import Paper2.HighTangle.ReceiverAcyclicPaths

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G B : SimpleGraph V}

private theorem walkEdgeGraph_concat {a b c : V} (P : G.Walk a b) (e : G.Adj b c) :
    walkEdgeGraph (P.concat e) = walkEdgeGraph P ⊔ edge b c := by
  rw [walkEdgeGraph, walkEdgeGraph, SimpleGraph.edge, ← fromEdgeSet_union]
  congr 1
  ext f
  simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
    mem_ofPred_eq, mem_union, mem_singleton_iff]

/-- A path joining two sides of an acyclic graph across a separation
keeps the graph acyclic. Every strict interior vertex of the added
path is isolated in the original graph. -/
theorem acyclic_sup_walk_between_separated_sides {a b : V} (P : G.Walk a b) (hP : P.IsPath)
    (hab : a ≠ b) (hB : B.IsAcyclic) (D : Set V) (hb : b ∈ D)
    (hD : ∀ x ∈ D, ∀ y, B.Adj x y → y ∈ D)
    (hPside : ∀ x ∈ P.support, x ≠ b → x ∉ D)
    (htouch : ∀ x ∈ P.support, x ≠ a → x ≠ b → ∀ y, ¬ B.Adj x y) :
    (B ⊔ walkEdgeGraph P).IsAcyclic := by
  have hn : ¬ P.Nil := P.not_nil_of_ne hab
  let Q := P.dropLast
  have hQ (x : V) (hx : x ∈ Q.support) : x ∈ P.support ∧ x ≠ b := by
    have he : Q.support ++ [b] = P.support := Walk.support_dropLast_concat hn
    exact ⟨he ▸ List.mem_append.2 (Or.inl hx), fun h =>
      (List.disjoint_of_nodup_append (he.symm ▸ hP.support_nodup)) hx (List.mem_singleton.2 h)⟩
  have hacyc := acyclic_sup_walk_at_first Q hP.dropLast hB
    (fun x hx ha => htouch x (hQ x hx).1 ha (hQ x hx).2)
  let H := B ⊔ walkEdgeGraph Q
  have closed (x : V) (hx : x ∈ D) (y : V) (e : H.Adj x y) : y ∈ D := by
    rcases e with e | e
    · exact hD x hx y e
    · have hE : s(x, y) ∈ Q.edges := ((fromEdgeSet_adj _).1 e).1
      have hX : x ∈ Q.support := Walk.mem_support_iff_exists_mem_edges.2
        (Or.inr ⟨_, hE, Sym2.mem_mk_left _ _⟩)
      exact (hPside x (hQ x hX).1 (hQ x hX).2 hx).elim
  have stays {x y : V} (R : H.Walk x y) (hx : x ∈ D) : y ∈ D := by
    induction R with
    | nil => exact hx
    | cons e _ ih => exact ih (closed _ hx _ e)
  have hreach : ¬ H.Reachable P.penultimate b := by
    intro h
    obtain ⟨R⟩ := h.symm
    have hp := hQ P.penultimate Q.end_mem_support
    exact hPside _ hp.1 hp.2 (stays R hb)
  have e := P.adj_penultimate hn
  have heq : B ⊔ walkEdgeGraph P = (B ⊔ walkEdgeGraph Q) ⊔ edge P.penultimate b := by
    rw [sup_assoc, ← walkEdgeGraph_concat Q e, Walk.concat_dropLast]
  rw [heq]
  exact hacyc.sup_edge_of_not_reachable hreach

end Paper2.HighTangle
