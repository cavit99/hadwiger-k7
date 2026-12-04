module

public import Paper2.HighTangle.CycleSplice
import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V I : Type} {G : SimpleGraph V}

/-- The selected edges of a walk, on the host's original vertex type. -/
def walkEdgeGraph {a b : V} (P : G.Walk a b) : SimpleGraph V :=
  fromEdgeSet {e | e ∈ P.edges}

theorem walkEdgeGraph_cons {a b c : V} (e : G.Adj a b) (P : G.Walk b c) :
    walkEdgeGraph (Walk.cons e P) = edge a b ⊔ walkEdgeGraph P := by
  rw [walkEdgeGraph, walkEdgeGraph, SimpleGraph.edge, ← fromEdgeSet_union]
  congr 1
  ext f
  simp only [Walk.edges_cons, mem_ofPred_eq, List.mem_cons, mem_union, mem_singleton_iff]

/-- A path whose vertices other than its first are isolated in an
acyclic graph can be added without creating a cycle. -/
theorem acyclic_sup_walk_at_first {a b : V} (P : G.Walk a b) (hP : P.IsPath)
    {B : SimpleGraph V} (hB : B.IsAcyclic)
    (htouch : ∀ x ∈ P.support, x ≠ a → ∀ y, ¬ B.Adj x y) :
    (B ⊔ walkEdgeGraph P).IsAcyclic := by
  induction P generalizing B with
  | nil => simpa [walkEdgeGraph] using hB
  | @cons u v w euv P ih =>
    have hnew : ¬ B.Reachable u v := by
      intro h
      obtain ⟨y, hy⟩ := h.nonempty_neighborSet_right euv.ne
      exact htouch v (List.mem_cons_of_mem _ P.start_mem_support) euv.ne.symm y hy
    have hacyc := hB.sup_edge_of_not_reachable hnew
    rw [walkEdgeGraph_cons, ← sup_assoc]
    apply ih hP.of_cons hacyc
    intro x hx hn y he
    have hxu : x ≠ u := fun h => (List.nodup_cons.1 hP.support_nodup).1 (h ▸ hx)
    rcases he with he | he
    · exact htouch x (List.mem_cons_of_mem _ hx) hxu y he
    · exact ((edge_adj u v x y).1 he).1.elim (fun h => hxu h.1) (fun h => hn h.1)

/-- A disjoint family of literal paths is a forest on the union of
their edge sets. Every edge keeps its two original host vertices. -/
theorem disjoint_paths_form_acyclic_graph [Finite I] {a b : I → V} (P : ∀ i, G.Walk (a i) (b i))
    (hP : ∀ i, (P i).IsPath)
    (hdis : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) :
    (fromEdgeSet {e | ∃ i, e ∈ (P i).edges}).IsAcyclic := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let H (J : Finset I) : SimpleGraph V := fromEdgeSet {e | ∃ i ∈ J, e ∈ (P i).edges}
  have hH (J : Finset I) : (H J).IsAcyclic := by
    induction J using Finset.induction_on with
    | empty => simp [H]
    | @insert i J hi ih =>
      have eq : H (insert i J) = H J ⊔ walkEdgeGraph (P i) := by
        change fromEdgeSet {e | ∃ j ∈ insert i J, e ∈ (P j).edges} =
          fromEdgeSet {e | ∃ j ∈ J, e ∈ (P j).edges} ⊔ walkEdgeGraph (P i)
        rw [walkEdgeGraph, ← fromEdgeSet_union]
        congr 1
        ext e
        constructor
        · rintro ⟨j, hj, he⟩
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact Or.inr he
          · exact Or.inl ⟨j, hj, he⟩
        · rintro (⟨j, hj, he⟩ | he)
          · exact ⟨j, Finset.mem_insert_of_mem hj, he⟩
          · exact ⟨i, Finset.mem_insert_self .., he⟩
      rw [eq]
      apply acyclic_sup_walk_at_first (P i) (hP i) ih
      intro x hx _ y e
      change (fromEdgeSet {e | ∃ j ∈ J, e ∈ (P j).edges}).Adj x y at e
      obtain ⟨j, hJ, hedge⟩ := ((fromEdgeSet_adj _).1 e).1
      have hx' : x ∈ walkVertices (P j) := Walk.mem_support_iff_exists_mem_edges.2
        (Or.inr ⟨_, hedge, Sym2.mem_mk_left _ _⟩)
      have hn : i ≠ j := fun h => hi (h.symm ▸ hJ)
      exact Set.disjoint_left.1 (hdis hn) hx hx'
  simpa [H] using hH Finset.univ

end Paper2.HighTangle
