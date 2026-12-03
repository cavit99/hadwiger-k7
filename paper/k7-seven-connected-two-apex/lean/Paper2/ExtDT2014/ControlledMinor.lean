module

public import Paper2.LeanChain
public import GraphMinor.GM17.Defs
public import GraphMinor.GM10.Section4Minors

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface SimpleGraph

variable {V W : Type} [Finite V] [Finite W]

/-- A controlled minor in the hypergraph representation gives Paper 2's branch sets. -/
theorem isMinor_of_controlsMinor {G : SimpleGraph V} {H : SimpleGraph W} {T}
    (h : GM17.ControlsMinor (asHypergraph G) T (asHypergraph H)) : IsMinor H G := by
  obtain ⟨_, bag, edges, edgeMap, hbag, hdis, hmap, _, hcontact, _, _⟩ := h
  have hlocal (i : W) := hbag i (mem_univ i)
  refine ⟨⟨bag, ?_, ?_, ?_⟩⟩
  · intro i
    refine ((G.induce (bag i)).connected_iff).mpr ⟨?_, Set.nonempty_coe_sort.mpr (hlocal i).1⟩
    intro a b
    have hpath := (hlocal i).2.2.2.2 a a.2 b b.2
    have hinduce (x y : V) (hx : x ∈ bag i) (hy : y ∈ bag i)
        (hp : Relation.ReflTransGen (fun u v => s(u, v) ∈ edges i) x y) :
        (G.induce (bag i)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      induction hp with
      | refl => exact SimpleGraph.Reachable.rfl
      | @tail z y _ he ih =>
        have hz := ((hlocal i).2.2.2.1 z y he).1
        have hzy := (hlocal i).2.2.1 he
        rw [asHypergraph_skeleton] at hzy
        exact (ih hz).trans (SimpleGraph.Adj.reachable (G.mem_edgeSet.mp hzy))
    exact hinduce a b a.2 b.2 hpath
  · intro i j hij
    exact hdis i (mem_univ i) j (mem_univ j) hij
  · intro i j hij
    have he : s(i, j) ∈ (asHypergraph H).edgeSet := H.mem_edgeSet.mpr hij
    have hi : (asHypergraph H).Inc s(i, j) i :=
      ⟨j, rfl, H.mem_edgeSet.mpr hij⟩
    have hj : (asHypergraph H).Inc s(i, j) j :=
      ⟨i, Sym2.eq_swap, H.mem_edgeSet.mpr hij⟩
    obtain ⟨x, hx, y, hy, heq⟩ := hcontact _ he i j hij.ne hi hj
    have hxy := hmap _ he
    rw [heq, asHypergraph_skeleton] at hxy
    exact ⟨x, hx, y, hy, G.mem_edgeSet.mp hxy⟩

theorem asHypergraph_isGraph (G : SimpleGraph V) : (asHypergraph G).IsGraph :=
  GM10.ofGraph_isGraph _ _ _

end Paper2.ExtDT2014
