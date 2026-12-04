module

public import Paper2.ExtTW2022.RestrictedRendition
import Paper2.ExtTW2022.RetainedSeparation
import GraphMinor.Surface.DiscMerge

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem walk_end_avoids_cell {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (hS : IsClosedSurface S) (D : TWDecomposition S G)
    {Δ : Set S} (hΔ : Δ ∈ D.cells) {x y : V} (p : G.Walk x y)
    (hx : x ∉ D.cellVertices Δ) (hAvoid : ∀ v ∈ p.support, v ∉ D.boundary Δ) :
    y ∉ D.cellVertices Δ := by
  induction p with
  | nil => exact hx
  | @cons x z y hadj p ih =>
    apply ih ?_ (fun v hv => hAvoid v (by simp [hv]))
    intro hz
    obtain ⟨Γ, hΓ, hEdge⟩ := D.exists_cell_edge hadj
    by_cases he : Γ = Δ
    · exact hx (he ▸ (D.cellSubgraph Γ).edge_vert hEdge)
    · have hNode : z ∈ D.nodes := D.shared_cell_vertices hS hΔ hΓ (Ne.symm he)
        ⟨hz, (D.cellSubgraph Γ).edge_vert ((D.cellSubgraph Γ).symm.symm _ _ hEdge)⟩
      have hzBd : z ∈ D.boundary Δ := D.cell_nodes_eq_boundary hS hΔ ▸ ⟨hNode, hz⟩
      exact hAvoid z (by simp) hzBd

private theorem exists_adj_of_rim {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {n : ℕ}
    {R : TWCylindricalRendition (S := S) G Ω} {C : R.Nest n} (hC : C.IsRendition)
    {x : V} (hx : x ∈ Ω.bar) : ∃ y, G.Adj x y := by
  obtain ⟨hn, hVertices⟩ := hC
  let i : Fin n := (Fin.last (n - 1)).cast (by omega)
  have hOn : x ∈ (C.cycle i).vertices := hVertices.symm ▸ hx
  obtain ⟨e, he, hxE⟩ := ((C.cycle i).cycle.mem_support_iff_exists_mem_edges_of_not_nil
    (C.cycle i).isCycle.not_nil).mp hOn
  have hEdge := (C.cycle i).cycle.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ a b =>
    have hab := G.mem_edgeSet.mp hEdge
    rcases Sym2.mem_iff.mp hxE with rfl | rfl
    · exact ⟨b, hab⟩
    · exact ⟨a, hab.symm⟩

/-- The small-separator alternative of tightness gives a vortex-free
retained shore of the same order. This is the first case of Lemma 34
of Thilikos–Wiederrecht, with the contact geometry restored explicitly. -/
theorem vortexFreeSide_of_small_rim_separator {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} {n k : ℕ}
    (hS : IsClosedSurface S) (R : TWCylindricalRendition (S := S) G Ω)
    (C : R.Nest n) (hC : C.IsRendition) {Z : Set V} (hSize : Z.ncard ≤ k)
    (hHit : ∀ ⦃x y⦄, x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
      ∀ p : G.Walk x y, p.IsPath → (twWalkVertices p ∩ Z).Nonempty) :
    TWVortexFreeSide S G Ω k := by
  obtain ⟨A, B, hAB, hZ, hSep, hRim, _, hReach⟩ := exists_reachable_shore_of_path_separator hHit
  let D := R.rendition.dec
  have hAvoid : Disjoint (A \ B) (D.cellVertices R.vortex) := by
    refine Set.disjoint_left.mpr ?_
    intro y hyU hyV
    obtain ⟨x, hx, p, hp⟩ := hReach y hyU
    have hAvoidBd (v : V) (hv : v ∈ p.support) : v ∉ D.boundary R.vortex := by
      intro hvBd
      classical
      let w := p.takeUntil v hv
      obtain ⟨z, hz, hzZ⟩ := hHit hx hvBd w.bypass w.bypass_isPath
      exact hp (p.support_takeUntil_subset_support hv (w.support_bypass_subset_support hz)) hzZ
    have hxV : x ∉ D.cellVertices R.vortex := by
      intro hxV
      have hxBd : x ∈ D.boundary R.vortex := D.cell_nodes_eq_boundary hS R.vortex_mem ▸
        ⟨R.rendition.rim_nodes hx, hxV⟩
      exact hAvoidBd x p.start_mem_support hxBd
    exact walk_end_avoids_cell hS D R.vortex_mem p hxV hAvoidBd hyV
  have hCover (y : V) (hy : y ∈ A \ B) : ∃ Δ ∈ D.cells, y ∈ D.cellVertices Δ := by
    obtain ⟨x, hx, p, _⟩ := hReach y hy
    have hAdj : ∃ v, G.Adj y v := by
      by_cases hn : p.Nil
      · exact hn.eq ▸ exists_adj_of_rim hC hx
      · exact ⟨p.penultimate, (p.adj_penultimate hn).symm⟩
    obtain ⟨v, hv⟩ := hAdj
    obtain ⟨Δ, hΔ, hEdge⟩ := D.exists_cell_edge hv
    exact ⟨Δ, hΔ, (D.cellSubgraph Δ).edge_vert hEdge⟩
  obtain ⟨Ω', Ω₀, Q, hOrd, hBar, hFun, _, hSmall⟩ :=
    exists_vortexFree_rendition_of_retained_vertices hS R (A \ B) hAvoid hCover
  exact ⟨A, B, hAB, hZ.symm ▸ hSize, @hSep, hRim, Ω', Ω₀, Q, hOrd, hBar, hFun, hSmall⟩

/-- For `t ≥ 2`, the small-separator case gives the
separator bound in Lemma 31(i), for any nest length. -/
theorem twLemma31_of_small_rim_separator {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} {n θ t : ℕ}
    (hS : IsClosedSurface S) (R : TWCylindricalRendition (S := S) G Ω)
    (C : R.Nest n) (hC : C.IsRendition) (ht : 2 ≤ t)
    (hSep : ∃ Z : Set V, Z.ncard ≤ θ ∧ ∀ ⦃x y⦄,
      x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
      ∀ p : G.Walk x y, p.IsPath → (twWalkVertices p ∩ Z).Nonempty) :
    TWVortexFreeSide S G Ω (12 * θ * (t - 1)) := by
  obtain ⟨Z, hZ, h⟩ := hSep
  have hθ : θ ≤ 12 * θ * (t - 1) := by
    calc
      θ ≤ 12 * θ := by omega
      _ = (12 * θ) * 1 := (Nat.mul_one _).symm
      _ ≤ (12 * θ) * (t - 1) := Nat.mul_le_mul_left _ (by omega)
  exact vortexFreeSide_of_small_rim_separator hS R C hC (hZ.trans hθ) h

end Paper2.ExtTW2022
