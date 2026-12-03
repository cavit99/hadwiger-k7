module

public import Paper2.ExtDT2014.CellConformality
public import Paper2.ExtDT2014.CellularPortrayal
import GraphMinor.GM11.Theorem61
import GraphMinor.GM17.Section8Proved

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface
open GraphMinor.Hypergraph

/-- Every tangle in a drawing on the sphere is respectful. The two discs
bounded by a short normal curve give opposite separations. -/
theorem isRespectful_of_sphere {S : Type} [TopologicalSpace S]
    (hS : IsClosedSurface S) (hsphere : IsSphere S) (D : Drawing S)
    {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsTangle D.toHypergraph θ T) : (PaintingOrDrawing.drawing D).IsRespectful θ T := by
  let : T2Space S := hS.2.1
  let P := PaintingOrDrawing.drawing D
  have hc : ConnectedSpace S := by
    obtain ⟨e⟩ := hsphere
    exact e.connectedSpace_iff.mpr inferInstance
  refine ⟨hc, ?_⟩
  intro F hF hn hcard
  obtain ⟨A, B, _, hA, hB, hbA, hbB, hu, hi, _, _⟩ := sphere_disc S hsphere F hF
  have hOutside {C C' : Set S} (hC' : IsClosedDisc C') (hbd : discBd C' = F)
      (hUC : C ∪ C' = univ) (hIC : C ∩ C' = F) :
      closure (univ \ C) = C' := by
    apply subset_antisymm
    · exact closure_minimal (fun x hx => ((hUC.ge (mem_univ x)).resolve_left hx.2)) hC'.isClosed
    · refine hC'.subset_closure_discInt.trans (closure_mono fun x hx => ⟨mem_univ x, ?_⟩)
      exact fun hxC => hx.2 (hbd.symm ▸ hIC ▸ ⟨hxC, hx.1⟩)
  have hAB := hOutside hB hbB hu hi
  have hBA := hOutside hA hbA (by rwa [Set.union_comm]) (by rwa [Set.inter_comm])
  have hfrA := (IsClosedDisc.frontier_eq_discBd hS hA).trans hbA
  have hfrB := (IsClosedDisc.frontier_eq_discBd hS hB).trans hbB
  have hsep : P.toHypergraph.IsSeparation (P.inter A) (P.interOutside A) :=
    isSeparation_inter hA.isClosed (hfrA.symm ▸ hn)
  have hord : separationOrder (P.inter A) (P.interOutside A) < θ := by
    have hs : (P.inter A ∩ P.interOutside A).vertexSet ⊆ F ∩ P.V := by
      intro x hx
      exact hfrA ▸ inter_outside_subset hx
    exact (ncard_le_ncard hs (D.finite_V.inter_of_right F)).trans_lt hcard
  rcases hT.axiom1 hsep hord with h | h
  · exact ⟨A, hA, (subBd_eq_frontier _).trans hfrA, h⟩
  · refine ⟨B, hB, (subBd_eq_frontier _).trans hfrB, ?_⟩
    have e₁ : P.interOutside A = P.inter B := by rw [PaintingOrDrawing.interOutside, hAB]
    have e₂ : P.interOutside B = P.inter A := by rw [PaintingOrDrawing.interOutside, hBA]
    rw [e₂]
    rwa [e₁] at h

/-- The capped skeleton of a spherical portrayal without border cells carries
a respectful tangle whose orientation is transferred from the cell
hypergraph. Its rooted model recovers the host orientation for separations
whose opposite sides meet the prescribed branch sets. -/
theorem exists_respectful_spherical_cappedSkeleton {V E : Type} {G : Hypergraph V E}
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty)
    (hm : 1 ≤ m) (hord : 2 * m ≤ θ)
    {Z : Type} [TopologicalSpace Z] (cap : GM19.IsCappedSurface π.S Z) (hsphere : IsSphere Z) :
    ∃ (D : Drawing Z) (M : MinorModel D.toGraph.toSimpleGraph G.skeleton),
      let T' := GM19.skeletonTangle cap.emb D.toHypergraph (portrayalCellTangle π T θ) m
      (PaintingOrDrawing.drawing D).IsTwoCell ∧
      IsTangle D.toHypergraph m T' ∧ (PaintingOrDrawing.drawing D).IsRespectful m T' ∧
      ∀ A B, G.IsSeparation A B → separationOrder A B < m →
        (∃ C D', (C, D') ∈ T' ∧
          ∀ v : D.V, v.val ∈ D'.vertexSet → (M.bag v ∩ B.vertexSet).Nonempty) →
        (A, B) ∈ T := by
  let : T2Space π.S := π.isSurface.2.1
  obtain ⟨D, hDV, hD, ⟨M, hM⟩, hgap, _⟩ :=
    exists_cellular_drawnMinor_of_redundant_portrayal hT π htrue hw hred cap
  have hAdj (c : Set π.S) (hc : c ∈ π.Γ.C) (x : π.S) (hx : x ∈ tilde c)
      (y : π.S) (hy : y ∈ tilde c) (hxy : x ≠ y) :
      ∃ e ∈ D.toHypergraph.edgeSet, D.toHypergraph.Inc e (cap.emb x) ∧
        D.toHypergraph.Inc e (cap.emb y) := by
    obtain ⟨L, ⟨hL, he⟩, _⟩ := hgap c hc (hborder c hc) x hx y hy hxy
    let e := cap.emb '' (L \ π.Γ.N)
    have hdiff : L \ π.Γ.N = L \ {x, y} := by
      rw [← hL.2.2.2]
      tauto_set
    have hclosure : cap.emb '' L ⊆ closure e := by
      change cap.emb '' L ⊆ closure (cap.emb '' (L \ π.Γ.N))
      rw [(cap.isClosedEmbedding π.isSurface).closure_image_eq, hdiff]
      exact image_mono hL.2.1.subset_closure_diff
    exact ⟨e, he, ⟨he, hDV.symm ▸ mem_image_of_mem _ (π.Γ.tilde_subset_N hc hx),
      hclosure (mem_image_of_mem _ hL.2.1.left_mem)⟩,
      ⟨he, hDV.symm ▸ mem_image_of_mem _ (π.Γ.tilde_subset_N hc hy),
      hclosure (mem_image_of_mem _ hL.2.1.right_mem)⟩⟩
  have hT' := exists_skeleton_tangle_of_no_border π hborder hT htrue.1 hm (by omega)
    ⟨cap.emb, cap.isEmbedding.injective⟩ D.toHypergraph hDV hAdj
  have hdom := GM17.theorem_8_4_proof hT π htrue
    (hred.mono (z₁ := 2 * p + 3) (by unfold portrayalRedundancy; omega)) hw
    (by
      have h := hred.1
      unfold portrayalRedundancy at h
      omega)
  refine ⟨D, M, hD, hT', isRespectful_of_sphere cap.isClosedSurface hsphere D hT', ?_⟩
  intro A B hsep hj ⟨C, D', hCD, hside⟩
  exact host_orientation_of_rooted_model π hborder hdom hT htrue.1 hord
    ⟨cap.emb, cap.isEmbedding.injective⟩ hDV hCD M hM hsep hj hside

end Paper2.ExtDT2014
