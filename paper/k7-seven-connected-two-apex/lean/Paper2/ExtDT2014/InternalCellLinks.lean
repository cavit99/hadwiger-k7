module

public import Paper2.ExtDT2014.PortrayalDiscs
public import Paper2.ExtDT2014.PortrayalSkeleton
public import Paper2.ExtDT2014.RootedTriangle
import GraphMinor.GM17.Section8Proved
import GraphMinor.GM17.Section9Proved

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface Set

variable {V E : Type} {G : Hypergraph V E}

private theorem lift_cell_model {I S : Type} {H : Hypergraph V E}
    (hle : H ≤ G) (e : I ≃ S)
    (M : MinorModel (⊤ : SimpleGraph I) H.skeleton) :
    ∃ N : MinorModel (⊤ : SimpleGraph S) G.skeleton, ∀ i, N.bag i = M.bag (e.symm i) := by
  have hmono : H.skeleton ≤ G.skeleton := by
    rintro x y ⟨hxy, f, hx, hy⟩
    have hf := hle.ends_eq f (H.edge_mem_of_inc hx)
    have hx' : x ∈ G.ends f := hf.symm ▸ (show x ∈ H.ends f from hx)
    have hy' : y ∈ G.ends f := hf.symm ▸ (show y ∈ H.ends f from hy)
    exact ⟨hxy, f, hx', hy'⟩
  refine ⟨⟨fun i => M.bag (e.symm i), ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    exact (M.connected (e.symm i)).mono (fun _ _ h => hmono h)
  · intro i j hij
    exact M.disjoint (e.symm.injective.ne hij)
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.contact (show e.symm i ≠ e.symm j from e.symm.injective.ne hij)
    exact ⟨x, hx, y, hy, hmono hxy⟩

/-- Every internal cell of a sufficiently redundant true portrayal contains
a clique model rooted at its boundary. The branch sets use only vertices of
that cell. -/
theorem linkedModels_in_cell_of_redundant_portrayal {T : Set (Hypergraph V E × Hypergraph V E)}
    {θ p a r : ℕ} (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    {c : Set π.S} (hc : c ∈ π.Γ.C) (hint : ¬ (c ∩ bd π.S).Nonempty) :
    ∃ M : MinorModel (⊤ : SimpleGraph (tilde c)) (π.cellGraph c).skeleton,
      (∀ n, M.bag n ⊆ (π.cellGraph c).vertexSet) ∧ ∀ n, π.nodeVertex n.val ∈ M.bag n := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  have hred' := hred.mono (z₁ := 2 * p + 3) (by unfold portrayalRedundancy; omega)
  have hbudget := hred.1
  unfold portrayalRedundancy at hbudget
  have hord : 4 * p + 5 < θ := by omega
  have hdom := GM17.theorem_8_4_proof hT π htrue hred' hw hord
  obtain ⟨_, hsize, _⟩ := GM17.theorem_8_2_proof hT π htrue hred' hw hord
  have hsmall := π.Γ.ncard_tilde_cell_le hc
  have hbig := hsize c hc
  have hv (n : tilde c) : π.nodeVertex n.val ∈ (π.cellGraph c).vertexSet :=
    π.p2 c hc n.val ⟨n.2, hdom.symm ▸ π.Γ.tilde_subset_N hc n.2⟩
  have hrootInj : Function.Injective (fun n : tilde c => π.nodeVertex n.val) := by
    intro n m h
    exact Subtype.ext (π.nodeVertex_injOn (hdom.symm ▸ π.Γ.tilde_subset_N hc n.2)
      (hdom.symm ▸ π.Γ.tilde_subset_N hc m.2) h)
  have hpath (n m : tilde c) (hnm : n ≠ m) :
      (π.cellGraph c).skeleton.Reachable (π.nodeVertex n.val) (π.nodeVertex m.val) := by
    obtain ⟨L, _⟩ := GM17.theorem_9_1_proof hT π htrue hred' hw hord hc hint
      n.2 m.2 (fun he => hnm (Subtype.ext he))
    obtain ⟨v, w, W, _, hv, hw⟩ := L
    have hfirst : v = π.nodeVertex n.val := hv
    have hlast : w = π.nodeVertex m.val := hw
    subst v
    subst w
    exact ⟨W⟩
  let : Fintype (tilde c) := (π.Γ.finite_tilde_cell hc).fintype
  have hindex (k : ℕ) (hk : (tilde c).ncard = k) : Nonempty (Fin k ≃ ↥(tilde c)) :=
    ⟨(Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard _).trans hk)).symm⟩
  have lift_indexed {k : ℕ} (e : Fin k ≃ ↥(tilde c))
      (M : MinorModel (⊤ : SimpleGraph (Fin k)) (π.cellGraph c).skeleton)
      (hM : ∀ i, M.bag i ⊆ (π.cellGraph c).vertexSet)
      (hrM : ∀ i, π.nodeVertex (e i).val ∈ M.bag i) :
      ∃ N : MinorModel (⊤ : SimpleGraph (tilde c)) (π.cellGraph c).skeleton,
        (∀ n, N.bag n ⊆ (π.cellGraph c).vertexSet) ∧ ∀ n, π.nodeVertex n.val ∈ N.bag n := by
    obtain ⟨N, hN⟩ := lift_cell_model le_rfl e M
    refine ⟨N, fun n => hN n ▸ hM (e.symm n), fun n => ?_⟩
    rw [hN]
    simpa only [Equiv.apply_symm_apply] using hrM (e.symm n)
  by_cases htwo : (tilde c).ncard = 2
  · obtain ⟨e⟩ := hindex 2 htwo
    let roots (i : Fin 2) := π.nodeVertex (e i).val
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    obtain ⟨M, hM, hrM⟩ := rootedEdge_of_reachable roots (hv (e 1)) (hrootInj.ne hne)
      (hpath (e 0) (e 1) hne)
    exact lift_indexed e M hM hrM
  · have hthree : (tilde c).ncard = 3 := by omega
    obtain ⟨e⟩ := hindex 3 hthree
    let roots (i : Fin 3) := π.nodeVertex (e i).val
    rcases rootedTriangle_or_tripartition roots (fun i => hv (e i))
        (hpath (e 0) (e 1) (e.injective.ne (by decide)))
        (hpath (e 2) (e 0) (e.injective.ne (by decide))) with hM | hsep
    · obtain ⟨M, hM, hrM⟩ := hM
      exact lift_indexed e M hM hrM
    · obtain ⟨m, hm, P, hp, hcov, hinter⟩ := hsep
      have hnodes : tilde c = {(e 0).val, (e 1).val, (e 2).val} := by
        ext n
        constructor
        · intro hn
          obtain ⟨i, hi⟩ := e.surjective ⟨n, hn⟩
          have hn' : (e i).val = n := congrArg Subtype.val hi
          fin_cases i <;> simp [← hn']
        · rintro (rfl | rfl | rfl)
          · exact (e 0).2
          · exact (e 1).2
          · exact (e 2).2
      exact (GM17.theorem_9_2_proof hT π htrue hred' hw hord hc hint hnodes hthree
        (hp 0).1 (hp 1).1 (hp 2).1 hm (hp 0).2 (hp 1).2 (hp 2).2 hcov
        (hinter 0 1 (by decide)).2 (hinter 0 2 (by decide)).2 (hinter 1 2 (by decide)).2
        (hinter 0 1 (by decide)).1 (hinter 0 2 (by decide)).1 (hinter 1 2 (by decide)).1).elim

/-- Every internal cell of a sufficiently redundant true portrayal contains
a clique model rooted at its boundary. The branch sets use only vertices of
that cell. -/
theorem linkedModels_of_redundant_portrayal {T : Set (Hypergraph V E × Hypergraph V E)}
    {θ p a r : ℕ} (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    {c : Set π.S} (hc : c ∈ π.Γ.C) (hint : ¬ (c ∩ bd π.S).Nonempty) :
    ∃ M : MinorModel (⊤ : SimpleGraph (tilde c)) G.skeleton,
      (∀ n, M.bag n ⊆ (π.cellGraph c).vertexSet) ∧ ∀ n, π.nodeVertex n.val ∈ M.bag n := by
  obtain ⟨M, hM, hrM⟩ := linkedModels_in_cell_of_redundant_portrayal hT π htrue hw hred hc hint
  obtain ⟨N, hN⟩ := lift_cell_model (π.cellGraph_le c hc) (Equiv.refl _) M
  exact ⟨N, fun n => hN n ▸ hM n, fun n => hN n ▸ hrM n⟩

/-- The drawing built from the internal cells of a true redundant portrayal
has a minor model in the host, obtained by gluing the rooted cell models. -/
theorem exists_drawnMinor_of_redundant_portrayal {T : Set (Hypergraph V E × Hypergraph V E)}
    {θ p a r : ℕ} (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r)) :
    ∃ D : Drawing π.S, D.V = π.Γ.N ∧ IsMinor D.toGraph.toSimpleGraph G.skeleton := by
  have hred' := hred.mono (z₁ := 2 * p + 3) (by unfold portrayalRedundancy; omega)
  have hbudget := hred.1
  unfold portrayalRedundancy at hbudget
  have hord : 4 * p + 5 < θ := by omega
  have hdom := GM17.theorem_8_4_proof hT π htrue hred' hw hord
  obtain ⟨_, _, hn⟩ := GM17.theorem_8_2_proof hT π htrue hred' hw hord
  exact exists_drawnMinor_of_linked_portrayal π hdom hn
    (fun _ hc hi => linkedModels_of_redundant_portrayal hT π htrue hw hred hc hi)

end Paper2.ExtDT2014
