module

public import Paper2.ExtDT2014.CappedFaceWalk
import GraphMinor.GM11.RadialPrescribed
import GraphMinor.GM11.RadialRegions
import GraphMinor.GM11.Section6

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {V E : Type} {G : Hypergraph V E}

/-- The radial drawing can be chosen with each cuff-face hub in the open
cap itself, even when that face contains regions of the original painting. -/
theorem exists_radial_with_cuff_hubs {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
    [T2Space S] (cap : GM19.IsCappedSurface S Z) (D : Drawing Z)
    (hD : (PaintingOrDrawing.drawing D).IsTwoCell)
    (f : cuffs S → D.R) (hf : Function.Injective f)
    (hcap : ∀ Θ, cap.cuffDisc Θ.val ⊆ (f Θ).val) :
    ∃ K : Drawing Z, (PaintingOrDrawing.drawing D).IsRadialDrawing K ∧
      ∀ Θ : cuffs S, ∃ x ∈ K.V, x ∈ cap.cuffDisc Θ.val := by
  classical
  let : T2Space Z := cap.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  have hhub (R : Set Z) (hR : R ∈ D.R) :
      ∃ x ∈ R, ∀ Θ : cuffs S, (f Θ).val = R → x ∈ cap.cuffDisc Θ.val := by
    by_cases h : ∃ Θ : cuffs S, (f Θ).val = R
    · obtain ⟨Θ, rfl⟩ := h
      have h := (cap.cuffDisc_closedDisc Θ.val Θ.2).nonempty_discInt.mono (discInt_subset _)
      obtain ⟨x, hx⟩ := h.of_closure
      exact ⟨x, hcap Θ hx, fun Ψ hΨ => (hf (Subtype.ext hΨ)).symm ▸ hx⟩
    · obtain ⟨x, hx⟩ := region_nonempty hR
      exact ⟨x, hx, fun Θ hΘ => (h ⟨Θ, hΘ⟩).elim⟩
  let hub (R : Set Z) := if h : R ∈ D.R then (hhub R h).choose else Classical.arbitrary Z
  have hmem (R : Set Z) (hR : R ∈ D.R) : hub R ∈ R := by
    simpa only [hub, dite_eq_left hR] using (hhub R hR).choose_spec.1
  obtain ⟨K, hK, hVs, _⟩ := exists_radial_with_spokes cap.isClosedSurface hD hub hmem
    (fun _ : Empty => ∅) (fun i : Empty => i.elim) (fun _ : Empty => ∅) ∅
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨K, hK, fun Θ => ⟨hub (f Θ).val, hVs _ (f Θ).2, ?_⟩⟩
  simpa only [hub, dite_eq_left (f Θ).2] using (hhub _ (f Θ).2).choose_spec.2 Θ rfl

private theorem radial_link_into_face {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {D K : Drawing S}
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    {e : Set S} {x y : S} (he : K.toGraph.IsLink e x y) (hx : x ∈ D.V) :
    ∃ R ∈ D.R, y ∈ R ∧ x ∈ closure R := by
  obtain ⟨v, hv, R, hR, w, hw, _, hends, hsub⟩ := spoke_ends ⟨hK.1, hK.2.1⟩ hS he.edge_mem
  have heq : ({v, w} : Set S) = {x, y} := hends.symm.trans he.2.2.2
  rcases pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hx' : v ∈ closure e ∩ K.V := he.2.2.2.symm ▸ mem_insert _ _
    exact ⟨R, hR, hw, closure_mono hsub hx'.1⟩
  · exact (region_subset hR hw (D.V_subset_U hx)).elim

private theorem trace_radial_node_to_hub {S Z : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Z]
    (cap : GM19.IsCappedSurface S Z) {N : Set S} {D K : Drawing Z}
    (hDV : D.V = cap.emb '' N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    {R : Set Z} (hR : R ∈ D.R) {x y : Z} (hx : x ∈ D.V) (hy : y ∈ R)
    (W : GraphWalk K.toGraph x y) :
    ∃ k : ℕ, W.length = 2 * k + 1 ∧ ∃ s : Fin (k + 1) → S, cap.emb (s 0) = x ∧
      (∀ i, s i ∈ N) ∧ cap.emb (s (Fin.last k)) ∈ closure R ∧
      ∀ i : Fin k, ∃ Q ∈ D.R,
        cap.emb (s i.castSucc) ∈ closure Q ∧ cap.emb (s i.succ) ∈ closure Q := by
  let : T2Space Z := cap.isSurface.2.1
  let hS := cap.isClosedSurface
  have hxN : x ∈ cap.emb '' N := hDV ▸ hx
  obtain ⟨a, ha, hax⟩ := hxN
  cases W with
  | nil h =>
    exact (region_subset hR hy (D.V_subset_U hx)).elim
  | @cons _ u _ e hxu rest =>
    obtain ⟨Q, hQ, hu, hxQ⟩ := radial_link_into_face hS hK hxu hx
    cases rest with
    | nil hh =>
      have he := region_eq_of_mem hQ hR hu hy
      refine ⟨0, rfl, fun _ => a, hax, fun _ => ha, ?_, fun i => Fin.elim0 i⟩
      exact hax ▸ he ▸ hxQ
    | @cons _ v _ f huv tail =>
      have hu' : u ∉ D.V := fun h => region_subset hQ hu (D.V_subset_U h)
      have hv : v ∈ D.V := by
        by_contra h
        exact hu' ((bipartite_of_preRadial hK.2.1 _ _ _ huv).mpr h)
      obtain ⟨P, hP, huP, hvP⟩ := radial_link_into_face hS hK huv.symm hv
      have he := region_eq_of_mem hP hQ huP hu
      obtain ⟨k, hk, s, hvs, hs, hlast, hstep⟩ :=
        trace_radial_node_to_hub cap hDV hK hR hv hy tail
      let s' : Fin (k + 2) → S := Fin.cases a s
      have hlast' : Fin.last (k + 1) = (Fin.last k).succ := rfl
      refine ⟨k + 1, by simp only [GraphWalk.length_cons, hk]; omega,
        s', hax, Fin.cases ha hs, ?_, ?_⟩
      · rw [hlast']
        exact hlast
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨Q, hQ, hax ▸ hxQ, hvs.symm ▸ he ▸ hvP⟩
        · have hidx : j.succ.castSucc = j.castSucc.succ := rfl
          simpa only [s', hidx, Fin.cases_succ] using hstep j
termination_by W.length

/-- The radial hubs of distinct cuff faces cannot be connected by a short
radial walk. This measures the length of the walk itself. -/
theorem no_short_radial_walk_between_cuffs
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hreg : ∀ q ∈ π.Γ.regions, IsOpenDisc q ∧ IsOArc (closure q \ q))
    {Z : Type} [TopologicalSpace Z] (cap : GM19.IsCappedSurface π.S Z) {D K : Drawing Z}
    (hDV : D.V = cap.emb '' π.Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hacc : ∀ R ∈ D.R, CappedFaceAccess π.Γ cap R)
    (hgaps : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ x ∈ tilde c, ∀ y ∈ tilde c, x ≠ y →
      ∃ L, π.Γ.IsGap c L x y)
    (hcaps : ∀ Θ Ψ, Θ ∈ cuffs π.S → Ψ ∈ cuffs π.S → Θ ≠ Ψ →
      ∀ R ∈ D.R, ¬ (cap.cuffDisc Θ ⊆ R ∧ cap.cuffDisc Ψ ⊆ R))
    {Θ Ψ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S) (hne : Θ ≠ Ψ)
    {R₀ R₁ : Set Z} (hR₀ : R₀ ∈ D.R) (hR₁ : R₁ ∈ D.R)
    (hcap₀ : cap.cuffDisc Θ ⊆ R₀) (hcap₁ : cap.cuffDisc Ψ ⊆ R₁)
    {x y : Z} (hx : x ∈ R₀) (hy : y ∈ R₁) (W : GraphWalk K.toGraph x y) :
    2 * r < 3 * W.length := by
  let : T2Space Z := cap.isSurface.2.1
  let : T2Space π.S := π.isSurface.2.1
  by_contra! hlen
  cases W with
  | nil h =>
    have he := region_eq_of_mem hR₀ hR₁ hx hy
    exact hcaps Θ Ψ hΘ hΨ hne R₁ hR₁ ⟨he ▸ hcap₀, hcap₁⟩
  | @cons _ z _ e hxz rest =>
    have hx' : x ∉ D.V := fun h => region_subset hR₀ hx (D.V_subset_U h)
    have hz : z ∈ D.V := by
      by_contra h
      exact hx' ((bipartite_of_preRadial hK.2.1 _ _ _ hxz).mpr h)
    obtain ⟨R, hR, hxR, hzR⟩ := radial_link_into_face cap.isClosedSurface hK hxz.symm hz
    have he := region_eq_of_mem hR hR₀ hxR hx
    obtain ⟨k, hk, s, hsz, hs, hlast, hsteps⟩ :=
      trace_radial_node_to_hub cap hDV hK hR₁ hz hy rest
    exact no_short_capped_face_walk_between_cuffs hT π htrue hw hred hreg cap D hacc hgaps hcaps
      s hs hsteps hΘ hΨ hne hR₀ hR₁ hcap₀ hcap₁ (hsz.symm ▸ he ▸ hzR) hlast (by
        rw [GraphWalk.length_cons, hk] at hlen
        omega)

end Paper2.ExtDT2014
