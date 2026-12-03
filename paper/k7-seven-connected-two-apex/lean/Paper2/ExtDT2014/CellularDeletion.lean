module

public import GraphMinor.GM11.Defs
import GraphMinor.GM11.Forest
import GraphMinor.GM11.Regions
import GraphMinor.GM11.Section4c
import GraphMinor.GM11.Section5
import GraphMinor.GM11.Walks
import GraphMinor.GM12.Section73DeleteRadialEdge
import GraphMinor.GM12.Section74EdgeDeletion

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.Surface GraphMinor.GM11 Set

variable {S : Type} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
theorem region_containing_old_region {D K : Drawing S} (hKD : K.IsSubdrawing D)
    {r : Set S} (hr : r ∈ D.R) : ∃ t ∈ K.R, r ⊆ t := by
  obtain ⟨x, hx⟩ := region_nonempty hr
  have hdis : Disjoint r K.U :=
    disjoint_left.mpr fun _ hy hU => region_subset hr hy (hKD.U_subset hU)
  obtain ⟨t, ht, hxt⟩ := exists_region_of_notMem (disjoint_left.mp hdis hx)
  exact ⟨t, ht, subset_region ht (region_isPreconnected hr) hdis hx hxt⟩

omit [T2Space S] in
private theorem region_eq_of_subset {D : Drawing S} {r t : Set S}
    (hr : r ∈ D.R) (ht : t ∈ D.R) (h : r ⊆ t) : r = t := by
  obtain ⟨x, hx⟩ := region_nonempty hr
  exact region_eq_of_mem hr ht hx (h hx)

variable [ConnectedSpace S]

private theorem distinct_old_regions_after_one_deletion (hS : IsClosedSurface S)
    {D : Drawing S} (hD : (PaintingOrDrawing.drawing D).IsTwoCell)
    {e p q : Set S} (he : e ∈ D.E) (hp : p ∈ D.R) (hq : q ∈ D.R) (hne : p ≠ q)
    (hep : e ⊆ closure p) (heq : e ⊆ closure q)
    {r : Set S} (hr : r ∈ (D.deleteEdge e).R) {s t : Set S}
    (hs : s ∈ D.R) (ht : t ∈ D.R) (hsp : s ≠ p) (htp : t ≠ p)
    (hsr : s ⊆ r) (htr : t ⊆ r) : s = t := by
  rcases GM12.region_deleteEdge_cases hS he hp hq hne (hD.2 p hp) (hD.2 q hq) hep heq hr with
    rfl | ⟨hr, _, _⟩
  · have hq' {u : Set S} (hu : u ∈ D.R) (hup : u ≠ p) (hur : u ⊆ p ∪ q ∪ e) : u = q := by
      obtain ⟨x, hx⟩ := region_nonempty hu
      rcases hur hx with (hxp | hxq) | hxe
      · exact (hup (region_eq_of_mem hu hp hx hxp)).elim
      · exact region_eq_of_mem hu hq hx hxq
      · exact (region_subset hu hx (he.2.1 hxe).1).elim
    exact (hq' hs hsp hsr).trans (hq' ht htp htr).symm
  · exact (region_eq_of_subset hs hr hsr).trans (region_eq_of_subset ht hr htr).symm

/-- Delete a finite family of edges from a cellular drawing. Each edge has a
region on one side whose closure meets none of the other deleted edges.
Original regions other than those selected on these sides remain in distinct
regions of the resulting drawing. -/
theorem exists_twoCell_delete_leaf_edges (hS : IsClosedSurface S) (F : Finset (Set S))
    (D : Drawing S) (hD : (PaintingOrDrawing.drawing D).IsTwoCell)
    (p q : Set S → Set S)
    (hfaces : ∀ e ∈ F, e ∈ D.E ∧ p e ∈ D.R ∧ q e ∈ D.R ∧ p e ≠ q e ∧
      e ⊆ closure (p e) ∧ e ⊆ closure (q e))
    (hprivate : ∀ e ∈ F, ∀ f ∈ F, e ≠ f → Disjoint f (closure (p e))) :
    ∃ K : Drawing S, K.IsSubdrawing D ∧ (PaintingOrDrawing.drawing K).IsTwoCell ∧
      K.V = D.V ∧ K.E = D.E \ (F : Set (Set S)) ∧ K.U = D.U \ ⋃ f ∈ F, f ∧
      ∀ s ∈ D.R, ∀ t ∈ D.R, (∀ e ∈ F, s ≠ p e ∧ t ≠ p e) →
        ∀ r ∈ K.R, s ⊆ r → t ⊆ r → s = t := by
  classical
  induction F using Finset.induction_on generalizing D q with
  | empty =>
    refine ⟨D, Drawing.IsSubdrawing.refl D, hD, rfl, by simp, by simp, ?_⟩
    intro s hs t ht _ r hr hsr htr
    exact (region_eq_of_subset hs hr hsr).trans (region_eq_of_subset ht hr htr).symm
  | insert e F heF ih =>
    let D' := D.deleteEdge e
    let hf (f : Set S) (h : f ∈ F) : f ∈ insert e F := Finset.mem_insert_of_mem h
    have heI : e ∈ insert e F := Finset.mem_insert_self _ _
    obtain ⟨he, hpe, hqe, hne, hep, heq⟩ := hfaces e heI
    have hD' := GM12.isTwoCell_deleteEdge_of_distinct_regions hS hD he hpe hqe hne hep heq
    have hDD' := deleteEdge_isSubdrawing D e
    have hpp (f : Set S) (hfF : f ∈ F) : p f ∈ D'.R := by
      let : LocallyConnectedSpace S := GM11.IsClosedSurface.locallyConnectedSpace hS
      exact region_deleteEdge_of_not_incident he (hfaces f (hf f hfF)).2.1
        (hprivate f (hf f hfF) e heI (fun h => heF (h ▸ hfF)))
    have hq' (f : Set S) (hfF : f ∈ F) : ∃ r ∈ D'.R, q f ⊆ r ∧ p f ≠ r := by
      obtain ⟨_, hp, hq, hne, _, _⟩ := hfaces f (hf f hfF)
      obtain ⟨r, hr, hqr⟩ := region_containing_old_region hDD' hq
      exact ⟨r, hr, hqr, fun h => hne (region_eq_of_subset hq hp (h.symm ▸ hqr)).symm⟩
    choose! q' hqR hqsub hqne using hq'
    have hfaces' (f : Set S) (hfF : f ∈ F) :
        f ∈ D'.E ∧ p f ∈ D'.R ∧ q' f ∈ D'.R ∧ p f ≠ q' f ∧
          f ⊆ closure (p f) ∧ f ⊆ closure (q' f) := by
      obtain ⟨hE, _, _, _, hp, hq⟩ := hfaces f (hf f hfF)
      have hE' : f ∈ D'.E := by
        rw [deleteEdge_E D e]
        exact ⟨hE, fun h => heF ((show f = e from h) ▸ hfF)⟩
      exact ⟨hE', hpp f hfF, hqR f hfF, hqne f hfF, hp, hq.trans (closure_mono (hqsub f hfF))⟩
    obtain ⟨K, hKsub, hK, hKV, hKE, hKU, hclasses⟩ := ih D' hD' q' hfaces'
      (fun f hfF g hgF hne => hprivate f (hf f hfF) g (hf g hgF) hne)
    refine ⟨K, hKsub.trans hDD', hK, hKV.trans (deleteEdge_V D e), ?_, ?_, ?_⟩
    · rw [hKE, deleteEdge_E D e, Finset.coe_insert, Set.sdiff_sdiff, singleton_union]
    · rw [hKU, deleteEdge_U D he, Finset.set_biUnion_insert, Set.sdiff_sdiff]
    · intro s hs t ht hst r hr hsr htr
      obtain ⟨s', hs', hss'⟩ := region_containing_old_region hDD' hs
      obtain ⟨t', ht', htt'⟩ := region_containing_old_region hDD' ht
      have hfollow {u u' : Set S} (hu : u ∈ D.R) (hu' : u' ∈ D'.R)
          (huu' : u ⊆ u') (hur : u ⊆ r) : u' ⊆ r := by
        obtain ⟨w, hw, hsub⟩ := region_containing_old_region hKsub hu'
        obtain ⟨x, hx⟩ := region_nonempty hu
        exact (region_eq_of_mem hw hr (hsub (huu' hx)) (hur hx)) ▸ hsub
      have hst' : ∀ f ∈ F, s' ≠ p f ∧ t' ≠ p f := fun f hfF =>
        ⟨fun h => (hst f (hf f hfF)).1
          (region_eq_of_subset hs (hfaces f (hf f hfF)).2.1 (h ▸ hss')),
         fun h => (hst f (hf f hfF)).2
          (region_eq_of_subset ht (hfaces f (hf f hfF)).2.1 (h ▸ htt'))⟩
      have hm := hclasses s' hs' t' ht' hst' r hr (hfollow hs hs' hss' hsr) (hfollow ht ht' htt' htr)
      exact distinct_old_regions_after_one_deletion hS hD he hpe hqe hne hep heq hs' hs ht
        (hst e heI).1 (hst e heI).2 hss' (hm.symm ▸ htt')

end Paper2.ExtDT2014
