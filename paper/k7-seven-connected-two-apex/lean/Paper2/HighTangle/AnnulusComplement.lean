module

public import Paper2.HighTangle.FanAnnulus
import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface GM09.PlanarNests Set

variable {S : Type} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
/-- On the sphere the exterior of the open disc is a closed disc with
the same boundary. -/
theorem sphere_exterior_disc (hS : IsClosedSurface S) (hSphere : IsSphere S) {A : Set S}
    (hA : IsClosedDisc A) : IsClosedDisc (interior A)ᶜ ∧ discBd (interior A)ᶜ = discBd A := by
  obtain ⟨D, E, _, hD, hE, hDbd, hEbd, hunion, hinter, _, hall⟩ :=
    sphere_disc S hSphere (discBd A) hA.isOArc_discBd
  have other : ∃ B, IsClosedDisc B ∧ discBd B = discBd A ∧ A ∪ B = univ ∧ A ∩ B = discBd A := by
    rcases hall A hA rfl with rfl | rfl
    · exact ⟨E, hE, hEbd, hunion, hinter⟩
    · exact ⟨D, hD, hDbd, (union_comm _ _).trans hunion, (inter_comm _ _).trans hinter⟩
  obtain ⟨B, hB, hBbd, hu, hi⟩ := other
  have hfront := GM14.IsClosedDisc.frontier_eq_discBd hS hA
  have eq : (interior A)ᶜ = B := by
    ext z
    constructor
    · intro hz
      rcases (show z ∈ A ∪ B from hu.symm ▸ mem_univ z) with hA' | hB'
      · exact (hi.symm ▸ hfront ▸ (show z ∈ frontier A from ⟨subset_closure hA', hz⟩)).2
      · exact hB'
    · intro hz hiA
      have hf : z ∈ frontier A := hfront.symm ▸ hi ▸ ⟨interior_subset hiA, hz⟩
      exact hf.2 hiA
  exact eq.symm ▸ ⟨hB, hBbd⟩

/-- View the working circles from the fan side. Their bounded clean
regions decrease, so the complementary discs give an increasing nest. -/
theorem exterior_nest_for_working_circles (hS : IsClosedSurface S) (hSphere : IsSphere S)
    {H : Drawing S} {k : ℕ} (hk : 0 < k) {Y : Set S} (hY : IsClosedDisc Y)
    (A : Fin k → Set S) (R : Fin k → Drawing S)
    (hA : ∀ i, IsClosedDisc (A i)) (hR : ∀ i, (R i).IsSubdrawing H ∧ (R i).IsCircuit)
    (hBoundary : ∀ i, frontier (A i) = (R i).U)
    (hNest : ∀ i j, i < j → A j ⊆ interior (A i)) (hInside : ∀ i, Y ⊆ interior (A i)) :
    let Δ := (interior Y)ᶜ
    IsClosedDisc Δ ∧ IsDiscNest H Δ (R ⟨0, hk⟩) (R ⟨k - 1, by omega⟩) R ∧
      (∀ i, Disjoint (R i).U (discBd Δ)) ∧
      ∀ i, GraphMinor.GM14.discIns Δ (R i) = (interior (A i))ᶜ ∧
        (A i)ᶜ ⊆ interior (GraphMinor.GM14.discIns Δ (R i)) := by
  let Δ := (interior Y)ᶜ
  obtain ⟨hΔ, hYbd⟩ := sphere_exterior_disc hS hSphere hY
  have exterior (i : Fin k) : IsClosedDisc (interior (A i))ᶜ ∧ discBd (interior (A i))ᶜ = (R i).U := by
    obtain ⟨hAi, hai⟩ := sphere_exterior_disc hS hSphere (hA i)
    exact ⟨hAi, hai.trans ((GM14.IsClosedDisc.frontier_eq_discBd hS (hA i)).symm.trans (hBoundary i))⟩
  have extSub (i : Fin k) : (interior (A i))ᶜ ⊆ Δ :=
    compl_subset_compl.2 (interior_subset.trans (hInside i))
  have sub (i : Fin k) : (R i).U ⊆ Δ :=
    (show (R i).U ⊆ (interior (A i))ᶜ from (exterior i).2 ▸ Surface.discBd_subset _).trans (extSub i)
  have eq (i : Fin k) : GM14.discIns Δ (R i) = (interior (A i))ᶜ :=
    ((GM14.discIns_spec hΔ (hR i).2 (sub i)).2 _ (extSub i) (exterior i).1 (exterior i).2).symm
  have apart (i j : Fin k) (hij : i < j) : Disjoint (R i).U (R j).U := by
    refine Set.disjoint_left.2 fun z hi hj => ?_
    have hz : z ∈ A j := (hA j).isCompact.isClosed.frontier_subset ((hBoundary j).symm ▸ hj)
    exact ((hBoundary i).symm ▸ hi : z ∈ frontier (A i)).2 (hNest i j hij hz)
  refine ⟨hΔ, ⟨fun i => ⟨(hR i).1, (hR i).2, sub i⟩, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (apart i j h).mono (R i).V_subset_U (R j).V_subset_U
    · exact (apart j i h).symm.mono (R i).V_subset_U (R j).V_subset_U
  · intro i j hij
    change GraphMinor.GM14.discIns Δ (R i) ⊆ GraphMinor.GM14.discIns Δ (R j)
    rw [eq i, eq j]
    rcases hij.lt_or_eq with h | rfl
    · exact compl_subset_compl.2 (interior_subset.trans (hNest i j h))
    · exact Subset.rfl
  · intro i
    rw [show discBd Δ = discBd Y from hYbd]
    exact Set.disjoint_left.2 fun z hz hr =>
      ((hBoundary i).symm ▸ hz : z ∈ frontier (A i)).2 (hInside i (Surface.discBd_subset Y hr))
  · intro i
    refine ⟨eq i, ?_⟩
    rw [eq i]
    exact (hA i).isCompact.isClosed.isOpen_compl.subset_interior_iff.2 (compl_subset_compl.2 interior_subset)

end Paper2.HighTangle
