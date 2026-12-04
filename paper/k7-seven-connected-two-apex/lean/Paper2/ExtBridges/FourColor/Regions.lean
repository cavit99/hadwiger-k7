/-
Adapted from Dunpeng Cai's FourColorStudy (Apache-2.0),
revision aef0979891997ebd3be6a6b8de81eba5ae83a4e5.
See LICENSE and NOTICE in this directory.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.IntermediateValue

/-! # Open map regions from closed vertex sites

Each site contains a connected core disjoint from all other sites. The component
of its strict distance cell containing the vertex contains that entire core.
An edge midpoint is in the closures of the two corresponding regions and
outside every other closure.
-/

set_option warningAsError true

public section

namespace Paper2.ExtBridges.FourColor

open Set

universe u

/-- A family of regions in the plane representing the vertices of a graph.
An edge needs a contact in the closures of its two regions outside every other closure. -/
structure PlaneRegionModel {V : Type u} (G : SimpleGraph V) where
  vertex : V → ℝ × ℝ
  region : V → Set (ℝ × ℝ)
  isOpen_region : ∀ v, IsOpen (region v)
  isPreconnected_region : ∀ v, IsPreconnected (region v)
  mem_region : ∀ v, vertex v ∈ region v
  disjoint_region : ∀ ⦃u v⦄, u ≠ v → Disjoint (region u) (region v)
  contact : ∀ ⦃u v⦄, G.Adj u v →
    ∃ p, p ∈ closure (region u) ∧ p ∈ closure (region v) ∧
      ∀ w, w ≠ u → w ≠ v → p ∉ closure (region w)

/-- Closed vertex sites with disjoint cores and prescribed edge contacts. -/
structure ClosedSiteModel {V : Type u} (G : SimpleGraph V) where
  vertex : V → ℝ × ℝ
  site : V → Set (ℝ × ℝ)
  core : V → Set (ℝ × ℝ)
  site_closed : ∀ v, IsClosed (site v)
  core_preconnected : ∀ v, IsPreconnected (core v)
  vertex_mem_core : ∀ v, vertex v ∈ core v
  core_subset_site : ∀ v, core v ⊆ site v
  core_avoids_site : ∀ {v w}, v ≠ w → Disjoint (core v) (site w)
  edge_contact : ∀ {v w}, G.Adj v w →
    ∃ p, p ∈ closure (core v) ∧ p ∈ closure (core w) ∧
      ∀ z, z ≠ v → z ≠ w → p ∉ site z

namespace ClosedSiteModel

variable {V : Type u} {G : SimpleGraph V} (S : ClosedSiteModel G)

private theorem plane_locallyConnected : LocallyConnectedSpace (ℝ × ℝ) := by
  let _ : LocallyConnectedSpace ℝ :=
    locallyConnectedSpace_of_connected_bases Metric.ball (fun _ r => 0 < r)
      (fun _ => Metric.nhds_basis_ball) (by
        intro x r _
        rw [Real.ball_eq_Ioo]
        exact isPreconnected_Ioo)
  infer_instance

private theorem site_nonempty (v : V) : (S.site v).Nonempty :=
  ⟨S.vertex v, S.core_subset_site v (S.vertex_mem_core v)⟩

private def cell (v : V) : Set (ℝ × ℝ) :=
  { p | ∀ w, w ≠ v → Metric.infDist p (S.site v) < Metric.infDist p (S.site w) }

private theorem cell_open [Finite V] (v : V) : IsOpen (S.cell v) := by
  classical
  have h : S.cell v = ⋂ w : {w // w ≠ v},
      {p | Metric.infDist p (S.site v) < Metric.infDist p (S.site w)} := by
    ext p
    simp [cell]
  rw [h]
  exact isOpen_iInter_of_finite fun w =>
    isOpen_lt (Metric.continuous_infDist_pt (S.site v))
      (Metric.continuous_infDist_pt (S.site w))

private theorem core_subset_cell (v : V) : S.core v ⊆ S.cell v := by
  intro p hp w hw
  rw [Metric.infDist_zero_of_mem (S.core_subset_site v hp)]
  have hnot : p ∉ S.site w := fun hmem => (Set.disjoint_left.mp
    (S.core_avoids_site (Ne.symm hw))) hp hmem
  exact ((S.site_closed w).notMem_iff_infDist_pos (S.site_nonempty w)).mp hnot

private def region (v : V) : Set (ℝ × ℝ) :=
  connectedComponentIn (S.cell v) (S.vertex v)

private theorem core_subset_region (v : V) : S.core v ⊆ S.region v :=
  (S.core_preconnected v).subset_connectedComponentIn (S.vertex_mem_core v)
    (S.core_subset_cell v)

private theorem closure_region_subset_le {v w : V} (h : w ≠ v) :
    closure (S.region v) ⊆
      {p | Metric.infDist p (S.site v) ≤ Metric.infDist p (S.site w)} := by
  apply closure_minimal _ (isClosed_le (Metric.continuous_infDist_pt (S.site v))
    (Metric.continuous_infDist_pt (S.site w)))
  intro p hp
  exact ((connectedComponentIn_subset _ _ hp) w h).le

/-- The connected components of the strict cells containing their vertices
form open regions with the required edge contacts. -/
def toPlaneRegionModel [Finite V] : PlaneRegionModel G where
  vertex := S.vertex
  region := S.region
  isOpen_region v := by
    let _ := plane_locallyConnected
    exact (S.cell_open v).connectedComponentIn
  isPreconnected_region _ := isPreconnected_connectedComponentIn
  mem_region v := S.core_subset_region v (S.vertex_mem_core v)
  disjoint_region := by
    intro v w hvw
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hv := connectedComponentIn_subset _ _ hp w hvw.symm
    have hw := connectedComponentIn_subset _ _ hq v hvw
    exact lt_asymm hv hw
  contact := by
    intro v w h
    obtain ⟨p, hv, hw, hp⟩ := S.edge_contact h
    refine ⟨p, closure_mono (S.core_subset_region v) hv,
      closure_mono (S.core_subset_region w) hw, ?_⟩
    intro z hzv hzw hmem
    have hle := S.closure_region_subset_le hzv.symm hmem
    have hv' := closure_minimal (S.core_subset_site v) (S.site_closed v) hv
    change Metric.infDist p (S.site z) ≤ Metric.infDist p (S.site v) at hle
    rw [Metric.infDist_zero_of_mem hv'] at hle
    exact not_lt_of_ge hle
      (((S.site_closed z).notMem_iff_infDist_pos (S.site_nonempty z)).mp (hp z hzv hzw))

end ClosedSiteModel

end Paper2.ExtBridges.FourColor
