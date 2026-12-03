module

public import Paper2.Surfaces.KleinMeshFaces
public import Paper2.Surfaces.MeshApproximation
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The closed Klein triangles form the mesh used to approximate connected
sets by graph patches. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open GraphMinor Surface SimpleGraph Set Topology

noncomputable section

variable {j : ℕ}

def corners (c : Cell j) : Set (Vertex j) :=
  {corner c false false, corner c true false, corner c false true}

def triangleEdge (hj : 4 ≤ j) (c : Cell j) (i : Fin 3) : (kleinMesh j).edgeSet :=
  edgeEquiv hj (![horizontalSegment c, verticalSegment c, diagonalSegment c] i)

private theorem triangleEdge_corners (hj : 4 ≤ j) (c : Cell j) (i : Fin 3) {v : Vertex j}
    (hv : v ∈ (triangleEdge hj c i).val) : v ∈ corners c := by
  fin_cases i
  · change v ∈ (edgeEquiv hj (horizontalSegment c)).val at hv
    rw [horizontal_ends, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> simp [corners]
  · change v ∈ (edgeEquiv hj (verticalSegment c)).val at hv
    rw [vertical_ends, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> simp [corners]
  · change v ∈ (edgeEquiv hj (diagonalSegment c)).val at hv
    rw [diagonal_ends, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> simp [corners]

private theorem every_corner_incident (hj : 4 ≤ j) (c : Cell j) {v : Vertex j} (hv : v ∈ corners c) :
    ∃ i, v ∈ (triangleEdge hj c i).val := by
  rcases hv with rfl | rfl | hv
  · refine ⟨0, ?_⟩
    change _ ∈ (edgeEquiv hj (horizontalSegment c)).val
    rw [horizontal_ends]
    exact Sym2.mem_mk_left ..
  · refine ⟨0, ?_⟩
    change _ ∈ (edgeEquiv hj (horizontalSegment c)).val
    rw [horizontal_ends]
    exact Sym2.mem_mk_right ..
  · obtain rfl := mem_singleton_iff.mp hv
    refine ⟨1, ?_⟩
    change _ ∈ (edgeEquiv hj (verticalSegment c)).val
    rw [vertical_ends]
    exact Sym2.mem_mk_right ..

theorem corners_connected (hj : 4 ≤ j) (c : Cell j) :
    ((kleinMesh j).induce (corners c)).Connected := by
  let a := corner c false false
  let b := corner c true false
  let d := corner c false true
  have hab : (kleinMesh j).Adj a b := by
    have hp := (edgeEquiv hj (horizontalSegment c)).property
    rw [horizontal_ends] at hp
    exact hp
  have had : (kleinMesh j).Adj a d := by
    have hp := (edgeEquiv hj (verticalSegment c)).property
    rw [vertical_ends] at hp
    exact hp
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨a, Or.inl rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  have hx' : x = a ∨ x = b ∨ x = d := hx
  rcases hx' with rfl | rfl | rfl
  · exact Reachable.rfl
  · exact Adj.reachable hab
  · exact Adj.reachable had

private theorem frontier_eq_iUnion_edges (hj : 4 ≤ j) (c : Cell j) :
    frontier (face c) = ⋃ i : Fin 3, closure ((drawing hj).edge (triangleEdge hj c i)).val := by
  rw [frontier_face_edges hj c]
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

theorem corner_on_closedFace (hj : 4 ≤ j) (c : Cell j) {v : Vertex j} (hv : v ∈ corners c) :
    (vertexPoint (by omega)) v ∈ closure (face c) := by
  obtain ⟨i, hi⟩ := every_corner_incident hj c hv
  have h := ((drawing hj).incident v (triangleEdge hj c i)).mpr hi
  have he : (vertexPoint (by omega)) v ∈ frontier (face c) := by
    rw [frontier_eq_iUnion_edges hj c]
    exact mem_iUnion.mpr ⟨i, h⟩
  exact frontier_subset_closure he

theorem touching_closedFaces_share_corner (hj : 4 ≤ j) (c d : Cell j)
    (h : (closure (face c) ∩ closure (face d)).Nonempty) : (corners c ∩ corners d).Nonempty := by
  classical
  by_cases he : c = d
  · subst d
    exact ⟨corner c false false, Or.inl rfl, Or.inl rfl⟩
  obtain ⟨x, hxc, hxd⟩ := h
  let D := drawing hj
  have hF : x ∈ frontier (face c) ∩ frontier (face d) := by
    refine ⟨⟨hxc, ?_⟩, ⟨hxd, ?_⟩⟩
    · intro hc
      have hb := (faces_disjoint he).closure_right (face_isOpenDisc c).1
      exact Set.disjoint_left.mp hb (interior_subset hc) hxd
    · intro hc
      have hb := (faces_disjoint (Ne.symm he)).closure_right (face_isOpenDisc d).1
      exact Set.disjoint_left.mp hb (interior_subset hc) hxc
  rw [frontier_eq_iUnion_edges hj c, frontier_eq_iUnion_edges hj d] at hF
  obtain ⟨i, hi⟩ := mem_iUnion.mp hF.1
  obtain ⟨k, hk⟩ := mem_iUnion.mp hF.2
  by_cases hx : x ∈ D.drawing.V
  · obtain ⟨u, hu⟩ := D.vertex.surjective ⟨x, hx⟩
    have hux : (D.vertex u).val = x := congrArg Subtype.val hu
    refine ⟨u, triangleEdge_corners hj c i ?_, triangleEdge_corners hj d k ?_⟩
    · exact (D.incident u _).1 (hux.symm ▸ hi)
    · exact (D.incident u _).1 (hux.symm ▸ hk)
  · let e := D.edge (triangleEdge hj c i)
    let f := D.edge (triangleEdge hj d k)
    have hi' : x ∈ e.val := by
      rw [← D.drawing.closure_diff_V e.property]
      exact ⟨hi, hx⟩
    have hk' : x ∈ f.val := by
      rw [← D.drawing.closure_diff_V f.property]
      exact ⟨hk, hx⟩
    have heq := D.edge.injective (Subtype.ext (D.drawing.edge_eq_of_mem
      e.property f.property hi' hk'))
    let v := first (show 0 < j by omega) (![horizontalSegment c, verticalSegment c, diagonalSegment c] i)
    have hv : v ∈ (triangleEdge hj c i).val := by
      rw [triangleEdge, edgeEquiv_apply]
      exact Sym2.mem_mk_left ..
    exact ⟨v, triangleEdge_corners hj c i hv, triangleEdge_corners hj d k (heq ▸ hv)⟩

/-- The mesh cells used for approximation are the closed facial triangles. -/
def closedMesh (hj : 4 ≤ j) :
    ClosedMesh (X := SurfaceKind.klein.Space) (I := Cell j) (kleinMesh j) where
  carrier c := closure (face c)
  vertices := corners
  closed _ := isClosed_closure
  connected := corners_connected hj
  common_vertex := touching_closedFaces_share_corner hj

private theorem abs_diff_le_cell_width {n : ℕ} (hn : 0 < n) {a u v : ℝ}
    (hu : a ≤ u * n ∧ u * n ≤ a + 1) (hv : a ≤ v * n ∧ v * n ≤ a + 1) :
    |u - v| ≤ 1 / n := by
  have h : (0 : ℝ) < n := by positivity
  apply (le_div_iff₀ h).mpr
  rw [← abs_of_nonneg h.le, ← abs_mul, sub_mul, abs_le]
  exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

theorem closedFace_square_diameter (c : Cell j) {p q : Square}
    (hp : p ∈ closedFace c) (hq : q ∈ closedFace c) : Dist.dist p q ≤ 1 / (j : ℝ) := by
  have hJ : 0 < j := Nat.zero_lt_of_lt c.1.1.isLt
  have hR : 0 < 2 * j := by omega
  obtain ⟨hpx, hpx', hpy, hpy', _⟩ := (closedFace_spec c p).1 hp
  obtain ⟨hqx, hqx', hqy, hqy', _⟩ := (closedFace_spec c q).1 hq
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · exact abs_diff_le_cell_width hJ ⟨hpx, hpx'⟩ ⟨hqx, hqx'⟩
  · exact (abs_diff_le_cell_width hR ⟨hpy, hpy'⟩ ⟨hqy, hqy'⟩).trans
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show j ≤ 2 * j by omega)))

/-- Cell diameters shrink uniformly after any continuous map from the Klein
bottle into a metric space. In particular this applies to any compatible
metric model of the quotient. -/
theorem closedFaces_eventually_small {X : Type} [PseudoMetricSpace X]
    (f : SurfaceKind.klein.Space → X) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ (c : Cell j), ∀ p ∈ closure (face c), ∀ q ∈ closure (face c),
      Dist.dist (f p) (f q) < ε := by
  have hu : UniformContinuous (f ∘ kleinPoint) :=
    CompactSpace.uniformContinuous_of_continuous (hf.comp continuous_kleinPoint)
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨max n 1, ?_⟩
  intro j hj c p hp q hq
  rw [closure_face] at hp hq
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  apply hcont
  apply (closedFace_square_diameter c ha hb).trans_lt
  have hJ : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hN : 1 / δ < j := hn.trans_le (by exact_mod_cast (show n ≤ j by omega))
  apply (div_lt_iff₀ hJ).mpr
  have h := (div_lt_iff₀ hδ).mp hN
  simpa [mul_comm] using h

end

end Paper2.Surfaces.KleinSquareMesh
