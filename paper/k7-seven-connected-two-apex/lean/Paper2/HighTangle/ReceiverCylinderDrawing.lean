module

public import Paper2.HighTangle.ReceiverCylinderGrid
public import Paper2.HighTangle.ReceiverWallHoleDrawing
import GraphMinor.GM16.RectangularGridLinePoints
import GraphMinor.GM16.RectangularGridLineIntersections
import GraphMinor.GM16.LineImageEmbedding
import GraphMinor.Surface.Cap

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.HP25 GraphMinor.Surface

private noncomputable def receiver_grid_plane {m n : ℕ} (G : SimpleGraph (Fin m × Fin n))
    (below : G ≤ pathGraph m □ pathGraph n) (X : Set (Fin m × Fin n)) : PlaneEmbedding G X where
  pt := receiverComplexCoordinates ∘ rectangularGridPoint
  line u v := receiverComplexCoordinates '' rectangularGridLine s(u, v)
  finite := Set.toFinite _
  injOn := (receiverComplexCoordinates.injective.comp (rectangularGridPoint_injective m n)).injOn
  line_comm _ _ := congrArg (fun e => receiverComplexCoordinates '' rectangularGridLine e) Sym2.eq_swap
  isLine _ _ _ _ h := isLineWithEnds_image_embedding receiverComplexCoordinates.isEmbedding
    (rectangularGridLine_isLine (below h))
  inter u _ v _ x _ y _ huv hxy neq z hz := by
    obtain ⟨p, hp, hzp⟩ := hz.1
    obtain ⟨p', hp', hzp'⟩ := hz.2
    have same := receiverComplexCoordinates.injective (hzp.trans hzp'.symm)
    have e := (pathGraph m □ pathGraph n).mem_edgeSet.2 (below huv)
    have f := (pathGraph m □ pathGraph n).mem_edgeSet.2 (below hxy)
    obtain ⟨w, hw⟩ := rectangularGridLine_intersection e f neq ⟨hp, same.symm ▸ hp'⟩
    have w₁ := Sym2.mem_iff.1 (rectangularGridLine_vertex e (hw.symm ▸ hp))
    have w₂ := Sym2.mem_iff.1 (rectangularGridLine_vertex f (hw.symm ▸ (same.symm ▸ hp')))
    exact ⟨w, ⟨w₁, w₂⟩, (congrArg receiverComplexCoordinates hw).trans hzp⟩
  avoid u _ v _ e w _ hw := by
    obtain ⟨p, hp, h⟩ := hw
    have eq := receiverComplexCoordinates.injective h
    exact Sym2.mem_iff.1 (rectangularGridLine_vertex ((pathGraph m □ pathGraph n).mem_edgeSet.2
      (below e)) (eq ▸ hp))

private theorem receiver_lattice_horizontal_segment (i j : ℕ) :
    horizontalLatticeLine i j ⊆ segment ℝ (latticePoint (i, j)) (latticePoint (i + 1, j)) := by
  rintro z ⟨hz, hj⟩
  have hj' : z.2 = (j : ℝ) := hj
  refine ⟨1 - (z.1 - i), z.1 - i, by linarith [hz.2], by linarith [hz.1], by ring, ?_⟩
  apply Prod.ext
  · simp only [latticePoint, Nat.cast_add, Nat.cast_one, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [latticePoint, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hj']
    ring

private theorem receiver_lattice_vertical_segment (i j : ℕ) :
    verticalLatticeLine i j ⊆ segment ℝ (latticePoint (i, j)) (latticePoint (i, j + 1)) := by
  rintro z ⟨hi, hz⟩
  have hi' : z.1 = (i : ℝ) := hi
  refine ⟨1 - (z.2 - j), z.2 - j, by linarith [hz.2], by linarith [hz.1], by ring, ?_⟩
  apply Prod.ext
  · simp only [latticePoint, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hi']
    ring
  · simp only [latticePoint, Nat.cast_add, Nat.cast_one, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

private theorem receiver_grid_line_in_segment {m n : ℕ} {u v : Fin m × Fin n}
    (h : (pathGraph m □ pathGraph n).Adj u v) :
    rectangularGridLine s(u, v) ⊆ segment ℝ (rectangularGridPoint u) (rectangularGridPoint v) := by
  rcases rectangularGridLine_spec (e := s(u, v)) h with ⟨i, j, _, he, line⟩ | ⟨i, j, _, he, line⟩
  · rw [line]
    rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
      exact receiver_lattice_horizontal_segment _ _
    · rw [a, b, segment_symm]
      exact receiver_lattice_horizontal_segment _ _
  · rw [line]
    rcases Sym2.eq_iff.1 he with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
      exact receiver_lattice_vertical_segment _ _
    · rw [a, b, segment_symm]
      exact receiver_lattice_vertical_segment _ _

private theorem receiver_grid_drawn_line_in_segment {m n : ℕ} {u v : Fin m × Fin n}
    (h : (pathGraph m □ pathGraph n).Adj u v) :
    receiverComplexCoordinates '' rectangularGridLine s(u, v) ⊆
      segment ℝ (receiverComplexCoordinates (rectangularGridPoint u))
        (receiverComplexCoordinates (rectangularGridPoint v)) := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨s, t, hs, ht, one, eq⟩ := receiver_grid_line_in_segment h hp
  refine ⟨s, t, hs, ht, one, ?_⟩
  change s • Complex.equivRealProdCLM.symm (rectangularGridPoint u) +
    t • Complex.equivRealProdCLM.symm (rectangularGridPoint v) = Complex.equivRealProdCLM.symm p
  rw [← map_smul, ← map_smul, ← map_add, eq]

def receiverCylinderOuter (r q : ℕ) : Set ℂ :=
  Icc (0 : ℝ) (2 * r + 2 * q + 3) ×ℂ Icc (0 : ℝ) (2 * r + 3)

private theorem receiver_cylinder_outer_convex (r q : ℕ) : Convex ℝ (receiverCylinderOuter r q) :=
  ((convex_Icc _ _).is_linear_preimage (f := Complex.reLm) Complex.reLm.isLinear).inter
    ((convex_Icc _ _).is_linear_preimage (f := Complex.imLm) Complex.imLm.isLinear)

private theorem receiver_cylinder_point_inside (r q : ℕ) {v : ReceiverCylinderVertex r q}
    (hx : 0 < v.1.val) (hx' : v.1.val < 2 * r + 2 * q + 3)
    (hy : 0 < v.2.val) (hy' : v.2.val < 2 * r + 3) :
    receiverComplexCoordinates (rectangularGridPoint v) ∈ interior (receiverCylinderOuter r q) := by
  let X := Ioo (0 : ℝ) (2 * r + 2 * q + 3) ×ℂ Ioo (0 : ℝ) (2 * r + 3)
  have hX : IsOpen X := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have sub : X ⊆ receiverCylinderOuter r q := by
    intro z hz
    rcases Complex.mem_reProdIm.1 hz with ⟨ha, hb⟩
    exact Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self ha, Ioo_subset_Icc_self hb⟩
  apply interior_maximal sub hX
  change ((0 : ℝ) < (v.1.val : ℝ) ∧ (v.1.val : ℝ) < 2 * r + 2 * q + 3) ∧
    ((0 : ℝ) < (v.2.val : ℝ) ∧ (v.2.val : ℝ) < 2 * r + 3)
  exact ⟨⟨by exact_mod_cast hx, by exact_mod_cast hx'⟩, by exact_mod_cast hy, by exact_mod_cast hy'⟩

theorem receiver_cylinder_toe_on_rim (r q : ℕ) (i : Fin q) :
    receiverComplexCoordinates (rectangularGridPoint (receiverCylinderToe r i)) ∈
      frontier (receiverCylinderOuter r q) := by
  apply top_subset_frontier_rect
  · change (0 : ℝ) ≤ ((r + 2 * i.val + 1 : ℕ) : ℝ) ∧
      ((r + 2 * i.val + 1 : ℕ) : ℝ) ≤ 2 * r + 2 * q + 3
    have h : r + 2 * i.val + 1 ≤ 2 * r + 2 * q + 3 := by have := i.isLt; omega
    exact ⟨by positivity, by exact_mod_cast h⟩
  · change ((2 * r + 3 : ℕ) : ℝ) = 2 * r + 3
    push_cast
    rfl
  · positivity

private theorem receiver_cylinder_toes_not_adjacent {r q : ℕ} (i j : Fin q) :
    ¬ (receiverCylinderGrid r q).Adj (receiverCylinderToe r i) (receiverCylinderToe r j) := by
  intro adj
  rcases boxProd_adj.1 adj with ⟨h, _⟩ | ⟨h, _⟩
  · rcases pathGraph_adj.1 h with hf | hb
    · change r + 2 * i.val + 1 + 1 = r + 2 * j.val + 1 at hf
      omega
    · change r + 2 * j.val + 1 + 1 = r + 2 * i.val + 1 at hb
      omega
  · exact (pathGraph _).irrefl h

private theorem receiver_cylinder_segment_in {B : Set ℂ} (convex : Convex ℝ B) {X : Set ℂ}
    (includeInterior : interior B ⊆ X) {a b : ℂ} (ha : a ∈ B) (hx : a ∈ X) (hb : b ∈ interior B) :
    segment ℝ a b ⊆ X := by
  rintro _ ⟨s, t, hs, ht, one, rfl⟩
  rcases eq_or_lt_of_le ht with eq | hpos
  · have hs' : s = 1 := by linarith
    simpa only [← eq, hs', one_smul, zero_smul, add_zero] using hx
  · exact includeInterior (convex.combo_self_interior_mem_interior ha hb hs hpos one)

/-- Draw all rings and rails of the reference cylinder, recording the
arcs and the coverage by their original walks. -/
theorem receiver_cylinder_plane_drawing_data (r q : ℕ) :
    ∃ (S : (receiverCylinderGrid r q).Subgraph) (d : PlaneEmbedding S.spanningCoe S.verts)
      (C : ∀ j : Fin r, S.spanningCoe.Walk
        (receiverCylinderLeft q j, receiverCylinderBottom j) (receiverCylinderLeft q j, receiverCylinderBottom j))
      (P : ∀ i : Fin q, S.spanningCoe.Walk (receiverCylinderToe r i) (receiverCylinderFinish r i)),
      IsClosedDisc (receiverCylinderOuter r q) ∧
      (∀ v, d.pt v = receiverComplexCoordinates (rectangularGridPoint v)) ∧
      d.U ⊆ interior (receiverCylinderOuter r q) ∪ range (fun i => d.pt (receiverCylinderToe r i)) ∧
      (∀ i, receiverCylinderToe r i ∈ S.verts ∧
        d.pt (receiverCylinderToe r i) ∈ discBd (receiverCylinderOuter r q)) ∧
      (∀ j, (C j).IsCycle ∧ walkVertices (C j) = receiverCylinderRingVertices q j) ∧
      (∀ i, (P i).IsPath) ∧ Pairwise (fun j k => Disjoint (walkVertices (C j)) (walkVertices (C k))) ∧
      Pairwise (fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      (∀ i j, walkVertices (P i) ∩ walkVertices (C j) =
        {(receiverCylinderColumn r i, receiverCylinderTop j)}) ∧
      (∀ u v, S.spanningCoe.Adj u v → d.line u v ⊆ segment ℝ (d.pt u) (d.pt v)) ∧
      (∀ i, walkVertices (P i) = {v | v.1 = receiverCylinderColumn r i ∧
        r + 2 ≤ v.2.val ∧ v.2.val ≤ 2 * r + 3}) ∧
      S.verts = (⋃ j, walkVertices (C j)) ∪ (⋃ i, walkVertices (P i)) ∧
      S.edgeSet = (⋃ j, {e | e ∈ (C j).edges}) ∪ (⋃ i, {e | e ∈ (P i).edges}) := by
  classical
  obtain ⟨C, P, hC, hP, apartC, apartP, contact⟩ := receiver_cylinder_grid_paths r q
  let S := (⨆ j, (C j).toSubgraph) ⊔ (⨆ i, (P i).toSubgraph)
  let A := receiverCylinderOuter r q
  let d := receiver_grid_plane S.spanningCoe S.spanningCoe_le S.verts
  have disc := isClosedDisc_rect (by positivity : (0 : ℝ) < 2 * r + 2 * q + 3)
    (by positivity : (0 : ℝ) < 2 * r + 3)
  let tips := range (fun i => d.pt (receiverCylinderToe r i))
  have toeV (i : Fin q) : receiverCylinderToe r i ∈ S.verts :=
    (SimpleGraph.Subgraph.verts_mono ((le_iSup (fun i => (P i).toSubgraph) i).trans le_sup_right))
      (P i).start_mem_verts_toSubgraph
  have toeBd (i : Fin q) : d.pt (receiverCylinderToe r i) ∈ discBd A :=
    disc.2.symm ▸ receiver_cylinder_toe_on_rim r q i
  have vertexPosition {v : ReceiverCylinderVertex r q} (hv : v ∈ S.verts) :
      d.pt v ∈ interior A ∨ ∃ i, v = receiverCylinderToe r i := by
    change v ∈ ((⨆ j, (C j).toSubgraph) ⊔ (⨆ i, (P i).toSubgraph)).verts at hv
    rw [SimpleGraph.Subgraph.verts_sup, SimpleGraph.Subgraph.verts_iSup,
      SimpleGraph.Subgraph.verts_iSup] at hv
    rcases hv with h | h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have hv : v ∈ receiverCylinderRingVertices q j := (hC j).2 ▸
        (show v ∈ walkVertices (C j) from (C j).mem_verts_toSubgraph.1 hj)
      have bounds : 0 < v.1.val ∧ v.1.val < 2 * r + 2 * q + 3 ∧
          0 < v.2.val ∧ v.2.val < 2 * r + 3 := by
        have hjr := j.isLt
        unfold receiverCylinderRingVertices at hv
        rcases hv with ⟨h | h, hl, hr⟩ | ⟨h | h, hl, hr⟩ <;>
          simp only [receiverCylinderLeft, receiverCylinderRight, receiverCylinderBottom,
            receiverCylinderTop, Fin.le_def, Fin.ext_iff] at h hl hr <;> omega
      exact Or.inl (receiver_cylinder_point_inside r q bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have hv : v ∈ {v | v.1 = receiverCylinderColumn r i ∧ r + 2 ≤ v.2.val ∧ v.2.val ≤ 2 * r + 3} :=
        (hP i).2 ▸ (show v ∈ walkVertices (P i) from (P i).mem_verts_toSubgraph.1 hi)
      by_cases top : v.2.val = 2 * r + 3
      · exact Or.inr ⟨i, Prod.ext hv.1 (Fin.ext top)⟩
      · left
        have h := i.isLt
        have hx := congrArg Fin.val hv.1
        change v.1.val = r + 2 * i.val + 1 at hx
        have hlo := hv.2.1
        have hhi := hv.2.2
        exact receiver_cylinder_point_inside r q (by omega) (by omega) (by omega) (by omega)
  have vertexAllowed {v : ReceiverCylinderVertex r q} (hv : v ∈ S.verts) :
      d.pt v ∈ A ∧ d.pt v ∈ interior A ∪ tips := by
    rcases vertexPosition hv with h | ⟨i, rfl⟩
    · exact ⟨interior_subset h, Or.inl h⟩
    · exact ⟨discBd_subset A (toeBd i), Or.inr (mem_range_self i)⟩
  have support : d.U ⊆ interior A ∪ tips := by
    rintro _ (⟨v, hv, rfl⟩ | hz)
    · exact (vertexAllowed hv).2
    · obtain ⟨u, hu, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨v, hv, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨e, he⟩ := mem_iUnion.1 hz
      have segment := receiver_grid_drawn_line_in_segment (S.spanningCoe_le e) he
      have conv := receiver_cylinder_outer_convex r q
      have hu' := vertexAllowed hu
      have hv' := vertexAllowed hv
      rcases vertexPosition hv with inV | ⟨j, rfl⟩
      · exact receiver_cylinder_segment_in conv subset_union_left hu'.1 hu'.2 inV segment
      · rcases vertexPosition hu with inU | ⟨i, rfl⟩
        · rw [segment_symm] at segment
          exact receiver_cylinder_segment_in conv subset_union_left hv'.1 hv'.2 inU segment
        · exact (receiver_cylinder_toes_not_adjacent i j (S.spanningCoe_le e)).elim
  have cIn (j : Fin r) (e : Sym2 (ReceiverCylinderVertex r q)) (he : e ∈ (C j).edges) :
      e ∈ S.spanningCoe.edgeSet := by
    rw [SimpleGraph.Subgraph.edgeSet_spanningCoe]
    exact SimpleGraph.Subgraph.edgeSet_mono ((le_iSup (fun j => (C j).toSubgraph) j).trans le_sup_left)
      ((C j).mem_edges_toSubgraph.2 he)
  have pIn (i : Fin q) (e : Sym2 (ReceiverCylinderVertex r q)) (he : e ∈ (P i).edges) :
      e ∈ S.spanningCoe.edgeSet := by
    rw [SimpleGraph.Subgraph.edgeSet_spanningCoe]
    exact SimpleGraph.Subgraph.edgeSet_mono ((le_iSup (fun i => (P i).toSubgraph) i).trans le_sup_right)
      ((P i).mem_edges_toSubgraph.2 he)
  refine ⟨S, d, fun j => (C j).transfer _ (cIn j), fun i => (P i).transfer _ (pIn i),
    disc.1, fun _ => rfl, support, fun i => ⟨toeV i, toeBd i⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(Walk.isCycle_transfer (cIn j)).2 (hC j).1,
      by simpa only [walkVertices, Walk.support_transfer] using (hC j).2⟩
  · intro i
    simpa only [Walk.isPath_def, Walk.support_transfer] using (hP i).1
  · simpa only [walkVertices, Walk.support_transfer] using apartC
  · simpa only [walkVertices, Walk.support_transfer] using apartP
  · simpa only [walkVertices, Walk.support_transfer] using contact
  · exact fun u v h => receiver_grid_drawn_line_in_segment (S.spanningCoe_le h)
  · intro i
    simpa only [walkVertices, Walk.support_transfer] using (hP i).2
  · rw [SimpleGraph.Subgraph.verts_sup, SimpleGraph.Subgraph.verts_iSup, SimpleGraph.Subgraph.verts_iSup]
    simp only [walkVertices, Walk.support_transfer, Walk.verts_toSubgraph]
  · rw [SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.Subgraph.edgeSet_iSup,
      SimpleGraph.Subgraph.edgeSet_iSup]
    simp only [Walk.edges_transfer, Walk.edgeSet_toSubgraph, Walk.edgeSet]

/-- Draw the chosen cylinder rings and rails in the reference disc. Its
only contacts with the outer boundary are the prescribed, spaced toes. -/
theorem receiver_cylinder_plane_drawing (r q : ℕ) :
    ∃ (S : (receiverCylinderGrid r q).Subgraph) (d : PlaneEmbedding S.spanningCoe S.verts)
      (C : ∀ j : Fin r, S.spanningCoe.Walk
        (receiverCylinderLeft q j, receiverCylinderBottom j) (receiverCylinderLeft q j, receiverCylinderBottom j))
      (P : ∀ i : Fin q, S.spanningCoe.Walk (receiverCylinderToe r i) (receiverCylinderFinish r i)),
      IsClosedDisc (receiverCylinderOuter r q) ∧
      (∀ v, d.pt v = receiverComplexCoordinates (rectangularGridPoint v)) ∧
      d.U ⊆ interior (receiverCylinderOuter r q) ∪ range (fun i => d.pt (receiverCylinderToe r i)) ∧
      (∀ i, receiverCylinderToe r i ∈ S.verts ∧
        d.pt (receiverCylinderToe r i) ∈ discBd (receiverCylinderOuter r q)) ∧
      (∀ j, (C j).IsCycle ∧ walkVertices (C j) = receiverCylinderRingVertices q j) ∧
      (∀ i, (P i).IsPath) ∧ Pairwise (fun j k => Disjoint (walkVertices (C j)) (walkVertices (C k))) ∧
      Pairwise (fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      ∀ i j, walkVertices (P i) ∩ walkVertices (C j) =
        {(receiverCylinderColumn r i, receiverCylinderTop j)} := by
  obtain ⟨S, d, C, P, closed, points, support, toes, rings, rails, apartC, apartP, meet, _, _, _, _⟩ :=
    receiver_cylinder_plane_drawing_data r q
  exact ⟨S, d, C, P, closed, points, support, toes, rings, rails, apartC, apartP, meet⟩

end Paper2.HighTangle
