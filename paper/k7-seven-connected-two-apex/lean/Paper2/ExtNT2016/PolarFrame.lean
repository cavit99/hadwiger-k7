module

public import Paper2.ExtNT2016.PolarFaces
public import Paper2.ExtNT2016.DrawnLadder
public import Paper2.ExtNT2016.Rigidity
import GraphMinor.GM16.PathDrawingOnLine
import GraphMinor.GM16.FiniteDrawingUnion
import GraphMinor.GM16.DrawingFamilyCompatibility
import GraphMinor.GM16.DrawingGraphPaths
import GraphMinor.GM16.GraphIsoUnion

@[expose] public section

namespace Paper2.ExtNT2016

open Set Graph Topology Metric GraphMinor GM09 Surface SimpleGraph OrdinaryPinwheel

private noncomputable def polarBranch (v : LadderVertex) : OnePoint EuclideanPlane :=
  ladderPolarBranch v.1 v.2

noncomputable def polarLine : LadderEdge → Set (OnePoint EuclideanPlane)
  | .rim s i => ladderPolarRimLine s i
  | .rung i => ladderPolarRungLine i

private theorem polarLine_ends (e : LadderEdge) :
    IsLineWithEnds (polarLine e) (polarBranch e.start) (polarBranch e.finish) := by
  cases e with
  | rim s i => exact ladderPolarRimLine_isLine s i
  | rung i => exact ladderPolarRungLine_isLine i

private theorem angle_mono : StrictMono ladderAngle := by
  intro i j h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

private theorem angle_Ico (i : Fin 104) : ladderAngle i.val ∈ Ico (0 : ℝ) 1 := by
  change (i.val : ℝ) / 104 ∈ Ico (0 : ℝ) 1
  refine ⟨by positivity, ?_⟩
  exact (div_lt_one (by norm_num)).2 (by exact_mod_cast i.isLt)

private theorem angle_zero : ladderAngle 0 = 0 := by simp [ladderAngle]

private theorem angle_one : ladderAngle 104 = 1 := by norm_num [ladderAngle]

private theorem rim_angle_bounds {i : Fin 104} {t : ℝ}
    (h : t ∈ Icc (ladderAngle i.val) (ladderAngle (i.val + 1))) : t ∈ Icc (0 : ℝ) 1 := by
  have htop := angle_mono.monotone (show i.val + 1 ≤ 104 from i.isLt)
  rw [angle_one] at htop
  exact ⟨(angle_Ico i).1.trans h.1, h.2.trans htop⟩

private theorem angles_of_periodic {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : ∃ m : ℤ, a = b + m) : a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  obtain ⟨m, hm⟩ := h
  have hl : (-1 : ℝ) ≤ m := by linarith [ha.1, hb.2]
  have hu : (m : ℝ) ≤ 1 := by linarith [ha.2, hb.1]
  have hl' : (-1 : ℤ) ≤ m := by exact_mod_cast hl
  have hu' : m ≤ 1 := by exact_mod_cast hu
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl
  · norm_num at hm
    exact Or.inr (Or.inl ⟨by linarith [ha.1, hb.2], by linarith [ha.1, hb.2]⟩)
  · norm_num at hm
    exact Or.inl hm
  · norm_num at hm
    exact Or.inr (Or.inr ⟨by linarith [ha.2, hb.1], by linarith [ha.2, hb.1]⟩)

private theorem angle_eq_of_branch_periodic {i j : Fin 104}
    (h : ∃ m : ℤ, ladderAngle i.val = ladderAngle j.val + m) : i = j := by
  have hi := angle_Ico i
  have hj := angle_Ico j
  rcases angles_of_periodic ⟨hi.1, hi.2.le⟩ ⟨hj.1, hj.2.le⟩ h with e | e | e
  · exact Fin.ext (angle_mono.injective e)
  · exact (hj.2.ne e.2).elim
  · exact (hi.2.ne e.1).elim

private theorem polarBranch_injective : Function.Injective polarBranch := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  change ladderPolar ⟨ladderAngle i.val, 1 + s.val⟩ =
    ladderPolar ⟨ladderAngle j.val, 1 + t.val⟩ at h
  obtain ⟨hr, hp⟩ := ladderPolar_coordinates
    (show (0 : ℝ) < 1 + s.val by positivity) (show (0 : ℝ) < 1 + t.val by positivity) h
  have hr' : (1 : ℝ) + s.val = 1 + t.val := hr
  have hs : s = t := Fin.ext (by exact_mod_cast add_left_cancel hr')
  exact Prod.ext hs (angle_eq_of_branch_periodic hp)

private theorem polar_at_next_rung (i : Fin 104) (r : ℝ) :
    ladderPolar ⟨ladderAngle (i.val + 1), r⟩ = ladderPolar ⟨ladderAngle (i + 1 : Fin 104).val, r⟩ := by
  change ladderPolar ⟨ladderAngle (i.val + 1), r⟩ =
    ladderPolar ⟨ladderAngle ((i.val + 1) % 104), r⟩
  by_cases hi : i.val + 1 < 104
  · rw [Nat.mod_eq_of_lt hi]
  · have hlast : i.val + 1 = 104 := by have := i.isLt; omega
    rw [hlast, Nat.mod_self, angle_one, angle_zero]
    have he : ee 1 = ee 0 := ee_eq_iff.mpr ⟨1, by norm_num⟩
    change sph (r • (ee 1 : ℂ)) = sph (r • (ee 0 : ℂ))
    rw [he]

private theorem polar_at_rim_finish (s : Fin 2) (i : Fin 104) :
    ladderPolar ⟨ladderAngle (i.val + 1), 1 + s.val⟩ = polarBranch (s, i + 1) :=
  polar_at_next_rung i _

private theorem branch_on_polarLine {e : LadderEdge} {v : LadderVertex} (h : polarBranch v ∈ polarLine e) :
    v = e.start ∨ v = e.finish := by
  obtain ⟨s, j⟩ := v
  cases e with
  | rim t i =>
    obtain ⟨a, ha, he⟩ := h
    have he' : ladderPolar ⟨a, 1 + t.val⟩ = ladderPolar ⟨ladderAngle j.val, 1 + s.val⟩ := he
    obtain ⟨hr, hp⟩ := ladderPolar_coordinates
      (show (0 : ℝ) < 1 + t.val by positivity) (show (0 : ℝ) < 1 + s.val by positivity) he'
    have hr' : (1 : ℝ) + t.val = 1 + s.val := hr
    have hs : t = s := Fin.ext (by exact_mod_cast add_left_cancel hr')
    subst t
    have hj := angle_Ico j
    rcases angles_of_periodic (rim_angle_bounds ha) ⟨hj.1, hj.2.le⟩ hp with e | e | e
    · have hlow := angle_mono.le_iff_le.mp (e ▸ ha.1)
      have hhigh := angle_mono.le_iff_le.mp (e ▸ ha.2)
      rcases (show j.val = i.val ∨ j.val = i.val + 1 by omega) with hji | hji
      · exact Or.inl (Prod.ext rfl (Fin.ext hji))
      · refine Or.inr (Prod.ext rfl (Fin.ext ?_))
        change j.val = (i.val + 1) % 104
        rw [Nat.mod_eq_of_lt (hji ▸ j.isLt)]
        exact hji
    · exact (hj.2.ne e.2).elim
    · have hjz : j.val = 0 := angle_mono.injective (e.2.trans angle_zero.symm)
      have htop : ladderAngle 104 ≤ ladderAngle (i.val + 1) := by
        rw [angle_one, ← e.1]
        exact ha.2
      have h := angle_mono.le_iff_le.mp htop
      have hi' : i.val + 1 = 104 := by have := i.isLt; omega
      refine Or.inr (Prod.ext rfl (Fin.ext ?_))
      change j.val = (i.val + 1) % 104
      rw [hi', Nat.mod_self, hjz]
  | rung i =>
    obtain ⟨r, hr, he⟩ := h
    have he' : ladderPolar ⟨ladderAngle i.val, r⟩ = ladderPolar ⟨ladderAngle j.val, 1 + s.val⟩ := he
    have hc := ladderPolar_coordinates (zero_lt_one.trans_le hr.1)
      (show (0 : ℝ) < 1 + s.val by positivity) he'
    have hij := angle_eq_of_branch_periodic hc.2
    subst j
    fin_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem rim_rim_meet {s t : Fin 2} {i j : Fin 104} (hne : LadderEdge.rim s i ≠ .rim t j) :
    ladderPolarRimLine s i ∩ ladderPolarRimLine t j ⊆ range polarBranch := by
  rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, he⟩⟩
  have he' : ladderPolar ⟨b, 1 + t.val⟩ = ladderPolar ⟨a, 1 + s.val⟩ := he
  obtain ⟨hr, hp⟩ := ladderPolar_coordinates
    (show (0 : ℝ) < 1 + t.val by positivity) (show (0 : ℝ) < 1 + s.val by positivity) he'
  have hr' : (1 : ℝ) + t.val = 1 + s.val := hr
  have hs : t = s := Fin.ext (by exact_mod_cast add_left_cancel hr')
  subst t
  have hij : i ≠ j := fun e => hne (congrArg (LadderEdge.rim s) e)
  rcases angles_of_periodic (rim_angle_bounds hb) (rim_angle_bounds ha) hp with e | e | e
  · have hj : a ∈ Icc (ladderAngle j.val) (ladderAngle (j.val + 1)) := e ▸ hb
    rcases lt_or_gt_of_ne (fun h : i.val = j.val => hij (Fin.ext h)) with h | h
    · have hu := (angle_mono.monotone (Nat.succ_le_of_lt h)).trans hj.1
      have ha' : a = ladderAngle (i.val + 1) := le_antisymm ha.2 hu
      exact ⟨(s, i + 1), by rw [ha']; exact (polar_at_rim_finish s i).symm⟩
    · have hl := hj.2.trans (angle_mono.monotone (Nat.succ_le_of_lt h))
      have ha' : a = ladderAngle i.val := le_antisymm hl ha.1
      exact ⟨(s, i), by rw [ha']; rfl⟩
  · refine ⟨(s, 0), ?_⟩
    change polarBranch (s, 0) = ladderPolar ⟨a, 1 + s.val⟩
    rw [← he', e.1]
    simp [polarBranch, ladderPolarBranch, angle_zero]
  · exact ⟨(s, 0), by rw [e.2]; simp [polarBranch, ladderPolarBranch, angle_zero]⟩

private theorem rim_rung_meet (s : Fin 2) (i j : Fin 104) :
    ladderPolarRimLine s i ∩ ladderPolarRungLine j ⊆ range polarBranch := by
  rintro _ ⟨⟨a, _, rfl⟩, ⟨r, hr, he⟩⟩
  have he' : ladderPolar ⟨ladderAngle j.val, r⟩ = ladderPolar ⟨a, 1 + s.val⟩ := he
  have hr' : r = 1 + s.val := (ladderPolar_coordinates (zero_lt_one.trans_le hr.1)
    (show (0 : ℝ) < 1 + s.val by positivity) he').1
  refine ⟨(s, j), ?_⟩
  change ladderPolar ⟨ladderAngle j.val, 1 + s.val⟩ = ladderPolar ⟨a, 1 + s.val⟩
  exact (congrArg (fun r => ladderPolar ⟨ladderAngle j.val, r⟩) hr'.symm).trans he'

private theorem polarLine_meet {e f : LadderEdge} (hne : e ≠ f) :
    polarLine e ∩ polarLine f ⊆ range polarBranch := by
  cases e with
  | rim s i =>
    cases f with
    | rim t j => exact rim_rim_meet hne
    | rung j => exact rim_rung_meet s i j
  | rung i =>
    cases f with
    | rim s j => exact fun _ h => rim_rung_meet s j i ⟨h.2, h.1⟩
    | rung j =>
      rintro _ ⟨⟨r, hr, rfl⟩, ⟨q, hq, he⟩⟩
      have he' : ladderPolar ⟨ladderAngle j.val, q⟩ = ladderPolar ⟨ladderAngle i.val, r⟩ := he
      have hc := ladderPolar_coordinates (zero_lt_one.trans_le hq.1) (zero_lt_one.trans_le hr.1) he'
      exact (hne (congrArg LadderEdge.rung (angle_eq_of_branch_periodic hc.2).symm)).elim

theorem polarLine_subset_frame (e : LadderEdge) : polarLine e ⊆ ladderPolarFrame := by
  cases e with
  | rim s i =>
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨⟨a, 1 + s.val⟩, Or.inl ⟨rim_angle_bounds ha, ?_⟩, rfl⟩
    change (1 : ℝ) + s.val = 1 ∨ (1 : ℝ) + s.val = 2
    fin_cases s <;> norm_num
  | rung i =>
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨⟨ladderAngle i.val, r⟩, Or.inr ⟨⟨i.val, by have := i.isLt; omega⟩, rfl, hr⟩, rfl⟩

private instance : Finite LadderEdge := by
  let f : LadderEdge → (Fin 2 × Fin 104) ⊕ Fin 104
    | .rim s i => .inl (s, i)
    | .rung i => .inr i
  apply Finite.of_injective f
  intro a b h
  cases a <;> cases b <;> simp [f] at h
  · exact congrArg₂ LadderEdge.rim h.1 h.2
  · exact congrArg LadderEdge.rung h

private def carrierWalk {V : Type} {G : SimpleGraph V} {u v : V} :
    G.Walk u v → GraphWalk (Graph.ofSimpleGraph G) u v
  | .nil => .nil (mem_univ _)
  | @SimpleGraph.Walk.cons _ _ u w _ h p =>
    .cons (e := s(u, w)) ⟨rfl, G.mem_edgeSet.mpr h⟩ (carrierWalk p)

private theorem carrierWalk_support {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (carrierWalk p).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
    change _ :: (carrierWalk p).support = _ :: p.support
    rw [ih]

private theorem carrierWalk_edges {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (carrierWalk p).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
    change _ :: (carrierWalk p).edges = _ :: p.edges
    rw [ih]
    rfl

private theorem endpoints_of_shared_segment {V : Type} {G : SimpleGraph V} (S : LadderSubdivision G)
    {e f : LadderEdge} (hne : e ≠ f) {x : V} (he : x ∈ segmentVerts S e) (hf : x ∈ segmentVerts S f) :
    x = S.vertex e.start ∨ x = S.vertex e.finish := by
  by_contra! h
  have hN := S.avoidsBranches e x he h.1 h.2
  exact S.privateInteriors hne x he h.1 h.2 hf
    (fun h => hN ⟨f.start, h.symm⟩) (fun h => hN ⟨f.finish, h.symm⟩)

/-- Draw the entire labelled subdivided ladder on the polar frame.
Every replacement path occupies exactly its prescribed polar line,
and every branch vertex occupies its specified point. -/
theorem exists_polar_ladder_drawing {V : Type} [Finite V] {G : SimpleGraph V}
    (S : LadderSubdivision G) :
    ∃ Γ : GraphDrawing (ladderFrameSociety S).G (OnePoint EuclideanPlane),
      Γ.drawing.U = ⋃ e, polarLine e ∧
      (∀ e (x : V((ladderFrameSociety S).G)), x.1 ∈ segmentVerts S e →
        (Γ.iso.vertexEquiv x).1 ∈ polarLine e) ∧
      (∀ v (x : V((ladderFrameSociety S).G)), x.1 = S.vertex v →
        (Γ.iso.vertexEquiv x).1 = ladderPolarBranch v.1 v.2) ∧
      ∀ e (a : E((ladderFrameSociety S).G)), a.1 ∈ (S.path e).edgeSet →
        closure (Γ.iso.edgeEquiv a).1 ⊆ polarLine e := by
  classical
  let H := (ladderFrameSociety S).G
  let P (e : LadderEdge) := walkSubgraph (carrierWalk (S.path e))
  have hPath (e : LadderEdge) :
      IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P e) (S.vertex e.start) (S.vertex e.finish) := by
    apply isGraphPathWithEnds_walkSubgraph
    change (carrierWalk (S.path e)).support.Nodup
    rw [carrierWalk_support]
    exact (S.isPath e).support_nodup
  have hPverts (e : LadderEdge) : V(P e) = segmentVerts S e := by
    change V(walkSubgraph (carrierWalk (S.path e))) = _
    rw [vertexSet_walkSubgraph, carrierWalk_support, segmentVerts]
  have hPedges (e : LadderEdge) : E(P e) = (S.path e).toSubgraph.edgeSet := by
    change E(walkSubgraph (carrierWalk (S.path e))) = _
    rw [edgeSet_walkSubgraph, carrierWalk_edges, Walk.edgeSet_toSubgraph, Walk.edgeSet]
  have hHV : V(H) = ⋃ e, V(P e) := by
    change V((ladderFrameSociety S).G) = _
    rw [ladderFrameSociety_verts, LadderSubdivision.carrier, Subgraph.verts_iSup]
    simp only [hPverts, Walk.verts_toSubgraph, segmentVerts]
  have hHE : E(H) = ⋃ e, E(P e) := by
    change E((ladderFrameSociety S).G) = _
    rw [ladderFrameSociety_edges, LadderSubdivision.carrier, Subgraph.edgeSet_iSup]
    simp only [hPedges]
  have hP (e : LadderEdge) : P e ≤ H :=
    (Compatible.of_le_le (hPath e).le (ladderFrameSociety_le S)).le_iff.mpr
      ⟨fun _ h => hHV.symm ▸ mem_iUnion_of_mem e h, fun _ h => hHE.symm ▸ mem_iUnion_of_mem e h⟩
  have hSource (e f : LadderEdge) (hne : e ≠ f) : V(P e) ∩ V(P f) ⊆ range S.vertex := by
    rintro x ⟨he, hf⟩
    rcases endpoints_of_shared_segment S hne (hPverts e ▸ he) (hPverts f ▸ hf) with h | h
    · exact ⟨e.start, h.symm⟩
    · exact ⟨e.finish, h.symm⟩
  have hDisjoint (e f : LadderEdge) (hne : e ≠ f) : Disjoint E(P e) E(P f) := by
    rw [hPedges, hPedges, Set.disjoint_left]
    intro a
    induction a using Sym2.ind with
    | h x y =>
      intro he hf
      have he' := (S.path e).toSubgraph.mem_edgeSet.mp he
      have hf' := (S.path f).toSubgraph.mem_edgeSet.mp hf
      exact hne (segment_eq_of_two_common S ((S.path e).toSubgraph.adj_sub he').ne
        ((S.path e).mem_verts_toSubgraph.mp ((S.path e).toSubgraph.edge_vert he'))
        ((S.path e).mem_verts_toSubgraph.mp ((S.path e).toSubgraph.edge_vert he'.symm))
        ((S.path f).mem_verts_toSubgraph.mp ((S.path f).toSubgraph.edge_vert hf'))
        ((S.path f).mem_verts_toSubgraph.mp ((S.path f).toSubgraph.edge_vert hf'.symm)))
  choose D hDU hLeft hRight using fun e : LadderEdge =>
    GM16.exists_path_drawing_on_line (hPath e) (S.vertex.injective.ne (LadderEdge.ends_ne e))
      (polarLine_ends e) (polarBranch_injective.ne (LadderEdge.ends_ne e))
  have hCentre (e : LadderEdge) (v : LadderVertex) (x : V(P e)) (hx : x.1 = S.vertex v) :
      ((D e).iso.vertexEquiv x).1 = polarBranch v := by
    have hx' : S.vertex v ∈ segmentVerts S e := hx ▸ (hPverts e ▸ x.2)
    by_cases hs : v = e.start
    · subst v
      exact hLeft e x hx
    · by_cases hf : v = e.finish
      · subst v
        exact hRight e x hx
      · exact (S.avoidsBranches e _ hx' (S.vertex.injective.ne hs) (S.vertex.injective.ne hf)
          (mem_range_self v)).elim
  have hPointSource (e : LadderEdge) (v : LadderVertex) (h : polarBranch v ∈ (D e).drawing.U) :
      S.vertex v ∈ V(P e) := by
    rw [hDU] at h
    rw [hPverts]
    rcases branch_on_polarLine h with rfl | rfl
    · exact (S.path e).start_mem_support
    · exact (S.path e).end_mem_support
  have hTarget (e f : LadderEdge) (hne : e ≠ f) :
      (D e).drawing.U ∩ (D f).drawing.U ⊆ range polarBranch := by
    rw [hDU, hDU]
    exact polarLine_meet hne
  have hBase (e : LadderEdge) : (D e).drawing.U ∩ range polarBranch ⊆ (D e).drawing.V := by
    rintro _ ⟨h, ⟨v, rfl⟩⟩
    let x : V(P e) := ⟨S.vertex v, hPointSource e v h⟩
    exact hCentre e v x rfl ▸ ((D e).iso.vertexEquiv x).2
  have hcover : range polarBranch ⊆ ⋃ e, (D e).drawing.V := by
    rintro _ ⟨⟨s, i⟩, rfl⟩
    let e := LadderEdge.rim s i
    have hx : S.vertex (s, i) ∈ V(P e) := (hPverts e).symm ▸ (S.path e).start_mem_support
    let x : V(P e) := ⟨S.vertex (s, i), hx⟩
    exact mem_iUnion_of_mem e (hCentre e (s, i) x rfl ▸ ((D e).iso.vertexEquiv x).2)
  obtain ⟨J, hJU, hJV, hJE⟩ := GM16.exists_drawing_of_finite_drawings
    (finite_univ : (univ : Set LadderEdge).Finite) (finite_range polarBranch) (fun e => (D e).drawing)
    (fun e _ => hBase e) (fun e _ f _ h => hTarget e f h)
  simp only [mem_univ, iUnion_true] at hJU hJV hJE
  have hJV' : J.V = ⋃ e, (D e).drawing.V := hJV.trans (union_eq_self_of_subset_left hcover)
  have hSub (e : LadderEdge) : (D e).drawing.IsSubdrawing J :=
    ⟨fun _ h => hJV'.symm ▸ mem_iUnion_of_mem e h, fun _ h => hJE.symm ▸ mem_iUnion_of_mem e h⟩
  have hQ (e : LadderEdge) : (D e).drawing.toGraph ≤ J.toGraph :=
    GM16.toGraph_le_of_isSubdrawing (hSub e)
  obtain ⟨hvF, hvB⟩ := GM16.drawing_family_vertex_maps_compatible P D S.vertex polarBranch
    hSource hTarget hPointSource hCentre
  have heF (i j : LadderEdge) (e : Sym2 V) (hi : e ∈ E(P i)) (hj : e ∈ E(P j)) :
      ((D i).iso.edgeEquiv ⟨e, hi⟩).1 = ((D j).iso.edgeEquiv ⟨e, hj⟩).1 := by
    by_cases hij : i = j
    · subst j
      rfl
    exact ((disjoint_left.mp (hDisjoint i j hij)) hi hj).elim
  have heB (i j : LadderEdge) (e : Set (OnePoint EuclideanPlane))
      (hi : e ∈ (D i).drawing.E) (hj : e ∈ (D j).drawing.E) :
      ((D i).iso.edgeEquiv.symm ⟨e, hi⟩).1 = ((D j).iso.edgeEquiv.symm ⟨e, hj⟩).1 := by
    by_cases hij : i = j
    · subst j
      rfl
    have h := GM16.drawing_family_edges_disjoint (fun e => (D e).drawing) (range polarBranch) hBase hTarget hij
    exact ((disjoint_left.mp h) hi hj).elim
  obtain ⟨φ, hφV, hφE⟩ := GM16.exists_iso_of_subgraph_unions P (fun e => (D e).drawing.toGraph)
    hP hQ (fun e => (D e).iso) hHV hHE hJV' hJE hvF hvB heF heB
  have hJU' : J.U = ⋃ e, polarLine e := by
    rw [hJU, show (⋃ e, (D e).drawing.U) = ⋃ e, polarLine e by simp only [hDU]]
    apply union_eq_self_of_subset_left
    exact hcover.trans (iUnion_mono fun e => hDU e ▸ (D e).drawing.V_subset_U)
  refine ⟨⟨J, φ⟩, hJU', ?_, ?_, ?_⟩
  · intro e x hx
    let y : V(P e) := ⟨x.1, (hPverts e).symm ▸ hx⟩
    change (φ.vertexEquiv ⟨y.1, (hP e).vertexSet_mono y.2⟩).1 ∈ polarLine e
    rw [hφV e y, ← hDU]
    exact (D e).drawing.V_subset_U ((D e).iso.vertexEquiv y).2
  · intro v x hx
    let e := LadderEdge.rim v.1 v.2
    have hv : x.1 ∈ V(P e) := hx.symm ▸ ((hPverts e).symm ▸ (S.path e).start_mem_support)
    let y : V(P e) := ⟨x.1, hv⟩
    exact (hφV e y).trans (hCentre e v y hx)
  · intro e a ha
    have haP : a.1 ∈ E(P e) := by
      rw [hPedges, Walk.edgeSet_toSubgraph]
      exact ha
    let b : E(P e) := ⟨a.1, haP⟩
    change closure (φ.edgeEquiv ⟨b.1, (hP e).edgeSet_mono b.2⟩).1 ⊆ _
    rw [hφE e b, ← hDU e]
    exact (D e).drawing.closure_subset_U ((D e).iso.edgeEquiv b).2

/-- The disc of a ladder face in the polar model. -/
noncomputable def polarFaceDisc : LadderFace → Set (OnePoint EuclideanPlane)
  | .rim s => if s = 0 then ladderPolarInnerCap else ladderPolarOuterCap
  | .cell i => ladderPolarCell i

theorem polarFaceDisc_closed (F : LadderFace) : IsClosedDisc (polarFaceDisc F) := by
  cases F with
  | rim s =>
    fin_cases s
    · exact ladderPolarInnerCap_closed.1
    · exact ladderPolarOuterCap_closed.1
  | cell i => exact (ladderPolarCell_closed i).1

private theorem polarLine_subset_disc {F : LadderFace} {e : LadderEdge} (huse : F.uses e) :
    polarLine e ⊆ polarFaceDisc F := by
  cases F with
  | rim s =>
    cases e with
    | rung i => exact huse.elim
    | rim t i =>
      change s = t at huse
      subst t
      rintro _ ⟨a, _, rfl⟩
      fin_cases s
      · change ladderPolar ⟨a, (1 : ℝ) + ((0 : Fin 2).val : ℝ)⟩ ∈ ladderPolarInnerCap
        have hr : (1 : ℝ) + ((0 : Fin 2).val : ℝ) = 1 := by norm_num
        rw [hr]
        exact ⟨(1 : ℝ) • (ee a : ℂ), by simp [mem_closedBall, dist_eq_norm], rfl⟩
      · change ladderPolar ⟨a, (1 : ℝ) + ((1 : Fin 2).val : ℝ)⟩ ∈ ladderPolarOuterCap
        have hr : (1 : ℝ) + ((1 : Fin 2).val : ℝ) = 2 := by norm_num
        rw [hr]
        let z : ℂ := (2 : ℝ) • (ee a : ℂ)
        have hz : ‖z‖ = 2 := by simp [z]
        have hne : z ≠ 0 := fun h => by simp [h] at hz
        refine ⟨z⁻¹, ?_, ?_⟩
        · rw [mem_closedBall, dist_eq_norm, sub_zero, norm_inv, hz]
          norm_num
        · change rsph z⁻¹ = sph z
          rw [rsph_of_ne (inv_ne_zero hne), inv_inv]
  | cell i =>
    cases e with
    | rim s j =>
      change i = j at huse
      subst j
      rintro _ ⟨a, ha, rfl⟩
      have hs : (1 : ℝ) + s.val ∈ Icc (1 : ℝ) 2 := by
        fin_cases s <;> norm_num
      exact ⟨⟨a, 1 + s.val⟩, ⟨ha, hs⟩, rfl⟩
    | rung j =>
      rintro _ ⟨r, hr, rfl⟩
      change j = i ∨ j = i + 1 at huse
      have hle := angle_mono.monotone (Nat.le_succ i.val)
      rcases huse with h | h
      · subst j
        exact ⟨⟨ladderAngle i.val, r⟩, ⟨⟨le_rfl, hle⟩, hr⟩, rfl⟩
      · subst j
        exact ⟨⟨ladderAngle (i.val + 1), r⟩, ⟨⟨hle, le_rfl⟩, hr⟩, polar_at_next_rung i r⟩

theorem polarFaceDisc_frame_meet (F : LadderFace) :
    ladderPolarFrame ∩ polarFaceDisc F ⊆ discBd (polarFaceDisc F) := by
  cases F with
  | rim s =>
    fin_cases s
    · exact ladderPolarFrame_inter_caps.1
    · exact ladderPolarFrame_inter_caps.2
  | cell i => exact ladderPolarFrame_inter_cell i

/-- A replacement segment used by a face lies on that face's boundary. -/
theorem polarLine_subset_face_boundary {F : LadderFace} {e : LadderEdge} (huse : F.uses e) :
    polarLine e ⊆ discBd (polarFaceDisc F) :=
  fun _ h => polarFaceDisc_frame_meet F ⟨polarLine_subset_frame e h, polarLine_subset_disc huse h⟩

/-- A polar carrier drawing with its boundary orders gives a face
drawing with all the topological separation properties required for gluing. -/
noncomputable def polarLadderFaceDrawing {V : Type} [Finite V] {G : SimpleGraph V}
    {S : LadderSubdivision G} (Γ : GraphDrawing (ladderFrameSociety S).G (OnePoint EuclideanPlane))
    (hU : Γ.drawing.U ⊆ ladderPolarFrame)
    (order : ∀ F : LadderFace, ∃ φ : Circle ≃ₜ discBd (polarFaceDisc F),
      AgreesWithOArcHomeo (faceFramePoint Γ) (F.order S) (discBd (polarFaceDisc F)) φ) :
    LadderFaceDrawing S (OnePoint EuclideanPlane) := by
  refine ⟨Γ, polarFaceDisc, polarFaceDisc_closed, order, ?_, ?_⟩
  · intro F z hz
    exact polarFaceDisc_frame_meet F ⟨hU hz.1, hz.2⟩
  · intro F J h
    have hrim (s : Fin 2) (i : Fin 104) :
        polarFaceDisc (.cell i) ∩ polarFaceDisc (.rim s) ⊆
          discBd (polarFaceDisc (.cell i)) ∩ discBd (polarFaceDisc (.rim s)) := by
      fin_cases s
      · exact (ladderPolarCell_inter_caps i).1
      · exact (ladderPolarCell_inter_caps i).2
    cases F with
    | rim s =>
      cases J with
      | rim t =>
        fin_cases s <;> fin_cases t
        · exact (h rfl).elim
        · exact fun _ hz => ((disjoint_left.mp ladderPolarCaps_disjoint) hz.1 hz.2).elim
        · exact fun _ hz => ((disjoint_left.mp ladderPolarCaps_disjoint) hz.2 hz.1).elim
        · exact (h rfl).elim
      | cell i =>
        intro z hz
        exact ⟨(hrim s i ⟨hz.2, hz.1⟩).2, (hrim s i ⟨hz.2, hz.1⟩).1⟩
    | cell i =>
      cases J with
      | rim s => exact hrim s i
      | cell j => exact ladderPolarCell_inter (fun e => h (congrArg LadderFace.cell e))

end Paper2.ExtNT2016
