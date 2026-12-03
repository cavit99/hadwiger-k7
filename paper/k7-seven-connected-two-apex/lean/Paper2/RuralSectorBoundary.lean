module

public import Paper2.RuralDrawnSectors

/-! The closed cut sides give the graph-theoretic sector entry rules. -/

public section

namespace Paper2.RuralStrip.OrderedRimPair

open Set SimpleGraph GraphMinor DrawnPath

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable {P : MarkedRimPair D} {R : OrderedRimPair P} {hom : D.Homogeneous}
variable {E : HP25.PlaneEmbedding G (range P.apices)ᶜ}

namespace DrawnSectors

variable (T : DrawnSectors R hom E)

@[expose] def walls (k : Fin 7) : Set V := ⋃ s, walkVertices (R.sideRung hom k s)

@[expose] def curve (k : Fin 7) : Set ℂ := Surface.side (T.near k) (T.cross k)

theorem jordanParts (k : Fin 7) : Surface.IsJordanParts (T.curve k) :=
  let ⟨f⟩ := (T.cut k).oArc_side
  Surface.isJordanParts f

@[expose] def openSector (k : Fin 7) : Set ℂ := Surface.inner (T.curve k)

@[expose] def selected (k : Fin 7) : Set V :=
  {x | x ∈ (range P.apices)ᶜ ∧ E.pt x ∈ Surface.closedInner (T.curve k) ∧
    x ∉ walkVertices (R.rim 0) ∧ x ∉ walls (R := R) (hom := hom) k}

theorem sideRung_nontrivial (k : Fin 7) (s : Fin 2) : 0 < (R.sideRung hom k s).length := by
  apply Walk.not_nil_iff_lt_length.mp
  intro h
  have h₀ : R.sideVertex k 0 s ∈ walkVertices (R.rim 0) := (R.rim 0).getVert_mem_support _
  have h₁ : R.sideVertex k 1 s ∈ walkVertices (R.rim 1) := (R.rim 1).getVert_mem_support _
  exact Set.disjoint_left.mp R.disjoint h₀ (h.eq.symm ▸ h₁)

theorem sideRung_retained (k : Fin 7) (s : Fin 2) :
    walkVertices (R.sideRung hom k s) ⊆ (range P.apices)ᶜ := by
  intro x hx hA
  rw [R.sideRung_support] at hx
  exact Set.disjoint_left.mp ((P.rung (sideIndex k s)).avoids_stationary P.moving (empty_subset _))
    hx (P.apices_stationary hA)

theorem walls_on_curve (k : Fin 7) {x : V} (hx : x ∈ walls (R := R) (hom := hom) k) : E.pt x ∈ T.curve k := by
  obtain ⟨s, hs⟩ := mem_iUnion.mp hx
  have ink := pt_mem_lines E (R.sideRung hom k s) (sideRung_nontrivial (R := R) (hom := hom) k s) (sideRung_retained (R := R) (hom := hom) k s) hs
  apply Or.inr
  rw [T.cross_image, divider, lines_append, lines_append, lines_reverse]
  have hcase : s = 0 ∨ s = 1 := (by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) s
  rcases hcase with rfl | rfl
  · exact Or.inl (Or.inl ink)
  · exact Or.inr ink

theorem selected_of_open (k : Fin 7) {x : V} (hx : x ∈ (range P.apices)ᶜ)
    (hU : E.pt x ∈ T.openSector k) : x ∈ T.selected k := by
  refine ⟨hx, Or.inl hU, ?_, ?_⟩
  · intro hc
    have hlen := Walk.not_nil_iff_lt_length.mp (R.isCycle 0).not_nil
    have ink := pt_mem_lines E (R.rim 0) hlen (fun _ h => Set.disjoint_left.mp (R.avoids_apices 0) h) hc
    have h := ((T.cut k).closedInner_facts T.jordan).2.2.2.2.1 ⟨Or.inl hU, ink⟩
    exact (T.jordanParts k).inner_subset_compl hU (Or.inl h)
  · intro h
    exact (T.jordanParts k).inner_subset_compl hU (T.walls_on_curve k h)

theorem frontier_supported (k : Fin 7) :
    frontier (T.openSector k) ⊆ boundaryDrawing E (walkVertices (R.rim 0) ∪
      walkVertices (R.rim 1) ∪ walls (R := R) (hom := hom) k) := by
  change frontier (Surface.inner (T.curve k)) ⊆ _
  rw [(T.jordanParts k).frontier_inner]
  rintro z (ha | he)
  · have h := T.near_image k ▸ ha
    refine lines_subset_boundaryDrawing E (R.sideArc hom k 0) ?_ ?_ h
    · exact (R.sideArc_le hom k 0).trans (fun _ h => Set.disjoint_left.mp (R.avoids_apices 0) h)
    · exact (R.sideArc_le hom k 0).trans (subset_union_left.trans subset_union_left)
  · have h := T.cross_image k ▸ he
    refine lines_subset_boundaryDrawing E (R.divider hom k) (R.divider_retained hom k) ?_ h
    intro x hx
    change x ∈ (((R.sideRung hom k 0).append (R.sideArc hom k 1)).append
      (R.sideRung hom k 1).reverse).support at hx
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    rcases hx with (h | h) | h
    · exact Or.inr (mem_iUnion.mpr ⟨0, h⟩)
    · exact Or.inl (Or.inr (R.sideArc_le hom k 1 h))
    · exact Or.inr (mem_iUnion.mpr ⟨1, h⟩)

theorem selected_inner_or_open (k : Fin 7) {x : V} (hx : x ∈ T.selected k) :
    x ∈ walkVertices (R.rim 1) ∨ E.pt x ∈ T.openSector k := by
  rcases hx.2.1 with h | h
  · exact Or.inr h
  have front : E.pt x ∈ frontier (T.openSector k) :=
    ((T.jordanParts k).frontier_inner).symm ▸ h
  rcases T.frontier_supported k front with p | ⟨u, hu, v, hv, adj, hvx⟩
  · obtain ⟨v, hv, eq⟩ := p
    have e := E.injOn hv.2 hx.1 eq
    have him := e ▸ hv.1
    exact Or.inl ((him.resolve_right hx.2.2.2).resolve_left hx.2.2.1)
  · have hu' : E.pt x ∈ E.line u v := hvx
    have hpt := E.avoid u hu.2 v hv.2 adj x hx.1 hu'
    have hm := hpt.elim (fun h => h.symm ▸ hu.1) (fun h => h.symm ▸ hv.1)
    exact Or.inl ((hm.resolve_right hx.2.2.2).resolve_left hx.2.2.1)

/-- The entry rule for the drawn sector, with its side rungs excluded. -/
noncomputable def toSectorBoundary (k : Fin 7) :
    SectorBoundary G (walkVertices (R.rim 0) ∪ range P.apices) (walkVertices (R.rim 1)) := by
  refine {
    interior := T.selected k
    outerEnd := fun s => R.sideVertex k 0 s
    innerEnd := fun s => R.sideVertex k 1 s
    side := R.sideRung hom k
    side_path := R.sideRung_path hom k
    outer_end := fun _ => Or.inl ((R.rim 0).getVert_mem_support _)
    inner_end := fun _ => (R.rim 1).getVert_mem_support _
    side_avoids_forbidden := ?_
    side_avoids_interior := ?_
    entry := ?_ }
  · intro s x hx h
    rcases h with h | h
    · exact (R.rung_contact _ 0 _ (R.sideRung_support hom k s ▸ hx) h).trans
        (R.sideVertex_eq hom k 0 s).symm
    · exact ((sideRung_retained (R := R) (hom := hom) k s hx) h).elim
  · exact fun s => Set.disjoint_left.mpr (fun x hx hy => hy.2.2.2 (mem_iUnion.mpr ⟨s, hx⟩))
  · intro x y hadj hxF hxD hyD hxNot hyIn
    have hx : x ∈ (range P.apices)ᶜ := fun h => hxF (Or.inr h)
    have hy : y ∈ (range P.apices)ᶜ := hyIn.1
    have hOut : E.pt x ∉ T.openSector k := fun h => hxNot (T.selected_of_open k hx h)
    have hIn : E.pt y ∈ T.openSector k := (T.selected_inner_or_open k hyIn).resolve_left hyD
    have h := edge_enters_through_boundary E (T.jordanParts k).isOpen_inner
      (T.frontier_supported k) hx hy hadj hOut hIn
    rcases h with (h | h) | h
    · exact (hxF (Or.inl h)).elim
    · exact (hxD h).elim
    · exact mem_iUnion.mp h

theorem selected_pairwise : Pairwise fun i j => Disjoint (T.selected i) (T.selected j) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ h₀ h₁ => Set.disjoint_left.mp (T.disjoint hij) h₀.2.1 h₁.2.1

private theorem flank_between (k : Fin 7) (t : Fin 2) :
    sideIndex k 0 < flankIndex k t ∧ flankIndex k t < sideIndex k 1 := by
  have h : t = 0 ∨ t = 1 := (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) t
  rcases h with rfl | rfl
  · exact ⟨sectorIndex_order k (show (0 : Fin 22) < 1 by decide),
      sectorIndex_order k (show (1 : Fin 22) < 21 by decide)⟩
  · exact ⟨sectorIndex_order k (show (0 : Fin 22) < 5 by decide),
      sectorIndex_order k (show (5 : Fin 22) < 21 by decide)⟩

private theorem flank_disjoint_side (k : Fin 7) (i j : Fin 2) :
    Disjoint (walkVertices (P.rung (flankIndex k i)).walk) (walkVertices (R.sideRung hom k j)) := by
  rw [R.sideRung_support]
  have h : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
  apply P.rungs_disjoint hom
  rcases h with rfl | rfl
  · exact (flank_between k i).1.ne.symm
  · exact (flank_between k i).2.ne

private theorem flank_foot_in_arc (k : Fin 7) (i s : Fin 2) :
    (P.rung (flankIndex k i)).foot s ∈ walkVertices (R.sideArc hom k s) := by
  rw [← R.getVert_foot hom s (flankIndex k i)]
  exact walkInterval_vertex (R.rim s) (sidePos_order hom k s).le
    (foot_order hom s (flank_between k i).1).le (foot_order hom s (flank_between k i).2).le

theorem inner_gap_selected (k : Fin 7) :
    walkVertices (R.sector hom k).innerGap ⊆ T.selected k := by
  intro x hx
  obtain ⟨i, h₀, h₁, rfl⟩ := R.sector_innerGap_support hom k x hx
  have left : sidePos (P := P) k 1 0 < i :=
    (foot_order hom 1 (flank_between k 0).1).trans_le h₀
  have right : i < sidePos (P := P) k 1 1 :=
    h₁.trans_lt (foot_order hom 1 (flank_between k 1).2)
  let y := (R.rim 1).getVert i
  have hY : y ∈ walkVertices (R.rim 1) := (R.rim 1).getVert_mem_support _
  have hArc : y ∈ walkVertices (R.sideArc hom k 1) :=
    walkInterval_vertex (R.rim 1) (sidePos_order hom k 1).le left.le right.le
  have on_arc := pt_mem_lines E (R.sideArc hom k 1) (Nat.zero_lt_one.trans (R.sideArc_long hom k 1))
    (fun _ h => Set.disjoint_left.mp (R.avoids_apices 1) (R.sideArc_le hom k 1 h)) hArc
  have on_divider : E.pt y ∈ lines E (R.divider hom k) (R.divider hom k).length := by
    rw [divider, lines_append, lines_append]
    exact Or.inl (Or.inr on_arc)
  refine ⟨Set.disjoint_left.mp (R.avoids_apices 1) hY,
    Or.inr (Or.inr (T.cross_image k ▸ on_divider)), fun h => Set.disjoint_left.mp R.disjoint h hY, ?_⟩
  intro h
  obtain ⟨s, hs⟩ := mem_iUnion.mp h
  have hContact := R.rung_contact (sideIndex k s) 1 y (R.sideRung_support hom k s ▸ hs) hY
  have eq : (R.rim 1).getVert i = (R.rim 1).getVert (sidePos (P := P) k 1 s) :=
    hContact.trans (R.getVert_foot hom 1 (sideIndex k s)).symm
  have e : i = sidePos (P := P) k 1 s :=
    (R.isCycle 1).getVert_injOn'
      (show i ≤ (R.rim 1).length - 1 by have := R.sidePos_lt hom k 1 1; omega)
      (show sidePos (P := P) k 1 s ≤ (R.rim 1).length - 1 by have := R.sidePos_lt hom k 1 s; omega) eq
  have cases : s = 0 ∨ s = 1 := (by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) s
  rcases cases with rfl | rfl
  · exact left.ne e.symm
  · exact right.ne e

theorem flank_in_closed_sector (inside : E.U ⊆ Surface.closedInner (R.facialCurve E))
    (k : Fin 7) (i : Fin 2) :
    E.pt '' (walkVertices (P.rung (flankIndex k i)).walk) ⊆ Surface.closedInner (T.curve k) := by
  let M := P.rung (flankIndex k i)
  have hX : walkVertices M.walk ⊆ (range P.apices)ᶜ :=
    fun _ h hA => Set.disjoint_left.mp (M.avoids_stationary P.moving (empty_subset _))
      h (P.apices_stationary hA)
  have len : 0 < M.walk.length := by
    apply Walk.not_nil_iff_lt_length.mp
    intro hn
    have hL := R.sideArc_le hom k 0 (flank_foot_in_arc (R := R) (hom := hom) k i 0)
    have hR := R.sideArc_le hom k 1 (flank_foot_in_arc (R := R) (hom := hom) k i 1)
    exact Set.disjoint_left.mp R.disjoint hL (hn.eq.symm ▸ hR)
  have start := pt_mem_lines E (R.sideArc hom k 0) (Nat.zero_lt_one.trans (R.sideArc_long hom k 0))
    (fun _ h => Set.disjoint_left.mp (R.avoids_apices 0) (R.sideArc_le hom k 0 h))
    (flank_foot_in_arc (R := R) (hom := hom) k i 0)
  have stop := pt_mem_lines E (R.sideArc hom k 1) (Nat.zero_lt_one.trans (R.sideArc_long hom k 1))
    (fun _ h => Set.disjoint_left.mp (R.avoids_apices 1) (R.sideArc_le hom k 1 h))
    (flank_foot_in_arc (R := R) (hom := hom) k i 1)
  have hcontact : walkVertices M.walk ∩ walkVertices (R.divider hom k) ⊆ {M.foot 1} := by
    rintro w ⟨hw, hv⟩
    change w ∈ (((R.sideRung hom k 0).append (R.sideArc hom k 1)).append
      (R.sideRung hom k 1).reverse).support at hv
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
    rcases hv with (h | h) | h
    · exact (Set.disjoint_left.mp (flank_disjoint_side (R := R) (hom := hom) k i 0) hw h).elim
    · exact R.rung_contact _ 1 w hw (R.sideArc_le hom k 1 h)
    · exact (Set.disjoint_left.mp (flank_disjoint_side (R := R) (hom := hom) k i 1) hw h).elim
  obtain ⟨f, hf, f0, f1, fImage⟩ := exists_arcMap_of_walk (E := E) M.walk M.path hX len
  have arcIn : range f ⊆ Surface.closedInner (R.facialCurve E) :=
    fImage.symm ▸ (lines_subset_drawing E M.walk hX).trans inside
  have arc_start : f 0 ∈ range (T.near k) := by
    rw [f0, T.near_image]
    exact start
  have arc_finish : f 1 ∈ range (T.cross k) := by
    rw [f1, T.cross_image, divider, lines_append, lines_append]
    exact Or.inl (Or.inr stop)
  have meet : range f ∩ range (T.cross k) ⊆ {f 1} := by
    rw [fImage, T.cross_image, f1]
    exact lines_inter_single_vertex E M.walk (R.divider hom k) hX (R.divider_retained hom k) hcontact
  have target := arc_subset_cut_side (T.cut k) T.jordan hf arcIn arc_start meet arc_finish
  rintro _ ⟨x, hx, rfl⟩
  exact target (fImage ▸ pt_mem_lines E M.walk len hX hx)

theorem detour_selected (inside : E.U ⊆ Surface.closedInner (R.facialCurve E))
    (k : Fin 7) :
    walkVertices (R.sector hom k).detour ⊆ walkVertices (R.rim 0) ∪ T.selected k := by
  have flank (i : Fin 2) : walkVertices (P.rung (flankIndex k i)).walk ⊆
      walkVertices (R.rim 0) ∪ T.selected k := by
    intro x hx
    by_cases hR : x ∈ walkVertices (R.rim 0)
    · exact Or.inl hR
    · refine Or.inr ⟨fun hA => Set.disjoint_left.mp
          ((P.rung (flankIndex k i)).avoids_stationary P.moving (empty_subset _))
          hx (P.apices_stationary hA),
        T.flank_in_closed_sector inside k i ⟨x, hx, rfl⟩, hR, ?_⟩
      intro hm
      obtain ⟨s, hs⟩ := mem_iUnion.mp hm
      exact Set.disjoint_left.mp (flank_disjoint_side (R := R) (hom := hom) k i s) hx hs
  rw [R.sector_detour_support hom k]
  exact union_subset (union_subset (flank 0) ((T.inner_gap_selected k).trans subset_union_right)) (flank 1)

include T in
/-- The actual 154 marked blocks give a K₇ minor once the facial disc and
the three off-face neighbours are present. -/
theorem hasK7Minor_of_facial_disc [Finite V]
    (inside : E.U ⊆ Surface.closedInner (R.facialCurve E))
    (conn : (G.induce (walkVertices (R.rim 0) ∪ range P.apices)ᶜ).Connected)
    (offFace : ∀ i, ∃ x ∉ walkVertices (R.rim 0) ∪ range P.apices, G.Adj (P.apices i) x) :
    HasK7Minor G :=
  hasK7Minor_of_annular_sectors P.apices (R.sector hom) T.toSectorBoundary
    (R.sector_apex hom) (R.sector_outer hom) (R.sector_inner hom) T.selected_pairwise
    (T.detour_selected inside) T.inner_gap_selected (R.sectorMarks hom) conn offFace

end DrawnSectors

/-- The drawn annulus closure for a planar facial disc containing the
extreme rail, with every stationary apex having an off-face neighbour. -/
theorem hasK7Minor_of_facial_disc [Finite V] (hom : D.Homogeneous)
    (inside : E.U ⊆ Surface.closedInner (R.facialCurve E))
    (conn : (G.induce (walkVertices (R.rim 0) ∪ range P.apices)ᶜ).Connected)
    (offFace : ∀ i, ∃ x ∉ walkVertices (R.rim 0) ∪ range P.apices, G.Adj (P.apices i) x) :
    HasK7Minor G := by
  obtain ⟨T⟩ := R.exists_drawn_sectors hom E inside
  exact T.hasK7Minor_of_facial_disc inside conn offFace

end Paper2.RuralStrip.OrderedRimPair
