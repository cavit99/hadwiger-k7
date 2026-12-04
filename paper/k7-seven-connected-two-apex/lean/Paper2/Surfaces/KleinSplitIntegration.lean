module

public import Paper2.Surfaces.KleinSplitRealisation
public import Paper2.Surfaces.KleinPolarBox
public import Paper2.Surfaces.KleinPolarFaces
public import Paper2.Surfaces.KleinColourBlocks
import GraphMinor.GM11.PaintingCells

/-! The two crossed angular gaps give the chart that realises a
conforming split and keeps the facial circuit labels. -/

public section

namespace Paper2.Surfaces.HegdeThomas.Split

open GraphMinor GM06 GM11 Surface Set SimpleGraph Topology Filter KleinSplitChart

/-- Realise a conforming split in any closed facial drawing. -/
theorem exists_facialDrawing {s : SurfaceKind} [T2Space s.Space]
    [CompactSpace s.Space] [ConnectedSpace s.Space] (hX : IsClosedSurface s.Space)
    {V : Type} [Finite V] {G : SimpleGraph V} {D : Disks G} {v : V}
    (S : Split G v) (hS : S.Conforming D) (F : FacialDrawing s G D) :
    Nonempty (FacialDrawing s S.graph (S.disks D)) := by
  classical
  let Γ := F.drawing.drawing
  let z := (F.drawing.vertex v).val
  obtain ⟨A,hVertex,hEdge⟩ := F.drawing.exists_arcLayout fun e => by
    obtain ⟨⟨u,w⟩,he⟩ := Sym2.mk_surjective e.val
    change s(u,w) = e.val at he
    have hw := e.property
    rw [← he] at hw
    exact ⟨u,w,(show G.Adj u w from hw).ne,he ▸ Sym2.mem_mk_left ..,he ▸ Sym2.mem_mk_right ..⟩
  have hTwo : 2 ≤ (G.neighborSet v).ncard := S.first_size.trans (ncard_le_ncard S.subset)
  obtain ⟨Φ,E,d,hΦ,hE,hEnd,hArc⟩ := F.exists_labelled_polar_chart hX v hTwo A hVertex hEdge
  let : Finite E := Finite.of_equiv (G.neighborSet v) d
  have hTwoE : 2 ≤ E.ncard := by
    change 2 ≤ Nat.card E
    rw [← Nat.card_congr d]
    exact hTwo
  obtain ⟨next,face,hNext,hInj,hGap,hNextSegment,hSector,hFaces⟩ :=
    F.exists_polar_face_gaps hX hΦ d hE
      (fun a => by simpa only [d.apply_symm_apply] using hEnd (d.symm a)) hTwoE
  let colour (a : E) : Bool := decide ((d.symm a).val ∈ S.first)
  obtain ⟨hCross, m, n, hmn, hMixed⟩ := S.two_crossed_polar_gaps hS
    (fun a => (d.symm a).val) hInj hSector hFaces
  have hChanges (i : E) : colour i ≠ colour (next i) ↔ i = m ∨ i = n := by
    rw [← hMixed i,hCross i]
    by_cases hi : (d.symm i).val ∈ S.first <;>
      by_cases hn : (d.symm (next i)).val ∈ S.first <;> simp [colour,hi,hn]
  have hGapDis : Pairwise fun a b : E => Disjoint (circleOpenArc a.val (next a).val)
      (circleOpenArc b.val (next b).val) := by
    intro a b hab
    rw [← hGap a,← hGap b]
    exact (F.disjoint_faces (fun h => hab (hInj h))).preimage _
  have hGapOff (a : E) : Disjoint (circleOpenArc a.val (next a).val) (range (Subtype.val : E → Circle)) := by
    rw [← hGap a, Subtype.range_coe]
    exact Set.disjoint_left.mpr fun w hw he => Set.disjoint_left.mp (F.off_support (face a))
      ((hE w).mpr he) hw
  have hGapCover : (range (Subtype.val : E → Circle))ᶜ ⊆
      ⋃ a : E, circleOpenArc a.val (next a).val := by
    rw [Subtype.range_coe]
    intro w hw
    have hFinite : E.Finite := Set.toFinite _
    obtain ⟨u,hu,_⟩ := exists_unique_nextSegment_of_mem_compl hFinite ⟨m.val,m.property⟩ hw
    let i : E := ⟨u,hu.1⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [← hNextSegment i]
    exact hu.2
  let dir : E ↪ Circle := ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨a,b,hab,hCut,hPos,hNeg,hPure⟩ :=
    exists_cut_colour_blocks dir next (fun i => (hNext i).symm) colour hmn hChanges hGapDis hGapOff hGapCover
  obtain ⟨Q,angle,hQ,hScale,hTop,hBottom,hRight,hLeft⟩ := exists_box_rim_matching_cuts hab
  obtain ⟨χ,hCentre,hRim,hRay⟩ := exists_box_coordinates_of_polar hX Φ hΦ.inj Q hQ hScale angle
  let P : PolarBox Φ Q angle := ⟨χ,hCentre,hRim,hRay⟩
  have hCutFaces : ∃ (top bottom : E),
      a ∈ circleOpenArc top.val (next top).val ∧ b ∈ circleOpenArc bottom.val (next bottom).val ∧
      S.Crosses (face top).val ∧ S.Crosses (face bottom).val ∧
      ∀ i, S.Crosses (face i).val → i = top ∨ i = bottom := by
    have hm := (hMixed m).mpr (Or.inl rfl)
    have hn := (hMixed n).mpr (Or.inr rfl)
    rcases hCut with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact ⟨m,n,ha,hb,hm,hn,fun i h => (hMixed i).mp h⟩
    · exact ⟨n,m,ha,hb,hn,hm,fun i h => ((hMixed i).mp h).symm⟩
  obtain ⟨top,bottom,ha,hb,hTopCross,hBottomCross,hAllCross⟩ := hCutFaces
  have hDisc (C : D) : IsOpenDisc (F.face C) := by
    rw [← F.disc_interior]
    exact isOpenDisc_interior hX (F.closed_disc C)
  have hRegion : Γ.R = range F.face :=
    regions_of_open_discs Γ F.face F.covers hDisc F.disjoint_faces
  have hNice (C : D) : IsGammaNice Γ (F.face C) := by
    have h : F.face C ∈ Γ.A := Or.inr (hRegion.symm ▸ mem_range_self C)
    exact ⟨{F.face C},singleton_subset_iff.mpr h,by simp⟩
  have hTopRim : polarRimMap Φ (angle (angle.symm a)) ∈ F.face (face top) := by
    rw [angle.apply_symm_apply]
    exact (hGap top).symm.subset ha
  have hBottomRim : polarRimMap Φ (angle (angle.symm b)) ∈ F.face (face bottom) := by
    rw [angle.apply_symm_apply]
    exact (hGap bottom).symm.subset hb
  have hTopStrip := P.eventually_strip_in_face hΦ hQ (F.isOpen (face top))
    (hNice (face top)) cutTop.2 (by norm_num [cutTop]) hTop hTopRim
  have hBottomStrip := P.eventually_strip_in_face hΦ hQ (F.isOpen (face bottom))
    (hNice (face bottom)) cutBottom.2 (by norm_num [cutBottom]) hBottom hBottomRim
  have hGraphOpen (e : G.edgeSet) {a : unitInterval} (ha : a = 0 ∨ a = 1) :
      ∀ᶠ t in 𝓝[≠] a, A.arc e t ∈ (F.drawing.edge e).val := by
    rw [← hEdge e]
    have ht : ∀ᶠ t in 𝓝[≠] a, t ∈ arcInterior := by
      rcases ha with rfl | rfl
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : unitInterval) < 1))]
          with t ht hlt
        have hpos : (0 : unitInterval) < t := unitInterval.pos_iff_ne_zero.mpr
          (fun h => ht (mem_singleton_iff.mpr h))
        exact ⟨hpos,hlt⟩
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0 : unitInterval) < 1))]
          with t ht hlt
        have hlt' : t < (1 : unitInterval) := lt_of_le_of_ne
          (show t ≤ (1 : unitInterval) from t.property.2)
          (fun h => ht (mem_singleton_iff.mpr h))
        exact ⟨hlt,hlt'⟩
    exact ht.mono fun t ht => ⟨t,ht,rfl⟩
  have hArcSide (e : G.edgeSet) (u : G.neighborSet v)
      (hEq : e = ⟨s(v,u.val),u.property⟩) {a : unitInterval} (ha : a = 0 ∨ a = 1)
      (hAt : A.arc e a = z) :
      ∀ᶠ t in 𝓝[≠] a, ∃ p : Box, A.arc e t = (χ p).val ∧
        if u.val ∈ S.first then p.2.val^2 < p.1.val else p.1.val < -p.2.val^2 := by
    let w := angle.symm (d u).val
    have hSide : if u.val ∈ S.first then 0 < (boxRim Q w).1.val else (boxRim Q w).1.val < 0 := by
      have hu : angle w = (d u).val := angle.apply_symm_apply _
      by_cases h : u.val ∈ S.first
      · rw [ite_eq_left h,← hRight w,hu]
        exact (hPos (d u)).mpr (by simp [colour,d.symm_apply_apply,h])
      · rw [ite_eq_right h,← hLeft w,hu]
        exact (hNeg (d u)).mpr (by simp [colour,d.symm_apply_apply,h])
    apply PolarBox.eventually_arc_side hΦ P hQ (A.continuous e) hAt w _ hSide
    refine (hGraphOpen e ha).mono fun t ht hp => ?_
    obtain ⟨r,hr,he⟩ := hArc u (A.arc e t) hp (hEq ▸ ht)
    refine ⟨r,hr,?_⟩
    rw [angle.apply_symm_apply,he]
  have heq (e : G.edgeSet) : e.val = s(A.first e,A.last e) :=
    Sym2.ext fun x => (A.incident x e).trans Sym2.mem_iff.symm
  apply S.exists_facialDrawing_of_chart_sectors hX hS F A hVertex hEdge
    (isCompact_range Φ.continuous).isClosed χ hRim ((hCentre.trans hΦ.centre).trans (hVertex v).symm)
  · intro e hv
    have he : e.val = s(v,A.last e) := hv ▸ heq e
    let u : G.neighborSet v := ⟨A.last e,show s(v,A.last e) ∈ G.edgeSet from he ▸ e.property⟩
    exact hArcSide e u (Subtype.ext he) (Or.inl rfl) (by rw [A.at_first,hv,hVertex])
  · intro e hv
    have he : e.val = s(v,A.first e) := (hv ▸ heq e).trans (Sym2.eq_swap ..)
    let u : G.neighborSet v := ⟨A.first e,show s(v,A.first e) ∈ G.edgeSet from he ▸ e.property⟩
    exact hArcSide e u (Subtype.ext he) (Or.inr rfl) (by rw [A.at_last,hv,hVertex])
  · intro C hC
    have hv : v ∈ C.val.verts := by
      obtain ⟨_,_,_,_,h,_⟩ := hC
      exact C.val.edge_vert h
    obtain ⟨i,rfl⟩ := hFaces C hv
    rcases hAllCross i hC with rfl | rfl
    · exact ⟨1,by norm_num,by simpa only [cutTop] using hTopStrip⟩
    · exact ⟨-1,by norm_num,by simpa only [cutBottom] using hBottomStrip⟩
  · intro C hC
    have hTopC := F.disjoint_faces (show face top ≠ C from fun h => hC (h ▸ hTopCross))
    have hBottomC := F.disjoint_faces (show face bottom ≠ C from fun h => hC (h ▸ hBottomCross))
    apply eventually_nonzero_of_sides
    · filter_upwards [hTopStrip] with t ht p hy hx
      exact Set.disjoint_left.mp hTopC (ht p (by simpa [cutTop] using hy) hx)
    · filter_upwards [hBottomStrip] with t ht p hy hx
      exact Set.disjoint_left.mp hBottomC
        (ht p (by simpa [cutBottom] using hy) (by simpa only [neg_sq] using hx))
  · intro C p hC hp
    have hp' : p ≠ point := fun h => by
      rw [h,hCentre,hΦ.centre] at hp
      exact Set.disjoint_left.mp (F.off_support C)
        (Γ.V_subset_U (F.drawing.vertex v).property) hp
    obtain ⟨t,w,ht,heq,hX,_⟩ := P.exists_ray_of_point hp'
    have hw : polarRimMap Φ (angle w) ∈ F.face C :=
      (polarDiscPoint_mem_nice_iff hΦ (hNice C) (angle w) ht).mp (heq ▸ hp)
    have hNot : angle w ∈ (range (Subtype.val : E → Circle))ᶜ := by
      rw [Subtype.range_coe]
      exact fun h => Set.disjoint_left.mp (F.off_support C) ((hE _).mpr h) hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hGapCover hNot)
    have hFaceEq : face i = C := by
      by_contra hne
      exact Set.disjoint_left.mp (F.disjoint_faces hne) ((hGap i).symm.subset hi) hw
    have hPure' : colour i = colour (next i) := by
      by_contra h
      have hi' := (hChanges i).mp h
      exact hC (hFaceEq ▸ (hMixed i).mpr hi')
    let u := (d.symm i).val
    refine ⟨u,hFaceEq ▸ (hSector i u).mpr (Or.inl rfl),?_⟩
    have hInside := hPure i hPure' hi
    by_cases hu : u ∈ S.first
    · rw [ite_eq_left hu,hX]
      apply mul_pos (unitInterval.coe_pos.mpr ht)
      exact (hRight _).mp (by simpa [colour,u,hu] using hInside)
    · rw [ite_eq_right hu,hX]
      apply mul_neg_of_pos_of_neg (unitInterval.coe_pos.mpr ht)
      exact (hLeft _).mp (by simpa [colour,u,hu] using hInside)

end Paper2.Surfaces.HegdeThomas.Split

namespace Paper2.Surfaces

/-- The fixed Klein-bottle triangulation supplies Theorem 3.2. -/
theorem klein_triangulation_exclusion (ext : SurfaceExternalInputs) :
    KleinTriangulationExclusion := by
  apply KleinSquareMesh.fixed_klein_exclusion_of_conforming_split ext
  intro V _ G D v S hS F
  let : T2Space SurfaceKind.klein.Space := klein_isClosedSurface.2.1
  let : CompactSpace SurfaceKind.klein.Space := klein_isClosedSurface.1
  let : ConnectedSpace SurfaceKind.klein.Space :=
    inferInstanceAs (ConnectedSpace (Quotient (Relation.EqvGen.setoid kleinSide)))
  exact S.exists_facialDrawing klein_isClosedSurface hS F

end Paper2.Surfaces
