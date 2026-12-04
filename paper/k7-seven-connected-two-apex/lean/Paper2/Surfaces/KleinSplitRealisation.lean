module

public import Paper2.Surfaces.KleinSplitCircuits
public import Paper2.Surfaces.KleinSplitDrawing
public import Paper2.Surfaces.KleinSplitFaceLift
public import Paper2.Surfaces.KleinSplitSectorLimits

/-! Realise a conforming split from its two separating directions in
a local chart, keeping the labelled facial discs. -/

public section

namespace Paper2.Surfaces.HegdeThomas.Split

open scoped Classical

open GraphMinor Surface Set Topology SimpleGraph Filter
open Paper2.Surfaces.KleinSplitChart

private theorem split_parameter_of_not_middle (p : Box) (hp : p ∈ splitEdge)
    (h : ¬ |p.1.val| < 1 / 2) : p = segmentPoint 0 ∨ p = segmentPoint 1 := by
  have hx : |p.1.val| = 1 / 2 := le_antisymm (abs_le.mpr hp.2) (le_of_not_gt h)
  rcases le_or_gt 0 p.1.val with hs | hs
  · rw [abs_of_nonneg hs] at hx
    exact Or.inl (Prod.ext (Subtype.ext (by simpa [segmentPoint] using hx)) (Subtype.ext hp.1))
  · rw [abs_of_neg hs] at hx
    exact Or.inr (Prod.ext (Subtype.ext (by
      change p.1.val = 1 / 2 - (1 : ℝ)
      linarith)) (Subtype.ext hp.1))

private theorem chart_half_access_of_closure {X : Type} [TopologicalSpace X]
    {P R : Set X} (χ : Box ≃ₜ P) (f : X → X)
    (hInside : ∀ p : Box, f (χ p).val = (χ (collapse p)).val)
    {p : Box} (hp : (χ p).val ∈ interior P) (hc : (χ p).val ∈ closure (f ⁻¹' R))
    (sign : Bool) (hsign : if sign then 0 < p.1.val else p.1.val < 0) :
    ∃ q : Box, (χ q).val ∈ R ∧ if sign then 0 ≤ q.1.val else q.1.val ≤ 0 := by
  let W : Set Box := {q | if sign then 0 < q.1.val else q.1.val < 0}
  have hVal : Continuous (fun q : Box => q.1.val) := continuous_subtype_val.comp continuous_fst
  have hW : IsOpen W := by
    cases sign
    · exact isOpen_lt hVal continuous_const
    · exact isOpen_lt continuous_const hVal
  let j : Box → X := Subtype.val ∘ χ
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp χ.isEmbedding
  obtain ⟨U,hU,hUW⟩ := hj.isInducing.isOpen_iff.mp hW
  have hpU : j p ∈ U ∩ interior P := by
    refine ⟨?_,hp⟩
    change p ∈ j ⁻¹' U
    rw [hUW]
    exact hsign
  obtain ⟨x,⟨hxU,hxP⟩,hxR⟩ := mem_closure_iff.mp hc _ (hU.inter isOpen_interior) hpU
  obtain ⟨q,hq⟩ := χ.surjective ⟨x,interior_subset hxP⟩
  have hqx : j q = x := congrArg Subtype.val hq
  have hqU : q ∈ W := hUW ▸ (show j q ∈ U from hqx.symm ▸ hxU)
  have hqR : (χ (collapse q)).val ∈ R := by
    rw [← hInside q,show (χ q).val = x from hqx]
    exact hxR
  refine ⟨collapse q,hqR,?_⟩
  change (if sign then 0 < q.1.val else q.1.val < 0) at hqU
  cases sign
  · exact (collapse_first_sign q).2 hqU.le
  · exact (collapse_first_sign q).1 hqU.le

/-- A split of the original labelled drawing with a separating chart
lifts to a labelled drawing with the split facial system. -/
theorem exists_facialDrawing_of_chart_sectors {s : SurfaceKind} [T2Space s.Space]
    [CompactSpace s.Space] [ConnectedSpace s.Space] (hSurface : IsClosedSurface s.Space)
    {V : Type} [Finite V] {G : SimpleGraph V} {D : Disks G} {v : V}
    (S : Split G v) (hS : S.Conforming D) (F : FacialDrawing s G D)
    (A : ArcLayout s (fun (x : V) (e : G.edgeSet) => x ∈ e.val))
    (hPoint : ∀ x, A.point x = (F.drawing.vertex x).val)
    (hEdge : ∀ e, A.openEdge e = (F.drawing.edge e).val)
    {P : Set s.Space} (hP : IsClosed P) (χ : Box ≃ₜ P)
    (hRim : ∀ x : P, x.val ∈ frontier P →
      |(χ.symm x).1.val| = 1 ∨ |(χ.symm x).2.val| = 1)
    (hCentre : (χ point).val = A.point v)
    (hFirst : ∀ e : G.edgeSet, A.first e = v →
      ∀ᶠ t in 𝓝[≠] (0 : unitInterval), ∃ p : Box, A.arc e t = (χ p).val ∧
        if A.last e ∈ S.first then p.2.val ^ 2 < p.1.val else p.1.val < -p.2.val ^ 2)
    (hLast : ∀ e : G.edgeSet, A.last e = v →
      ∀ᶠ t in 𝓝[≠] (1 : unitInterval), ∃ p : Box, A.arc e t = (χ p).val ∧
        if A.first e ∈ S.first then p.2.val ^ 2 < p.1.val else p.1.val < -p.2.val ^ 2)
    (hCrossed : ∀ C : D, S.Crosses C.val → ∃ ε : ℝ, |ε| = 1 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q : Box, q.2.val = ε * t →
        |q.1.val| ≤ t ^ 2 → (χ q).val ∈ F.face C)
    (hMissed : ∀ C : D, ¬ S.Crosses C.val →
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ q : Box, q.2.val = t →
        |q.1.val| ≤ t ^ 2 → (χ q).val ∉ F.face C)
    (hHalf : ∀ (C : D) (q : Box), ¬ S.Crosses C.val → (χ q).val ∈ F.face C →
      ∃ x, C.val.Adj v x ∧ if x ∈ S.first then 0 < q.1.val else q.1.val < 0) :
    Nonempty (FacialDrawing s S.graph (S.disks D)) := by
  classical
  obtain ⟨f,L,B,γ,hf,_,hInside,hLift,hFib,hV,hLeft,hRight,hArc,hArcFirst,hArcLast,hOld,hNew⟩ :=
    S.exists_drawing_of_chart_sides A hP χ hRim hCentre hFirst hLast
  let K := (Subtype.val ∘ χ) '' splitEdge
  have hNewK : closure (B.edge (S.labelledEdge none)).val = K := by
    rw [hNew]
    change range ((Subtype.val ∘ χ) ∘ segmentPoint) = _
    rw [range_comp,range_segmentPoint]
  have hK : IsClosed K := hNewK ▸ isClosed_closure
  have hKInterior (p : Box) (hp : p ∈ splitEdge) : (χ p).val ∈ interior P := by
    by_contra hn
    have h := hRim (χ p) ⟨subset_closure (χ p).property,hn⟩
    rw [χ.symm_apply_apply] at h
    rcases h with h | h
    · linarith [abs_le.mpr hp.2]
    · rw [show p.2.val = 0 from hp.1,abs_zero] at h
      norm_num at h
  have hFibre (x : s.Space) : f x = (F.drawing.vertex v).val ↔ x ∈ K := by
    rw [← hPoint v,← hCentre]
    exact hFib x
  have hVRange : range A.point = F.drawing.drawing.V := by
    rw [show A.point = Subtype.val ∘ F.drawing.vertex from funext hPoint,range_comp,
      F.drawing.vertex.surjective.range_eq,Subtype.coe_image_univ]
  have hOldBase (e : G.edgeSet) : closure (A.openEdge e) = range (A.arc e) :=
    closure_arcInterior_image (A.continuous e)
  have hSupport : A.support = F.drawing.drawing.U := by
    rw [F.drawing.drawing.U_eq,ArcLayout.support,hVRange]
    congr 1
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨e,hx⟩
      rw [← hOldBase e,hEdge e] at hx
      exact ⟨(F.drawing.edge e).val,(F.drawing.edge e).property,hx⟩
    · rintro ⟨e,he,hx⟩
      obtain ⟨a,ha⟩ := F.drawing.edge.surjective ⟨e,he⟩
      exact ⟨a,hOldBase a ▸ (hEdge a).symm ▸ (congrArg Subtype.val ha).symm ▸ hx⟩
  have hUSupport : B.drawing.U = f ⁻¹' F.drawing.drawing.U := by
    rw [← hSupport]
    exact S.drawing_support_of_chart_sides A χ hCentre f L B γ hInside hLift hFib hV
      hArc hOld hNew
  have hImage (e : G.edgeSet) :
      f '' closure (B.edge (S.labelledEdge (some e))).val = closure (F.drawing.edge e).val := by
    rw [hOld e,← hEdge e,hOldBase e,← range_comp]
    exact congrArg range (funext (hArc e))
  let L' := L.symm.trans (Homeomorph.setCongr (show ({(χ point).val} : Set s.Space)ᶜ =
    ({(F.drawing.vertex v).val} : Set s.Space)ᶜ by rw [hCentre,hPoint]))
  have hL' (x : ↥Kᶜ) : (L' x).val = f x.val := by
    have h := hLift (L.symm x)
    rw [L.apply_symm_apply] at h
    exact h.symm
  apply S.exists_facialDrawing_of_segment_frontiers hSurface hS F B hK hf
    (Set.ext hFibre) L' hL' hUSupport (fun C hC => S.isCircuit_lift (F.circuit C hC)) hImage
    hNewK.subset
  intro C
  let R := F.face C
  have hzR : (χ point).val ∉ R := by
    rw [hCentre,hPoint]
    exact fun h => Set.disjoint_left.mp (F.off_support C)
      (F.drawing.drawing.V_subset_U (F.drawing.vertex v).property) h
  have hFrontier : frontier (f ⁻¹' R) = closure (f ⁻¹' R) \ f ⁻¹' R := by
    rw [frontier,((F.isOpen C).preimage hf).interior_eq]
  have hFront (x : s.Space) (hx : x ∈ K) (h : x ∈ closure (f ⁻¹' R)) :
      x ∈ frontier (f ⁻¹' R) := by
    rw [hFrontier]
    exact ⟨h,fun hm => hzR (((hFib x).mpr hx) ▸ hm)⟩
  have hEdgeFront (e : G.edgeSet) (he : e.val ∈ C.val.edgeSet) :
      closure (B.edge (S.labelledEdge (some e))).val ⊆ frontier (f ⁻¹' R) := by
    apply closure_minimal _ isClosed_frontier
    intro x hx
    have hxE : x ∈ closure (B.edge (S.labelledEdge (some e))).val := subset_closure hx
    have hxOut : x ∉ K := by
      intro hxK
      have h := (S.old_edge_inter_fibre A B f (fun x hk => ((hFib x).mpr hk).trans hCentre)
        e (γ e) (hArc e) (hArcFirst e) (hArcLast e) (hOld e)).subset ⟨hxE,hxK⟩
      have hxV := ((B.edge (S.labelledEdge (some e))).property.2.1 hx).2
      rcases h.1 with h | h
      · exact hxV (h ▸ (B.vertex _).property)
      · exact hxV (h ▸ (B.vertex _).property)
    have hfE : f x ∈ closure (F.drawing.edge e).val := hImage e ▸ mem_image_of_mem f hxE
    have hfC : f x ∈ discBd (closure R) := (F.boundary C).symm.subset (mem_iUnion₂.mpr ⟨e,he,hfE⟩)
    have hRf : frontier R = discBd (closure R) := by
      rw [frontier,(F.isOpen C).interior_eq,← F.disc_interior C,
        sdiff_sdiff_cancel_left (Surface.discBd_subset _)]
    have h := (frontier_preimage_off_segment hK L' hL').symm.subset
      (show x ∈ f ⁻¹' frontier R \ K from ⟨hRf.symm ▸ hfC,hxOut⟩)
    exact h.1
  have hCrossFront (hC : S.Crosses C.val) : K ⊆ frontier (f ⁻¹' R) := by
    obtain ⟨ε,hε,hCut⟩ := hCrossed C hC
    exact fun x hx => hFront x hx (splitEdge_subset_closure_of_sector χ f hInside ε hε hCut hx)
  have hEnd (x : V) (hx : C.val.Adj v x) :
      (B.vertex (S.endpoint v x)).val ∈
        ⋃ e' : S.graph.edgeSet, ⋃ (_ : e'.val ∈ (S.lift C.val).edgeSet),
          closure (B.edge e').val := by
    let e : G.edgeSet := ⟨s(v,x),C.val.adj_sub hx⟩
    refine mem_iUnion₂.mpr ⟨S.labelledEdge (some e),(S.labelledEdge_some_mem_lift C.val e).mpr hx,?_⟩
    apply (B.incident (S.endpoint v x) (S.labelledEdge (some e))).mpr
    change S.endpoint v x ∈ S.liftEnds s(v,x)
    rw [S.liftEnds_mk]
    exact Sym2.mem_mk_left ..
  apply Set.ext
  intro x
  constructor
  · rintro ⟨hx,hxK⟩
    refine ⟨?_,hxK⟩
    by_cases hC : S.Crosses C.val
    · exact mem_iUnion₂.mpr ⟨S.labelledEdge none,
        (S.labelledEdge_none_mem_lift C.val).mpr hC,hNewK.symm ▸ hxK⟩
    · obtain ⟨p,hp,rfl⟩ := hxK
      have hpClose := frontier_subset_closure hx
      have hpInt := hKInterior p hp
      have hNot : ¬ |p.1.val| < 1 / 2 := fun h =>
        notMem_closure_of_missed_sector χ f hInside hzR (hMissed C hC) hp h hpInt hpClose
      rcases split_parameter_of_not_middle p hp hNot with rfl | rfl
      · obtain ⟨q,hq,hqSign⟩ := chart_half_access_of_closure χ f hInside hpInt hpClose true
          (by norm_num [segmentPoint])
        obtain ⟨a,ha,haSign⟩ := hHalf C q hC hq
        have ha' : a ∈ S.first := by
          by_contra hn
          rw [ite_eq_right hn] at haSign
          exact (not_lt_of_ge hqSign) haSign
        have he : S.endpoint v a = some v := by simp [Split.endpoint,ha']
        change (χ (segmentPoint 0)).val ∈ _
        rw [← hLeft,← he]
        exact hEnd a ha
      · obtain ⟨q,hq,hqSign⟩ := chart_half_access_of_closure χ f hInside hpInt hpClose false
          (by norm_num [segmentPoint])
        obtain ⟨a,ha,haSign⟩ := hHalf C q hC hq
        have ha' : a ∉ S.first := by
          intro ha'
          rw [ite_eq_left ha'] at haSign
          exact (not_lt_of_ge hqSign) haSign
        have he : S.endpoint v a = none := by simp [Split.endpoint,ha']
        change (χ (segmentPoint 1)).val ∈ _
        rw [← hRight,← he]
        exact hEnd a ha
  · rintro ⟨hx,hxK⟩
    refine ⟨?_,hxK⟩
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨label,rfl⟩ := S.labelledEdge_bijective.2 e
    cases label
    · exact hCrossFront ((S.labelledEdge_none_mem_lift C.val).mp he) hxK
    · exact hEdgeFront _ ((S.labelledEdge_some_mem_lift C.val _).mp he) hx

end Paper2.Surfaces.HegdeThomas.Split
