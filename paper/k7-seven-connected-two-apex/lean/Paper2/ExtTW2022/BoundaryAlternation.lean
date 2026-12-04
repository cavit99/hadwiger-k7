module

public import GraphMinor.Surface.Crossing
public import GraphMinor.Surface.DiscGrow
import GraphMinor.GM07.Section2Base
import Paper2.ExtTW2022.DiscTransport
import GraphMinor.GM12.Section3OneDiscComplement
import GraphMinor.GM14.Section8Core
import GraphMinor.Surface.TriPath

public section

namespace Paper2.ExtTW2022

open GraphMinor Surface Set

private theorem exists_compact_subarc {S : Type} [TopologicalSpace S] {L : Set S}
    {a c b d : S} (hL : IsLineWithEnds L a c) (hb : b ∈ L \ {a,c}) (hd : d ∈ L \ {a,c}) :
    ∃ B : Set S, IsCompact B ∧ IsConnected B ∧ b ∈ B ∧ d ∈ B ∧ B ⊆ L \ {a,c} := by
  obtain ⟨φ, ha, hc⟩ := hL
  let f : unitInterval → S := Subtype.val ∘ φ
  let u := φ.symm ⟨b,hb.1⟩
  let v := φ.symm ⟨d,hd.1⟩
  have hu : f u = b := by simp [u,f]
  have hv : f v = d := by simp [v,f]
  have hOff (t : unitInterval) (ht : f t ∈ L \ {a,c}) : 0 < t ∧ t < 1 := by
    refine ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) ?_,
      lt_of_le_of_ne (show t ≤ 1 from t.property.2) ?_⟩
    · intro he
      exact ht.2 (Or.inl (he.symm ▸ ha))
    · intro he
      exact ht.2 (Or.inr (he.symm ▸ hc))
  obtain ⟨hu₀,hu₁⟩ := hOff u (hu.symm ▸ hb)
  obtain ⟨hv₀,hv₁⟩ := hOff v (hv.symm ▸ hd)
  let B := f '' Icc (min u v) (max u v)
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  have hInj : Function.Injective f := Subtype.val_injective.comp φ.injective
  refine ⟨B, isCompact_Icc.image hf, (isConnected_Icc (min_le_max : min u v ≤ max u v)).image f hf.continuousOn,
    ⟨u, ⟨min_le_left _ _, le_max_left _ _⟩, hu⟩, ⟨v, ⟨min_le_right _ _, le_max_right _ _⟩, hv⟩, ?_⟩
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨(φ t).property, ?_⟩
  rintro (he | he)
  · exact ((lt_min hu₀ hv₀).trans_le ht.1).ne (hInj (ha.trans he.symm))
  · exact (ht.2.trans_lt (max_lt hu₁ hv₁)).ne (hInj (he.trans hc.symm))

/-- The two nonalternating pairs on a circle admit disjoint compact
connecting sets on the circle itself. -/
theorem exists_disjoint_boundary_connections {S : Type} [TopologicalSpace S] [T2Space S]
    {F : Set S} (hF : IsOArc F) {a c b d : S}
    (ha : a ∈ F) (hc : c ∈ F) (hb : b ∈ F) (hd : d ∈ F)
    (hac : a ≠ c) (hbd : b ≠ d) (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d)
    (hNo : ¬ PairsCrossOn F a c b d) :
    ∃ I J : Set S, I ⊆ F ∧ J ⊆ F ∧ Disjoint I J ∧
      IsCompact I ∧ IsConnected I ∧ a ∈ I ∧ c ∈ I ∧
      IsCompact J ∧ IsConnected J ∧ b ∈ J ∧ d ∈ J := by
  have hEq : connectedComponentIn (F \ {a,c}) b = connectedComponentIn (F \ {a,c}) d :=
    not_ne_iff.mp fun h => hNo ⟨ha,hb,hc,hd,hac,hbd,hab,had,hcb,hcd,h⟩
  have hb' : b ∈ F \ {a,c} := ⟨hb, by simp [hab.symm, hcb.symm]⟩
  have hd' : d ∈ F \ {a,c} := ⟨hd, by simp [had.symm, hcd.symm]⟩
  obtain ⟨B₁, B₂, hComp, hDis, hCover, h1, h2⟩ := GM07.Net.oArc_components_diff_pair hF ha hc hac
  have hMem : connectedComponentIn (F \ {a,c}) b ∈ ({B₁,B₂} : Set (Set S)) :=
    hComp ▸ (show connectedComponentIn (F \ {a,c}) b ∈ componentsIn (F \ {a,c}) from ⟨b,hb',rfl⟩)
  have hSub₁ : B₁ ⊆ F \ {a,c} := hCover.symm ▸ subset_union_left
  have hSub₂ : B₂ ⊆ F \ {a,c} := hCover.symm ▸ subset_union_right
  have hBuild {A B : Set S} (hA : A ⊆ F \ {a,c}) (hB : B ⊆ F \ {a,c})
      (hDis : Disjoint A B) (hLA : IsLineWithEnds (A ∪ {a,c}) a c)
      (hLB : IsLineWithEnds (B ∪ {a,c}) a c) (hbA : b ∈ A) (hdA : d ∈ A) :
      ∃ I J : Set S, I ⊆ F ∧ J ⊆ F ∧ Disjoint I J ∧
        IsCompact I ∧ IsConnected I ∧ a ∈ I ∧ c ∈ I ∧
        IsCompact J ∧ IsConnected J ∧ b ∈ J ∧ d ∈ J := by
    have hbL : b ∈ (A ∪ {a,c}) \ {a,c} := ⟨Or.inl hbA,(hA hbA).2⟩
    have hdL : d ∈ (A ∪ {a,c}) \ {a,c} := ⟨Or.inl hdA,(hA hdA).2⟩
    obtain ⟨J,hJc,hJpre,hbJ,hdJ,hJ⟩ := exists_compact_subarc hLA hbL hdL
    have hJA : J ⊆ A := fun x hx => (hJ hx).1.resolve_right (hJ hx).2
    have hPts : ({a,c} : Set S) ⊆ F := by
      rintro _ (rfl | rfl)
      · exact ha
      · exact hc
    refine ⟨B ∪ {a,c}, J, union_subset (hB.trans sdiff_subset) hPts, hJA.trans (hA.trans sdiff_subset),
      ?_, hLB.isCompact, ⟨⟨a,hLB.left_mem⟩,hLB.isPreconnected_self⟩,
      hLB.left_mem,hLB.right_mem,hJc,hJpre,hbJ,hdJ⟩
    refine Set.disjoint_left.mpr ?_
    rintro x (hx | hx) hxJ
    · exact Set.disjoint_left.mp hDis (hJA hxJ) hx
    · exact (hA (hJA hxJ)).2 hx
  rcases hMem with h | h
  · exact hBuild hSub₁ hSub₂ hDis h1 h2 (h ▸ mem_connectedComponentIn hb')
      (hEq.symm.trans h ▸ mem_connectedComponentIn hd')
  · exact hBuild hSub₂ hSub₁ hDis.symm h2 h1 (h ▸ mem_connectedComponentIn hb')
      (hEq.symm.trans h ▸ mem_connectedComponentIn hd')

/-- Disjoint compact connected arms between nested discs reflect
alternation from the outer ends to the inner ends. This also applies
when the two disc boundaries touch. -/
theorem outer_crosses_imp_inner_crosses {S : Type} [TopologicalSpace S] [T2Space S]
    {E Δ : Set S} (hE : IsClosedDisc E) (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ E)
    (A : Fin 4 → Set S) (outer inner : Fin 4 → S) (hInj : Function.Injective inner)
    (hArms : ∀ i, IsCompact (A i) ∧ IsConnected (A i) ∧ A i ⊆ E ∧
      outer i ∈ A i ∧ inner i ∈ A i ∧ inner i ∈ discBd Δ ∧ A i ∩ Δ ⊆ {inner i})
    (hDis : Pairwise fun i j => Disjoint (A i) (A j))
    (hCross : PairsCrossOn (discBd E) (outer 0) (outer 2) (outer 1) (outer 3)) :
    PairsCrossOn (discBd Δ) (inner 0) (inner 2) (inner 1) (inner 3) := by
  by_contra hNo
  obtain ⟨I,J,hI,hJ,hIJ,hIc,hIcon,ha,hc,hJc,hJcon,hb,hd⟩ :=
    exists_disjoint_boundary_connections hΔ.isOArc_discBd
    (hArms 0).2.2.2.2.2.1 (hArms 2).2.2.2.2.2.1
    (hArms 1).2.2.2.2.2.1 (hArms 3).2.2.2.2.2.1
    (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide))
    (hInj.ne (by decide)) (hInj.ne (by decide)) (hInj.ne (by decide)) hNo
  let P := (A 0 ∪ I) ∪ A 2
  let Q := (A 1 ∪ J) ∪ A 3
  have hIE : I ⊆ E := hI.trans ((discBd_subset Δ).trans hSub)
  have hJE : J ⊆ E := hJ.trans ((discBd_subset Δ).trans hSub)
  have hIP (i) (hi : inner i ∈ J) : Disjoint I (A i) := by
    refine Set.disjoint_left.mpr fun z hz hzA => ?_
    have he : z = inner i := (hArms i).2.2.2.2.2.2 ⟨hzA, discBd_subset Δ (hI hz)⟩
    exact Set.disjoint_left.mp hIJ hz (he.symm ▸ hi)
  have hJQ (i) (hi : inner i ∈ I) : Disjoint (A i) J := by
    refine Set.disjoint_left.mpr fun z hzA hz => ?_
    have he : z = inner i := (hArms i).2.2.2.2.2.2 ⟨hzA, discBd_subset Δ (hJ hz)⟩
    exact Set.disjoint_left.mp hIJ (he.symm ▸ hi) hz
  have hD (i j : Fin 4) (h : i ≠ j) : Disjoint (A i) (A j) := hDis h
  have hPQ : Disjoint P Q :=
    ((((hD 0 1 (by decide)).union_left (hIP 1 hb)).union_left (hD 2 1 (by decide))).union_right
      (((hJQ 0 ha).union_left hIJ).union_left (hJQ 2 hc))).union_right
      (((hD 0 3 (by decide)).union_left (hIP 3 hd)).union_left (hD 2 3 (by decide)))
  have hPC : IsConnected P := ((hArms 0).2.1.union ⟨_, (hArms 0).2.2.2.2.1, ha⟩ hIcon).union
    ⟨_, Or.inr hc, (hArms 2).2.2.2.2.1⟩ (hArms 2).2.1
  have hQC : IsConnected Q := ((hArms 1).2.1.union ⟨_, (hArms 1).2.2.2.2.1, hb⟩ hJcon).union
    ⟨_, Or.inr hd, (hArms 3).2.2.2.2.1⟩ (hArms 3).2.1
  have h := disc_crossing E P Q _ _ _ _ hE
    (union_subset (union_subset (hArms 0).2.2.1 hIE) (hArms 2).2.2.1)
    (union_subset (union_subset (hArms 1).2.2.1 hJE) (hArms 3).2.2.1)
    (((hArms 0).1.union hIc).union (hArms 2).1) (((hArms 1).1.union hJc).union (hArms 3).1)
    hPC hQC (Or.inl (Or.inl (hArms 0).2.2.2.1)) (Or.inr (hArms 2).2.2.2.1)
    (Or.inl (Or.inl (hArms 1).2.2.2.1)) (Or.inr (hArms 3).2.2.2.1) hCross
  exact (not_nonempty_iff_eq_empty.mpr hPQ.inter_eq) h

/-- Two radial arms in a spherical annulus block exterior connections
between alternating points of its inner boundary. -/
private theorem exterior_connector_meets_radial_arms_on_sphere {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hSphere : IsSphere S) {E Δ : Set S}
    (hE : IsClosedDisc E) (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ E)
    {P Q W : Set S} {a c b d u v : S}
    (hP : IsCompact P) (hQ : IsCompact Q) (hW : IsCompact W)
    (hPC : IsConnected P) (hQC : IsConnected Q) (hWC : IsConnected W)
    (hOut : P ∪ Q ∪ W ⊆ E \ discInt Δ)
    (hu : u ∈ P ∩ discBd E) (hv : v ∈ Q ∩ discBd E) (huv : u ≠ v)
    (ha : a ∈ P) (hc : c ∈ Q) (hb : b ∈ W) (hd : d ∈ W)
    (hCross : PairsCrossOn (discBd Δ) a c b d) : ((P ∪ Q) ∩ W).Nonempty := by
  let E' := closure (univ \ E)
  let Δ' := closure (univ \ Δ)
  obtain ⟨hE', hEb⟩ := GM12.isClosedDisc_closure_compl_of_sphere hS hSphere hE
  obtain ⟨hΔ', hΔb⟩ := GM12.isClosedDisc_closure_compl_of_sphere hS hSphere hΔ
  have hSub' : E' ⊆ Δ' := closure_mono (fun _ hx => ⟨hx.1, fun h => hx.2 (hSub h)⟩)
  have hOutside : E \ discInt Δ ⊆ Δ' := by
    rintro x ⟨_, hx⟩
    change x ∈ closure (univ \ Δ)
    rw [← compl_eq_univ_sdiff, closure_compl]
    intro h
    exact hx ⟨interior_subset h, fun hb =>
      ((GM11.IsClosedDisc.frontier_eq_discBd hS hΔ).symm ▸ hb).2 h⟩
  obtain ⟨J, hJ, hJE, hJb⟩ := GM14.exists_chord_of_isClosedDisc hE'
    (hEb.symm ▸ hu.2) (hEb.symm ▸ hv.2) huv
  have hJE' : J ∩ E ⊆ {u, v} := by
    rintro x ⟨hj, hx⟩
    have hxb : x ∈ frontier E := by
      rw [frontier_eq_closure_inter_closure, compl_eq_univ_sdiff]
      exact ⟨subset_closure hx, hJE hj⟩
    exact hJb ▸ ⟨hj, hEb.symm ▸ (GM11.IsClosedDisc.frontier_eq_discBd hS hE ▸ hxb)⟩
  let U := (P ∪ J) ∪ Q
  have hU : U ⊆ Δ' := union_subset
    (union_subset (fun _ hx => hOutside (hOut (Or.inl (Or.inl hx)))) (hJE.trans hSub'))
    (fun _ hx => hOutside (hOut (Or.inl (Or.inr hx))))
  have hUC : IsConnected U := (hPC.union ⟨u, hu.1, hJ.left_mem⟩
    ⟨⟨u, hJ.left_mem⟩, hJ.isPreconnected_self⟩).union ⟨v, Or.inr hJ.right_mem, hv.1⟩ hQC
  obtain ⟨x, hx, hxW⟩ := disc_crossing Δ' U W a c b d hΔ' hU
    (fun _ h => hOutside (hOut (Or.inr h))) ((hP.union hJ.isCompact).union hQ) hW
    hUC hWC (Or.inl (Or.inl ha)) (Or.inr hc) hb hd (hΔb.symm ▸ hCross)
  rcases hx with (hx | hx) | hx
  · exact ⟨x, Or.inl hx, hxW⟩
  · have he := hJE' ⟨hx, (hOut (Or.inr hxW)).1⟩
    rcases he with rfl | rfl
    · exact ⟨_, Or.inl hu.1, hxW⟩
    · exact ⟨_, Or.inr hv.1, hxW⟩
  · exact ⟨x, Or.inr hx, hxW⟩

/-- An exterior connector whose inner endpoints alternate with the
contacts of two radial arms must meet one of those arms. -/
theorem exterior_connector_meets_radial_arms {S : Type} [TopologicalSpace S] [T2Space S]
    {E Δ : Set S} (hE : IsClosedDisc E) (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ E)
    {P Q W : Set S} {a c b d u v : S}
    (hP : IsCompact P) (hQ : IsCompact Q) (hW : IsCompact W)
    (hPC : IsConnected P) (hQC : IsConnected Q) (hWC : IsConnected W)
    (hOut : P ∪ Q ∪ W ⊆ E \ discInt Δ)
    (hu : u ∈ P ∩ discBd E) (hv : v ∈ Q ∩ discBd E) (huv : u ≠ v)
    (ha : a ∈ P) (hc : c ∈ Q) (hb : b ∈ W) (hd : d ∈ W)
    (hCross : PairsCrossOn (discBd Δ) a c b d) : ((P ∪ Q) ∩ W).Nonempty := by
  classical
  obtain ⟨T, tT, hT2, f, hT, hSphere, hfc, hfi⟩ := exists_sphere_embedding_on_disc hE
  let : TopologicalSpace T := tT
  let : T2Space T := hT2
  let : Nonempty S := ⟨a⟩
  obtain ⟨hE', hEb⟩ := hE.image_injOn hfc hfi
  obtain ⟨hΔ', hΔb⟩ := hΔ.image_injOn (hfc.mono hSub) (hfi.mono hSub)
  obtain ⟨g, hgc, hgf⟩ := Surface.exists_inv_of_compactOn hE.isCompact hfc hfi
  have hfg {x : T} (hx : x ∈ f '' E) : f (g x) = x := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hgf hy]
  have hRange := (discBd_subset Δ).trans hSub
  have hCross' : PairsCrossOn (discBd (f '' Δ)) (f a) (f c) (f b) (f d) := by
    by_contra hn
    have hPoints := hCross
    obtain ⟨ha', hb', hc', hd', hac, hbd, hab, had, hcb, hcd, _⟩ := hPoints
    have hNe {x y : S} (hx : x ∈ discBd Δ) (hy : y ∈ discBd Δ) (hne : x ≠ y) : f x ≠ f y :=
      fun he => hne (hfi (hRange hx) (hRange hy) he)
    have hBd (x : S) (hx : x ∈ discBd Δ) : f x ∈ discBd (f '' Δ) := hΔb ▸ mem_image_of_mem f hx
    obtain ⟨I, J, hI, hJ, hDis, hIc, hIC, hIa, hIc', hJc, hJC, hJb, hJd⟩ :=
      exists_disjoint_boundary_connections hΔ'.isOArc_discBd
        (hBd a ha') (hBd c hc') (hBd b hb') (hBd d hd')
        (hNe ha' hc' hac) (hNe hb' hd' hbd) (hNe ha' hb' hab)
        (hNe ha' hd' had) (hNe hc' hb' hcb) (hNe hc' hd' hcd) hn
    have hBack {K : Set T} (hK : K ⊆ discBd (f '' Δ)) : g '' K ⊆ discBd Δ := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hΔb ▸ hK hx
      exact (hgf (hRange hy)).symm ▸ hy
    have hCont {K : Set T} (hK : K ⊆ discBd (f '' Δ)) : ContinuousOn g K :=
      hgc.mono (hK.trans (hΔb.symm ▸ image_mono hRange))
    have hEnd {K : Set T} {x : S} (hx : x ∈ discBd Δ) (h : f x ∈ K) : x ∈ g '' K :=
      ⟨f x, h, hgf (hRange hx)⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩ := disc_crossing Δ (g '' I) (g '' J) a c b d hΔ
      ((hBack hI).trans (discBd_subset _)) ((hBack hJ).trans (discBd_subset _))
      (hIc.image_of_continuousOn (hCont hI)) (hJc.image_of_continuousOn (hCont hJ))
      (hIC.image g (hCont hI)) (hJC.image g (hCont hJ))
      (hEnd ha' hIa) (hEnd hc' hIc') (hEnd hb' hJb) (hEnd hd' hJd) hCross
    have hx' : x ∈ f '' E := image_mono hRange (hΔb ▸ hI hx)
    have hy' : y ∈ f '' E := image_mono hRange (hΔb ▸ hJ hy)
    have hxy : y = x := (hfg hy').symm.trans ((congrArg f he).trans (hfg hx'))
    exact Set.disjoint_left.mp hDis hx (hxy ▸ hy)
  have hSubP : P ⊆ E := fun _ hx => (hOut (Or.inl (Or.inl hx))).1
  have hSubQ : Q ⊆ E := fun _ hx => (hOut (Or.inl (Or.inr hx))).1
  have hSubW : W ⊆ E := fun _ hx => (hOut (Or.inr hx)).1
  have hOut' : f '' P ∪ f '' Q ∪ f '' W ⊆ (f '' E) \ discInt (f '' Δ) := by
    rw [← image_union, ← image_union]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem f (hOut hx).1, fun h => (hOut hx).2 ⟨?_, ?_⟩⟩
    · obtain ⟨y, hy, he⟩ := h.1
      exact hfi (hSub hy) (hOut hx).1 he ▸ hy
    · exact fun hb' => h.2 (hΔb ▸ mem_image_of_mem f hb')
  obtain ⟨_, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩ :=
    exterior_connector_meets_radial_arms_on_sphere hT hSphere hE' hΔ' (image_mono hSub)
      (hP.image_of_continuousOn (hfc.mono hSubP)) (hQ.image_of_continuousOn (hfc.mono hSubQ))
      (hW.image_of_continuousOn (hfc.mono hSubW)) (hPC.image f (hfc.mono hSubP))
      (hQC.image f (hfc.mono hSubQ)) (hWC.image f (hfc.mono hSubW)) hOut'
      ⟨mem_image_of_mem f hu.1, hEb ▸ mem_image_of_mem f hu.2⟩
      ⟨mem_image_of_mem f hv.1, hEb ▸ mem_image_of_mem f hv.2⟩
      (fun he => huv (hfi (hSubP hu.1) (hSubQ hv.1) he))
      (mem_image_of_mem f ha) (mem_image_of_mem f hc) (mem_image_of_mem f hb) (mem_image_of_mem f hd) hCross'
  · exact ⟨x, Or.inl hx, hfi (hSubW hy) (hSubP hx) he ▸ hy⟩
  · exact ⟨x, Or.inr hx, hfi (hSubW hy) (hSubQ hx) he ▸ hy⟩

end Paper2.ExtTW2022
