module

public import GraphMinor.HP25.Prop32
public import GraphMinor.Surface.CutTree
import GraphMinor.Surface.Crossing
import GraphMinor.Surface.PlaneDisc

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- A connected drawing running from the inner to the outer domain of a
Jordan curve meets the curve. -/
theorem jordan_ring_contact {F K : Set ℂ}
    (hF : IsOArc F) (hK : IsPreconnected K)
    (hin : (K ∩ inner F).Nonempty) (hout : (K ∩ outer F).Nonempty) :
    (K ∩ F).Nonempty := by
  by_contra hn
  have J := isJordanParts hF.some
  have hcov : K ⊆ inner F ∪ outer F := by
    rw [J.union_eq]
    exact fun v h hv => hn ⟨v, h, hv⟩
  rcases IsPreconnected.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint hcov hK with
    hi | ho
  · obtain ⟨v, hv, hvout⟩ := hout
    exact Set.disjoint_left.1 J.disjoint (hi hv) hvout
  · obtain ⟨v, hv, hvin⟩ := hin
    exact Set.disjoint_left.1 J.disjoint hvin (ho hv)

private theorem jordan_circle_chart {F : Set ℂ} (hF : IsOArc F) :
    ∃ H : ℂ ≃ₜ ℂ, H '' Metric.sphere 0 1 = F ∧ H '' Metric.ball 0 1 = inner F := by
  let e := complexPlane.toHomeomorph
  have hUnit : e '' Metric.sphere (0 : ℂ) 1 = UnitCircle := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [UnitCircle, mem_sphere_zero_iff_norm]
      exact (complexPlane.norm_map z).trans (mem_sphere_zero_iff_norm.1 hz)
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [UnitCircle, mem_sphere_zero_iff_norm] at hw
      exact mem_sphere_zero_iff_norm.2 ((complexPlane.symm.norm_map w).trans hw)
  let diskBoundary : Metric.sphere (0 : ℂ) 1 ≃ₜ UnitCircle :=
    (e.image _).trans (Homeomorph.setCongr hUnit)
  let φ : Metric.sphere (0 : ℂ) 1 ≃ₜ F := hF.some
  let chart : UnitCircle ≃ₜ e '' F := diskBoundary.symm.trans (φ.trans (e.image F))
  obtain ⟨g, hg⟩ := schoenflies_theorem (e '' F) chart
  let H := (e.trans g).trans e.symm
  have heq (z : Metric.sphere (0 : ℂ) 1) : H z.val = (φ z).val := by
    have hval : (diskBoundary z).val = e z.val := rfl
    have hpoint : chart (diskBoundary z) = (e.image F) (φ z) := by
      change (e.image F) (φ (diskBoundary.symm (diskBoundary z))) = _
      rw [diskBoundary.symm_apply_apply]
    have h := hg (diskBoundary z)
    rw [hval, hpoint] at h
    change e.symm (g (e z.val)) = _
    rw [h]
    exact e.symm_apply_apply _
  have hf : H '' Metric.sphere 0 1 = F := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact heq ⟨z, hz⟩ ▸ (φ ⟨z, hz⟩).2
    · intro hv
      let z := φ.symm ⟨v, hv⟩
      exact ⟨z.val, z.2, (heq z).trans (congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩))⟩
  obtain ⟨hD, hBd⟩ := isClosedDisc_closedBall.1.image (f := H) (f' := H.symm)
    H.continuous.continuousOn H.symm.continuous.continuousOn (fun z _ => H.symm_apply_apply z)
  rw [isClosedDisc_closedBall.2, hf] at hBd
  have hclosed := eq_closedInner_of_discBd hF hD hBd
  refine ⟨H, hf, ?_⟩
  rw [← Metric.closedBall_sdiff_sphere, image_sdiff H.injective, hclosed, hf, closedInner_sdiff hF]

/-- Alternating connections on the exterior side of a Jordan curve must
meet. Invert a circle chart to reduce to crossing in a closed disc. -/
theorem exterior_disc_crossing {F A B : Set ℂ} {a c b d : ℂ}
    (hF : IsOArc F) (hA : A ⊆ (inner F)ᶜ) (hB : B ⊆ (inner F)ᶜ)
    (hAc : IsCompact A) (hAn : IsPreconnected A) (hBn : IsPreconnected B)
    (ha : a ∈ A) (hc : c ∈ A) (hb : b ∈ B) (hd : d ∈ B)
    (hcross : PairsCrossOn F a c b d) : (A ∩ B).Nonempty := by
  obtain ⟨H, hFimage, hIimage⟩ := jordan_circle_chart hF
  let f (z : ℂ) := (H.symm z)⁻¹
  let g (z : ℂ) := H z⁻¹
  have hgf : Function.LeftInverse g f := by intro z; simp [g, f]
  have hfg : Function.LeftInverse f g := by intro z; simp [g, f]
  have hn {v : ℂ} (hv : v ∈ (inner F)ᶜ) : 1 ≤ ‖H.symm v‖ := by
    by_contra! hn
    exact hv (hIimage ▸ ⟨H.symm v, mem_ball_zero_iff.mpr hn, H.apply_symm_apply v⟩)
  have hfc : ContinuousOn f (inner F)ᶜ :=
    H.symm.continuous.continuousOn.inv₀ (fun z hz he => by
      have h := hn hz
      rw [he, norm_zero] at h
      exact (by norm_num : ¬ (1 : ℝ) ≤ 0) h)
  have normF {v : ℂ} (hv : v ∈ F) : ‖f v‖ = 1 := by
    obtain ⟨w, hw, rfl⟩ := hFimage.symm ▸ hv
    simp [f, norm_inv, mem_sphere_zero_iff_norm.1 hw]
  have imgF : f '' F = Metric.sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (normF hv)
    · intro hz
      have h := mem_sphere_zero_iff_norm.1 hz
      have hu : g z ∈ F := hFimage ▸ ⟨z⁻¹, mem_sphere_zero_iff_norm.2 (by simp [norm_inv, h]), rfl⟩
      exact ⟨g z, hu, hfg z⟩
  have hsub (K : Set ℂ) (hK : K ⊆ (inner F)ᶜ) : f '' K ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff]
    change ‖(H.symm z)⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hn (hK hz))
  have hFout : F ⊆ (inner F)ᶜ := fun z hz h => (isJordanParts hF.some).inner_subset_compl h hz
  obtain ⟨haF, hbF, hcF, hdF, hac, _, hab, had, hcb, hcd, hcomp⟩ := hcross
  have hCimg : f '' (F \ {a, c}) = Metric.sphere 0 1 \ {f a, f c} := by
    rw [image_sdiff hgf.injective, imgF, image_pair]
  have hgc : ContinuousOn g (f '' (F \ {a, c})) := by
    rw [hCimg]
    exact H.continuous.comp_continuousOn (continuousOn_inv₀.mono
      (fun z hz hz0 => by
        have h := mem_sphere_zero_iff_norm.1 hz.1
        rw [show z = 0 from hz0, norm_zero] at h
        norm_num at h))
  have hcomponent (v : ℂ) (hv : v ∈ F \ {a, c}) :
      f '' connectedComponentIn (F \ {a, c}) v =
        connectedComponentIn (Metric.sphere 0 1 \ {f a, f c}) (f v) := by
    rw [← hCimg]
    exact image_connectedComponentIn (hfc.mono (sdiff_subset.trans hFout)) hgc (hgf.leftInvOn _) hv
  have hnew : connectedComponentIn (Metric.sphere 0 1 \ {f a, f c}) (f b) ≠
      connectedComponentIn (Metric.sphere 0 1 \ {f a, f c}) (f d) := by
    rw [← hcomponent b ⟨hbF, fun h => h.elim hab.symm hcb.symm⟩,
      ← hcomponent d ⟨hdF, fun h => h.elim had.symm hcd.symm⟩]
    exact fun h => hcomp (image_injective.mpr hgf.injective h)
  obtain ⟨_, ⟨v, hv, rfl⟩, ⟨w, hw, he⟩⟩ := crossing_unit
    (hAc.image_of_continuousOn (hfc.mono hA)) (hAn.image _ (hfc.mono hA)) (hBn.image _ (hfc.mono hB))
    (hsub A hA) (hsub B hB) (mem_image_of_mem _ ha) (mem_image_of_mem _ hc)
    (mem_image_of_mem _ hb) (mem_image_of_mem _ hd) (normF haF) (normF hcF) (normF hbF) (normF hdF)
    (hgf.injective.ne hac) (hgf.injective.ne hab.symm) (hgf.injective.ne hcb.symm)
    (hgf.injective.ne had.symm) (hgf.injective.ne hcd.symm) hnew
  exact ⟨v, hv, hgf.injective he ▸ hw⟩

/-- Jordan nonalternation for the centre-side paths in Lemma 4.8.
The paths have their given ends on the rim and may use other boundary
vertices. -/
theorem paths_in_disc_nonalternating (φ : PlaneEmbedding G univ)
    {C : List V} (hC : IsCycleList G C)
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < C.length)
    (P : G.Walk C[a] C[c]) (Q : G.Walk C[b] C[d])
    (hp : P.IsPath) (hq : Q.IsPath)
    (hPin : φ.pathImage P.support ⊆ closedInner (φ.cycleImage C))
    (hQin : φ.pathImage Q.support ⊆ closedInner (φ.cycleImage C)) :
    ¬ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support} := by
  intro hdis
  have hP := PlaneEmbedding.isPathList_support hp (fun _ _ => mem_univ _)
  have hQ := PlaneEmbedding.isPathList_support hq (fun _ _ => mem_univ _)
  have hne {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (h : i ≠ j) :
      C[i] ≠ C[j] := fun he => h ((List.Nodup.getElem_inj_iff hC.2.1).1 he)
  have hlength {u v : V} (p : G.Walk u v) (huv : u ≠ v) : 2 ≤ p.support.length := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons _ q => exact Nat.succ_le_succ (List.length_pos_of_mem q.start_mem_support)
  have hPl := hlength P (hne (by omega) (by omega) (by omega))
  have hQl := hlength Q (hne (by omega) hd (by omega))
  obtain ⟨hPc, hPconn⟩ := φ.isCompact_isConnected_pathImage hP hPl
  obtain ⟨hQc, hQconn⟩ := φ.isCompact_isConnected_pathImage hQ hQl
  obtain ⟨hDisc, hBd⟩ := isClosedDisc_closedInner (φ.isOArc_cycleImage hC (fun _ _ => mem_univ _))
  have hcross := φ.pairsCrossOn_cycleImage hC (fun _ _ => mem_univ _) hab hbc hcd hd
  rw [← hBd] at hcross
  have hmeet := disc_crossing (closedInner (φ.cycleImage C))
    (φ.pathImage P.support) (φ.pathImage Q.support) _ _ _ _ hDisc hPin hQin hPc hQc hPconn hQconn
    (φ.pt_mem_pathImage hP hPl P.start_mem_support) (φ.pt_mem_pathImage hP hPl P.end_mem_support)
    (φ.pt_mem_pathImage hQ hQl Q.start_mem_support) (φ.pt_mem_pathImage hQ hQl Q.end_mem_support) hcross
  exact Set.not_disjoint_iff_nonempty_inter.2 hmeet
    (φ.disjoint_pathImage hP hQ (fun _ hx hy => Set.disjoint_left.1 hdis hx hy))

end Paper2.HighTangle
