module

public import Paper2.ExtKNTW18.BoundaryAlignment
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.RuralClean
import GraphMinor.GM09.Section9
import GraphMinor.GM19.FeatureOrient

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Function Topology Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type}

private theorem drawing_agreement_of_vertex_images {G H : Graph V E}
    {Γ : GraphDrawing G EuclideanPlane} {Γ' : GraphDrawing H EuclideanPlane}
    {Ω : CyclicPerm V} {A B : Set EuclideanPlane} {φ : Circle ≃ₜ A} {ψ : Circle ≃ₜ B}
    {f : EuclideanPlane → EuclideanPlane} (hB : B = f '' A)
    (hp : ∀ t, (ψ t).val = f (φ t).val)
    (hv : ∀ v ∈ Ω.bar, graphDrawingVertexSet Γ' v = f '' graphDrawingVertexSet Γ v)
    (h : DrawingAgreesWithOArcHomeo Γ Ω A φ) :
    DrawingAgreesWithOArcHomeo Γ' Ω B ψ := by
  refine ⟨fun v hmem => ?_, fun a b c hcw => ?_⟩
  · rw [hv v hmem, hB]
    exact image_mono (h.1 v hmem)
  · obtain ⟨x, y, z, hxy, hyz, hzx, hx, hy, hz⟩ := h.2 _ _ _ hcw
    have transfer (v : V) (hmem : v ∈ [a, b, c]) (t : ℝ)
        (hpt : (φ (Circle.exp t)).val ∈ graphDrawingVertexSet Γ v) :
        (ψ (Circle.exp t)).val ∈ graphDrawingVertexSet Γ' v := by
      rw [hp, hv v (hcw.2.1 v hmem)]
      exact mem_image_of_mem _ hpt
    exact ⟨x, y, z, hxy, hyz, hzx, transfer a (by simp) x hx,
      transfer b (by simp) y hy, transfer c (by simp) z hz⟩

/-- Glue two rural neighbourhoods with a nonempty common boundary,
retaining the outer boundary of one and the inner boundary of the other. -/
theorem rural_neighborhood_union {O I M : Neighborhood V E}
    (hO : O.IsRural) (hI : I.IsRural) (hsep : IsGraphSeparation M.G O.G I.G)
    (houter : O.Ω = M.Ω) (hinner : I.Ω₀ = M.Ω₀) (hmid : O.Ω₀ = I.Ω)
    (hcommon : V(O.G) ∩ V(I.G) = I.Ω.bar) (hne : I.Ω.bar.Nonempty) :
    M.IsRural := by
  classical
  obtain ⟨P, _, _, _⟩ := hO.exists_clean
  obtain ⟨Q, hQrim, hQhole, _⟩ := hI.exists_clean
  have hmidpres : IsClosedDisc P.Δ₀ ∧ ∃ ψ : Circle ≃ₜ subBd P.Δ₀,
      IsClockwiseDiscHomeo P.Δ₀ ψ ∧ DrawingAgreesWithOArcHomeo P.Γ O.Ω₀ (subBd P.Δ₀) ψ := by
    rcases P.agrees_Δ₀ with ⟨_, he⟩ | h
    · exact ((not_nonempty_iff_eq_empty.mpr (hmid ▸ he)) hne).elim
    · exact h
  obtain ⟨hmidD, ψ, hψ, hoag⟩ := hmidpres
  obtain ⟨φ, hφ, hiag⟩ := Q.agrees_Δ
  let p := vertexPt P.Γ
  let q := vertexPt Q.Γ
  have hIbar := I.bar_subset
  have hObar : I.Ω.bar ⊆ V(O.G) := hmid ▸ O.bar₀_subset
  have hQag := agreesWithOArcHomeo_of_drawingAgreesWithOArcHomeo Q.Γ hIbar
    (fun v hv => (vertexEquiv_eq_vertexPt Q.Γ ⟨v, hv⟩).symm) hiag
  have hPag := agreesWithOArcHomeo_of_drawingAgreesWithOArcHomeo P.Γ hObar
    (fun v hv => (vertexEquiv_eq_vertexPt P.Γ ⟨v, hv⟩).symm) (hmid ▸ hoag)
  obtain ⟨f, hf, hmatch, hsign⟩ := exists_plane_alignment Q.isClosedDisc_Δ hmidD hφ hψ
    hQag hPag ((vertexPt_injOn Q.Γ).mono hIbar) ((vertexPt_injOn P.Γ).mono hObar)
  have hQΔ : Q.Γ.drawing.U ⊆ Q.Δ := Q.U_subset.trans sdiff_subset
  have hcomp := Q.isClosedDisc_Δ.isCompact.of_isClosed_subset Q.Γ.drawing.isClosed_U hQΔ
  obtain ⟨ΓI, hUI, _, hνI, _, _, _⟩ :=
    GM09.GraphDrawing.transportOn Q.Γ hcomp f.continuous.continuousOn f.injective.injOn
  have hIf : ΓI.drawing.U ⊆ P.Δ₀ := by
    rw [hUI, ← hf]
    exact image_mono hQΔ
  have f_mem {A : Set EuclideanPlane} {x : EuclideanPlane} : f x ∈ f '' A ↔ x ∈ A :=
    ⟨fun ⟨y, hy, he⟩ => f.injective he ▸ hy, mem_image_of_mem f⟩
  have f_bd {D : Set EuclideanPlane} (hD : IsClosedDisc D) :
      subBd (f '' D) = f '' subBd D := by
    obtain ⟨hd, hb⟩ := GM19.homeo_image_disc f hD
    rw [subBd_eq_discBd_plane hd, subBd_eq_discBd_plane hD, hb]
  have at_rim {x : EuclideanPlane} (hx : x ∈ ΓI.drawing.U) (hb : x ∈ subBd P.Δ₀) :
      ∃ v ∈ I.Ω.bar, p v = x := by
    rw [hUI] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← hf, f_bd Q.isClosedDisc_Δ, f_mem] at hb
    have hm : y ∈ Q.Γ.drawing.U ∩ subBd Q.Δ := ⟨hy, hb⟩
    rw [hQrim] at hm
    obtain ⟨v, hv, hqv⟩ := mem_iUnion₂.mp hm
    rw [vertexSet_eq_vertexPt Q.Γ (hIbar hv), mem_singleton_iff] at hqv
    exact ⟨v, hv, (hmatch v hv).symm.trans (congrArg f hqv.symm)⟩
  let ν (v : V) := if v ∈ V(O.G) then p v else f (q v)
  have hνO {v : V} (hv : v ∈ V(O.G)) : ν v = p v := ite_eq_left hv
  have hνI' {v : V} (hv : v ∈ V(I.G)) : ν v = f (q v) := by
    by_cases hvO : v ∈ V(O.G)
    · exact (hνO hvO).trans (hmatch _ (hcommon ▸ ⟨hvO, hv⟩)).symm
    · exact ite_eq_right hvO
  have hPO : ∀ v : V(O.G), (P.Γ.iso.vertexEquiv v).val = ν v := fun v =>
    (vertexEquiv_eq_vertexPt P.Γ v).trans (hνO v.2).symm
  have hPI : ∀ v : V(I.G), (ΓI.iso.vertexEquiv v).val = ν v := fun v =>
    (hνI v).trans (congrArg f (vertexEquiv_eq_vertexPt Q.Γ v)) |>.trans (hνI' v.2).symm
  have common_rim {x : EuclideanPlane} (ho : x ∈ P.Γ.drawing.U) (hi : x ∈ ΓI.drawing.U) :
      x ∈ subBd P.Δ₀ := by
    rw [subBd_eq_diff_interior_of_isClosed hmidD.isCompact.isClosed]
    exact ⟨hIf hi, (P.U_subset ho).2⟩
  have pointI {v : V} (hv : v ∈ V(I.G)) : ν v ∈ ΓI.drawing.U :=
    hPI ⟨v, hv⟩ ▸ ΓI.drawing.V_subset_U (ΓI.iso.vertexEquiv ⟨v, hv⟩).2
  have pointO {v : V} (hv : v ∈ V(O.G)) : ν v ∈ P.Γ.drawing.U :=
    (hνO hv).symm ▸ vertexPt_mem_U P.Γ hv
  have inj : InjOn ν V(M.G) := by
    have mixed {u v : V} (hu : u ∈ V(O.G)) (hv : v ∈ V(I.G)) (he : ν u = ν v) : u = v := by
      obtain ⟨w, hw, hwp⟩ := at_rim (pointI hv) (common_rim (he ▸ pointO hu) (pointI hv))
      have huw := vertexPt_injOn P.Γ hu (hObar hw) ((hνO hu).symm.trans (he.trans hwp.symm))
      have hwv := vertexPt_injOn Q.Γ (hIbar hw) hv (f.injective
        ((hmatch w hw).trans (hwp.trans (hνI' hv))))
      exact huw.trans hwv
    intro u hu v hv he
    rcases (hsep.2.2.1.symm ▸ hu : u ∈ V(O.G) ∪ V(I.G)) with hu | hu <;>
      rcases (hsep.2.2.1.symm ▸ hv : v ∈ V(O.G) ∪ V(I.G)) with hv | hv
    · exact vertexPt_injOn P.Γ hu hv ((hνO hu).symm.trans (he.trans (hνO hv)))
    · exact mixed hu hv he
    · exact (mixed hv hu he.symm).symm
    · exact vertexPt_injOn Q.Γ hu hv (f.injective ((hνI' hu).symm.trans (he.trans (hνI' hv))))
  have meet : P.Γ.drawing.U ∩ ΓI.drawing.U ⊆ ν '' (V(O.G) ∩ V(I.G)) := by
    rintro x ⟨ho, hi⟩
    obtain ⟨v, hv, hx⟩ := at_rim hi (common_rim ho hi)
    exact ⟨v, hcommon.symm ▸ hv, (hνO (hObar hv)).trans hx⟩
  obtain ⟨Γ, hU, hν⟩ := GM09.GraphDrawing.glue hsep.1 hsep.2.1 hsep.2.2.1 hsep.2.2.2.1
    hsep.2.2.2.2 inj P.Γ ΓI hPO hPI meet
  have hpt {v : V} (hv : v ∈ V(M.G)) : graphDrawingVertexSet Γ v = {ν v} := by
    rw [graphDrawingVertexSet_eq_singleton Γ hv, hν ⟨v, hv⟩]
  have hOpoint {v : V} (hv : v ∈ V(O.G)) :
      graphDrawingVertexSet Γ v = graphDrawingVertexSet P.Γ v := by
    rw [hpt (hsep.1.vertexSet_mono hv), hνO hv, vertexSet_eq_vertexPt P.Γ hv]
  have hIpoint {v : V} (hv : v ∈ V(I.G)) :
      graphDrawingVertexSet Γ v = f '' graphDrawingVertexSet Q.Γ v := by
    rw [hpt (hsep.2.1.vertexSet_mono hv), hνI' hv, vertexSet_eq_vertexPt Q.Γ hv, image_singleton]
  let D := f '' Q.Δ₀
  have hDsub : D ⊆ P.Δ₀ := hf ▸ image_mono Q.Δ₀_subset_Δ
  have hUsub : Γ.drawing.U ⊆ P.Δ \ interior D := by
    rw [hU]
    rintro x (hx | hx)
    · exact ⟨(P.U_subset hx).1, fun hi => (P.U_subset hx).2 (interior_mono hDsub hi)⟩
    · refine ⟨P.Δ₀_subset_Δ (hIf hx), ?_⟩
      rw [hUI] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      change f y ∉ interior (f '' Q.Δ₀)
      rw [← f.image_interior, f_mem]
      exact (Q.U_subset hy).2
  have houter_bd (v : V) (hv : v ∈ V(M.G)) :
      graphDrawingVertexSet Γ v ⊆ subBd P.Δ ↔ v ∈ M.Ω.bar := by
    by_cases ho : v ∈ V(O.G)
    · rw [hOpoint ho, ← houter]
      exact P.mem_bd_Δ_iff v ho
    have hi : v ∈ V(I.G) := (hsep.2.2.1.symm ▸ hv : v ∈ V(O.G) ∪ V(I.G)).resolve_left ho
    refine iff_of_false (fun hb => ?_) (fun hb => ho (O.bar_subset (houter.symm ▸ hb)))
    have hpt' : ν v ∈ subBd P.Δ := hb ((hpt hv).symm ▸ mem_singleton _)
    have hseam := inter_subBd_subset_subBd P.Δ₀_subset_Δ ⟨hIf (pointI hi), hpt'⟩
    obtain ⟨w, hw, hwv⟩ := at_rim (pointI hi) hseam
    have he : w = v := inj (hsep.1.vertexSet_mono (hObar hw)) hv ((hνO (hObar hw)).trans hwv)
    exact ho (he ▸ hObar hw)
  have hinner_bd (v : V) (hv : v ∈ V(M.G)) :
      graphDrawingVertexSet Γ v ⊆ subBd D ↔ v ∈ M.Ω₀.bar := by
    by_cases hi : v ∈ V(I.G)
    · rw [← hinner]
      rcases Q.agrees_Δ₀ with ⟨he, hemp⟩ | ⟨hd, _, _, _⟩
      · have hD : D = ∅ := by simp [D, he]
        simp [hD, subBd, hpt hv, hemp]
      · rw [hIpoint hi, show subBd D = f '' subBd Q.Δ₀ from f_bd hd,
          image_subset_image_iff f.injective]
        exact Q.mem_bd_Δ₀_iff v hi
    have ho : v ∈ V(O.G) := (hsep.2.2.1.symm ▸ hv : v ∈ V(O.G) ∪ V(I.G)).resolve_right hi
    refine iff_of_false (fun hb => ?_) (fun hb => hi (I.bar₀_subset (hinner.symm ▸ hb)))
    have hd : IsClosedDisc Q.Δ₀ := by
      rcases Q.agrees_Δ₀ with ⟨he, _⟩ | ⟨hd, _, _, _⟩
      · exfalso
        have hD : D = ∅ := by simp [D, he]
        simp [hD, subBd, hpt hv] at hb
      · exact hd
    have hx : ν v ∈ f '' subBd Q.Δ₀ := f_bd hd ▸ hb ((hpt hv).symm ▸ mem_singleton _)
    obtain ⟨y, hy, hyv⟩ := hx
    have hyD := discBd_subset Q.Δ₀ ((subBd_eq_discBd_plane hd) ▸ hy)
    have hνmid : ν v ∈ subBd P.Δ₀ := by
      rw [subBd_eq_diff_interior_of_isClosed hmidD.isCompact.isClosed]
      exact ⟨hDsub ⟨y, hyD, hyv⟩, (P.U_subset (pointO ho)).2⟩
    rw [← hf, f_bd Q.isClosedDisc_Δ, ← hyv, f_mem] at hνmid
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp (hQhole ⟨hyD, hνmid⟩)
    rw [vertexSet_eq_vertexPt Q.Γ (hIbar hw), mem_singleton_iff] at hyw
    exact hi ((inj (hsep.2.1.vertexSet_mono (hIbar hw)) hv
      ((hνI' (hIbar hw)).trans ((congrArg f hyw).symm.trans hyv))) ▸ hIbar hw)
  obtain ⟨α, hα, hα'⟩ := P.agrees_Δ
  refine ⟨Γ, P.Δ, D, P.isClosedDisc_Δ, hDsub.trans P.Δ₀_subset_Δ, hUsub, houter_bd, hinner_bd,
    ⟨α, hα, ?_⟩, ?_⟩
  · rw [← houter]
    exact drawing_agreement_of_vertex_images (f := id) (by rw [image_id]) (fun _ => rfl)
      (fun v hv => by rw [image_id]; exact hOpoint (O.bar_subset hv)) hα'
  rcases Q.agrees_Δ₀ with ⟨he, hempty⟩ | ⟨hd, β, hβ, hβ'⟩
  · exact Or.inl ⟨by simp [D, he], hinner ▸ hempty⟩
  · obtain ⟨β', hc, hp⟩ := hsign hd hβ
    refine Or.inr ⟨(GM19.homeo_image_disc f hd).1, β', hc, ?_⟩
    rw [← hinner]
    exact drawing_agreement_of_vertex_images (f_bd hd) hp
      (fun v hv => hIpoint (I.bar₀_subset hv)) hβ'

end Paper2.ExtKNTW18
