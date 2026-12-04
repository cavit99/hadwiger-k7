module

public import Paper2.HighTangle.ReceiverBoundary
public import Paper2.HighTangle.ReceiverGluingCore
import GraphMinor.GM09.RuralClean

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.Surface GraphMinor.GM09 Set Function Graph

variable {V E S : Type} [TopologicalSpace S] [T2Space S]

/-- A rural receiver exterior can be realigned and glued to the receiver
interior in its existing drawing. The same construction works for a
rural neighbourhood retained when taking a planar truncation. -/
theorem receiver_glue_rural_neighborhood_with_image {K J : Graph V E} {N : Neighborhood V E}
    [Nonempty S] (inside : GraphDrawing K S) (hrural : N.IsRural)
    (hK : K ≤ J) (hN : N.G ≤ J) (hv : V(K) ∪ V(N.G) = V(J))
    (he : E(K) ∪ E(N.G) = E(J)) (hd : Disjoint E(K) E(N.G))
    (hshared : V(K) ∩ V(N.G) = N.Ω.bar)
    (A : Set S) {B : Set S} (hB : IsClosedDisc B)
    (hin : inside.drawing.U ⊆ A) (hab : A ∩ B ⊆ discBd B)
    {ν : V → S} {φ : Circle ≃ₜ discBd B}
    (hregister : ∀ v : V(K), (inside.iso.vertexEquiv v).val = ν v.val)
    (horder : AgreesWithOArcHomeo ν N.Ω (discBd B) φ) :
    ∃ (P : Presentation N) (outside : GraphDrawing N.G S) (joint : GraphDrawing J S)
      (f : EuclideanPlane → S),
      outside.drawing.U ⊆ B ∧ joint.drawing.U = inside.drawing.U ∪ outside.drawing.U ∧
      (∀ v : V(K), (joint.iso.vertexEquiv ⟨v.val, hK.vertexSet_mono v.2⟩).val =
        (inside.iso.vertexEquiv v).val) ∧
      ContinuousOn f P.Δ ∧ InjOn f P.Δ ∧ MapsTo f P.Δ B ∧ outside.drawing.U = f '' P.Γ.drawing.U ∧
      ∀ v : V(N.G), (joint.iso.vertexEquiv ⟨v.val, hN.vertexSet_mono v.2⟩).val =
        f (vertexPt P.Γ v.val) := by
  classical
  have νinj : InjOn ν V(K) := by
    intro x hx y hy eq
    exact congrArg Subtype.val (inside.iso.vertexEquiv.injective
      (Subtype.ext ((hregister ⟨x, hx⟩).trans (eq.trans (hregister ⟨y, hy⟩).symm))))
  have bar_K : N.Ω.bar ⊆ V(K) := hshared ▸ inter_subset_left
  obtain ⟨P, hclean, _, _⟩ := hrural.exists_clean
  obtain ⟨ψ, _, hψ⟩ := P.agrees_Δ
  let η := vertexPt P.Γ
  have hψ' : AgreesWithOArcHomeo η N.Ω (subBd P.Δ) ψ := by
    constructor
    · intro v hv
      exact hψ.1 v hv ((vertexSet_eq_vertexPt P.Γ (N.bar_subset hv)).symm ▸ mem_singleton _)
    · intro x y z hcw
      obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := hψ.2 x y z hcw
      have hbar := hcw.2.1
      refine ⟨a, b, c, hab, hbc, hca, ?_, ?_, ?_⟩
      · exact mem_singleton_iff.1 (vertexSet_eq_vertexPt P.Γ (N.bar_subset (hbar x (by simp))) ▸ ha)
      · exact mem_singleton_iff.1 (vertexSet_eq_vertexPt P.Γ (N.bar_subset (hbar y (by simp))) ▸ hb)
      · exact mem_singleton_iff.1 (vertexSet_eq_vertexPt P.Γ (N.bar_subset (hbar z (by simp))) ▸ hc)
  obtain ⟨e₀, he₀⟩ := receiver_match_society_boundaries hψ' horder
    ((vertexPt_injOn P.Γ).mono N.bar_subset) (νinj.mono bar_K)
  have hbP : subBd P.Δ = discBd P.Δ := subBd_eq_discBd_plane P.isClosedDisc_Δ
  let e : discBd P.Δ ≃ₜ discBd B := (Homeomorph.setCongr hbP.symm).trans e₀
  refine ⟨P, ?_⟩
  apply receiver_glue_registered_presentation_with_image inside P hclean hK hN hv he hd hshared
    A hB hin hab e hregister
  intro v hv z hz
  have h : (Homeomorph.setCongr hbP.symm) z = (⟨η v, hψ'.1 v hv⟩ : subBd P.Δ) := Subtype.ext hz
  change (e₀ ((Homeomorph.setCongr hbP.symm) z)).val = ν v
  rw [h]
  exact he₀ v hv

/-- A rural receiver exterior can be glued to the interior with all
original receiver vertices still at their exact positions. -/
theorem receiver_glue_rural_neighborhood {K J : Graph V E} {N : Neighborhood V E}
    [Nonempty S] (inside : GraphDrawing K S) (hrural : N.IsRural)
    (hK : K ≤ J) (hN : N.G ≤ J) (hv : V(K) ∪ V(N.G) = V(J))
    (he : E(K) ∪ E(N.G) = E(J)) (hd : Disjoint E(K) E(N.G))
    (hshared : V(K) ∩ V(N.G) = N.Ω.bar)
    (A : Set S) {B : Set S} (hB : IsClosedDisc B)
    (hin : inside.drawing.U ⊆ A) (hab : A ∩ B ⊆ discBd B)
    {ν : V → S} {φ : Circle ≃ₜ discBd B}
    (hregister : ∀ v : V(K), (inside.iso.vertexEquiv v).val = ν v.val)
    (horder : AgreesWithOArcHomeo ν N.Ω (discBd B) φ) :
    ∃ (outside : GraphDrawing N.G S) (joint : GraphDrawing J S),
      outside.drawing.U ⊆ B ∧ joint.drawing.U = inside.drawing.U ∪ outside.drawing.U ∧
      ∀ v : V(K), (joint.iso.vertexEquiv ⟨v.val, hK.vertexSet_mono v.2⟩).val =
        (inside.iso.vertexEquiv v).val := by
  obtain ⟨_, outside, joint, _, out, glued, registered, _⟩ :=
    receiver_glue_rural_neighborhood_with_image inside hrural hK hN hv he hd hshared A hB hin hab
      hregister horder
  exact ⟨outside, joint, out, glued, registered⟩

end Paper2.HighTangle
