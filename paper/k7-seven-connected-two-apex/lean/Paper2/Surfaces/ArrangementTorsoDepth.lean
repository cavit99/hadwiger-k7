module

public import Paper2.Surfaces.ArrangementTorsoCollar
import GraphMinor.Compute.Algorithm99TransportSociety

/-! Transport the distinguished society depth unchanged when its vertex
labels are restricted to a placed torso collar. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set GM09 GM14 GraphMinor.Transport

private theorem depth_relabel {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}
    (e : H ≃g G) {Ω : CyclicPerm V} {d : ℕ} (h : twDepthAtMost G Ω d) :
    twDepthAtMost H (relabelCyclicPerm e.symm.toEquiv.toEmbedding Ω) d := by
  let f := e.symm.toEquiv.toEmbedding
  let Ω' := relabelCyclicPerm f Ω
  intro A' B' hA' hB' hDis m L hAvoid
  let A := f ⁻¹' A'
  let B := f ⁻¹' B'
  have hSegment {X : Set U} (hX : twSegment Ω' X) : twSegment Ω (f ⁻¹' X) := by
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,he⟩ := hX.1 hx
      exact f.injective he ▸ hy
    · intro a b c d ha hc hb hd hClock
      apply hX.2 ha hc hb hd
      exact (isClockwiseSeq_relabelCyclicPerm_iff f Ω [a,b,c,d]).mpr hClock
  let L₀ : TWLinkage G A B m := {
    first := fun i => e (L.first i)
    last := fun i => e (L.last i)
    path := fun i => (L.path i).map e.toHom
    isPath := fun i => (Walk.isPath_map_iff_of_injective e.injective).mpr (L.isPath i)
    first_mem := fun i => by
      change f (e (L.first i)) ∈ A'
      rw [show f (e (L.first i)) = L.first i from e.symm_apply_apply _]
      exact L.first_mem i
    last_mem := fun i => by
      change f (e (L.last i)) ∈ B'
      rw [show f (e (L.last i)) = L.last i from e.symm_apply_apply _]
      exact L.last_mem i
    disjoint := by
      intro i j hij
      refine Set.disjoint_left.mpr ?_
      intro p hp hq
      change p ∈ ((L.path i).map e.toHom).support at hp
      change p ∈ ((L.path j).map e.toHom).support at hq
      rw [Walk.support_map] at hp hq
      obtain ⟨x,hx,hxp⟩ := List.mem_map.mp hp
      obtain ⟨y,hy,hyp⟩ := List.mem_map.mp hq
      exact Set.disjoint_left.mp (L.disjoint hij) hx ((e.injective (hxp.trans hyp.symm)).symm ▸ hy) }
  refine h A B (hSegment hA') (hSegment hB') (hDis.preimage f) m L₀ ?_
  intro i p hp
  have hP : p ∈ ((L.path i).map e.toHom).support := hp.1
  rw [Walk.support_map] at hP
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hP
  have hX : x ∈ Ω'.bar := ⟨e x,hp.2,e.symm_apply_apply x⟩
  exact (hAvoid i ⟨hx,hX⟩).imp (congrArg e) (congrArg e)

private theorem order_relabel {U V S : Type} [TopologicalSpace S] {p : V → S}
    {Ω : CyclicPerm V} {C : Set S} (e : U ≃ V) (h : IsNaturalOrderFrom p Ω C) :
    IsNaturalOrderFrom (p ∘ e) (relabelCyclicPerm e.symm.toEmbedding Ω) C := by
  let f := e.symm.toEmbedding
  obtain ⟨hC,φ,hφ,hClock⟩ := h
  refine ⟨hC,φ,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change p (e (e.symm x)) ∈ C
    rw [e.apply_symm_apply]
    exact hφ x hx
  · intro a b c h
    obtain ⟨x,y,z,hx,hy,hz,hxyz⟩ := exists_of_isClockwise3_relabelCyclicPerm f Ω h
    have ha : x = e a := by rw [← hx]; exact (e.apply_symm_apply x).symm
    have hb : y = e b := by rw [← hy]; exact (e.apply_symm_apply y).symm
    have hc : z = e c := by rw [← hz]; exact (e.apply_symm_apply z).symm
    exact hClock _ _ _ (ha ▸ hb ▸ hc ▸ hxyz)

namespace ApexSegregation.Placed.TorsoCrossingDrawing

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
  {P : S.Placed ordinary s} (F : P.TorsoCrossingDrawing)

/-- The collar society has the same boundary order and transaction bound
as the original distinguished society. -/
theorem collar_depthAtMost {Γ : Set s.Space} {i : {i : I // i ∉ ordinary}}
    (hIn : P.disc i.val ⊆ Γ)
    (C : TWVortexCollar s.Space (F.drawing.regionGraph Γ).verts (F.drawing.regionGraph Γ).coe)
    (hC : C.society = F.collarSociety Γ i.val) (hV : C.vortex = P.disc i.val)
    (hPoint : ∀ x, C.point x = F.drawing.point x.val) {d : ℕ}
    (hDepth : ∃ Ω : CyclicPerm (S.society i.val).verts,
      Ω.bar = (F.society i).point ⁻¹' discBd (P.disc i.val) ∧
      IsNaturalOrderFrom (F.society i).point Ω (discBd (P.disc i.val)) ∧
      twDepthAtMost (S.society i.val).coe Ω d) : C.DepthAtMost d := by
  let E := F.collarSocietyIso Γ i hIn
  obtain ⟨Ω,hBar,hOrder,hD⟩ := hDepth
  rw [TWVortexCollar.DepthAtMost,hC,hV]
  have hPosition : (C.point ∘ Subtype.val : (F.collarSociety Γ i.val).verts → s.Space) =
      (F.society i).point ∘ E := by
    funext x
    exact (hPoint x.val).trans (F.society_position i (E x))
  rw [hPosition]
  refine ⟨relabelCyclicPerm E.symm.toEquiv.toEmbedding Ω,?_,
    order_relabel E.toEquiv hOrder,depth_relabel E hD⟩
  rw [relabelCyclicPerm_bar,hBar]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (F.society i).point (E (E.symm y)) ∈ discBd (P.disc i.val)
    rwa [E.apply_symm_apply]
  · intro hx
    exact ⟨E x,hx,E.symm_apply_apply x⟩

end ApexSegregation.Placed.TorsoCrossingDrawing
end Paper2.Surfaces
