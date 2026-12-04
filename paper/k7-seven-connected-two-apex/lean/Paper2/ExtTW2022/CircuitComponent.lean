module

public import Paper2.ExtTW2022.GroundedRerouting
import GraphMinor.GM08.Section8Defs
import GraphMinor.GM11.OArcCircuit
import GraphMinor.GM11.Regions
import GraphMinor.GM12.Section3AmbientTransfer
import GraphMinor.GM12.Section3SubspaceArcs
import GraphMinor.GM14.Section5
import GraphMinor.Surface.CutComp

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.Surface Set Topology

private theorem isClosedSurface_connectedComponent {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (v : S) : IsClosedSurface (connectedComponent v) := by
  let : LocallyConnectedSpace S := GM11.IsClosedSurface.locallyConnectedSpace hS
  let : CompactSpace S := hS.1
  exact ⟨isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact, inferInstance,
    fun x => (isInteriorPoint_sub isOpen_connectedComponent).mpr (hS.2.2 x.val)⟩

private theorem circuit_from_closed_subspace {S : Type} [TopologicalSpace S]
    {C : Set S} (hC : IsClosed C) {Q : Drawing C} (hQ : Q.IsCircuit) :
    (GM12.drawingFromClosedSubspace C hC Q).IsCircuit := by
  let B := GM12.drawingFromClosedSubspace C hC Q
  let f : C → S := Subtype.val
  let g : Set C → Set S := image f
  have hV (x : C) (hx : x ∈ Q.toGraph.vertexSet) : f x ∈ B.toGraph.vertexSet := by
    change f x ∈ (GM12.drawingFromClosedSubspace C hC Q).V
    rw [GM12.drawingFromClosedSubspace_V]
    exact mem_image_of_mem f hx
  have hL {e : Set C} {x y : C} (hle : Q.toGraph.IsLink e x y) : B.toGraph.IsLink (g e) (f x) (f y) :=
    GM12.isLink_drawingFromClosedSubspace C hC Q hle
  obtain ⟨u, W, hW, hLen, hWV, hWE⟩ := hQ
  refine ⟨f u, GM08.mapGraphWalk f g hV @hL W,
    GM08.mapGraphWalk_isSimpleClosed f g hV @hL Subtype.val_injective.injOn
      (image_injective.mpr Subtype.val_injective).injOn hW, ?_, ?_, ?_⟩
  · rwa [GM08.mapGraphWalk_length f g hV @hL W]
  · rw [GM12.drawingFromClosedSubspace_V, hWV, GM08.mapGraphWalk_support f g hV @hL W]
    ext x
    exact List.mem_map.symm
  · rw [GM12.drawingFromClosedSubspace_E, hWE, GM08.mapGraphWalk_edges f g hV @hL W]
    ext e
    exact List.mem_map.symm

/-- A circle in a drawing contained in a disc is the support of a
circuit, in the original ambient surface. -/
theorem exists_circuit_of_oArc_on_closed_surface {S : Type} [TopologicalSpace S]
    (hS : IsClosedSurface S) {Γ : Drawing S} {D F : Set S} (hD : IsClosedDisc D)
    (hU : Γ.U ⊆ D) (hF : IsOArc F) (hFΓ : F ⊆ Γ.U) :
    ∃ Q : Drawing S, Q.IsCircuit ∧ Q.IsSubdrawing Γ ∧ Q.U = F := by
  let : T2Space S := hS.2.1
  obtain ⟨v, hv⟩ := GM14.IsClosedDisc.nonempty hD
  let C := connectedComponent v
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hC : IsClosed C := isClosed_connectedComponent
  have hDC : D ⊆ C := (GM14.IsClosedDisc.isPreconnected hD).subset_connectedComponent hv
  have hUC : Γ.U ⊆ C := hU.trans hDC
  have hFC := hFΓ.trans hUC
  let Γ' := GM12.drawingInSubspace Γ C hUC
  have hF' := GM12.isOArc_subtype_preimage hFC hF
  have hFΓ' : (Subtype.val : C → S) ⁻¹' F ⊆ Γ'.U := by
    rw [show Γ'.U = _ from GM12.drawingInSubspace_U Γ C hUC]
    exact preimage_mono hFΓ
  obtain ⟨Q, hQ, hQΓ, hQU⟩ := GM11.exists_circuit_of_oArc (N := Γ') hF' hFΓ'
  refine ⟨GM12.drawingFromClosedSubspace C hC Q, circuit_from_closed_subspace hC hQ,
    GM12.drawingFromClosedSubspace_isSubdrawing Γ C hC hUC hQΓ, ?_⟩
  rw [GM12.drawingFromClosedSubspace_U, hQU, Subtype.image_preimage_coe, inter_eq_right.mpr hFC]

/-- Circuit extraction in a closed surface, using the ambient component
containing the disc to carry out the homotopy argument. -/
theorem exists_inside_circuit_of_boundary_homotopy_on_closed_surface {S : Type}
    [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S) (Γ : Drawing S)
    {D F : Set S} (hD : IsClosedDisc D) (hF : IsClosedDisc F) (hFD : F ⊆ D)
    {v : S} (hv : v ∈ discInt F) (hU : Γ.U ⊆ D \ {v})
    (e : Circle ≃ₜ discBd F) (φ : C(Circle, S)) (hφ : range φ ⊆ Γ.U)
    (hHom : ClosedCurvesHomotopicIn (D \ {v})
      ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩ φ) :
    ∃ (Q : Drawing S) (E : Set S), Q.IsCircuit ∧ Q.IsSubdrawing Γ ∧
      IsClosedDisc E ∧ E ⊆ D ∧ discBd E = Q.U ∧ v ∈ discInt E := by
  let C := connectedComponent v
  let : ConnectedSpace C := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hC : IsClosed C := isClosed_connectedComponent
  have hSC : IsClosedSurface C := isClosedSurface_connectedComponent hS v
  let f : C → S := Subtype.val
  have hDC : D ⊆ C := (GM14.IsClosedDisc.isPreconnected hD).subset_connectedComponent (hFD hv.1)
  have hFC : F ⊆ C := hFD.trans hDC
  have hUC : Γ.U ⊆ C := hU.trans (sdiff_subset.trans hDC)
  let D' : Set C := f ⁻¹' D
  let F' : Set C := f ⁻¹' F
  let Γ' := GM12.drawingInSubspace Γ C hUC
  have hΓ'U : Γ'.U = f ⁻¹' Γ.U := GM12.drawingInSubspace_U Γ C hUC
  let v' : C := ⟨v, mem_connectedComponent⟩
  obtain ⟨hD', _⟩ := GM12.isClosedDisc_subtype_preimage hDC hD
  obtain ⟨hF', hFBd⟩ := GM12.isClosedDisc_subtype_preimage hFC hF
  have hFD' : F' ⊆ D' := preimage_mono hFD
  have hv' : v' ∈ discInt F' := by
    refine ⟨hv.1, fun hz => ?_⟩
    rw [hFBd] at hz
    exact hv.2 hz
  have hU' : Γ'.U ⊆ D' \ {v'} := by
    intro z hz
    rw [hΓ'U] at hz
    have h := hU hz
    exact ⟨h.1, fun he => h.2 (congrArg f he)⟩
  have hFBdImg : f '' discBd F' = discBd F := by
    rw [hFBd, Subtype.image_preimage_coe, inter_eq_right.mpr ((discBd_subset F).trans hFC)]
  let k : discBd F' ≃ₜ discBd F :=
    Topology.IsEmbedding.subtypeVal.homeomorphImage (discBd F') |>.trans (Homeomorph.setCongr hFBdImg)
  let e' : Circle ≃ₜ discBd F' := e.trans k.symm
  have he' (x : Circle) : f (e' x).val = (e x).val := congrArg Subtype.val (k.apply_symm_apply (e x))
  let φ' : C(Circle, C) := ⟨fun x => ⟨φ x, hUC (hφ (mem_range_self x))⟩, φ.continuous.subtype_mk _⟩
  have hφ' : range φ' ⊆ Γ'.U := by
    rw [hΓ'U]
    rintro _ ⟨x, rfl⟩
    exact hφ (mem_range_self x)
  have hHom' : ClosedCurvesHomotopicIn (D' \ {v'})
      ⟨fun x => (e' x).val, continuous_subtype_val.comp e'.continuous⟩ φ' := by
    obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hHom
    let ψ' : C(Circle × unitInterval, C) :=
      ⟨fun x => ⟨ψ x, hDC (hψ x).1⟩, ψ.continuous.subtype_mk _⟩
    refine ⟨ψ', fun x => ⟨(hψ x).1, fun he => (hψ x).2 (congrArg f he)⟩, ?_, ?_⟩
    · intro x
      exact Subtype.ext ((hψ0 x).trans (he' x).symm)
    · intro x
      exact Subtype.ext (hψ1 x)
  obtain ⟨Q', E', hQ', hQΓ', hE', hED', hEBd', hvE'⟩ :=
    exists_inside_circuit_of_boundary_homotopy hSC Γ' hD' hF' hFD' hv' hU' e' φ' hφ' hHom'
  obtain ⟨hE, hEBd⟩ := GM12.isClosedDisc_subtype_image hE'
  refine ⟨GM12.drawingFromClosedSubspace C hC Q', f '' E', circuit_from_closed_subspace hC hQ',
    GM12.drawingFromClosedSubspace_isSubdrawing Γ C hC hUC hQΓ', hE, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hED' hz
  · rw [hEBd, hEBd', GM12.drawingFromClosedSubspace_U]
  · refine ⟨mem_image_of_mem f hvE'.1, fun hz => ?_⟩
    rw [hEBd] at hz
    obtain ⟨x, hx, he⟩ := hz
    exact hvE'.2 (Subtype.val_injective (show f x = f v' from he) ▸ hx)

end Paper2.ExtTW2022
