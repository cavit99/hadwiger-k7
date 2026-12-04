module

public import Paper2.ExtNT2016.AllocatedSocieties
public import Paper2.ExtNT2016.FaceGluing

@[expose] public section

namespace Paper2.ExtNT2016

open Set Graph SimpleGraph GraphMinor Surface Topology OrdinaryPinwheel

variable {V : Type} [Finite V] {G : SimpleGraph V} {S : LadderSubdivision G}

/-- A spherical drawing of the ladder carrier together with the
closed face discs and the orders of their boundary vertices. -/
structure LadderFaceDrawing (S : LadderSubdivision G) (SurfaceType : Type) [TopologicalSpace SurfaceType] [Nonempty SurfaceType] where
  frame : GraphDrawing (ladderFrameSociety S).G SurfaceType
  disc : LadderFace → Set SurfaceType
  closedDisc : ∀ F, IsClosedDisc (disc F)
  order : ∀ F : LadderFace, ∃ φ : Circle ≃ₜ discBd (disc F),
    GM09.AgreesWithOArcHomeo (faceFramePoint frame) (F.order S) (discBd (disc F)) φ
  frame_meet : ∀ F, frame.drawing.U ∩ disc F ⊆ discBd (disc F)
  discs_meet : ∀ F J, F ≠ J → disc F ∩ disc J ⊆ discBd (disc F) ∩ discBd (disc J)

variable {SurfaceType : Type} [TopologicalSpace SurfaceType] [T2Space SurfaceType] [Nonempty SurfaceType]

/-- Rurality of every patch extends a drawing of the ladder across
its face discs. Each chord is drawn in the patch that owns it. -/
theorem planar_of_rural_ladder_patches (hSurface : IsClosedSurface SurfaceType) (hSphere : IsSphere SurfaceType)
    (D : LadderFaceDrawing S SurfaceType) (A : FaceAllocation S)
    (hR : ∀ F, (A.patchSociety F).IsRuralSociety) : IsPlanar G := by
  classical
  let P := GM09.Society V (Sym2 V)
  let frame := ladderFrameSociety S
  let lookup (Q : P) : LadderFace :=
    if h : ∃ F, A.patchSociety F = Q then Classical.choose h else .rim 0
  have hlookup (Q : P) (hQ : Q ∈ A.societies) (hne : Q ≠ frame) :
      A.patchSociety (lookup Q) = Q := by
    have h : ∃ F, A.patchSociety F = Q := ((A.mem_societies_iff Q).mp hQ).resolve_left hne
    simpa only [lookup, dite_eq_left h] using Classical.choose_spec h
  let disc (Q : P) := D.disc (lookup Q)
  have hΓ := exists_drawing_of_rural_patches A.societies_form_segregation frame
    A.frame_mem_societies D.frame disc
  obtain ⟨Γ⟩ := hΓ (by
    intro Q hQ hn
    rw [← hlookup Q hQ hn, A.patchSociety_bar, ladderFrameSociety_verts]
    exact (lookup Q).boundary_subset S) (by
      intro Q hQ hn
      rw [← hlookup Q hQ hn]
      exact hR _) (fun Q _ _ => D.closedDisc (lookup Q)) (by
      intro Q hQ hn
      have he : Q.Ω = (lookup Q).order S :=
        (congrArg (fun R : P => R.Ω) (hlookup Q hQ hn)).symm.trans
          (A.patchSociety_order (lookup Q))
      rw [he]
      exact D.order _) (fun Q _ _ => D.frame_meet (lookup Q)) (by
      intro Q hQ R hR hnQ hnR hQR
      apply D.discs_meet
      intro h
      exact hQR ((hlookup Q hQ hnQ).symm.trans (h ▸ hlookup R hR hnR)))
  exact planar_of_sphere_drawing hSurface hSphere Γ

/-- For a drawn ladder in a four-connected host, the bridge allocation
gives either a planar drawing, a jump, a local triad, or a cross on one
of the assigned faces. -/
theorem planar_or_ladder_obstruction (hSurface : IsClosedSurface SurfaceType) (hSphere : IsSphere SurfaceType)
    (D : LadderFaceDrawing S SurfaceType) (hG : IsKConnected 4 G) :
    IsPlanar G ∨ LadderJump S ∨ (∃ C : LadderComponent S, LocalTriadFeet S (componentAttachments S C)) ∨
      ∃ (A : FaceAllocation S) (F : LadderFace) (Q₁ Q₂ : Graph V (Sym2 V)),
        (A.patchSociety F).IsCross Q₁ Q₂ := by
  classical
  rcases jump_or_triad_or_faceAllocation S with h | h | hA
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨A⟩ := hA
    by_cases h : ∃ (F : LadderFace) (Q₁ Q₂ : Graph V (Sym2 V)), (A.patchSociety F).IsCross Q₁ Q₂
    · obtain ⟨F, Q₁, Q₂, h⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨A, F, Q₁, Q₂, h⟩))
    · refine Or.inl (planar_of_rural_ladder_patches hSurface hSphere D A ?_)
      exact fun F => (A.patchSociety_rural_or_cross F hG).resolve_right
        (fun ⟨Q₁, Q₂, hx⟩ => h ⟨F, Q₁, Q₂, hx⟩)

end Paper2.ExtNT2016
