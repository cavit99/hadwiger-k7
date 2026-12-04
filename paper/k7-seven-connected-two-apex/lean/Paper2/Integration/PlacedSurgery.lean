module

public import Paper2.Integration.SurfaceModels
public import Paper2.HighTangle.VortexHandoff
public import Paper2.Surfaces.Exclusion

@[expose] public section

namespace Paper2.Integration

open Set SimpleGraph GraphMinor Surfaces

def sectionThreeHostTangle {n : ℕ} {G : SimpleGraph (Fin n)}
    (T : HighTangle.HostTangle G) : Surfaces.HostTangle G :=
  ⟨T.order, T.orientation, T.isTangle⟩

/-- Section 4 retains the very same placed arrangement for the surface
test and for the subsequent vortex cuts. -/
structure PlacedHostArrangement {n : ℕ} (G : SimpleGraph (Fin n))
    (T : HighTangle.HostTangle G) where
  vortices : ℕ
  depth : ℕ
  placed : DT2014PlacedArrangement G (sectionThreeHostTangle T) vortices depth

def placedArrangementProjection : HighTangle.ArrangementProjection where
  Arrangement := PlacedHostArrangement
  originalApices A := A.placed.apices
  respectfulOrder A := A.placed.respectful.order
  isSphere A := A.placed.surface = .sphere
  typeBound A p k := A.depth ≤ p ∧ A.vortices ≤ k
  vorticesSeparated A r := r ≤ A.placed.spacing
  vorticesSeparated_mono := by
    intro _ _ _ _ _ _ h hs
    exact h.trans hs

theorem placedProjection_of_DT2014 (hDT : DT2014_28Placed) :
    HighTangle.DT2014_28_projection placedArrangementProjection := by
  obtain ⟨k, p, choose⟩ := hDT
  refine ⟨k, max 1 p, le_max_left _ _, ?_⟩
  intro φ hmono hpos
  obtain ⟨Θ, α, hα, h⟩ := choose φ hmono hpos
  refine ⟨Θ, α, hα, ?_⟩
  intro n G T hΘ hf
  obtain ⟨C, hA, hr, hs⟩ := h G (sectionThreeHostTangle T) hΘ hf
  exact ⟨⟨k, p, C⟩, ⟨le_max_right _ _, le_rfl⟩, hA, hr, hs⟩

theorem placedSphereOnly_of_theorem_3_8
    (h : ∃ θ : ℕ, 1 ≤ θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V)
      (C : ArrangementSkeleton G), IsSevenConnected G → ¬ HasK7Minor G →
      θ ≤ C.respectful.order → C.surface = .sphere) :
    HighTangle.SphereOnlyTangle placedArrangementProjection := by
  obtain ⟨θ, hθ, h⟩ := h
  refine ⟨θ, hθ, ?_⟩
  intro n G hc hf T A hr
  exact h G A.placed.skeleton hc hf hr

def sphericalCutOfVortexCut {n a u b h : ℕ} {G : SimpleGraph (Fin n)}
    {T : HighTangle.HostTangle G} {A : Set (Fin n)}
    (D : VortexCutResult (sectionThreeHostTangle T) .sphere A a u b h)
    (hPosition : D.VerticesInCoreOrFaces) :
    HighTangle.SphericalCut T A a u b h where
  apices := D.A₁
  vertices := D.W
  disjoint := D.disjoint
  original_apices := D.apices_subset
  apex_bound := D.apices_card
  drawing := surfaceGraphDrawing D.embedding
  coreVertices := D.core.vertices
  core_subset := D.core_subset
  coreGraph := D.core.graph
  core_literal := D.core.literal
  coreDrawing := surfaceGraphDrawing D.core.drawing
  same_vertex := D.same_vertices
  same_edge := D.same_edges
  connected := D.connected
  respectfulOrder := D.respectful.order
  orientation := D.respectful.orientation
  respectful := ⟨D.cellular, D.respectful.tangle, D.respectful.respectful⟩
  order_bound := D.order_bound
  conformal := D.conformal
  contacts := D.contacts
  contacts_subset := D.contacts_subset
  contacts_bound := D.contacts_card
  contacts_cover := D.contacts_cover
  major := D.major
  major_original := D.major_subset
  major_bound := by simpa using D.major_card
  designated := D.designated
  designated_faces := D.designated_faces
  designated_bound := D.designated_card
  interior_core := by
    intro Δ _ _ _ hAvoid x hx
    rcases hPosition x with hc | ⟨f,hf,hxF⟩
    · exact hc
    · exact (Set.disjoint_left.mp (hAvoid f hf) (interior_subset hx) hxF).elim
  disc_portion := by
    intro Δ hΔ B hB hD x hx y hxM hyM hxy
    exact D.disc_portion hΔ.isClosed hB hD x hx hxM hyM hxy

theorem placedVortexSurgery_of_inputs (ext : SurfaceExternalInputs)
    (h32 : DT2014_32Statement) (h28 : TWLemma28) (h31 : TWLemma31) :
    HighTangle.VortexSurgery placedArrangementProjection := by
  obtain ⟨c, _, makeCut⟩ := exists_vortex_cut_of_placed ext h32 h28 h31
  intro k p _ a
  let a₁ := vortexCutApexBound k p c a
  refine ⟨a₁, 291 * 2 ^ a₁, vortexCutFaceBound k a, ?_⟩
  intro h _
  let := (surfaceKind_closed .sphere).2.1
  let := surfaceKind_connected .sphere
  obtain ⟨b₀, hb₀, cut⟩ := makeCut .sphere (surfaceKind_closed .sphere) (by decide) k p a h
  refine ⟨b₀, hb₀, ?_⟩
  intro n G T hc hf A htype hs hA hr hspace
  rcases A with ⟨k', p', C⟩
  change C.surface = .sphere at hs
  have mkCut (D : DT2014PlacedArrangement G (sectionThreeHostTangle T) k' p')
      (he : D.surface = .sphere)
      (hA : D.apices.ncard ≤ a) (hr : b₀ ≤ D.respectful.order) (hspace : b₀ ≤ D.spacing) :
      ∃ S : VortexCutResult (sectionThreeHostTangle T) .sphere D.apices a₁ (291 * 2 ^ a₁)
        (vortexCutFaceBound k a) h, S.VerticesInCoreOrFaces := by
    cases D with
    | mk surface t2 conn hclosed apices I finiteI S ordinary P hk hcell τ d hm spacing hsep depth
        M hroot howner hconf =>
      change surface = .sphere at he
      subst surface
      let : Finite I := finiteI
      refine cut P τ d hc hf hA (hk.trans htype.2) hm hr
        (fun i hi j hj hij => hspace.trans (hsep i hi j hj hij))
        P.covers_vertices ?_ P.linked ?_ M hroot howner hconf
      · intro i hi
        rcases P.repr_ordinary i hi with ⟨x, he, _⟩ | ⟨he, _⟩ | ⟨he, _, _, _⟩
        · simp [he]
        · omega
        · omega
      · intro i hi
        obtain ⟨Ω, hbar, hnat, hdepth⟩ := depth i hi
        exact ⟨Ω, hbar, hnat, fun _ _ ha hb hd m L hL =>
          (hdepth _ _ ha hb hd m L hL).trans htype.1⟩
  obtain ⟨D,hPos⟩ := mkCut C hs hA hr hspace
  exact ⟨sphericalCutOfVortexCut D hPos⟩

end Paper2.Integration
