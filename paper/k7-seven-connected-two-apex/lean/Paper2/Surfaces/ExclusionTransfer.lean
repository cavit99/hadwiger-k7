module

public import Paper2.Surfaces.External

/-! The transfer from fixed triangulation obstructions to the surface
restriction on the linked skeleton. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

/-- The conclusion of Theorem 3.2, before imposing the degree condition. -/
def KleinTriangulationExclusion : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (D : SimpleDrawing .klein T),
    Triangulates D ∧ IsKConnected 4 T ∧
    ∀ {V : Type} [Finite V] (G : SimpleGraph V), WeaklyFourConnected G →
      IsMinor T G → HasSurfaceEmbedding .klein G ∨ HasK7Minor G

/-- The fixed triangulation conclusion of Theorem 3.7. -/
def ProjectiveTriangulationExclusion : Prop :=
  ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (D : SimpleDrawing .projective P),
    Triangulates D ∧
    ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      IsSevenConnected G → IsMinor P G → HasK7Minor G

/-- The minor and locally planar extension alternatives in the proof of
Theorem 3.2. The same disk system is used in both alternatives. -/
theorem klein_exclusion_of_disk_system
    (enlargement : ∀ {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {G : SimpleGraph V}
      {D : HegdeThomas.Disks F}, WeaklyFourConnected F → WeaklyFourConnected G →
      IsMinor F G → HegdeThomas.IsDiskSystem D →
      ¬ HegdeThomas.HasLocallyPlanarExtension D G →
      ∃ (W : Type) (E : SimpleGraph W), HegdeThomas.Enlargement D E ∧ IsMinor E G)
    {U : Type} [Finite U] {F : SimpleGraph U} {D : HegdeThomas.Disks F}
    (hconn : IsKConnected 4 F) (hdisks : HegdeThomas.IsDiskSystem D)
    (henlarge : ∀ {W : Type} {E : SimpleGraph W},
      HegdeThomas.Enlargement D E → HasK7Minor E)
    (hplanar : ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      HegdeThomas.HasLocallyPlanarExtension D G → HasSurfaceEmbedding .klein G)
    {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) (hminor : IsMinor F G) :
    HasSurfaceEmbedding .klein G ∨ HasK7Minor G := by
  classical
  by_cases h : HegdeThomas.HasLocallyPlanarExtension D G
  · exact Or.inl (hplanar h)
  · obtain ⟨_, _, hE, hEG⟩ :=
      enlargement (weaklyFourConnected_of_four hconn) hG hminor hdisks h
    exact Or.inr ((henlarge hE).trans hEG)

/-- The degree conclusion of Theorem 3.2 for a given obstruction. -/
theorem klein_obstruction_of_minDegree (ext : SurfaceExternalInputs)
    {U V : Type} [Finite V] {T : SimpleGraph U} {G : SimpleGraph V}
    (hconn : WeaklyFourConnected G) (hmin : MinDegree G 7)
    (hT : IsMinor T G → HasSurfaceEmbedding .klein G ∨ HasK7Minor G)
    (hminor : IsMinor T G) : HasK7Minor G := by
  rcases hT hminor with hembed | hk7
  · exact ((not_minDegree_seven_of_edgeBound (by have := hconn.2.1; omega)
      (ext.kleinEuler hembed)) hmin).elim
  · exact hk7

/-- Corollary 3.3, from a fixed Klein-bottle triangulation obstruction. -/
theorem cor_3_3_of_triangulation (ext : SurfaceExternalInputs)
    (hKlein : KleinTriangulationExclusion) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {U V E : Type} [Finite V] (G : SimpleGraph V)
      (C : LooplessMultigraph U E) (D : MultigraphDrawing .klein C),
      IsSevenConnected G → ¬ HasK7Minor G → D.drawing.IsTwoCell →
      IsMinor C.underlying G →
      ¬ (FaceWidthAtLeast D.drawing r ∨ ∃ T : RespectfulTangle D.drawing, r ≤ T.order) := by
  obtain ⟨n, T, D, _, _, hT⟩ := hKlein
  obtain ⟨r, hr, htransfer⟩ := ext.DT2014_23 (s := .klein) (by decide) ⟨D⟩
  refine ⟨r, hr, ?_⟩
  intro U V E _ G C draw hconn hfree _ hC hwidth
  have hrep : FaceWidthAtLeast draw.drawing r := hwidth.elim id fun ⟨tau, horder⟩ =>
    tau.faceWidth horder
  exact hfree (klein_obstruction_of_minDegree ext (weaklyFourConnected_of_seven hconn)
    (minDegree_of_connected hconn) (hT G (weaklyFourConnected_of_seven hconn))
    ((htransfer C draw hrep).trans hC))

/-- The representativity consequence of Theorem 3.7, also for loopless
drawings with parallel edges. -/
theorem projective_faceWidth_exclusion (ext : SurfaceExternalInputs)
    (hProjective : ProjectiveTriangulationExclusion) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {U V E : Type} [Finite V] (G : SimpleGraph V)
      (C : LooplessMultigraph U E) (D : MultigraphDrawing .projective C),
      IsSevenConnected G → ¬ HasK7Minor G → IsMinor C.underlying G →
      ¬ FaceWidthAtLeast D.drawing r := by
  obtain ⟨n, P, D, _, hP⟩ := hProjective
  obtain ⟨r, hr, htransfer⟩ := ext.DT2014_23 (s := .projective) (by decide) ⟨D⟩
  refine ⟨r, hr, ?_⟩
  intro U V E _ G C draw hconn hfree hC hrep
  exact hfree (hP G hconn ((htransfer C draw hrep).trans hC))

theorem ArrangementSkeleton.isMinor {V : Type} {G : SimpleGraph V}
    (C : ArrangementSkeleton G) : IsMinor C.graph.underlying G := by
  let f : delete G C.apices →g G := ⟨Subtype.val, fun h => h⟩
  exact ⟨C.minor.comp (MinorModel.ofHom f Subtype.val_injective)⟩

/-- Theorem 3.8's surface elimination step, conditional on the two fixed
triangulation obstructions. It applies to every arrangement with sufficiently
large respectful order, independently of the exceptional set. -/
theorem theorem_3_8_of_triangulations (ext : SurfaceExternalInputs)
    (hKlein : KleinTriangulationExclusion) (hProjective : ProjectiveTriangulationExclusion) :
    ∃ θ : ℕ, 1 ≤ θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V)
      (C : ArrangementSkeleton G), IsSevenConnected G → ¬ HasK7Minor G →
      θ ≤ C.respectful.order → C.surface = .sphere := by
  obtain ⟨rK, hrK, hK⟩ := cor_3_3_of_triangulation ext hKlein
  obtain ⟨rP, _, hP⟩ := projective_faceWidth_exclusion ext hProjective
  refine ⟨max rK rP, hrK.trans (le_max_left _ _), ?_⟩
  intro V _ G C hconn hfree horder
  cases C with
  | mk surface apices U E graph drawing cellular respectful minor =>
    have hminor : IsMinor graph.underlying G :=
      (ArrangementSkeleton.mk surface apices U E graph drawing cellular respectful minor).isMinor
    cases surface with
    | sphere => rfl
    | projective =>
      exact (hP G graph drawing hconn hfree hminor
        (respectful.faceWidth ((le_max_right rK rP).trans horder))).elim
    | klein =>
      exact (hK G graph drawing hconn hfree cellular hminor
        (Or.inr ⟨respectful, (le_max_left rK rP).trans horder⟩)).elim

/-- High-order host tangles yield a spherical linked skeleton, with its order
and exceptional-set bound available to the caller. -/
theorem spherical_skeleton_of_high_tangle (ext : SurfaceExternalInputs)
    (hKlein : KleinTriangulationExclusion) (hProjective : ProjectiveTriangulationExclusion)
    (φ : ℕ → ℕ) (hmono : Monotone φ) (hpos : ∀ a, 1 ≤ φ a) :
    ∃ Θ α : ℕ, α < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V)
      (T : HostTangle G), Θ ≤ T.order → IsSevenConnected G → ¬ HasK7Minor G →
      ∃ C : ArrangementSkeleton G, C.surface = .sphere ∧ C.apices.ncard ≤ α ∧
        φ C.apices.ncard ≤ C.respectful.order := by
  obtain ⟨θ, _, onlySphere⟩ := theorem_3_8_of_triangulations ext hKlein hProjective
  let ψ a := max (φ a) θ
  obtain ⟨Θ, α, hΘ, existsC⟩ := ext.DT2014_28_skeleton ψ
    (fun _ _ hab => max_le_max (hmono hab) le_rfl) (fun a => (hpos a).trans (le_max_left _ _))
  refine ⟨Θ, α, hΘ, ?_⟩
  intro V _ G T horder hconn hfree
  obtain ⟨C, hA, hC⟩ := existsC G T horder hfree
  exact ⟨C, onlySphere G C hconn hfree ((le_max_right _ _).trans hC), hA,
    (le_max_left _ _).trans hC⟩

/-- The existential surface restriction at the shared `Paper2.HasTangle`
interface. -/
theorem spherical_skeleton_of_hasTangle (ext : SurfaceExternalInputs)
    (hKlein : KleinTriangulationExclusion) (hProjective : ProjectiveTriangulationExclusion)
    (φ : ℕ → ℕ) (hmono : Monotone φ) (hpos : ∀ a, 1 ≤ φ a) :
    ∃ Θ α : ℕ, α < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V),
      IsSevenConnected G → ¬ HasK7Minor G → (∃ t ≥ Θ, HasTangle G t) →
      ∃ C : ArrangementSkeleton G, C.surface = .sphere ∧ C.apices.ncard ≤ α ∧
        φ C.apices.ncard ≤ C.respectful.order := by
  obtain ⟨Θ, α, hΘ, h⟩ := spherical_skeleton_of_high_tangle ext hKlein hProjective φ hmono hpos
  refine ⟨Θ, α, hΘ, ?_⟩
  intro V _ G hconn hfree ht
  obtain ⟨t, ht', orientation, hOrientation⟩ := ht
  exact h G ⟨t, orientation, hOrientation⟩ ht' hconn hfree

end Paper2.Surfaces
