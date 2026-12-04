module

public import Paper2.Surfaces.CoreSeparation
public import Paper2.Surfaces.ExclusionTransfer
public import Paper2.Surfaces.Planarity
public import Paper2.Surfaces.ProjectiveMeshWitness
public import Paper2.Surfaces.ProjectiveRegions
public import Paper2.Surfaces.ProjectiveCoreBound
public import Paper2.Surfaces.ArrangementDT28
public import Paper2.Surfaces.ArrangementVortexCut
import Paper2.Surfaces.PlanarK33
import Paper2.Surfaces.KleinSplitIntegration
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! The threshold selection and surface case split in Theorem 3.7. The
arrangement type is retained so the cut construction can use its vortex
data in addition to its linked skeleton. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

universe w

/-- A positive nondecreasing function dominating the individual order
requests for each possible size of the original exceptional set. -/
def orderMajorant (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  ((Finset.range (a + 1)).sup f) + 1

theorem orderMajorant_monotone (f : ℕ → ℕ) : Monotone (orderMajorant f) := by
  intro a b hab
  exact Nat.add_le_add_right (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hab))) 1

theorem lt_orderMajorant (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) : f a < orderMajorant f b :=
  Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hab)))

section

variable (ext : SurfaceExternalInputs)
    (hKlein : KleinTriangulationExclusion)
    (Arr : ∀ {V : Type} [Finite V] (G : SimpleGraph V), HostTangle G → Type w)
    (skeleton : ∀ {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G},
      Arr G T → ArrangementSkeleton G)
    (hArrange : ∀ φ : ℕ → ℕ, Monotone φ → (∀ a, 1 ≤ φ a) →
      ∃ Θ α : ℕ, α < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V) (T : HostTangle G),
        Θ ≤ T.order → ¬ HasK7Minor G →
        ∃ C : Arr G T, (skeleton C).apices.ncard ≤ α ∧
          φ (skeleton C).apices.ncard ≤ (skeleton C).respectful.order)
    (a₁ u₁ b₁ : ℕ → ℕ) (b₀ limit : ℕ → ℕ → ℕ)
    (hCut : ∀ {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G}
      (C : Arr G T) {h : ℕ}, 1 ≤ h → IsSevenConnected G → ¬ HasK7Minor G →
      (skeleton C).surface ≠ .klein →
      b₀ (skeleton C).apices.ncard h ≤ (skeleton C).respectful.order →
      Nonempty (VortexCutResult T (skeleton C).surface (skeleton C).apices
        (a₁ (skeleton C).apices.ncard) (u₁ (skeleton C).apices.ncard)
        (b₁ (skeleton C).apices.ncard) h))
    (hProjective : ∀ {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G}
      {A₀ : Set V} {a u b h : ℕ}, IsSevenConnected G → ¬ HasK7Minor G →
      VortexCutResult T .projective A₀ a u b h → h < limit a u)
    (hSphere : ∀ {V : Type} {G : SimpleGraph V}, SimpleDrawing .sphere G → IsPlanar G)
    (hPlanarMinor : ∀ {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {G : SimpleGraph V},
      IsMinor F G → IsPlanar G → IsPlanar F)

include ext hKlein hArrange hCut hProjective hSphere in
/-- In the spherical case of Theorem 3.7, the mesh region for the cut
separator lifts into the retained planar graph. -/
private theorem projective_exclusion_of_mesh_witness
    (hMesh : ∀ b, ∃ (n : ℕ) (F : SimpleGraph (Fin n)) (D : SimpleDrawing .projective F),
      Triangulates D ∧ ∃ P : PersistentRegions F b,
        ∀ Z, Z.ncard ≤ b → ∀ {X : Type} [Finite X] {H : SimpleGraph X},
          IsMinor (F.induce (P.region Z)) H → ¬ IsPlanar H) :
    ProjectiveTriangulationExclusion := by
  obtain ⟨rK, _, excludesKlein⟩ := cor_3_3_of_triangulation ext hKlein
  let height a := max (a₁ a + u₁ a) (limit (a₁ a) (u₁ a)) + 1
  let req a := max rK (b₀ a (height a))
  obtain ⟨Θ₀, α, hΘ₀, arrange⟩ := hArrange (orderMajorant req) (orderMajorant_monotone req)
    (fun a => Nat.succ_le_succ (Nat.zero_le _))
  let Θ := max Θ₀ (orderMajorant (fun a => a₁ a + u₁ a) α)
  have hΘ : 1 ≤ Θ := (Nat.succ_le_of_lt hΘ₀).trans' (Nat.succ_le_succ (Nat.zero_le α))
    |>.trans (le_max_left _ _)
  obtain ⟨n, F, draw, hTri, P, hNonplanar⟩ := hMesh (3 * (Θ - 1))
  refine ⟨n, F, draw, hTri, ?_⟩
  intro V _ G hConn hMinor
  by_contra hFree
  obtain ⟨M⟩ := hMinor
  let T := P.hostTangle M hΘ le_rfl
  obtain ⟨C, hA, hOrder⟩ := arrange G T (le_max_left _ _) hFree
  let S := skeleton C
  let a := S.apices.ncard
  have hReq : req a ≤ S.respectful.order :=
    ((lt_orderMajorant req (a := a) (b := a) le_rfl).le).trans hOrder
  have hNoKlein (C : ArrangementSkeleton G) (hr : rK ≤ C.respectful.order) :
      C.surface ≠ .klein := by
    cases C with
    | mk surface apices U E graph drawing cellular respectful minor =>
      intro hs
      change surface = .klein at hs
      subst surface
      exact excludesKlein G graph drawing hConn hFree cellular
        (ArrangementSkeleton.mk .klein apices U E graph drawing cellular respectful minor).isMinor
        (Or.inr ⟨respectful, hr⟩)
  have hSNoKlein := hNoKlein S ((le_max_left _ _).trans hReq)
  have hHeight : 1 ≤ height a := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨D⟩ := hCut C hHeight hConn hFree hSNoKlein ((le_max_right _ _).trans hReq)
  have hsmall : a₁ a + u₁ a < Θ :=
    (lt_orderMajorant (fun i => a₁ i + u₁ i) (show a ≤ α from hA)).trans_le (le_max_right _ _)
  have hcore : a₁ a + u₁ a < height a :=
    Nat.lt_succ_of_le (le_max_left _ _)
  cases hs : S.surface with
  | klein => exact hSNoKlein hs
  | projective =>
      change VortexCutResult T S.surface S.apices (a₁ a) (u₁ a) (b₁ a) (height a) at D
      rw [hs] at D
      have hbad := hProjective hConn hFree D
      exact (not_lt_of_ge (Nat.le_succ_of_le (le_max_right _ _))) hbad
  | sphere =>
      change VortexCutResult T S.surface S.apices (a₁ a) (u₁ a) (b₁ a) (height a) at D
      rw [hs] at D
      obtain ⟨Z,hZ,hMinor⟩ := P.region_minor_in_spherical_cut M hΘ le_rfl D hsmall hcore
      exact hNonplanar Z hZ hMinor (hSphere D.embedding)

include ext hKlein hArrange hCut hProjective hSphere hPlanarMinor in
/-- Nested non-planar regions suffice for the mesh tangle of Theorem 3.7. -/
theorem projective_exclusion_of_persistent_regions
    (hMesh : ∀ b, ∃ (n : ℕ) (F : SimpleGraph (Fin n)) (D : SimpleDrawing .projective F),
      Triangulates D ∧ ∃ P : PersistentRegions F b,
        ∀ Z, Z.ncard ≤ b → ¬ IsPlanar (F.induce (P.region Z))) :
    ProjectiveTriangulationExclusion := by
  apply projective_exclusion_of_mesh_witness ext hKlein Arr skeleton hArrange a₁ u₁ b₁ b₀
    limit hCut hProjective hSphere
  intro b
  obtain ⟨n,F,D,hTri,R,hR⟩ := hMesh b
  refine ⟨n,F,D,hTri,R,?_⟩
  intro Z hZ X _ H hMinor hp
  exact hR Z hZ (hPlanarMinor hMinor hp)

include ext hKlein hArrange hCut hProjective hSphere hPlanarMinor in
/-- Theorem 3.7's assembly using the unique non-planar component after each
bounded deletion. -/
theorem projective_exclusion_of_cut_results
    (hMesh : ∀ b, ∃ (n : ℕ) (F : SimpleGraph (Fin n)) (D : SimpleDrawing .projective F),
      Triangulates D ∧ UniqueNonplanarAfter F b) :
    ProjectiveTriangulationExclusion := by
  apply projective_exclusion_of_persistent_regions ext hKlein Arr skeleton hArrange a₁ u₁ b₁ b₀
    limit hCut hProjective hSphere hPlanarMinor
  intro b
  obtain ⟨n,F,D,hTri,hUnique⟩ := hMesh b
  exact ⟨n,F,D,hTri,persistentNonplanarRegions hUnique,persistentNonplanarRegions_not_planar hUnique⟩

include ext hArrange hCut hProjective in
/-- Use Theorem 3.2 and the concrete clean rows and columns for the mesh tangle in Theorem
3.7. Their surviving bipartite minor certifies non-planarity. -/
theorem projective_exclusion_of_clean_cross :
    ProjectiveTriangulationExclusion := by
  apply projective_exclusion_of_mesh_witness ext (klein_triangulation_exclusion ext)
    Arr skeleton hArrange a₁ u₁ b₁ b₀ limit hCut hProjective (fun D => D.isPlanar)
  intro b
  obtain ⟨n,F,D,hTri,R,hR⟩ := ProjectiveSquareMesh.exists_triangulation_with_persistent_k33 b
  refine ⟨n,F,D,hTri,R,?_⟩
  intro Z hZ X _ H hMinor
  exact not_planar_of_k33_minor ((hR Z hZ).trans hMinor)

end

/-- Apply the projective core bound to the outputs of vortex surgery
and use the refining mesh to exclude surgery on a sphere. -/
theorem projective_exclusion_of_vortex_cuts
    (ext : SurfaceExternalInputs)
    (hRootedMinor : DT2014RootedMinor)
    (hEuler : ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      SimpleDrawing .projective G → edgeCount G ≤ 3 * order V)
    (hAnnulus : AnnulusRerouting)
    (Arr : ∀ {V : Type} [Finite V] (G : SimpleGraph V), HostTangle G → Type w)
    (skeleton : ∀ {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G},
      Arr G T → ArrangementSkeleton G)
    (hArrange : ∀ φ : ℕ → ℕ, Monotone φ → (∀ a, 1 ≤ φ a) →
      ∃ Θ α : ℕ, α < Θ ∧ ∀ {V : Type} [Finite V] (G : SimpleGraph V) (T : HostTangle G),
        Θ ≤ T.order → ¬ HasK7Minor G →
        ∃ C : Arr G T, (skeleton C).apices.ncard ≤ α ∧
          φ (skeleton C).apices.ncard ≤ (skeleton C).respectful.order)
    (a₁ u₁ b₁ : ℕ → ℕ) (b₀ : ℕ → ℕ → ℕ)
    (hCut : ∀ {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G}
      (C : Arr G T) {h : ℕ}, 1 ≤ h → IsSevenConnected G → ¬ HasK7Minor G →
      (skeleton C).surface ≠ .klein →
      b₀ (skeleton C).apices.ncard h ≤ (skeleton C).respectful.order →
      Nonempty (VortexCutResult T (skeleton C).surface (skeleton C).apices
        (a₁ (skeleton C).apices.ncard) (u₁ (skeleton C).apices.ncard)
        (b₁ (skeleton C).apices.ncard) h)) :
    ProjectiveTriangulationExclusion := by
  obtain ⟨limit,hProjective⟩ := projective_retained_order_bound hRootedMinor hEuler hAnnulus
  exact projective_exclusion_of_clean_cross ext Arr skeleton hArrange a₁ u₁ b₁ b₀ limit hCut hProjective

open GraphMinor Surface in
private theorem arrangement_surface_topology (s : SurfaceKind) :
    IsClosedSurface s.Space ∧ ConnectedSpace s.Space := by
  cases s with
  | sphere =>
    exact GM11.IsSphere.isClosedSurface
      ⟨(onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := EuclideanPlane) (by simp)).symm⟩
  | projective =>
    exact ⟨ProjectiveCharts.projective_isClosedSurface,
      inferInstanceAs (ConnectedSpace (Quotient (Relation.EqvGen.setoid projectiveSide)))⟩
  | klein =>
    exact ⟨klein_isClosedSurface,
      inferInstanceAs (ConnectedSpace (Quotient (Relation.EqvGen.setoid kleinSide)))⟩

/-- Theorem 3.7. The cut constructed from the placed arrangement gives
a fixed projective-plane triangulation excluded as a minor. -/
theorem projective_triangulation_exclusion (ext : SurfaceExternalInputs)
    (hDT : DT2014_28Placed) (h32 : DT2014_32Statement) (h28 : TWLemma28) (h31 : TWLemma31)
    (hRootedMinor : DT2014RootedMinor)
    (hEuler : ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      SimpleDrawing .projective G → edgeCount G ≤ 3 * order V)
    (hAnnulus : AnnulusRerouting) : ProjectiveTriangulationExclusion := by
  classical
  obtain ⟨k,p,hArrange⟩ := hDT.exists_normalised
  obtain ⟨c,_,hPlaced⟩ := exists_vortex_cut_of_placed ext h32 h28 h31
  let Arr {V : Type} [Finite V] (G : SimpleGraph V) (T : HostTangle G) :=
    {C : DT2014PlacedArrangement G T k p // C.respectful.order ≤ C.spacing}
  let skeleton {V : Type} [Finite V] {G : SimpleGraph V} {T : HostTangle G}
      (C : Arr G T) := C.val.skeleton
  let minimum (s : SurfaceKind) (a h : ℕ) : ℕ :=
    if hs : s = .klein then 1 else
      let hS := arrangement_surface_topology s
      letI : T2Space s.Space := hS.1.2.1
      letI : ConnectedSpace s.Space := hS.2
      (hPlaced s hS.1 hs k p a h).choose
  let b₀ (a h : ℕ) := max (minimum .sphere a h) (minimum .projective a h)
  let a₁ := vortexCutApexBound k p c
  let u₁ (a : ℕ) := 291 * 2 ^ (a₁ a)
  refine projective_exclusion_of_vortex_cuts ext hRootedMinor hEuler hAnnulus
    Arr skeleton ?_ a₁ u₁ (vortexCutFaceBound k) b₀ ?_
  · intro φ hMono hPos
    obtain ⟨Θ,α,hΘ,h⟩ := hArrange φ hMono hPos
    refine ⟨Θ,α,hΘ,?_⟩
    intro V _ G T hOrder hFree
    obtain ⟨C,hA,hC,hSpacing⟩ := h G T hOrder hFree
    exact ⟨⟨C,hSpacing.symm.le⟩,hA,hC.symm.le⟩
  · intro V _ G T C h _ hSeven hFree hs hOrder
    let F := C.val
    let s := F.surface
    let a := F.apices.ncard
    let _ : Finite F.Index := F.finiteIndex
    let hS := arrangement_surface_topology s
    let _ : T2Space s.Space := hS.1.2.1
    let _ : ConnectedSpace s.Space := hS.2
    have hs' : s ≠ .klein := hs
    have hLe : minimum s a h ≤ b₀ a h := by
      cases hEq : s with
      | sphere => exact le_max_left (minimum .sphere a h) (minimum .projective a h)
      | projective => exact le_max_right (minimum .sphere a h) (minimum .projective a h)
      | klein => exact (hs' hEq).elim
    have hMin : (hPlaced s hS.1 hs' k p a h).choose ≤ F.respectful.order := by
      have hBound : minimum s a h ≤ F.respectful.order := hLe.trans hOrder
      simpa only [minimum,dite_eq_right hs'] using hBound
    obtain ⟨cut,_⟩ := (hPlaced s hS.1 hs' k p a h).choose_spec.2 F.placed F.respectful F.metric
      hSeven hFree le_rfl F.distinguished_bound F.has_metric hMin
      (fun i hi j hj hne => hMin.trans (C.property.trans (F.separated i hi j hj hne)))
      F.covers_vertices F.ordinary_small F.ordinary_linked F.depth
      F.model F.model_root F.model_owner F.conformal
    exact ⟨cut⟩

end Paper2.Surfaces
