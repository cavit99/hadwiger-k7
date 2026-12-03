module

public import Paper2.Surfaces.ArrangementZonalPatches
public import Paper2.Surfaces.ArrangementTorsoCore
public import Paper2.Surfaces.ArrangementLiteralCut
public import Paper2.Surfaces.ArrangementMajor
public import Paper2.Surfaces.ArrangementTorsoModel

/-! Proposition 3.4 for a positioned linked-cell arrangement. Ordinary
interiors are suppressed via the rooted torso and recovered only when
bounding the contacts of the omitted host components. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface Set SimpleGraph GM14 GM09

/-- The apex and contact budget of the independent vortex cuts. -/
def vortexCutApexBound (k p c a : ℕ) : ℕ :=
  a + k * (12 * max (max 18 (2 * (12 * 18 ^ 2 + c + 1))) p * 17)

/-- The number of cleared zones, including those covering apex neighbours. -/
noncomputable def vortexCutFaceBound (k a : ℕ) : ℕ := k + 2 * a * edgeCount (clique 7)

theorem exists_vortex_cut_of_placed (ext : SurfaceExternalInputs)
    (h32 : DT2014_32Statement) (h28 : TWLemma28) (h31 : TWLemma31) :
    ∃ c > 0, ∀ (s : SurfaceKind) [T2Space s.Space] [ConnectedSpace s.Space],
      IsClosedSurface s.Space → s ≠ .klein → ∀ k p a h : ℕ,
      ∃ b₀ ≥ 1, ∀ {V I : Type} [Finite V] [Finite I] {G : SimpleGraph V} {A : Set V}
        {T : HostTangle G} {S : ApexSegregation G A I} {ordinary : Set I}
        (P : S.Placed ordinary s) (τ : RespectfulTangle P.drawing.drawing)
        (d : Set s.Space → Set s.Space → ℕ),
        IsSevenConnected G → ¬ HasK7Minor G →
        A.ncard ≤ a → ordinaryᶜ.ncard ≤ k →
        HasTangleMetric P.drawing.drawing τ.order τ.orientation d → b₀ ≤ τ.order →
        (∀ i ∉ ordinary, ∀ j ∉ ordinary, i ≠ j → b₀ ≤ d (P.repr i) (P.repr j)) →
        (∀ x ∉ A, ∃ i, x ∈ (S.society i).verts) →
        (∀ i ∈ ordinary, (S.boundary i).ncard ≤ 3) →
        (∀ i ∈ ordinary, ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i)) (S.society i).coe,
          ∀ x : S.boundary i, (⟨x.val,S.boundary_subset i x.property⟩ :
            (S.society i).verts) ∈ M.bag x) →
        (∀ i ∉ ordinary, ∃ Ω : CyclicPerm (S.society i).verts,
          Ω.bar = Subtype.val ⁻¹' S.boundary i ∧
          IsNaturalOrderFrom (P.point ∘ Subtype.val) Ω (discBd (P.disc i)) ∧
          twDepthAtMost (S.society i).coe Ω p) →
        ∀ M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A) P.drawing.drawing,
          (∀ x : P.vertices, x.val ∈ M.bag (P.drawing.vertex x)) →
          (∀ e : P.Edge, M.edge (P.drawing.edge e) ∈ (S.society (P.owner e)).edgeSet) →
          M.ConformalWithHost T τ →
          Nonempty (VortexCutResult T s A (vortexCutApexBound k p c a)
            (291 * 2 ^ (vortexCutApexBound k p c a)) (vortexCutFaceBound k a) h) := by
  classical
  obtain ⟨c,hc,hPatches⟩ := ApexSegregation.Placed.TorsoCrossingDrawing.exists_zonal_patches h28 h31 ext
  refine ⟨c,hc,?_⟩
  intro s _ _ hS hSurface k p a h
  let n := 12 * 18 ^ 2 + c
  let θ := max (max 18 (2 * (n+1))) p
  let b := vortexCutFaceBound k a
  obtain ⟨j,hLocal⟩ := ApexSegregation.Placed.exists_localised_collars h32 (clique 7) s hS a k (n+1)
  let R := max 2 j + 2 + 7 * (n+2)
  let b₀ := max (j + 5 + 7 * (n+2)) (max 4 h + (4*R+2)*b)
  refine ⟨b₀,by dsimp [b₀]; omega,?_⟩
  intro V I _ _ G A T S ordinary P τ d hSeven hFree hA hk hMetric hOrder hSpace
    hCover hSmall hLinked hDepth M hRoot hOwner hConformal
  have hOrder₄ : 4 ≤ τ.order :=
    (le_max_left 4 h).trans ((Nat.le_add_right _ _).trans ((le_max_right _ _).trans hOrder))
  obtain ⟨t,major,reps,Λ,ht,hMajorA,hMajorSize,hReps,hCount,hZones,hNest,hDisj,_,
    hFitsV,hFit⟩ := hLocal P hA hk τ d hMetric ((le_max_left _ _).trans hOrder)
      (fun i hi l hl hne => (by dsimp [b₀]; omega : j ≤ b₀).trans (hSpace i hi l hl hne)) hFree
  let _ : Fintype reps := Fintype.ofFinite reps
  let _ : Fintype {i : I // i ∉ ordinary} := Fintype.ofFinite _
  have hMajor : major.ncard ≤ if s = .sphere then 2 else 0 := by
    cases s with
    | sphere => exact sphere_major_bound hMajorSize
    | projective => simpa only [ite_eq_right (by decide : SurfaceKind.projective ≠ .sphere)]
        using (projective_major_bound hMajorSize).le
    | klein => exact (hSurface rfl).elim
  have hMajor₂ : major.ncard ≤ 2 := hMajor.trans (by split <;> decide)
  let rep : ↥ordinaryᶜ ↪ reps :=
    ⟨fun i => ⟨i.val,hReps i.property⟩,fun _ _ he =>
      Subtype.ext (congrArg (fun x : reps => x.val) he)⟩
  let last := Fin.last (n+2)
  let inner (i : reps) := Λ i (Fin.succ 0)
  let outer (i : reps) := Λ i last
  let radius := max 2 t + 2 + 7 * (n+2)
  have hR : radius ≤ R := by
    have := max_le_max_left 2 ht
    dsimp [radius,R]
    omega
  have hRepCard : Fintype.card reps ≤ b := by
    rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hDistCard : Fintype.card {i : I // i ∉ ordinary} ≤ k := by
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ↥ordinaryᶜ ≤ k
    rwa [Nat.card_coe_set_eq]
  have hBudget : max 4 h ≤ τ.order - (4*radius+2)*Fintype.card reps := by
    have hCost : (4*radius+2)*Fintype.card reps ≤ (4*R+2)*b :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hR) 2) hRepCard
    have h := (le_max_right (j + 5 + 7 * (n+2)) _).trans hOrder
    omega
  have hInner (i : reps) : inner i ⊆ outer i :=
    subset_closure.trans (hNest i _ _ (by change 1 < n+2; omega))
  have hVortex (i : I) (hi : i ∉ ordinary) : ∃ j, P.disc i ⊆ outer j := by
    let i' : ↥ordinaryᶜ := ⟨i,hi⟩
    exact ⟨rep i',(hFitsV (rep i') hi).trans (hInner (rep i'))⟩
  obtain ⟨Q,τ',hQ,hτ',hConn,hCell,_,hFaces,hInc,hConf,hQVertices,hQEdges⟩ :=
    P.exists_conformal_literal_cleared_drawing hS hSeven hMajor₂ hMajorA τ hOrder₄
      M hRoot hOwner hConformal inner hFit hMetric (fun i => hZones i last) hDisj
      ((show 2 ≤ max 4 h from (by omega)).trans hBudget)
      (fun i => ⟨i,hInner i⟩) hVortex
  have hAway (i : reps) : Disjoint Q.drawing.drawing.U (outer i) := by
    rw [hQ]
    apply Set.disjoint_left.mpr
    intro x hx hi
    have hClosed := isClosed_univ.sdiff (isOpen_iUnion (fun l => (hZones l last).isOpenDisc.1))
    exact (GM11.interSet_U_subset hClosed hx).2 (mem_iUnion.mpr ⟨i,hi⟩)
  obtain ⟨F⟩ := P.exists_torso_crossing_drawing hS
  have hDepth' (i : ↥ordinaryᶜ) : ∃ Ω : CyclicPerm (S.society i.val).verts,
      Ω.bar = (F.society i).point ⁻¹' discBd (P.disc i.val) ∧
      IsNaturalOrderFrom (F.society i).point Ω (discBd (P.disc i.val)) ∧
      twDepthAtMost (S.society i.val).coe Ω θ := by
    obtain ⟨Ω,hB,⟨hRim,e,hPos,hClock⟩,hD⟩ := hDepth i.val i.property
    have hEq (x : (S.society i.val).verts) (hx : x ∈ Ω.bar) :
        (F.society i).point x = P.point x.val := by
      have hx' : x ∈ Subtype.val ⁻¹' S.boundary i.val := hB ▸ hx
      exact (F.society_position i x).symm.trans
        (F.boundary_position _ (mem_iUnion.mpr ⟨i.val,hx'⟩))
    refine ⟨Ω,?_,⟨hRim,e,?_,?_⟩,?_⟩
    · rw [hB]
      exact Set.ext fun x => (F.society_boundary i x).symm
    · intro x hx
      rw [hEq x hx]
      exact hPos x hx
    · intro x y z h
      rw [hEq x (h.2.1 x (by simp)),hEq y (h.2.1 y (by simp)),hEq z (h.2.1 z (by simp))]
      exact hClock _ _ _ h
    · intro a b ha hb hDis m L h
      exact (hD a b ha hb hDis m L h).trans (le_max_right _ _)
  obtain ⟨model,_⟩ := S.exists_rooted_torso_minor ordinary hLinked
  have hFreeT : ¬ HasK7Minor (S.torso ordinary) := fun h => hFree (h.trans ⟨model⟩)
  have hθ : 18 ≤ θ := (le_max_left _ _).trans (le_max_left _ _)
  have hθ' : n+1 ≤ θ/2 := by
    have h := (le_max_right 18 (2*(n+1))).trans (le_max_left _ p)
    change 2*(n+1) ≤ θ at h
    omega
  obtain ⟨disk,hContains,hSides,⟨fit⟩⟩ := hPatches F hS rep hSeven hMajor₂ hMajorA
    τ hOrder₄ Λ (fun i : reps => P.repr i.val) (fun l => max 2 t + 2 + 7*l.val) d hZones hNest hDisj
    (fun i => hFitsV (rep i) i.property) hFit hDepth' hFreeT hθ (by dsimp [n]; omega) hθ'
  have hDisks : Pairwise fun i j => Disjoint (disk i) (disk j) := by
    intro i j hne
    exact (hDisj (rep.injective.ne hne)).mono
      ((hContains i).2.trans subset_closure) ((hContains j).2.trans subset_closure)
  have hSimple := F.exterior_open_arcs_disjoint disk (fun i hi => ⟨⟨i,hi⟩,(hContains ⟨i,hi⟩).1⟩)
  obtain ⟨f,hLabel,hVertex,hLine⟩ := F.preserves_core hSeven hMajor₂ hMajorA τ hOrder₄
    inner hFit Q hQVertices hQEdges (fun i => (hAway i).mono_right (hInner i))
  have hFaceCard : (range outer).ncard ≤ b := by
    rw [← image_univ]
    exact (ncard_image_le (f := outer) (s := univ)).trans
      (by simpa only [ncard_univ,Nat.card_eq_fintype_card] using hRepCard)
  have hτ'Order : max 4 h ≤ τ'.order := hτ'.symm ▸ hBudget
  obtain ⟨cut⟩ := S.cutResult_of_literal_patches ordinary F.drawing disk hDisks hSides hSimple fit
    hCover hSmall hSeven hFree (le_max_left _ _) Q f hLabel hVertex hLine
    (fun i => (hAway (rep i)).mono_right (hContains i).2) hConn hCell τ' hτ'Order hConf
    major hMajorA hMajor (range outer) hFaces hFaceCard hInc
  have hCutCard : A.ncard + Fintype.card {i : I // i ∉ ordinary} * (12 * θ * 17) ≤
      vortexCutApexBound k p c a := by
    exact Nat.add_le_add hA (Nat.mul_le_mul_right (12 * θ * 17) hDistCard)
  exact ⟨cut.weaken hCutCard
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hCutCard)) le_rfl (le_max_right _ _)⟩

end Paper2.Surfaces
