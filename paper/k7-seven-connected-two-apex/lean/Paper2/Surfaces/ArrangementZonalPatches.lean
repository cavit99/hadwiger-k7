module

public import Paper2.Surfaces.ArrangementLiteralNest
public import Paper2.Surfaces.ArrangementTorsoSides
public import Paper2.Surfaces.ArrangementTorsoDepth
public import Paper2.Surfaces.TWPatchTransport
import GraphMinor.GM14.Section6a

/-! Fit every distinguished society in a localised arrangement. A deep
society uses a minimum literal nest and Lemma 31. A small society uses
its original disc and has an empty separator. -/

public section

namespace Paper2.Surfaces.ApexSegregation.Placed.TorsoCrossingDrawing

open GraphMinor Surface Set SimpleGraph GM14

variable {V I : Type} [Finite V] {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
  [T2Space s.Space] [ConnectedSpace s.Space] {P : S.Placed ordinary s}

omit [Finite V] [T2Space s.Space] [ConnectedSpace s.Space] in
private theorem zone_discBd {Λ : Set s.Space} (hS : IsClosedSurface s.Space) {d : _}
    {r : ℕ} {z : Set s.Space} (hZ : IsLambdaZoneAround P.drawing.drawing d r z Λ) :
    discBd (closure Λ) = subBd Λ := by
  rw [← IsClosedDisc.subBd_eq_discBd hS hZ.isClosedDisc_closure]
  exact subBd_closure_eq_subBd_of_isOpenDisc hS hZ.isOpenDisc hZ.isOArc_bd hZ.isClosedDisc_closure

omit [Finite V] [T2Space s.Space] [ConnectedSpace s.Space] in
private theorem zone_discInt {Λ : Set s.Space} (hS : IsClosedSurface s.Space) {d : _}
    {r : ℕ} {z : Set s.Space} (hZ : IsLambdaZoneAround P.drawing.drawing d r z Λ) :
    discInt (closure Λ) = Λ := by
  obtain ⟨hDis,hEq⟩ := isOpen_disjoint_subBd_and_closure_eq hZ.isOpenDisc.1
  rw [discInt,zone_discBd hS hZ,hEq]
  ext x
  exact ⟨fun hx => hx.1.resolve_right hx.2,
    fun hx => ⟨Or.inl hx,Set.disjoint_left.mp hDis hx⟩⟩

theorem exists_zonal_patches (h28 : TWLemma28) (h31 : TWLemma31)
    (ext : SurfaceExternalInputs) :
    ∃ c > 0, ∀ {V I : Type} [Finite V] {G : SimpleGraph V} {A : Set V}
      {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}
      [T2Space s.Space] [ConnectedSpace s.Space] {P : S.Placed ordinary s},
      ∀ (F : P.TorsoCrossingDrawing), IsClosedSurface s.Space →
      ∀ {J : Type} (rep : {i : I // i ∉ ordinary} ↪ J) {major : Set V},
      IsSevenConnected G → major.ncard ≤ 2 → major ⊆ A →
      ∀ (τ : RespectfulTangle P.drawing.drawing), 4 ≤ τ.order →
      ∀ {n θ : ℕ} (Λ : J → Fin (n+3) → Set s.Space)
      (z : J → Set s.Space) (r : Fin (n+3) → ℕ) (d : Set s.Space → Set s.Space → ℕ),
      (∀ j l, IsLambdaZoneAround P.drawing.drawing d (r l) (z j) (Λ j l)) →
      (∀ j l m, l < m → closure (Λ j l) ⊆ Λ j m) →
      (Pairwise fun i j => Disjoint (closure (Λ i (Fin.last (n+2))))
        (closure (Λ j (Fin.last (n+2))))) →
      (∀ i : {i : I // i ∉ ordinary}, P.disc i.val ⊆ Λ (rep i) (Fin.succ 0)) →
      (∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
        ∃ j, P.disc i ⊆ Λ j (Fin.succ 0)) →
      (∀ i : {i : I // i ∉ ordinary}, ∃ Ω : GM09.CyclicPerm (S.society i.val).verts,
        Ω.bar = (F.society i).point ⁻¹' discBd (P.disc i.val) ∧
        IsNaturalOrderFrom (F.society i).point Ω (discBd (P.disc i.val)) ∧
        twDepthAtMost (S.society i.val).coe Ω θ) →
      ¬ HasK7Minor (S.torso ordinary) → 18 ≤ θ → 12 * 18 ^ 2 + c ≤ n+1 → n+1 ≤ θ / 2 →
      ∃ disk : {i : I // i ∉ ordinary} → Set s.Space,
        (∀ i, P.disc i.val ⊆ disk i ∧ disk i ⊆ Λ (rep i) (Fin.last (n+2))) ∧
        (∀ i e, F.drawing.line e ⊆ disk i ∨ Disjoint (F.drawing.line e) (discInt (disk i))) ∧
        Nonempty (∀ i, LiteralFittedCrop F.drawing (disk i) (12 * θ * 17)) := by
  classical
  obtain ⟨c,hc,hDeep⟩ := h31.exists_literal_deep_patch h28 ext
  refine ⟨c,hc,?_⟩
  intro V I _ G A S ordinary s _ _ P F hS J rep major hSeven hMajor hMajorA τ hOrder n θ Λ z r d
    hZone hNest hDisj hFitV hFit hDepth hFree hθ hn hnθ
  let Dist := {i : I // i ∉ ordinary}
  let ring (l : Fin (n+1)) : Fin (n+3) := Fin.succ l.castSucc
  let shell := ring (Fin.last n)
  let outer := Fin.last (n+2)
  let inner (j : J) := Λ j (Fin.succ 0)
  have hRing (l : Fin (n+1)) : (Fin.succ 0 : Fin (n+3)) ≤ ring l := by
    change 1 ≤ l.val + 1
    omega
  have hBefore (l : Fin (n+1)) : ring l < outer := by
    change l.val + 1 < n + 2
    omega
  have hMon (j : J) {l m : Fin (n+3)} (h : l ≤ m) : Λ j l ⊆ Λ j m := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact subset_closure.trans (hNest j l m h)
    · exact Subset.rfl
  have hOther {i j : Dist} (hne : i ≠ j) :
      Disjoint (P.disc j.val) (closure (Λ (rep i) shell)) := by
    refine (hDisj (rep.injective.ne hne.symm)).mono ?_ ?_
    · exact (hFitV j).trans (hMon (rep j) ((hRing (Fin.last n)).trans (hBefore _).le) |>.trans subset_closure)
    · exact (hNest _ _ _ (hBefore _)).trans subset_closure
  have hOne (i : Dist) : ∃ Δ,
      (P.disc i.val ⊆ Δ ∧ Δ ⊆ Λ (rep i) outer) ∧
      (∀ e, F.drawing.line e ⊆ Δ ∨ Disjoint (F.drawing.line e) (discInt Δ)) ∧
      Nonempty (LiteralFittedCrop F.drawing Δ (12 * θ * 17)) := by
    have hSmallOutside : P.disc i.val ⊆ Λ (rep i) outer :=
      (hFitV i).trans (hMon _ ((hRing (Fin.last n)).trans (hBefore _).le))
    by_cases hSize : 4 ≤ (S.boundary i.val).ncard
    · let Γ := closure (Λ (rep i) shell)
      have hΓ := (hZone (rep i) shell).isClosedDisc_closure
      have hΓRim : discBd Γ ⊆ P.drawing.drawing.U :=
        (zone_discBd hS (hZone (rep i) shell)).symm ▸ (hZone (rep i) shell).bd_subset_U
      obtain ⟨R,hCircuit,hSub,hRim⟩ := GM11.exists_circuit_of_oArc hΓ.isOArc_discBd hΓRim
      have hIn : P.disc i.val ⊆ Γ :=
        (hFitV i).trans ((hMon _ (hRing (Fin.last n))).trans subset_closure)
      have hOther' (j : I) (hj : j ∉ ordinary) (hne : j ≠ i.val) :
          Disjoint (P.disc j) Γ := hOther (i := i) (j := ⟨j,hj⟩)
            (fun h => hne (congrArg Subtype.val h.symm))
      obtain ⟨B,hDisk,hVortex,hSociety,hPoint,hLine,hLinked⟩ :=
        F.exists_vortex_collar hS hΓ R hSub hRim i hIn hOther' hSize
      have hSoc (e : (F.drawing.regionGraph Γ).coe.edgeSet) (he : e.val ∈ B.society.edgeSet) :
          F.drawing.line ((F.drawing.regionGraph Γ).hom.mapEdgeSet e) ⊆ B.vortex := by
        rw [hVortex]
        exact F.collarSociety_line_subset Γ i e (hSociety ▸ he)
      have hDepthB := F.collar_depthAtMost hIn B hSociety hVortex hPoint (hDepth i)
      let Δ (l : Fin (n+1)) := closure (Λ (rep i) (ring l))
      have hΔ (l : Fin (n+1)) := hZone (rep i) (ring l)
      have hΔIn (l : Fin (n+1)) : Δ l ⊆ Γ := by
        have h : ring l ≤ shell := by
          change l.val+1 ≤ n+1
          omega
        exact closure_mono (hMon _ h)
      have hΔNest (l m : Fin (n+1)) (h : l < m) : Δ l ⊆ discInt (Δ m) := by
        rw [show discInt (Δ m) = Λ (rep i) (ring m) from zone_discInt hS (hΔ m)]
        exact hNest _ _ _ (by change l.val+1 < m.val+1; exact Nat.add_lt_add_right h 1)
      have hΔV (l : Fin (n+1)) : B.vortex ⊆ discInt (Δ l) := by
        rw [hVortex,show discInt (Δ l) = Λ (rep i) (ring l) from zone_discInt hS (hΔ l)]
        exact (hFitV i).trans (hMon _ (hRing l))
      have hΔRim (l : Fin (n+1)) : discBd (Δ l) ⊆ P.drawing.drawing.U :=
        (zone_discBd hS (hΔ l)).symm ▸ (hΔ l).bd_subset_U
      have hΔAway (l : Fin (n+1)) (j : J) : Disjoint (discBd (Δ l)) (inner j) := by
        by_cases he : j = rep i
        · subst j
          refine Set.disjoint_left.mpr fun p hb hi => ?_
          have hp : p ∈ discInt (Δ l) := by
            rw [show discInt (Δ l) = Λ (rep i) (ring l) from zone_discInt hS (hΔ l)]
            exact hMon _ (hRing l) hi
          exact hp.2 hb
        · refine (hDisj (Ne.symm he)).mono ?_ ?_
          · exact (discBd_subset _).trans ((hΔIn l).trans ((hNest _ _ _ (hBefore _)).trans subset_closure))
          · exact (hMon _ ((hRing (Fin.last n)).trans (hBefore _).le)).trans subset_closure
      obtain ⟨N,_⟩ := F.exists_literalNest_of_zones hDisk hPoint hLine
        hSeven hMajor hMajorA τ hOrder inner hFit Δ (fun l => (hΔ l).isClosedDisc_closure)
        hΔIn hΔNest hΔV hΔRim hΔAway
      obtain ⟨C,hPatch⟩ := hDeep B hS hDisk hPoint hLine hSoc
        hFree hθ hn hnθ hDepthB ⟨N⟩
      have hCIn : C.disk ⊆ Γ := Eq.mp (congrArg (fun Δ => C.disk ⊆ Δ) hDisk) C.disk_le
      have hCContains : P.disc i.val ⊆ C.disk := hVortex ▸ C.surrounds
      have hCRim : discBd C.disk ⊆ P.drawing.drawing.U := by
        rw [C.rim_eq]
        exact iUnion₂_subset fun e _ => hLinked e
      obtain ⟨C',_,hCSub,hCEq⟩ := GM11.exists_circuit_of_oArc C.disk_closed.isOArc_discBd hCRim
      refine ⟨C.disk,⟨hCContains,hCIn.trans (hNest _ _ _ (hBefore _))⟩,?_,hPatch⟩
      apply F.line_side_of_linked_rim hS C.disk_closed C' hCSub hCEq
      intro j hj
      by_cases he : j = i.val
      · exact Or.inl (he ▸ hCContains)
      · exact Or.inr ((hOther' j hj he).mono_right ((discInt_subset _).trans hCIn))
    · have hSmall : (F.drawing.point ⁻¹' discBd (P.disc i.val)).ncard ≤ 3 := by
        have hB (x : (F.drawing.point ⁻¹' discBd (P.disc i.val) : Set (S.torsoVertices ordinary))) :
            x.val.val ∈ S.boundary i.val := by
          let y : (S.society i.val).verts :=
            ⟨x.val.val,(F.disc_vertices i.val x.val).mp (discBd_subset _ x.property)⟩
          exact (F.society_boundary i y).mp ((F.society_position i y) ▸ x.property)
        let f (x : (F.drawing.point ⁻¹' discBd (P.disc i.val) : Set (S.torsoVertices ordinary))) :
            S.boundary i.val := ⟨x.val.val,hB x⟩
        have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext
          (congrArg (fun x : S.boundary i.val => x.val) h))
        have hCard : (F.drawing.point ⁻¹' discBd (P.disc i.val)).ncard ≤ (S.boundary i.val).ncard := by
          simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hf
        exact hCard.trans (Nat.le_of_lt_succ (Nat.lt_of_not_ge hSize))
      obtain ⟨fit,_⟩ := F.drawing.exists_shallow_patch (P.disc_closed i.val) hSmall
        (k := 12 * θ * 17)
      exact ⟨P.disc i.val,⟨Subset.rfl,hSmallOutside⟩,F.line_side_of_distinguished_disc hS i,⟨fit⟩⟩
  choose disk hContain hSide hPatch using hOne
  exact ⟨disk,hContain,hSide,⟨fun i => (hPatch i).some⟩⟩

end Paper2.Surfaces.ApexSegregation.Placed.TorsoCrossingDrawing
