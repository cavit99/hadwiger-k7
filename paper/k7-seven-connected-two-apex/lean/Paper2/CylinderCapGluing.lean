module

public import Paper2.CapCrossForcing
public import Paper2.CapDiskPlacement
public import Paper2.PlaneEmbeddingTransport

/-! The two rural caps close the drawn cylinder in Theorem 5.3. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

namespace DrawnCylindricalPortion

theorem core_between_rims {P : CylindricalPortion G S m t} (E : DrawnCylindricalPortion P) :
    E.embedding.U ⊆ {z : ℂ | E.radius 0 ≤ ‖z‖ ∧ ‖z‖ ≤ E.radius (Fin.last m)} := by
  have after (i : Fin m) {z : ℂ} (hz : z ∈ P.layerImage E.embedding i) :
      E.radius 0 ≤ ‖z‖ ∧ ‖z‖ ≤ E.radius (Fin.last m) :=
    ⟨(E.radius_order.monotone (Fin.zero_le i.castSucc)).trans (E.layers i hz).1,
     (E.layers i hz).2.trans (E.radius_order.monotone (Fin.le_last i.succ))⟩
  intro z hz
  simp only [HP25.PlaneEmbedding.U, Set.mem_union, Set.mem_image, Set.mem_iUnion] at hz
  rcases hz with ⟨u, hu, he⟩ | ⟨u, hu, v, hv, he, hz⟩
  · obtain ⟨i, hi⟩ := P.vertex_in_layer.mp hu
    exact after i (Or.inl ⟨u, hi, he⟩)
  · obtain ⟨i, hi⟩ := P.edge_in_layer.mp he
    exact after i (Or.inr ⟨u, v, hi, hz⟩)

end DrawnCylindricalPortion

namespace CylindricalPortion.ExteriorShores

variable {P : CylindricalPortion G S 41 t} {Z : Set P.exterior.verts}

private theorem exists_capped_embedding [Finite V] (C : ExteriorShores P Z)
    (E : DrawnCylindricalPortion (P.steppedMiddle (by decide)))
    (hL : (C.leftSociety (by decide)).Rural) (hR : (C.rightSociety (by decide)).Rural) :
    IsPlanar (delete G (capDeletion (P := P) (Z := Z))) := by
  let T := P.steppedMiddle (by decide)
  let D := capDeletion (P := P) (Z := Z)
  let H := delete G D
  let L : H.Subgraph := (⊤ : H.Subgraph).induce C.leftSurvivors
  let R : H.Subgraph := (⊤ : H.Subgraph).induce C.rightSurvivors
  let M : H.Subgraph := {
    verts := Subtype.val ⁻¹' T.core.verts
    Adj := fun u v => T.core.Adj u.val v.val
    adj_sub := fun he => he.adj_sub
    edge_vert := fun he => he.fst_mem
    symm.symm := fun _ _ he => T.core.adj_symm he }
  let part (i : Fin 3) : H.Subgraph := if i.val = 0 then L else if i.val = 1 then M else R
  have bound := E.core_between_rims
  have hrad := E.radius_order (show (0 : Fin 40) < Fin.last 39 by decide)
  have ht : 0 < t := by have := T.circumference; omega
  let p₀ := E.embedding.pt ∘ T.portal 0
  let p₁ := E.embedding.pt ∘ T.portal (Fin.last 39)
  obtain ⟨EL, posL, hEL, cuffL⟩ := CapDiscCleanup.place (C.leftSociety (by decide)) hL false
    ht (E.radius_pos 0) (E.portal_order 0)
  obtain ⟨ER, posR, hER, cuffR⟩ := CapDiscCleanup.place (C.rightSociety (by decide)) hR true
    ht (E.radius_pos (Fin.last 39)) (E.portal_order (Fin.last 39))
  let dL : HP25.PlaneEmbedding L.spanningCoe L.verts :=
    PlaneEmbeddingTransport.onSupport EL (fun x => x) (fun _ _ he => he)
      (fun _ => mem_univ _) (fun _ _ he => he.2.2)
  let dR : HP25.PlaneEmbedding R.spanningCoe R.verts :=
    PlaneEmbeddingTransport.onSupport ER (fun x => x) (fun _ _ he => he)
      (fun _ => mem_univ _) (fun _ _ he => he.2.2)
  have hDL : dL.U = EL.U := PlaneEmbeddingTransport.onSupport_U _ _ _ _ _
    (fun x _ => ⟨x, rfl⟩) (fun x y he => ⟨x.property, y.property, he⟩)
  have hDR : dR.U = ER.U := PlaneEmbeddingTransport.onSupport_U _ _ _ _ _
    (fun x _ => ⟨x, rfl⟩) (fun x y he => ⟨x.property, y.property, he⟩)
  let coeM : M.verts → V := fun x => x.val.val
  let dM : HP25.PlaneEmbedding M.spanningCoe M.verts :=
    PlaneEmbeddingTransport.onSupport E.embedding coeM (fun _ _ he => Subtype.ext (Subtype.ext he))
      (fun x => x.property) (fun _ _ he => he)
  have midAvoid : Disjoint T.core.verts D := middle_avoids_capDeletion (Z := Z) (by decide)
  have hDM : dM.U = E.embedding.U := PlaneEmbeddingTransport.onSupport_U _ _ _ _ _
    (fun x hx => ⟨⟨⟨x, fun hs => Set.disjoint_left.mp midAvoid hx hs⟩, hx⟩, rfl⟩) (fun _ _ he => he)
  let drawType (i : Fin 3) := HP25.PlaneEmbedding (part i).spanningCoe (part i).verts
  let drawing : ∀ i, drawType i :=
    Fin.cases (motive := drawType) dL (Fin.cases (motive := fun i => drawType i.succ)
      dM (fun i => by obtain rfl := Fin.eq_zero i; exact dR))
  have pointL (x : ↥Dᶜ) (hx : x ∈ L.verts) :
      dL.pt x = EL.pt ⟨x, hx⟩ := PlaneEmbeddingTransport.point_eq EL (fun (z : L.verts) => z) x hx
  have pointR (x : ↥Dᶜ) (hx : x ∈ R.verts) :
      dR.pt x = ER.pt ⟨x, hx⟩ := PlaneEmbeddingTransport.point_eq ER (fun (z : R.verts) => z) x hx
  have pointM (x : ↥Dᶜ) (hx : x ∈ M.verts) :
      dM.pt x = E.embedding.pt x.val := PlaneEmbeddingTransport.point_eq E.embedding coeM x hx
  have left_agree (x : ↥Dᶜ) (hl : x ∈ L.verts) (hm : x ∈ M.verts) : dL.pt x = dM.pt x := by
    have hm' : x.val ∈ T.core.verts := hm
    have hl' : x.val ∈ C.steppedLeft.verts := hl
    have hip : x.val ∈ range (T.portal 0) := C.stepped_left_rim (by decide) ▸ And.intro hl' hm'
    obtain ⟨j, hj⟩ := hip
    have he : (C.leftSociety (by decide)).boundary j = (⟨x, hl⟩ : L.verts) :=
      Subtype.ext (Subtype.ext hj)
    calc
      dL.pt x = EL.pt ⟨x, hl⟩ := pointL x hl
      _ = EL.pt ((C.leftSociety (by decide)).boundary j) := congrArg EL.pt he.symm
      _ = p₀ j := congrFun posL j
      _ = E.embedding.pt x.val := congrArg E.embedding.pt hj
      _ = dM.pt x := (pointM x hm).symm
  have right_agree (x : ↥Dᶜ) (hr : x ∈ R.verts) (hm : x ∈ M.verts) : dR.pt x = dM.pt x := by
    have hm' : x.val ∈ T.core.verts := hm
    have hr' : x.val ∈ C.steppedRight.verts := hr
    have hip : x.val ∈ range (T.portal (Fin.last 39)) :=
      C.stepped_right_rim (by decide) ▸ And.intro hr' hm'
    obtain ⟨j, hj⟩ := hip
    have he : (C.rightSociety (by decide)).boundary j = (⟨x, hr⟩ : R.verts) :=
      Subtype.ext (Subtype.ext hj)
    calc
      dR.pt x = ER.pt ⟨x, hr⟩ := pointR x hr
      _ = ER.pt ((C.rightSociety (by decide)).boundary j) := congrArg ER.pt he.symm
      _ = p₁ j := congrFun posR j
      _ = E.embedding.pt x.val := congrArg E.embedding.pt hj
      _ = dM.pt x := (pointM x hm).symm
  have no_both (x : ↥Dᶜ) (hl : x ∈ L.verts) (hr : x ∈ R.verts) : False := by
    have hz : x.val ∈ Subtype.val '' Z := C.stepped_overlap (by decide) ▸
      And.intro (show x.val ∈ C.steppedLeft.verts from hl) (show x.val ∈ C.steppedRight.verts from hr)
    exact x.property (Or.inr hz)
  have sharedL {z : ℂ} (hl : z ∈ dL.U) (hm : z ∈ dM.U) :
      ∃ x : ↥Dᶜ, x ∈ L.verts ∧ x ∈ M.verts ∧ dL.pt x = z ∧ dM.pt x = z := by
    rw [hDL] at hl
    rw [hDM] at hm
    have hn : ‖z‖ = E.radius 0 := le_antisymm (hEL hl) (bound hm).1
    have hp : z ∈ range p₀ := (E.cuffs 0) ▸ And.intro hm hn
    obtain ⟨j, rfl⟩ := hp
    let x := (C.leftSociety (by decide)).boundary j
    have hxL : x.val ∈ L.verts := x.property
    have hxM : x.val ∈ M.verts := T.portal_subset_core 0 ⟨j, rfl⟩
    have he : dL.pt x.val = p₀ j := (pointL x.val hxL).trans (congrFun posL j)
    exact ⟨x.val, hxL, hxM, he, (left_agree x.val hxL hxM).symm.trans he⟩
  have sharedR {z : ℂ} (hr : z ∈ dR.U) (hm : z ∈ dM.U) :
      ∃ x : ↥Dᶜ, x ∈ R.verts ∧ x ∈ M.verts ∧ dR.pt x = z ∧ dM.pt x = z := by
    rw [hDR] at hr
    rw [hDM] at hm
    have hn : ‖z‖ = E.radius (Fin.last 39) := le_antisymm (bound hm).2 (hER hr)
    have hp : z ∈ range p₁ := (E.cuffs (Fin.last 39)) ▸ And.intro hm hn
    obtain ⟨j, rfl⟩ := hp
    let x := (C.rightSociety (by decide)).boundary j
    have hxR : x.val ∈ R.verts := x.property
    have hxM : x.val ∈ M.verts := T.portal_subset_core (Fin.last 39) ⟨j, rfl⟩
    have he : dR.pt x.val = p₁ j := (pointR x.val hxR).trans (congrFun posR j)
    exact ⟨x.val, hxR, hxM, he, (right_agree x.val hxR hxM).symm.trans he⟩
  have no_inter {z : ℂ} (hl : z ∈ dL.U) (hr : z ∈ dR.U) : False := by
    rw [hDL] at hl
    rw [hDR] at hr
    exact hrad.not_ge ((hER hr).trans (hEL hl))
  let A : PlanePartUnion part := {
    drawing := drawing
    agreed := by
      intro i j x hi hj
      fin_cases i <;> fin_cases j
      · rfl
      · exact left_agree x hi hj
      · exact (no_both x hi hj).elim
      · exact (left_agree x hj hi).symm
      · rfl
      · exact (right_agree x hj hi).symm
      · exact (no_both x hj hi).elim
      · exact right_agree x hi hj
      · rfl
    shared := by
      intro i j hne z hi hj
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · exact sharedL hi hj
      · exact (no_inter hi hj).elim
      · obtain ⟨x, hl, hm, eql, eqm⟩ := sharedL hj hi
        exact ⟨x, hm, hl, eqm, eql⟩
      · exact (hne rfl).elim
      · obtain ⟨x, hr, hm, eqr, eqm⟩ := sharedR hj hi
        exact ⟨x, hm, hr, eqm, eqr⟩
      · exact (no_inter hj hi).elim
      · exact sharedR hi hj
      · exact (hne rfl).elim }
  have he_cover : (⨆ i, part i) = ⊤ := by
    apply le_antisymm le_top
    constructor
    · intro x _
      have hx : x.val ∈ ((⊤ : G.Subgraph).induce Sᶜ).verts := fun h => x.property (Or.inl h)
      rw [← C.stepped_cover (by decide)] at hx
      change x.val ∈ T.core.verts ∪ (C.steppedLeft.verts ∪ C.steppedRight.verts) at hx
      rw [Subgraph.verts_iSup]
      rcases hx with hx | hx | hx
      · exact Set.mem_iUnion.mpr ⟨1, hx⟩
      · exact Set.mem_iUnion.mpr ⟨0, hx⟩
      · exact Set.mem_iUnion.mpr ⟨2, hx⟩
    · intro x y he
      have hd : ((⊤ : G.Subgraph).induce Sᶜ).Adj x.val y.val :=
        ⟨fun h => x.property (Or.inl h), fun h => y.property (Or.inl h), he⟩
      rw [← C.stepped_cover (by decide)] at hd
      apply Subgraph.iSup_adj.mpr
      rcases hd with hd | hd | hd
      · exact ⟨1, hd⟩
      · exact ⟨0, hd.fst_mem, hd.snd_mem, he⟩
      · exact ⟨2, hd.fst_mem, hd.snd_mem, he⟩
  have embedding := A.embedding
  rw [he_cover] at embedding
  exact ⟨embedding⟩

/-- Gluing the two rural caps to the intervening drawn portion leaves a
planar graph after deleting the apex and their shared separator. -/
theorem two_apex_of_rural_caps [Finite V] (C : ExteriorShores P Z)
    (hS : S.ncard ≤ 1) (hZ : Z.ncard ≤ 1)
    (E : DrawnCylindricalPortion (P.steppedMiddle (by decide)))
    (hL : (C.leftSociety (by decide)).Rural) (hR : (C.rightSociety (by decide)).Rural) : IsTwoApex G := by
  refine ⟨capDeletion (P := P) (Z := Z), ?_, C.exists_capped_embedding E hL hR⟩
  have h := Set.ncard_union_le S (Subtype.val '' Z)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h
  exact h.trans (by omega)

end CylindricalPortion.ExteriorShores

namespace CylindricalPortion

/-- The single stationary contact case of Theorem 5.3(1), including
the clean block, the exterior dichotomy, the cap crosses and the final
planar gluing. -/
theorem single_apex_two_apex [Finite V] (P : CylindricalPortion G S m t)
    (ext : BoundedTwExternalInputs) (inputReturns : KNTWbdtw_4_1) (inputCrosses : KNTWbdtw_8_1)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (E : DrawnCylindricalPortion P)
    (a : V) (hS : S = {a}) (hlen : cylinderBlockCount t ≤ m) : IsTwoApex G := by
  obtain ⟨b, hb, ⟨E'⟩, Z, C, hZ, hL, hR⟩ :=
    P.single_apex_rural_caps ext inputReturns inputCrosses hG hfree E a hS hlen
  exact C.two_apex_of_rural_caps (by simp [hS]) hZ E' hL hR

/-- Homogenisation reduces the drawn-cylinder theorem to common contact
sets with at least two vertices. -/
theorem homogenised_cases_ge_two [Finite V] (P : CylindricalPortion G S m t)
    (ext : BoundedTwExternalInputs) (inputReturns : KNTWbdtw_4_1) (inputCrosses : KNTWbdtw_8_1)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (E : DrawnCylindricalPortion P)
    (hsize : cylinderBlockCount t ^ (S.ncard + 1) * S.ncard.factorial ≤ m) :
    IsTwoApex G ∨
      ∃ (cut : Fin (cylinderBlockCount t + 1) → ℕ) (A : Set V)
        (Q : CylindricalPortion G A (cut (Fin.last (cylinderBlockCount t)) - cut 0) t),
        A ⊆ S ∧ 2 ≤ A.ncard ∧ StrictMono cut ∧ (∀ i, cut i ≤ m) ∧
        cylinderBlockCount t ≤ cut (Fin.last (cylinderBlockCount t)) - cut 0 ∧
        (∀ j : Fin (cylinderBlockCount t), P.contacts (cut j.castSucc) (cut j.succ) = A) ∧
        Nonempty (DrawnCylindricalPortion Q) := by
  obtain ⟨cut, A, Q, hA, hcut, hbounds, hlen, hblocks, ⟨F⟩⟩ :=
    P.homogenised_drawn_slice ext hsize E
  by_cases h : 2 ≤ A.ncard
  · exact Or.inr ⟨cut, A, Q, hA, h, hcut, hbounds, hlen, hblocks, ⟨F⟩⟩
  · have hn := homogenised_contact_set_nonempty ext hG Q F hlen
    have hcard : A.ncard = 1 := by have := hn.ncard_pos; omega
    obtain ⟨a, hAeq⟩ := Set.ncard_eq_one.mp hcard
    exact Or.inl (Q.single_apex_two_apex ext inputReturns inputCrosses hG hfree F a hAeq hlen)

end CylindricalPortion
end Paper2
