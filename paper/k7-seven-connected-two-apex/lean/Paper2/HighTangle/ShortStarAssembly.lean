module

public import Paper2.HighTangle.TorsoBramble
public import Paper2.HighTangle.TorsoStarCurvature
public import Paper2.HighTangle.TorsoExceptionalAnchors
public import Paper2.HighTangle.TorsoStarLift
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A uniform credit budget for the marks in one intact guarded grid. -/
def shortStarGridWidth (a j h : ℕ) : ℕ :=
  let b := a + h + 2 * 2 ^ a
  let e := 4 * j + 388 * 2 ^ (b + j)
  let p := h + 17 * 2 ^ a + 1
  10 * e + 6 * p + j + 10

private def apexLabels (G : SimpleGraph V) (A : Finset V) (v : V) : Set V :=
  {y ∈ (A : Set V) | G.Adj y v}

private theorem degree_eq_of_induced_neighbours [Finite V] {R : Set V} (v : R)
    (h : G.neighborSet v.val ⊆ R) : degree (G.induce R) v = degree G v.val := by
  have e : Subtype.val '' (G.induce R).neighborSet v = G.neighborSet v.val := by
    ext w
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hw => ⟨⟨w, h hw⟩, hw, rfl⟩⟩
  unfold Paper2.degree
  rw [← e, ncard_image_of_injective _ Subtype.val_injective]

private theorem fan_of_induced [Finite V] {R : Set V} {x : R} {X : Set R} {Y : Set V} {k : ℕ}
    (P : Fan (G.induce R) x X k) (hY : Subtype.val '' X ⊆ Y) :
    ∃ Q : Fan G x.val Y k, Q.vertices ⊆ R := by
  let f : G.induce R ↪g G := Embedding.induce R
  have support (i : Fin k) := Walk.support_map f.toHom (P.walk i)
  let Q : Fan G x.val Y k :=
    { first := fun i => (P.first i).val
      last := fun i => (P.last i).val
      edge := fun i => P.edge i
      walk := fun i => (P.walk i).map f.toHom
      isPath := fun i => (P.isPath i).map f.injective
      last_mem := fun i => hY ⟨P.last i, P.last_mem i, rfl⟩
      center_avoided := by
        intro i hi
        have hm : x.val ∈ (P.walk i).support.map f.toHom := support i ▸ hi
        obtain ⟨z, hz, h⟩ := List.mem_map.1 hm
        exact P.center_avoided i ((f.injective h) ▸ hz)
      disjoint := by
        intro i j hij
        refine Set.disjoint_left.2 ?_
        intro v hi hj
        change v ∈ ((P.walk i).map f.toHom).support at hi
        change v ∈ ((P.walk j).map f.toHom).support at hj
        have hmi : v ∈ (P.walk i).support.map f.toHom := support i ▸ hi
        have hmj : v ∈ (P.walk j).support.map f.toHom := support j ▸ hj
        obtain ⟨u, hu, hu'⟩ := List.mem_map.1 hmi
        obtain ⟨w, hw, hw'⟩ := List.mem_map.1 hmj
        exact Set.disjoint_left.1 (P.disjoint hij) hu ((f.injective (hu'.trans hw'.symm)).symm ▸ hw) }
  refine ⟨Q, ?_⟩
  rintro v (rfl | hv)
  · exact x.2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    change v ∈ ((P.walk i).map f.toHom).support at hi
    have hm : v ∈ (P.walk i).support.map f.toHom := support i ▸ hi
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hm
    exact w.2

set_option maxHeartbeats 1000000 in
/-- The deletion-robust star argument for one clean guard. Its bramble
lies in the guarded grid and its neighbours stay under the guard. -/
theorem short_star_from_clean_guard_bramble [Finite V] (hc : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (fmw : FMW2013_9) {W : Set V}
    (d : PlaneEmbedding (G.induce W) univ) (hconn : (G.induce W).Connected)
    (A Sep : Finset V) (hA : Disjoint (A : Set V) W)
    (hout : ∀ x ∈ W, ∀ y ∉ W ∪ (A : Set V), G.Adj x y → x ∈ Sep)
    (a j h : ℕ) (ha : A.card ≤ a) (hj : Sep.card ≤ j) (H : Finset W) (hh : H.card ≤ h)
    {Ω K Y : Set W} (hKΩ : K ⊆ Ω) (hKY : K ⊆ Y)
    (hΩ : ∀ x ∈ K, (G.induce W).neighborSet x ⊆ Ω)
    (hclean : ∀ x ∈ Ω, ∀ y ∈ A, ¬ G.Adj y x.val)
    (hHd : Disjoint Ω (H : Set W))
    (hgrid : HasBrambleOn (G.induce W) K (shortStarGridWidth a j h)) :
    ∃ x : W, {y ∈ (A : Set V) | G.Adj x.val y}.ncard = 2 ∧
      ∃ S : ShortClosedStar d x, Disjoint S.vertices (H : Set W) ∧
        inner (d.cycleImage S.rim) ∈ (induced_plane_drawing d ({x}ᶜ : Set W)).faces ∧
        d.pt x ∈ inner (d.cycleImage S.rim) ∧
        ∃ Q : Fan (G.induce W) x Y 4, Disjoint Q.vertices (H : Set W) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let F := G.induce W
  let U := ((Finset.univ : Finset W).filter (fun x =>
    degree F x ≤ 5 ∧ 3 ≤ (apexLabels G A x.val).ncard)).image Subtype.val
  obtain ⟨res, hresU, hres, reserved⟩ := reserve_singleton_triples (G := G) A U
  let B := (Finset.univ : Finset W).filter (fun x => x.val ∈ res)
  let D := H ∪ B
  let A' := A ∪ D.image Subtype.val
  have hDavoid : Disjoint Ω (D : Set W) := by
    refine Set.disjoint_left.2 ?_
    intro x hx hxD
    rcases Finset.mem_union.1 hxD with hxH | hxB
    · exact Set.disjoint_left.1 hHd hx hxH
    · have hxU := hresU (Finset.mem_filter.1 hxB).2
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 hxU
      have he : y = x := Subtype.ext hxy
      subst y
      have hlabel := (Finset.mem_filter.1 hy).2.2
      have hzero : apexLabels G A x.val = ∅ := eq_empty_iff_forall_notMem.2
        (fun w hw => hclean x hx w hw.1 hw.2)
      rw [hzero, ncard_empty] at hlabel
      omega
  have hBcard : B.card ≤ res.card := by
    rw [← Finset.card_image_of_injective B Subtype.val_injective]
    exact Finset.card_le_card (by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_filter.1 hw).2)
  let s := 2 ^ a
  let b := a + h + 2 * s
  let e := 4 * j + 388 * 2 ^ (b + j)
  let p := h + 17 * s + 1
  have hchoose : A.card.choose 3 ≤ s := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ha)
  have hDcard : D.card ≤ h + 2 * s := by
    have hunion := Finset.card_union_le H B
    change (H ∪ B).card ≤ h + 2 * s
    omega
  have hAcard : A'.card ≤ b := by
    have hunion := Finset.card_union_le A (D.image Subtype.val)
    have h' := Finset.card_image_le (s := D) (f := Subtype.val)
    change (A ∪ D.image Subtype.val).card ≤ a + h + 2 * s
    omega
  let width := shortStarGridWidth a j h
  have hwidth : width = 10 * e + 6 * p + j + 10 := rfl
  obtain ⟨component, hcomponent⟩ := hgrid.component_after_deletion (by omega : 0 < width) (hDavoid.mono_left hKΩ)
  let R : Set W := componentVertices component
  let F' := F.induce R
  have hR (x : R) : x.val ∉ D := by
    obtain ⟨v, _, he⟩ := x.2
    exact he ▸ v.2
  have hsep : ∀ x ∈ R, ∀ y ∉ R, F.Adj x y → y ∈ (D : Set W) :=
    fun x hx y hy he => componentVertices_boundary_subset component ⟨hy, x, hx, he.symm⟩
  obtain ⟨L, hL, hLcard, ⟨T⟩⟩ := exists_anchored_torso_of_bramble (by omega : 4 ≤ width) hcomponent
  let _ : Finite T.Vertex := T.finite
  let _ : Fintype T.Vertex := Fintype.ofFinite T.Vertex
  let inc : F' ↪g G := (Embedding.induce R).trans (Embedding.induce W)
  let vAnchor (v : T.Vertex) : W := (T.anchor v).val
  let tar (v : T.Vertex) : V := inc (T.anchor v)
  have htar : Function.Injective tar := inc.injective.comp T.anchor.injective
  let K' := (Set.toFinite (T.anchor ⁻¹' L)).toFinset
  have hKcard : width ≤ K'.card := by
    change width ≤ (Set.toFinite (T.anchor ⁻¹' L)).toFinset.card
    rwa [← ncard_eq_toFinset_card, ncard_preimage_of_injective_subset_range T.anchor.injective T.retainsMarks]
  have outside : ∀ x : R, ∀ y ∉ range inc ∪ (A' : Set V), G.Adj (inc x) y → inc x ∈ Sep := by
    intro x y hy hxy
    have hnot : y ∉ (A' : Set V) := fun h => hy (Or.inr h)
    by_cases hyW : y ∈ W
    · let z : W := ⟨y, hyW⟩
      have hzR : z ∉ R := fun hz => hy (Or.inl ⟨⟨z, hz⟩, rfl⟩)
      have hzD := hsep x.val x.2 z hzR hxy
      exact (hnot (Finset.mem_union_right _ (Finset.mem_image.2 ⟨z, hzD, rfl⟩))).elim
    · exact hout _ x.val.2 _ (fun u => u.elim hyW (fun h => hnot (Finset.mem_union_left _ h))) hxy
  have hLarge : 4 ≤ (range (inc ∘ T.anchor) \ (Sep : Set V)).ncard := by
    have h₁ : width ≤ (range tar).ncard := by
      rw [ncard_range_of_injective htar, Nat.card_eq_fintype_card]
      exact hKcard.trans (Finset.card_le_univ K')
    have heq : (range tar \ (Sep : Set V)) ∪ (range tar ∩ Sep) = range tar := by
      ext z
      exact ⟨fun hz => hz.elim And.left And.left, fun hz => by
        by_cases hm : z ∈ (Sep : Set V)
        · exact Or.inr ⟨hz, hm⟩
        · exact Or.inl ⟨hz, hm⟩⟩
    have h₂ : (range tar).ncard ≤ (range tar \ (Sep : Set V)).ncard + Sep.card := by
      calc
        _ = ((range tar \ (Sep : Set V)) ∪ (range tar ∩ Sep)).ncard := congrArg Set.ncard heq.symm
        _ ≤ (range tar \ (Sep : Set V)).ncard + (range tar ∩ (Sep : Set V)).ncard := ncard_union_le _ _
        _ ≤ _ := Nat.add_le_add_left (by simpa using ncard_le_ncard (show range tar ∩ (Sep : Set V) ⊆ Sep from inter_subset_right)) _
    change 4 ≤ (range tar \ (Sep : Set V)).ncard
    omega
  obtain ⟨E, hEsize, hE⟩ := T.exists_bounded_exceptional_anchors inc hc hfree A' Sep outside hLarge
  have hEbound : E.card ≤ e := by
    have hb' : ((A' : Set V) ∪ Sep).ncard ≤ b + j := by
      have hk := ncard_union_le (A' : Set V) (Sep : Set V)
      simp only [ncard_coe_finset] at hk
      omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hb'
    have hchoose4 := (Nat.choose_le_two_pow A'.card 4).trans (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : A'.card ≤ b + j))
    dsimp [e]
    omega
  obtain ⟨P⟩ := planar_minor_transport (induced_plane_drawing d R) T.model
  obtain ⟨Pdel, hdelSize, hdelSub, hdels⟩ := P.cover_faces_with_deleted_points d (fun _ => rfl)
    (fun _ _ _ => rfl) D (fun x hx hxR => hR ⟨x, hxR⟩ hx)
  have noDadj (v : T.Vertex) (hv : ∀ f ∈ Pdel, P.drawing.pt v ∉ frontier f) :
      ∀ x ∈ D, ¬ F.Adj (vAnchor v) x := by
    intro x hxD he
    obtain ⟨f, hf, _, hall⟩ := hdels x hxD
    exact hv f hf (hall v (T.anchor v) (T.anchored v) he)
  have noDlabel (v : T.Vertex) (hv : ∀ f ∈ Pdel, P.drawing.pt v ∉ frontier f) :
      apexLabels G A' (tar v) = apexLabels G A (tar v) := by
    ext z
    constructor
    · rintro ⟨hz, hzAdj⟩
      rcases Finset.mem_union.1 hz with hz | himg
      · exact ⟨hz, hzAdj⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 himg
        exact (noDadj v hv y hy hzAdj.symm).elim
    · rintro ⟨hz, he⟩
      exact ⟨Finset.mem_union_left _ hz, he⟩
  have origDegree (v : T.Vertex) (hv : v ∉ E) (hP : ∀ f ∈ Pdel, P.drawing.pt v ∉ frontier f) :
      degree F (vAnchor v) = degree T.graph v := by
    have hl : F.neighborSet (vAnchor v) ⊆ R := fun y hy => by
      by_contra hn
      exact noDadj v hP y (hsep _ (T.anchor v).2 y hn hy) hy
    rw [← degree_eq_of_induced_neighbours (T.anchor v) hl]
    unfold Paper2.degree
    rw [← T.neighbourhood_of_retained_neighbours v (hE v hv).1, ncard_image_of_injective _ T.anchor.injective]
  let M := T.model.comp (MinorModel.ofHom inc.toHom inc.injective)
  have anchorM (v : T.Vertex) : tar v ∈ M.bag v := ⟨T.anchor v, T.anchored v, rfl⟩
  let cand := (Finset.univ : Finset T.Vertex).filter (fun v => tar v ∈ U ∧ tar v ∉ res ∧ degree T.graph v ≤ 5)
  have hrW : ∀ y ∈ res, y ∈ W := by
    intro y hy
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 (hresU hy)
    exact w.2
  have hAR : Disjoint A res := Finset.disjoint_left.2 fun _ ha hr => Set.disjoint_left.1 hA ha (hrW _ hr)
  have hAM : ∀ y ∈ A, ∀ v, y ∉ M.bag v := by
    rintro y hy v ⟨z, _, rfl⟩
    exact Set.disjoint_left.1 hA hy z.val.2
  have hRM : ∀ y ∈ res, ∀ v, y ∉ M.bag v := by
    rintro y hy v ⟨z, _, rfl⟩
    exact hR z (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩))
  obtain ⟨Psing, hsSub, hsSize, hsCover⟩ := facial_cover_of_reserved_singleton_triples fmw P.drawing
    T.threeConnected hfree M tar anchorM A U res hAR hAM hRM reserved cand 5
    (fun _ hv => (Finset.mem_filter.1 hv).2)
  let Q := Pdel ∪ Psing
  have hQ : (Q : Set (Set ℂ)) ⊆ P.drawing.faces := by
    rw [Finset.coe_union]
    exact union_subset hdelSub hsSub
  have hQsize : Q.card + 1 ≤ p := by
    have h := Finset.card_union_le Pdel Psing
    change (Pdel ∪ Psing).card + 1 ≤ _
    dsimp only [p]
    omega
  have hQdel {v : T.Vertex} (hv : ∀ f ∈ Q, P.drawing.pt v ∉ frontier f) :
      ∀ f ∈ Pdel, P.drawing.pt v ∉ frontier f := fun f hf => hv f (Finset.mem_union_left _ hf)
  have cover (v : T.Vertex) (hv : v ∉ E) (hvQ : ∀ f ∈ Q, P.drawing.pt v ∉ frontier f)
      (hdeg : degree T.graph v < 6) : (apexLabels G A' (tar v)).ncard ≤ 2 := by
    rw [noDlabel v (hQdel hvQ)]
    by_contra! h3
    have h3' : 3 ≤ (apexLabels G A (vAnchor v).val).ncard := by
      change 3 ≤ (apexLabels G A (tar v)).ncard
      omega
    have hU : tar v ∈ U := Finset.mem_image.2 ⟨vAnchor v,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [origDegree v hv (hQdel hvQ)]; omega, h3'⟩, rfl⟩
    have hres : tar v ∉ res := fun hz => hRM _ hz v (anchorM v)
    have hvC : v ∈ cand := Finset.mem_filter.2 ⟨Finset.mem_univ _, hU, hres, by omega⟩
    obtain ⟨q, hq, hqv⟩ := hsCover v hvC (show 3 ≤ (apexLabels G A (tar v)).ncard from by omega)
    exact hvQ q (Finset.mem_union_right _ hq) hqv
  have hKmem {v : T.Vertex} (hv : v ∈ K') : vAnchor v ∈ K := by
    have h' : v ∈ T.anchor ⁻¹' L := (Set.toFinite (T.anchor ⁻¹' L)).mem_toFinset.1 hv
    exact hL h'
  have hKlabels (v : T.Vertex) (hv : v ∈ K' \ E) : apexLabels G A' (tar v) = ∅ := by
    have hvK := hKmem (Finset.mem_sdiff.1 hv).1
    apply eq_empty_iff_forall_notMem.2
    rintro z ⟨hz, e⟩
    rcases Finset.mem_union.1 hz with hz | hz
    · exact hclean (vAnchor v) (hKΩ hvK) z hz e
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact Set.disjoint_left.1 hDavoid (hΩ _ hvK e.symm) hy
  have hcredit : 9 * E.card + 6 * (Q.card + 1) < K'.card - E.card := by omega
  obtain ⟨v, hv, hQv, hlabel, S, hS, hCav, hCtr, ⟨fan⟩⟩ := T.exists_short_star_and_two_labelled_fan P.drawing
    E K' Q hQ (apexLabels G A' ∘ tar) (fun v hv => (hE v hv).2) cover (fun v hv => (hE v hv).1)
    hKlabels hcredit (by omega)
  have noPoints (x : W) (hx : x ∈ D) (i : Fin 5) : P.pointMap (d.pt x) ∉ (S.face i).val := by
    intro hx'
    obtain ⟨f, hf, hp, _⟩ := hdels x hx
    have heq := P.drawing.eq_of_mem_faces (hdelSub hf) (S.face i).2.1 hp hx'
    exact hQdel hQv f hf (heq.symm ▸ (S.face i).2.2)
  obtain ⟨star, hstarR, hstarCav, hstarPt⟩ := lifts_short_closed_star_with_cavity d hconn
    (componentVertices_connected component) hsep T P S hCav hCtr (fun i y hy => (hE y (hS i y hy)).1)
    noPoints (noDadj v (hQdel hQv))
  have endsY : Subtype.val '' (T.anchor '' (K' : Set T.Vertex)) ⊆ Y := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hKY (hKmem hw)
  obtain ⟨F4, hFanR⟩ := fan_of_induced fan endsY
  have hRdis : Disjoint R (H : Set W) := Set.disjoint_left.2 fun v hv hvH =>
    hR ⟨v, hv⟩ (Finset.mem_union_left _ hvH)
  have hLabelA : (apexLabels G A (tar v)).ncard = 2 := (noDlabel v (hQdel hQv)) ▸ hlabel
  have hSym : {y ∈ (A : Set V) | G.Adj (tar v) y} = apexLabels G A (tar v) := by
    ext y
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  exact ⟨vAnchor v, hSym.symm ▸ hLabelA, star, hRdis.mono_left hstarR,
    hstarCav, hstarPt, F4, hRdis.mono_left hFanR⟩

end Paper2.HighTangle
