module

public import Paper2.ExtKNTW18.Cosmopolitan
import GraphMinor.GM09.RuralClean
import GraphMinor.GM09.RuralExtend
import GraphMinor.Surface.PolyMoves

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type}

private theorem angles_in_upper_semicircle (Ω : CyclicPerm V) {v : V} (hv : v ∈ Ω.bar) :
    ∃ (L : List V) (θ : V → ℝ), Ω.IsOrbitList L ∧ IsValidAngle L θ ∧ θ v = 0 ∧
      ∀ w ∈ Ω.bar, 0 ≤ θ w ∧ θ w < 1 ∧ (w ≠ v → 0 < θ w) := by
  classical
  obtain ⟨L, hL, hhead⟩ := Ω.exists_isOrbitList_starting_at hv
  have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.2.1
  have hpos' : (0 : ℝ) < L.length := Nat.cast_pos.mpr hpos
  let θ (w : V) : ℝ :=
    if hw : w ∈ L then (CyclicPerm.indexOfMem L hw : ℝ) / L.length else 0
  have hget (i : ℕ) (hi : i < L.length) : θ L[i] = (i : ℝ) / (L.length : ℝ) := by
    simp only [θ, List.getElem_mem hi, dite_eq_left]
    rw [CyclicPerm.indexOfMem_getElem hL.1 hi]
  have hzero : θ v = 0 := by
    rw [← hhead hpos, hget]
    norm_num
  have hlt (i : ℕ) (hi : i < L.length) : θ L[i] < 1 := by
    rw [hget, div_lt_iff₀ hpos', one_mul]
    exact_mod_cast hi
  refine ⟨L, θ, hL, ⟨?_, ?_⟩, hzero, ?_⟩
  · intro i j hi hj hij
    rw [hget i hi, hget j hj]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hpos'
  · intro i hi
    have h₀ : θ L[0] = 0 := by rw [hhead, hzero]
    rw [h₀, zero_add]
    exact (hlt i hi).trans (by linarith [Real.pi_gt_three])
  · intro w hw
    rw [← hL.2.2.1, mem_ofPred_eq, List.mem_iff_getElem] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    refine ⟨by rw [hget]; positivity, hlt i hi, ?_⟩
    intro hne
    have hi' : 0 < i := Nat.pos_of_ne_zero fun he => hne (he ▸ hhead hpos)
    rw [hget]
    exact div_pos (Nat.cast_pos.mpr hi') hpos'

private theorem drawing_agrees_on_inner_disc {G : Graph V E} {Γ : GraphDrawing G EuclideanPlane}
    {D I : Set EuclideanPlane} (hD : IsClosedDisc D) (hI : IsClosedDisc I) (hsub : I ⊆ D)
    {φ : Circle ≃ₜ subBd D} {ψ : Circle ≃ₜ subBd I}
    (hφ : IsClockwiseDiscHomeo D φ) (hψ : IsClockwiseDiscHomeo I ψ)
    {Ω : CyclicPerm V} (hΩ : Ω.bar ⊆ V(G))
    (houter : DrawingAgreesWithOArcHomeo Γ Ω (subBd D) φ)
    (hinner : ∀ v ∈ Ω.bar, graphDrawingVertexSet Γ v ⊆ subBd I) :
    DrawingAgreesWithOArcHomeo Γ Ω (subBd I) ψ := by
  refine ⟨hinner, ?_⟩
  intro a b c h
  obtain ⟨hab, hac, hbc, ha, hb, hc, _⟩ := Ω.isClockwise3_iff.mp h
  obtain ⟨s, t, u, hst, htu, hus, hs, ht, hu⟩ := houter.2 a b c h
  let coord (v : V) (hv : v ∈ Ω.bar) : Circle := ψ.symm
    ⟨vertexPt Γ v, hinner v hv (by rw [vertexSet_eq_vertexPt Γ (hΩ hv)]; rfl)⟩
  have hp (v : V) (hv : v ∈ Ω.bar) : (ψ (coord v hv)).1 = vertexPt Γ v := by
    simp [coord]
  have hmatch {x : Circle} {v : V} (hv : v ∈ Ω.bar)
      (hx : (φ x).1 ∈ graphDrawingVertexSet Γ v) : (ψ (coord v hv)).1 = (φ x).1 := by
    rw [vertexSet_eq_vertexPt Γ (hΩ hv)] at hx
    exact (hp v hv).trans hx.symm
  have ne {v w : V} (hv : v ∈ Ω.bar) (hw : w ∈ Ω.bar) (hne : v ≠ w) :
      coord v hv ≠ coord w hw := fun h =>
    hne (vertexPt_injOn Γ (hΩ hv) (hΩ hw)
      ((hp v hv).symm.trans ((congrArg (fun p => (ψ p).1) h).trans (hp w hw))))
  have hcy : CircleCyclic (coord a ha) (coord b hb) (coord c hc) := by
    rcases circleCyclic_or (ne ha hb hab) (ne ha hc hac) (ne hb hc hbc) with h | h
    · exact h
    · have hr := order_of_nested_euclideanPlane hI hD hsub rfl rfl hψ hφ h
        (hmatch ha hs) (hmatch hc hu) (hmatch hb ht)
      exact (not_circleCyclic_both (circleCyclic_exp_of_lt hst htu hus) hr).elim
  obtain ⟨p, q, hp0, hpq, hq₂, hp', hq'⟩ := hcy
  let a₀ := Complex.arg (coord a ha : ℂ)
  have ha₀ : Circle.exp a₀ = coord a ha := Circle.exp_arg _
  refine ⟨a₀, a₀ + p, a₀ + q, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [ha₀, hp a ha, vertexSet_eq_vertexPt Γ (hΩ ha)]
    rfl
  · rw [Circle.exp_add, ha₀, ← hp', hp b hb, vertexSet_eq_vertexPt Γ (hΩ hb)]
    rfl
  · rw [Circle.exp_add, ha₀, ← hq', hp c hc, vertexSet_eq_vertexPt Γ (hΩ hc)]
    rfl

/-- An isolated loop on the common boundary can be drawn in the outer
disc and outside the interior of the inner disc. -/
theorem rural_single_boundary_loop (N : Neighborhood V E) {e : E} {v : V}
    (hV : V(N.G) = N.Ω.bar) (hΩ : N.Ω₀ = N.Ω)
    (hE : E(N.G) = {e}) (hl : N.G.IsLink e v v) : N.IsRural := by
  classical
  have hv := hV ▸ hl.left_mem
  obtain ⟨L, θ, hL, hθ, hzero, hrange⟩ := angles_in_upper_semicircle N.Ω hv
  let ν (w : V) := complexPlane (Circle.exp (θ w) : ℂ)
  have hnorm (w : V) : ‖(Circle.exp (θ w) : ℂ)‖ = 1 := Circle.norm_coe _
  have him (w : V) : (Circle.exp (θ w) : ℂ).im = Real.sin (θ w) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hsign (w : V) (hw : w ∈ N.Ω.bar) : 0 ≤ (Circle.exp (θ w) : ℂ).im := by
    by_cases he : w = v
    · rw [he, him, hzero, Real.sin_zero]
    · rw [him]
      exact (Real.sin_pos_of_pos_of_lt_pi ((hrange w hw).2.2 he)
        ((hrange w hw).2.1.trans (by linarith [Real.pi_gt_three]))).le
  have hstrict (w : V) (hw : w ∈ N.Ω.bar) (hne : w ≠ v) :
      0 < (Circle.exp (θ w) : ℂ).im := by
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi ((hrange w hw).2.2 hne)
      ((hrange w hw).2.1.trans (by linarith [Real.pi_gt_three]))
  obtain ⟨hupper, hupperBd⟩ := isClosedDisc_halfD (σ := 1) one_ne_zero
  obtain ⟨hlower, hlowerBd⟩ := isClosedDisc_halfD (σ := -1) (by norm_num)
  let I := complexPlane '' halfD 1
  let J := complexPlane '' halfD (-1)
  have hI₀ := hupper.image complexPlane.continuous.continuousOn complexPlane.symm.continuous.continuousOn
    (fun x _ => complexPlane.symm_apply_apply x)
  have hJ₀ := hlower.image complexPlane.continuous.continuousOn complexPlane.symm.continuous.continuousOn
    (fun x _ => complexPlane.symm_apply_apply x)
  have hI : IsClosedDisc I := hI₀.1
  have hJ : IsClosedDisc J := hJ₀.1
  have hIbd : subBd I = complexPlane '' discBd (halfD 1) :=
    (subBd_eq_discBd_euclideanPlane hI).trans hI₀.2
  have outside {w : EuclideanPlane} (hw : w ∈ subBd I) : w ∉ interior I := by
    rw [subBd, ← compl_eq_univ_sdiff, closure_compl] at hw
    exact hw.2
  have hD : IsClosedDisc ClosedUnitDisc := ⟨Homeomorph.refl ClosedUnitDisc⟩
  have into {σ : ℝ} : complexPlane '' halfD σ ⊆ ClosedUnitDisc := by
    rintro _ ⟨z, hz, rfl⟩
    change complexPlane z ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hz.1
  have hνI (w : V) (hw : w ∈ N.Ω.bar) : ν w ∈ subBd I := by
    rw [hIbd, hupperBd]
    exact ⟨_, Or.inl ⟨hnorm w, by simpa using hsign w hw⟩, rfl⟩
  have hνD (w : V) : ν w ∈ subBd ClosedUnitDisc :=
    (circleHomeomorphSubBdClosedUnitDisc (Circle.exp (θ w))).2
  have hνv : ν v ∈ discBd J := by
    rw [hJ₀.2, hlowerBd]
    exact ⟨_, Or.inr ⟨(hnorm v).le, by rw [him, hzero, Real.sin_zero]⟩, rfl⟩
  have hjoint : J ⊆ ClosedUnitDisc \ interior I := by
    intro w hw
    refine ⟨into hw, ?_⟩
    intro hwi
    obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨y, hy, heq⟩ := interior_subset hwi
    have hyx : y = x := complexPlane.injective heq
    subst y
    have hxim : x.im = 0 := by
      have ha : 0 ≤ 1 * x.im := hy.2
      have hb : 0 ≤ -1 * x.im := hx.2
      linarith
    have hxBd : complexPlane x ∈ subBd I := by
      rw [hIbd, hupperBd]
      exact ⟨x, Or.inr ⟨hx.1, hxim⟩, rfl⟩
    exact outside hxBd hwi
  have hνinj : InjOn ν V(N.G) := by
    rw [hV]
    exact fun _ hu _ hw he =>
      injOn_circle_exp_of_isValidAngle hL hθ hu hw (complexPlane.injective he)
  let H := Graph.noEdge V(N.G) E
  let T := N.G.induce {v}
  have hH : H ≤ N.G := noEdge_le_iff.mpr Subset.rfl
  have hT : T ≤ N.G := induce_le (singleton_subset_iff.mpr hl.left_mem)
  have hle : T.IsLink e v v := ⟨hl, mem_singleton v, mem_singleton v⟩
  have hTe : E(T) = {e} :=
    (hT.edgeSet_mono.trans hE.subset).antisymm (singleton_subset_iff.mpr hle.edge_mem)
  obtain ⟨ΓH, hΓH, hνH⟩ := GraphDrawing.of_edgeless (G := H) N.finite_V rfl hνinj
  obtain ⟨ΓT, hΓT, hνT⟩ := GraphDrawing.of_single_loop (G := T) rfl hTe hle hJ.isOArc_discBd hνv
  have hmeet : ΓH.drawing.U ∩ ΓT.drawing.U ⊆ ν '' (V(H) ∩ V(T)) := by
    rw [hΓH, hΓT]
    rintro _ ⟨⟨w, hw, rfl⟩, hwJ⟩
    have he : w = v := by
      by_contra hn
      obtain ⟨x, hx, he⟩ := discBd_subset J hwJ
      obtain rfl : x = (Circle.exp (θ w) : ℂ) := complexPlane.injective he
      have hlim : 0 ≤ -1 * (Circle.exp (θ w) : ℂ).im := hx.2
      linarith [hstrict w (hV ▸ hw) hn]
    exact ⟨w, ⟨hw, he⟩, rfl⟩
  obtain ⟨Γ, hΓ, hνΓ⟩ := GraphDrawing.glue hH hT (union_eq_left.mpr hT.vertexSet_mono)
    (by change ∅ ∪ E(T) = E(N.G); rw [empty_union, hTe, hE])
    ((disjoint_empty _).symm) hνinj ΓH ΓT hνH hνT hmeet
  have hpt (w : V) (hw : w ∈ N.Ω.bar) : graphDrawingVertexSet Γ w = {ν w} := by
    rw [graphDrawingVertexSet_eq_singleton Γ (hV.symm ▸ hw), hνΓ]
  have houter (w : V) (hw : w ∈ N.Ω.bar) : graphDrawingVertexSet Γ w ⊆ subBd ClosedUnitDisc := by
    rw [hpt w hw]
    exact singleton_subset_iff.mpr (hνD w)
  have hinner (w : V) (hw : w ∈ N.Ω.bar) : graphDrawingVertexSet Γ w ⊆ subBd I := by
    rw [hpt w hw]
    exact singleton_subset_iff.mpr (hνI w hw)
  let φ := circleHomeomorphSubBdClosedUnitDisc
  have hag := drawingAgrees_of_angles hL hθ φ houter (fun w hw => by rw [hpt w hw]; rfl)
  obtain ⟨ψ, hψ⟩ := exists_isClockwiseDiscHomeo hI
  have hag' := drawing_agrees_on_inner_disc hD hI into isClockwiseDiscHomeo_closedUnitDisc hψ
    N.bar_subset hag hinner
  refine ⟨Γ, ClosedUnitDisc, I, hD, into, ?_, ?_, ?_, ⟨φ, isClockwiseDiscHomeo_closedUnitDisc, hag⟩,
    Or.inr ⟨hI, ψ, hψ, hΩ.symm ▸ hag'⟩⟩
  · rw [hΓ, hΓH, hΓT]
    rintro w (⟨a, ha, rfl⟩ | hwJ)
    · refine ⟨subBd_subset_of_isClosed hD.isCompact.isClosed (hνD a), ?_⟩
      exact outside (hνI a (hV ▸ ha))
    · exact hjoint (discBd_subset J hwJ)
  · exact fun w hw => iff_of_true (houter _ (hV ▸ hw)) (hV ▸ hw)
  · rw [hΩ]
    exact fun w hw => iff_of_true (hinner _ (hV ▸ hw)) (hV ▸ hw)

/-- Deleting one boundary loop is a planar truncation with the same
vertex set and boundary permutation. -/
theorem boundary_loop_deletion_is_planarTruncation (S : Society V E) {e : E} {v : V}
    (hv : v ∈ S.Ω.bar) (he : S.G.IsLink e v v) :
    ∃ U N, U.G = S.G.deleteEdges {e} ∧ U.Ω = S.Ω ∧ IsPlanarTruncation S U N := by
  let U : Society V E := ⟨S.G.deleteEdges {e}, S.Ω, S.finite_V,
    S.finite_E.subset (deleteEdges_le (G := S.G)).edgeSet_mono, S.bar_subset⟩
  let H := (S.G.induce S.Ω.bar).restrict {e}
  have hH : H ≤ S.G := restrict_le.trans (induce_le S.bar_subset)
  let N : Neighborhood V E := ⟨H, S.Ω, S.Ω, S.Ω.finite_bar,
    S.finite_E.subset hH.edgeSet_mono, Subset.rfl, Subset.rfl⟩
  have hl : H.IsLink e v v := ⟨mem_singleton e, ⟨he, hv, hv⟩⟩
  have hE : E(H) = {e} := by
    refine (inter_subset_right : E(H) ⊆ {e}).antisymm ?_
    exact singleton_subset_iff.mpr hl.edge_mem
  have hr := rural_single_boundary_loop N rfl rfl hE hl
  refine ⟨U, N, rfl, rfl, isPlanarTruncation_of_composition ?_ hr⟩
  refine ⟨⟨⟨deleteEdges_le, hH, union_eq_left.mpr S.bar_subset, ?_, ?_⟩, Subset.rfl⟩,
    rfl, rfl, (inter_eq_right.mpr S.bar_subset).symm⟩
  · change (E(S.G) \ {e}) ∪ E(H) = E(S.G)
    rw [hE, sdiff_union_self]
    exact union_eq_left.mpr (singleton_subset_iff.mpr he.edge_mem)
  · change Disjoint (E(S.G) \ {e}) E(H)
    rw [hE]
    exact disjoint_sdiff_left

/-- A link joining consecutive marks can be drawn in the exterior without
altering the marks or the vertex set of the core. -/
theorem consecutive_boundary_edge_deletion_is_planarTruncation (S : Society V E)
    {a b : V} {e : E} (he : S.G.IsLink e a b) (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (hab : a ≠ b) (hgap : S.Ω.interval a b = ∅) :
    ∃ U N, IsPlanarTruncation S U N ∧
      U.G = S.G.deleteEdges {e} ∧ V(U.G) = V(S.G) ∧ U.Ω = S.Ω ∧ E(U.G).ncard < E(S.G).ncard := by
  classical
  obtain ⟨N₀, h₀⟩ := exists_reflexive_planarTruncation S
  obtain ⟨R, hR, hr⟩ := h₀.exists_composition_with_same_core
  have hvR : V(R.G) = S.Ω.bar := by
    rw [hR.2.2.2, inter_eq_right.mpr hR.1.1.2.1.vertexSet_mono]
  have heR : E(R.G) = ∅ := by
    have hdis := hR.1.1.2.2.2.2
    rwa [disjoint_iff_inter_eq_empty, inter_eq_right.mpr hR.1.1.2.1.edgeSet_mono] at hdis
  let H := (S.G.induce S.Ω.bar).restrict {e}
  have hH : H ≤ S.G := restrict_le.trans (induce_le S.bar_subset)
  have hl : H.IsLink e a b := ⟨mem_singleton e, ⟨he,ha,hb⟩⟩
  have hEH : E(H) = {e} :=
    (inter_subset_right : E(H) ⊆ {e}).antisymm (singleton_subset_iff.mpr hl.edge_mem)
  let N : Neighborhood V E := ⟨H,S.Ω,S.Ω,S.Ω.finite_bar,S.finite_E.subset hH.edgeSet_mono,Subset.rfl,Subset.rfl⟩
  have hRH : R.G ≤ H := by
    have hle := (Compatible.of_le_le hR.1.1.2.1 hH).le_iff.mpr
    exact hle ⟨hvR.subset,by rw [heR]; exact empty_subset _⟩
  have hrN : N.IsRural := hr.add_boundary_edge hR.2.1.symm hR.2.2.1.symm hRH hvR.symm
    (by rw [show E(N.G) = E(H) from rfl,hEH,heR]; simp)
    (by rw [heR]; exact notMem_empty _) hl (hR.2.1 ▸ ha) (hR.2.1 ▸ hb) hab (hR.2.1 ▸ hgap)
  let U : Society V E := ⟨S.G.deleteEdges {e}, S.Ω, S.finite_V,
    S.finite_E.subset (Graph.deleteEdges_le (G := S.G)).edgeSet_mono, S.bar_subset⟩
  have hcomp : S.IsComposition U N := by
    refine ⟨⟨⟨deleteEdges_le,hH,union_eq_left.mpr S.bar_subset,?_,?_⟩,Subset.rfl⟩,
      rfl,rfl,(inter_eq_right.mpr S.bar_subset).symm⟩
    · change (E(S.G) \ {e}) ∪ E(H) = E(S.G)
      rw [hEH,sdiff_union_self]
      exact union_eq_left.mpr (singleton_subset_iff.mpr he.edge_mem)
    · change Disjoint (E(S.G) \ {e}) E(H)
      rw [hEH]
      exact disjoint_sdiff_left
  exact ⟨U,N,isPlanarTruncation_of_composition hcomp hrN,rfl,rfl,rfl,
    ncard_sdiff_singleton_lt_of_mem he.edge_mem S.finite_E⟩

/-- Every finite society has a planar truncation preserving all vertices
and the boundary permutation, with no loops at its boundary vertices. -/
theorem exists_boundary_loopless_truncation (S : Society V E) :
    ∃ U N, IsPlanarTruncation S U N ∧ V(U.G) = V(S.G) ∧ U.Ω = S.Ω ∧
      ∀ v ∈ U.Ω.bar, ¬ U.G.Adj v v := by
  classical
  have normalize (m : ℕ) : ∀ S : Society V E, E(S.G).ncard = m →
      ∃ U N, IsPlanarTruncation S U N ∧ V(U.G) = V(S.G) ∧ U.Ω = S.Ω ∧
        ∀ v ∈ U.Ω.bar, ¬ U.G.Adj v v := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro T hm
      by_cases he : ∃ v ∈ T.Ω.bar, T.G.Adj v v
      · obtain ⟨v, hv, e, hl⟩ := he
        obtain ⟨U, N, hG, hU, htr⟩ := boundary_loop_deletion_is_planarTruncation T hv hl
        have hlt : E(U.G).ncard < m := by
          have ht := ncard_sdiff_singleton_lt_of_mem hl.edge_mem T.finite_E
          simpa only [hG, edgeSet_deleteEdges, hm] using ht
        obtain ⟨W, I, hWI, hWV, hWΩ, hn⟩ := ih E(U.G).ncard hlt U rfl
        obtain ⟨O, hWO⟩ := htr.trans hWI ⟨v, hU.symm ▸ hv⟩
        exact ⟨W, O, hWO, hWV.trans (hG ▸ rfl), hWΩ.trans hU, hn⟩
      · obtain ⟨N, hN⟩ := exists_reflexive_planarTruncation T
        exact ⟨T, N, hN, rfl, rfl, fun v hv h => he ⟨v, hv, h⟩⟩
  exact normalize _ S rfl

end Paper2.ExtKNTW18
