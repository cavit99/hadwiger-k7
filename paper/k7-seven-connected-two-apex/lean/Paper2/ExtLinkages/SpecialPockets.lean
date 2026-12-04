module

public import Paper2.ExtLinkages.BranchedReturns
import Paper2.ExtLinkages.CapDecomposition
import Paper2.ExtLinkages.ExcursionReturns
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section3c
import GraphMinor.GM09.Section11b

/-! Clipping paths and comparing pockets of special returns. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set GraphMinor GraphMinor.GM09 GraphMinor.Surface Topology

/-- A subpath contains every edge of its host path incident with an
internal vertex of the subpath. -/
theorem incident_edges_of_subpath_at_interior_vertex {V E : Type} {G P Q : Graph V E}
    {a b x y v : V} (hP : IsGraphPathWithEnds G P a b) (hQ : IsGraphPathWithEnds G Q x y)
    (hQP : Q ≤ P) (hv : v ∈ V(Q) \ {x, y}) {e : E} (he : P.Inc e v) : e ∈ E(Q) := by
  obtain ⟨U, W, hUQ, hWQ, hU, hW, _, _, hUW⟩ := hQ.exists_split_at hv.1
  obtain ⟨f, hf, hfv⟩ := hU.symm.exists_inc_left_of_ne (fun h => hv.2 (Or.inl h))
  obtain ⟨g, hg, hgv⟩ := hW.exists_inc_left_of_ne (fun h => hv.2 (Or.inr h))
  have hfg : f ≠ g := fun h => disjoint_left.mp hUW hf (h.symm ▸ hg)
  have hfP := hfv.mono (hUQ.trans hQP)
  have hgP := hgv.mono (hWQ.trans hQP)
  obtain ⟨L, M, hLP, hMP, hL, hM, hLM, _, _⟩ := hP.exists_split_at (hQP.vertexSet_mono hv.1)
  have sides {d : E} (hd : P.Inc d v) : d ∈ E(L) ∨ d ∈ E(M) := by
    have hd' := hd.edge_mem
    rw [← hLM, edgeSet_subgraphUnion hLP hMP] at hd'
    exact hd'
  have in_side {K : Graph V E} {d : E} (hKP : K ≤ P) (hd : d ∈ E(K)) (h : P.Inc d v) : K.Inc d v := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, (hKP.isLink_iff hd).mpr ht⟩
  have same {K : Graph V E} {t : V} (hKp : IsGraphPathWithEnds P K v t) {d d' : E}
      (hdK : d ∈ E(K)) (hd'K : d' ∈ E(K)) (hd : P.Inc d v) (hd' : P.Inc d' v) : d = d' :=
    hKp.inc_left_unique hdK hd'K (in_side hKp.le hdK hd) (in_side hKp.le hd'K hd')
  by_contra hne
  rcases sides he with heL | heM
  · have hNL {d : E} (hdQ : d ∈ E(Q)) (hd : P.Inc d v) : d ∉ E(L) :=
      fun h => hne ((same hL.symm heL h he hd).symm ▸ hdQ)
    exact hfg (same hM ((sides hfP).resolve_left (hNL (hUQ.edgeSet_mono hf) hfP))
      ((sides hgP).resolve_left (hNL (hWQ.edgeSet_mono hg) hgP)) hfP hgP)
  · have hNM {d : E} (hdQ : d ∈ E(Q)) (hd : P.Inc d v) : d ∉ E(M) :=
      fun h => hne ((same hM heM h he hd).symm ▸ hdQ)
    exact hfg (same hL.symm ((sides hfP).resolve_right (hNM (hUQ.edgeSet_mono hf) hfP))
      ((sides hgP).resolve_right (hNM (hWQ.edgeSet_mono hg) hgP)) hfP hgP)

/-- A path starting inside a return pocket either stays in its interior
or has a first contact with the inner cuff or the return. The prefix
ending at that contact stays in the pocket. -/
theorem clip_path_to_return_boundary {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D) (P : InnerReturn D)
    {A : Graph V E} {q z : V} (hA : IsGraphPathWithEnds S.G A q z)
    (hqN : q ∈ V(N.G)) (hqI : vertexPt D.Γ q ∈ interior P.pocket) :
    let Y := N.Ω₀.bar ∪ V(P.graph)
    (A ≤ N.G ∧ Disjoint V(A) Y ∧ graphDrawingSubgraphU D.Γ A ⊆ interior P.pocket) ∨
      ∃ (x : V) (B : Graph V E), x ∈ Y ∧ B ≤ A ∧ IsGraphPathWithEnds N.G B q x ∧
        Disjoint (V(B) \ {x}) Y ∧ graphDrawingSubgraphU D.Γ B ⊆ P.pocket ∧
        z ∉ V(B) \ {x} := by
  classical
  dsimp only
  let Y := N.Ω₀.bar ∪ V(P.graph)
  have hq₀ : q ∉ N.Ω₀.bar := fun h => disjoint_left.mp P.ear.disjoint_interior hqI
    (discBd_subset _ (hclean.vertexPt_mem_discBd h))
  have hqP : q ∉ V(P.graph) := by
    intro h
    have hb : vertexPt D.Γ q ∈ discBd P.pocket := P.ear.bdL ▸
      Or.inr (vertexPt_mem_subgraphU D.Γ h P.path.le)
    rw [interior_eq_discInt_plane P.ear.disc] at hqI
    exact hqI.2 hb
  have hqY : q ∉ Y := fun h => h.elim hq₀ hqP
  have hV₀ : N.Ω₀.bar = V(T.G) ∩ V(N.G) := hcomp.2.2.1 ▸ hcomp.2.2.2
  have hqT : q ∉ V(T.G) := fun h => hq₀ (hV₀.symm ▸ ⟨h, hqN⟩)
  have annular {B : Graph V E} {x : V} (hB : IsGraphPathWithEnds S.G B q x)
      (hd : Disjoint (V(B) \ {x}) Y) : B ≤ N.G := by
    apply (le_or_le_of_isGraphPathWithEnds hcomp.1.1 hB ?_).resolve_left
      (fun h => hqT (h.vertexSet_mono hB.left_mem))
    rw [← hV₀]
    refine hd.mono ?_ subset_union_left
    exact sdiff_subset_sdiff_right (singleton_subset_iff.mpr (Or.inr rfl))
  have on_boundary {B : Graph V E} (hB : B ≤ N.G) (hE : Disjoint E(B) E(P.graph))
      {p : EuclideanPlane} (hp : p ∈ graphDrawingSubgraphU D.Γ B) (hb : p ∈ discBd P.pocket) :
      ∃ v ∈ V(B) ∩ Y, p = vertexPt D.Γ v := by
    rw [P.ear.bdL] at hb
    rcases hb with hb | hb
    · obtain ⟨v, hv, rfl⟩ := hclean.exists_bar_of_mem
        (subgraphU_subset_U D.Γ hB hp) (discBd_subset _ (P.ear.A_subset hb))
      exact ⟨v, ⟨mem_vertexSet_of_vertexPt_mem D.Γ hB (N.bar₀_subset hv) hp, Or.inl hv⟩, rfl⟩
    · have hi : p ∈ graphDrawingSubgraphU D.Γ B ∩ graphDrawingSubgraphU D.Γ P.graph := ⟨hp, hb⟩
      rw [graphDrawingSubgraphU_inter_of_disjoint_edgeSet D.Γ hB P.path.le hE] at hi
      obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp hi
      rw [vertexSet_eq_vertexPt D.Γ (hB.vertexSet_mono hv.1), mem_singleton_iff] at hpv
      exact ⟨v, ⟨hv.1, Or.inr hv.2⟩, hpv⟩
  by_cases hit : (V(A) ∩ Y).Nonempty
  · obtain ⟨x, hx, B, _, hBA, _, hB, htail, _, hi, _, hd⟩ := hA.exists_first_split_at_mem hit
    have hBn := (hB.mono hA.le).of_le (annular (hB.mono hA.le) hd)
    have hE : Disjoint E(B) E(P.graph) := by
      refine disjoint_edgeSet_of_inter_singleton (z := x) hBn P.path.le ?_
      rintro v ⟨hvB, hvP⟩
      by_contra hn
      exact disjoint_left.mp hd ⟨hvB, hn⟩ (Or.inr hvP)
    have hne : q ≠ x := fun h => hqY (h.symm ▸ hx.2)
    obtain ⟨hline, _⟩ := isLineWithEnds_graphDrawingSubgraphU D.Γ hBn hne
    rw [vertexEquiv_eq_vertexPt, vertexEquiv_eq_vertexPt] at hline
    have hfree : Disjoint (graphDrawingSubgraphU D.Γ B \ {vertexPt D.Γ q, vertexPt D.Γ x})
        (discBd P.pocket) := by
      refine disjoint_left.mpr fun p hp hpBd => ?_
      obtain ⟨v, hv, he⟩ := on_boundary hBn.le hE hp.1 hpBd
      have hvx : v = x := by
        by_contra hvx
        exact disjoint_left.mp hd ⟨hv.1, hvx⟩ hv.2
      exact hp.2 (Or.inr (he.trans (congrArg (vertexPt D.Γ) hvx)))
    have hin : graphDrawingSubgraphU D.Γ B \ {vertexPt D.Γ q, vertexPt D.Γ x} ⊆ interior P.pocket := by
      refine (subset_interior_or_compl P.ear.disc hline.isPreconnected_diff hfree).resolve_right ?_
      intro hout
      obtain ⟨p, hp, hp'⟩ := mem_closure_iff.mp (hline.subset_closure_diff hline.left_mem)
        _ isOpen_interior hqI
      exact hout hp' (interior_subset hp)
    refine Or.inr ⟨x, B, hx.2, hBA, hBn, hd, hline.subset_closure_diff.trans
      (closure_minimal (hin.trans interior_subset) P.ear.disc.isCompact.isClosed), ?_⟩
    intro hz
    exact hz.2 (hi ▸ ⟨hz.1, htail.right_mem⟩)
  · have hd : Disjoint V(A) Y := disjoint_left.mpr fun v hv hy => hit ⟨v, hv, hy⟩
    have hAN := annular hA (hd.mono_left sdiff_subset)
    have hE : Disjoint E(A) E(P.graph) := disjoint_edgeSet_of_disjoint_vertexSet hAN P.path.le
      (hd.mono_right subset_union_right)
    have hfree : Disjoint (graphDrawingSubgraphU D.Γ A) (discBd P.pocket) := by
      refine disjoint_left.mpr fun p hp hpBd => ?_
      obtain ⟨v, hv, _⟩ := on_boundary hAN hE hp hpBd
      exact disjoint_left.mp hd hv.1 hv.2
    refine Or.inl ⟨hAN, hd, (subset_interior_or_compl P.ear.disc
      (isPreconnected_graphDrawingSubgraphU D.Γ (hA.of_le hAN)) hfree).resolve_right ?_⟩
    exact fun hout => hout (vertexPt_mem_subgraphU D.Γ hA.left_mem hAN) (interior_subset hqI)

/-- A cuff-to-cuff excursion with only its ends on the inner cuff has
a pocket within the outer disc. -/
theorem inner_return_of_return_path {V E : Type} {N : Neighborhood V E} {D : Presentation N}
    (hclean : IsCleanPresentation D) {R : Graph V E} {x y : V}
    (hR : IsGraphPathWithEnds N.G R x y) (hne : x ≠ y)
    (hx : x ∈ N.Ω₀.bar) (hy : y ∈ N.Ω₀.bar)
    (hd : Disjoint (V(R) \ {x, y}) N.Ω₀.bar) :
    ∃ Q : InnerReturn D, Q.graph = R ∧ Q.a = x ∧ Q.b = y := by
  obtain ⟨L, A, B, ear⟩ := exists_ear_of_return hclean hR hne hx hy hd
  have hLD : L ⊆ D.Δ := by
    apply subset_of_discBd_subset D.isClosedDisc_Δ ear.disc
    rw [ear.bdL]
    exact union_subset ((ear.A_subset.trans (discBd_subset _)).trans D.Δ₀_subset_Δ)
      (fun _ h => (D.U_subset (subgraphU_subset_U D.Γ hR.le h)).1)
  exact ⟨⟨R, x, y, hR, hne, hx, hy, hd, L, A, B, ear, hLD⟩, rfl, rfl, rfl⟩

private theorem strict_pocket_of_drawing_inside {V E : Type} {N : Neighborhood V E}
    {D : Presentation N} (P Q : InnerReturn D)
    (hQL : graphDrawingSubgraphU D.Γ Q.graph ⊆ P.pocket)
    {p : EuclideanPlane} (hp : p ∈ graphDrawingSubgraphU D.Γ Q.graph)
    (hpI : p ∈ interior P.pocket) : Q.pocket ⊂ P.pocket := by
  refine ssubset_iff_subset_ne.mpr ⟨P.ear.subset_of_open_subset Q.ear (sdiff_subset.trans hQL), ?_⟩
  intro heq
  have hdraw := P.ear.c_eq (heq ▸ Q.ear)
  have hbd : p ∈ discBd P.pocket := P.ear.bdL ▸ Or.inr (hdraw.symm ▸ hp)
  rw [interior_eq_discInt_plane P.ear.disc] at hpI
  exact hpI.2 hbd

/-- A third arm in an excursion pocket yields a smaller pocket through
the same junction. If the third arm finishes at an old cuff contact,
keep the old arm that goes to the other contact. -/
theorem smaller_return_of_third_arm {V E : Type} {N : Neighborhood V E} {D : Presentation N}
    (hclean : IsCleanPresentation D) (P : InnerReturn D) {C : Graph V E} {w z q : V}
    (hwP : w ∈ V(P.graph) \ N.Ω₀.bar)
    (hC : IsGraphPathWithEnds N.G C w z) (hz : z ∈ N.Ω₀.bar)
    (hd : Disjoint (V(C) \ {z}) N.Ω₀.bar) (hmeet : V(P.graph) ∩ V(C) ⊆ {w, z})
    (hCL : graphDrawingSubgraphU D.Γ C ⊆ P.pocket)
    (hqC : q ∈ V(C)) (hqI : vertexPt D.Γ q ∈ interior P.pocket) :
    ∃ Q : InnerReturn D, V(Q.graph) ⊆ V(P.graph) ∪ V(C) ∧
      E(Q.graph) ⊆ E(P.graph) ∪ E(C) ∧ w ∈ V(Q.graph) \ N.Ω₀.bar ∧ Q.pocket ⊂ P.pocket := by
  obtain ⟨X, Y, hXP, hYP, hX, hY, _, hi, _⟩ := P.path.exists_split_at hwP.1
  have hXn := hX.symm.mono P.path.le
  have hYn := hY.mono P.path.le
  have hX₀ : Disjoint (V(X) \ {P.a}) N.Ω₀.bar := by
    refine disjoint_left.mpr fun v hv h =>
      disjoint_left.mp P.disjoint_inner ⟨hXP.vertexSet_mono hv.1, ?_⟩ h
    rintro (ha | hb)
    · exact hv.2 ha
    · have hbw : P.b = w := mem_singleton_iff.mp (hi ▸ ⟨hb ▸ hv.1, hY.right_mem⟩)
      exact hwP.2 (hbw ▸ P.b_mem)
  have hY₀ : Disjoint (V(Y) \ {P.b}) N.Ω₀.bar := by
    refine disjoint_left.mpr fun v hv h =>
      disjoint_left.mp P.disjoint_inner ⟨hYP.vertexSet_mono hv.1, ?_⟩ h
    rintro (ha | hb)
    · have haw : P.a = w := mem_singleton_iff.mp (hi ▸ ⟨hX.left_mem, ha ▸ hv.1⟩)
      exact hwP.2 (haw ▸ P.a_mem)
    · exact hv.2 hb
  have keep {U : Graph V E} {x : V} (hUP : U ≤ P.graph)
      (hU : IsGraphPathWithEnds N.G U w x) (hx : x ∈ N.Ω₀.bar)
      (hU₀ : Disjoint (V(U) \ {x}) N.Ω₀.bar) (hzU : z ∉ V(U)) :
      ∃ Q : InnerReturn D, V(Q.graph) ⊆ V(P.graph) ∪ V(C) ∧
        E(Q.graph) ⊆ E(P.graph) ∪ E(C) ∧ w ∈ V(Q.graph) \ N.Ω₀.bar ∧ Q.pocket ⊂ P.pocket := by
    have hUC : V(U) ∩ V(C) = {w} := by
      refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.left_mem, hC.left_mem⟩)
      rintro v ⟨hvU, hvC⟩
      rcases hmeet ⟨hUP.vertexSet_mono hvU, hvC⟩ with rfl | rfl
      · rfl
      · exact (hzU hvU).elim
    obtain ⟨hne, hUCp, hwUC, hUC₀⟩ := inner_return_of_two_arms hU hC hUC hwP.2 hx hz hU₀ hd
    obtain ⟨Q, hQg, _, _⟩ := inner_return_of_return_path hclean hUCp hne hx hz hUC₀
    refine ⟨Q, ?_, ?_, ⟨hQg.symm ▸ hwUC.1, hwP.2⟩, strict_pocket_of_drawing_inside P Q ?_ ?_ hqI⟩
    · rw [hQg, vertexSet_subgraphUnion]
      exact union_subset_union_left _ hUP.vertexSet_mono
    · rw [hQg, edgeSet_subgraphUnion hU.le hC.le]
      exact union_subset_union_left _ hUP.edgeSet_mono
    · rw [hQg, graphDrawingSubgraphU_subgraphUnion D.Γ hU.le hC.le]
      exact union_subset ((graphDrawingSubgraphU_mono D.Γ hUP).trans P.ear.c_subset_L) hCL
    · rw [hQg, graphDrawingSubgraphU_subgraphUnion D.Γ hU.le hC.le]
      exact Or.inr (vertexPt_mem_subgraphU D.Γ hqC hC.le)
  by_cases hzX : z ∈ V(X)
  · have hzY : z ∉ V(Y) := by
      intro h
      have hzw : z = w := mem_singleton_iff.mp (hi ▸ (show z ∈ V(X) ∩ V(Y) from ⟨hzX, h⟩))
      exact hwP.2 (hzw ▸ hz)
    exact keep hYP hYn P.b_mem hY₀ hzY
  · exact keep hXP hXn P.a_mem hX₀ hzX

/-- A return drawn within a pocket and meeting its boundary only at the
inner cuff has its pocket strictly inside on the annular side. -/
theorem nested_pocket_of_return_inside {V E : Type} {N : Neighborhood V E} {D : Presentation N}
    (hclean : IsCleanPresentation D) (P Q : InnerReturn D)
    (hin : graphDrawingSubgraphU D.Γ Q.graph ⊆ P.pocket)
    (hi : V(P.graph) ∩ V(Q.graph) ⊆ N.Ω₀.bar)
    (he : Disjoint E(P.graph) E(Q.graph)) :
    Q.pocket ⊆ P.pocket ∧ Q.pocket \ D.Δ₀ ⊆ interior P.pocket := by
  have hsub := P.ear.subset_of_open_subset Q.ear (sdiff_subset.trans hin)
  refine ⟨hsub, ?_⟩
  rintro p ⟨hp, hp₀⟩
  rw [interior_eq_discInt_plane P.ear.disc]
  refine ⟨hsub hp, fun hbd => ?_⟩
  have hbd' : p ∈ discBd Q.pocket := by
    by_contra hn
    have hint : p ∈ interior Q.pocket := by
      rw [interior_eq_discInt_plane Q.ear.disc]
      exact ⟨hp, hn⟩
    have hpI := interior_mono hsub hint
    rw [interior_eq_discInt_plane P.ear.disc] at hpI
    exact hpI.2 hbd
  rw [P.ear.bdL] at hbd
  rw [Q.ear.bdL] at hbd'
  have hi' : p ∈ graphDrawingSubgraphU D.Γ P.graph ∩ graphDrawingSubgraphU D.Γ Q.graph :=
    ⟨hbd.resolve_left (fun h => hp₀ (discBd_subset _ (P.ear.A_subset h))),
      hbd'.resolve_left (fun h => hp₀ (discBd_subset _ (Q.ear.A_subset h)))⟩
  rw [graphDrawingSubgraphU_inter_of_disjoint_edgeSet D.Γ P.path.le Q.path.le he] at hi'
  obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp hi'
  have hv₀ := hi hv
  rw [vertexSet_eq_vertexPt D.Γ (N.bar₀_subset hv₀), mem_singleton_iff] at hpv
  exact hp₀ (hpv.symm ▸ discBd_subset _ (hclean.vertexPt_mem_discBd hv₀))

/-- If the far end of a target piece is outside the open pocket, the
first contact from an interior vertex is either on the inner cuff or
at a critical point on the return. -/
private theorem clipped_arm_of_exiting_piece {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D) (P : InnerReturn D)
    {critical : Set V} {R : Graph V E} {q t : V}
    (hR : IsGraphPathWithEnds S.G R q t)
    (hqN : q ∈ V(N.G)) (hqI : vertexPt D.Γ q ∈ interior P.pocket)
    (ht : t ∈ V(N.G) → vertexPt D.Γ t ∉ interior P.pocket)
    (hsat : ∀ {e v u}, R.IsLink e v u → v ∈ V(P.graph) → v ∉ N.Ω₀.bar →
      v ∉ critical → e ∈ E(P.graph)) :
    ∃ A x, A ≤ R ∧ IsGraphPathWithEnds N.G A q x ∧
      (x ∈ N.Ω₀.bar ∨ x ∈ V(P.graph) ∩ critical) ∧
      Disjoint (V(A) \ {x}) (N.Ω₀.bar ∪ V(P.graph)) ∧
      graphDrawingSubgraphU D.Γ A ⊆ P.pocket ∧ t ∉ V(A) \ {x} := by
  rcases clip_path_to_return_boundary hcomp hclean P hR hqN hqI with h | h
  · exact (ht (h.1.vertexSet_mono hR.right_mem)
      (h.2.2 (vertexPt_mem_subgraphU D.Γ hR.right_mem h.1))).elim
  obtain ⟨x, A, hx, hAR, hA, hd, hAL, htn⟩ := h
  refine ⟨A, x, hAR, hA, ?_, hd, hAL, htn⟩
  rcases hx with hx | hx
  · exact Or.inl hx
  · by_cases hx₀ : x ∈ N.Ω₀.bar
    · exact Or.inl hx₀
    right
    refine ⟨hx, ?_⟩
    by_contra hnx
    have hqne : x ≠ q := by
      intro heq
      have hbd : vertexPt D.Γ q ∈ discBd P.pocket := P.ear.bdL ▸
        Or.inr (vertexPt_mem_subgraphU D.Γ (heq ▸ hx) P.path.le)
      rw [interior_eq_discInt_plane P.ear.disc] at hqI
      exact hqI.2 hbd
    obtain ⟨e, heA, v, hl⟩ := hA.symm.exists_inc_left_of_ne hqne
    have heP := hsat (hl.mono hAR) hx hx₀ hnx
    have hlP := (P.path.le.isLink_iff heP).mpr (hl.mono hA.le)
    have hvx : v ≠ x := by
      intro h
      subst v
      exact hA.not_isLoopAt heA x (hl.mono hA.le)
    exact disjoint_left.mp hd ⟨hl.right_mem, hvx⟩ (Or.inr hlP.right_mem)

/-- Two arms clipped from a blocker on one target piece. Where the
return meets the piece off the inner cuff at a noncritical vertex,
the target's two incident edges are already edges of the return. -/
private theorem clipped_arms_of_blocker {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D) (P : InnerReturn D)
    {critical : Set V} {R : Graph V E} {a b q : V}
    (hR : IsGraphPathWithEnds S.G R a b) (hqR : q ∈ V(R))
    (hqN : q ∈ V(N.G)) (hqI : vertexPt D.Γ q ∈ interior P.pocket)
    (ha : a ∈ V(N.G) → vertexPt D.Γ a ∉ interior P.pocket)
    (hb : b ∈ V(N.G) → vertexPt D.Γ b ∉ interior P.pocket)
    (hsat : ∀ {e v u}, R.IsLink e v u → v ∈ V(P.graph) → v ∉ N.Ω₀.bar →
      v ∉ critical → e ∈ E(P.graph))
    (hcrit : V(R) ∩ critical ⊆ {a, b}) :
    ∃ (A B : Graph V E) (x y : V), A ≤ R ∧ B ≤ R ∧ V(A) ∩ V(B) = {q} ∧
      IsGraphPathWithEnds N.G A q x ∧ IsGraphPathWithEnds N.G B q y ∧
      (x ∈ N.Ω₀.bar ∨ x ∈ V(P.graph) ∩ critical) ∧
      (y ∈ N.Ω₀.bar ∨ y ∈ V(P.graph) ∩ critical) ∧
      Disjoint (V(A) \ {x}) (N.Ω₀.bar ∪ V(P.graph) ∪ critical) ∧
      Disjoint (V(B) \ {y}) (N.Ω₀.bar ∪ V(P.graph) ∪ critical) ∧
      graphDrawingSubgraphU D.Γ A ⊆ P.pocket ∧ graphDrawingSubgraphU D.Γ B ⊆ P.pocket := by
  have hqa : q ≠ a := fun h => ha (h ▸ hqN) (h ▸ hqI)
  have hqb : q ≠ b := fun h => hb (h ▸ hqN) (h ▸ hqI)
  obtain ⟨L, M, hLR, hMR, hL, hM, _, hLM, _⟩ := hR.exists_split_at hqR
  have aM : a ∉ V(M) := fun h => hqa.symm (mem_singleton_iff.mp (hLM ▸ ⟨hL.left_mem, h⟩))
  have bL : b ∉ V(L) := fun h => hqb.symm (mem_singleton_iff.mp (hLM ▸ ⟨h, hM.right_mem⟩))
  have clip {U : Graph V E} {t s : V} (hU : IsGraphPathWithEnds S.G U q t) (hUR : U ≤ R)
      (hs : s ∉ V(U)) (ht : t ∈ V(N.G) → vertexPt D.Γ t ∉ interior P.pocket)
      (hts : ({a, b} : Set V) = {t, s}) :
      ∃ A x, A ≤ U ∧ IsGraphPathWithEnds N.G A q x ∧
        (x ∈ N.Ω₀.bar ∨ x ∈ V(P.graph) ∩ critical) ∧
        Disjoint (V(A) \ {x}) (N.Ω₀.bar ∪ V(P.graph) ∪ critical) ∧
        graphDrawingSubgraphU D.Γ A ⊆ P.pocket := by
    obtain ⟨A, x, hAU, hA, hxc, hd, hAin, htn⟩ := clipped_arm_of_exiting_piece
      hcomp hclean P hU hqN hqI ht (fun hl => hsat (hl.mono hUR))
    refine ⟨A, x, hAU, hA, hxc, disjoint_left.mpr (fun v hv hc => ?_), hAin⟩
    rcases hc with hc | hc
    · exact disjoint_left.mp hd hv hc
    have hvts : v ∈ ({t, s} : Set V) := hts ▸ hcrit ⟨hUR.vertexSet_mono (hAU.vertexSet_mono hv.1), hc⟩
    rcases hvts with rfl | rfl
    · exact htn hv
    · exact hs (hAU.vertexSet_mono hv.1)
  obtain ⟨A, x, hAL, hA, hx, hAd, hAL'⟩ := clip (hL.symm.mono hR.le) hLR bL ha rfl
  obtain ⟨B, y, hBM, hB, hy, hBd, hBL'⟩ := clip (hM.mono hR.le) hMR aM hb (pair_comm _ _)
  have hAB : V(A) ∩ V(B) = {q} := subset_antisymm
    ((inter_subset_inter hAL.vertexSet_mono hBM.vertexSet_mono).trans hLM.subset)
    (singleton_subset_iff.mpr ⟨hA.left_mem, hB.left_mem⟩)
  exact ⟨A, B, x, y, hAL.trans hLR, hBM.trans hMR, hAB, hA, hB, hx, hy, hAd, hBd, hAL', hBL'⟩

/-- Two clipped arms from a centre inside a pocket give a strictly
smaller return through that centre. -/
theorem smaller_return_of_two_cuff_arms_inside {V E : Type} {N : Neighborhood V E}
    {D : Presentation N} (hclean : IsCleanPresentation D) (P : InnerReturn D)
    {A B : Graph V E} {w x y : V}
    (hA : IsGraphPathWithEnds N.G A w x) (hB : IsGraphPathWithEnds N.G B w y)
    (hAB : V(A) ∩ V(B) = {w}) (hw : vertexPt D.Γ w ∈ interior P.pocket)
    (hx : x ∈ N.Ω₀.bar) (hy : y ∈ N.Ω₀.bar)
    (hA₀ : Disjoint (V(A) \ {x}) N.Ω₀.bar) (hB₀ : Disjoint (V(B) \ {y}) N.Ω₀.bar)
    (hAL : graphDrawingSubgraphU D.Γ A ⊆ P.pocket) (hBL : graphDrawingSubgraphU D.Γ B ⊆ P.pocket) :
    ∃ Q : InnerReturn D, Q.graph = subgraphUnion N.G A B ∧ Q.pocket ⊂ P.pocket := by
  have hw₀ : w ∉ N.Ω₀.bar := fun h => disjoint_left.mp P.ear.disjoint_interior hw
    (discBd_subset _ (hclean.vertexPt_mem_discBd h))
  obtain ⟨hne, hU, hwU, hd⟩ := inner_return_of_two_arms hA hB hAB hw₀ hx hy hA₀ hB₀
  obtain ⟨Q, hQg, _, _⟩ := inner_return_of_return_path hclean hU hne hx hy hd
  have hQL : graphDrawingSubgraphU D.Γ Q.graph ⊆ P.pocket := by
    rw [hQg, graphDrawingSubgraphU_subgraphUnion D.Γ hA.le hB.le]
    exact union_subset hAL hBL
  refine ⟨Q, hQg, strict_pocket_of_drawing_inside P Q hQL ?_ hw⟩
  have hwd : vertexPt D.Γ w ∈ graphDrawingSubgraphU D.Γ Q.graph :=
    vertexPt_mem_subgraphU D.Γ (hQg.symm ▸ hwU.1) Q.path.le
  exact hwd

/-- A critical vertex inside a pocket with two incident pieces leaving
it supplies a smaller special return. The pieces leave at the cuff
before they can reach their far ends or cross the return. -/
theorem smaller_special_return_of_two_exiting_pieces {V E : Type}
    {S T : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D) (P : InnerReturn D)
    {critical : Set V} {F A B : Graph V E} {a b q : V}
    (hFS : F ≤ S.G) (hAF : A ≤ F) (hBF : B ≤ F)
    (hqC : q ∈ critical) (hqN : q ∈ V(N.G)) (hqI : vertexPt D.Γ q ∈ interior P.pocket)
    (hA : IsGraphPathWithEnds S.G A q a) (hB : IsGraphPathWithEnds S.G B q b)
    (hAB : V(A) ∩ V(B) = {q})
    (ha : a ∈ V(N.G) → vertexPt D.Γ a ∉ interior P.pocket)
    (hb : b ∈ V(N.G) → vertexPt D.Γ b ∉ interior P.pocket)
    (haP : a ∈ V(P.graph) ∩ critical → a ∈ N.Ω₀.bar)
    (hbP : b ∈ V(P.graph) ∩ critical → b ∈ N.Ω₀.bar)
    (hcritA : V(A) ∩ critical ⊆ {q, a}) (hcritB : V(B) ∩ critical ⊆ {q, b})
    (hsat : ∀ {e v u}, F.IsLink e v u → v ∈ V(P.graph) → v ∉ N.Ω₀.bar →
      v ∉ critical → e ∈ E(P.graph)) :
    ∃ Q : InnerReturn D, Q.graph ≤ F ∧
      (V(Q.graph) \ N.Ω₀.bar) ∩ critical = {q} ∧ Q.pocket ⊂ P.pocket := by
  have hq₀ : q ∉ N.Ω₀.bar := fun h => disjoint_left.mp P.ear.disjoint_interior hqI
    (discBd_subset _ (hclean.vertexPt_mem_discBd h))
  have hqP : q ∉ V(P.graph) := by
    intro h
    have hd : vertexPt D.Γ q ∈ discBd P.pocket := P.ear.bdL ▸
      Or.inr (vertexPt_mem_subgraphU D.Γ h P.path.le)
    rw [interior_eq_discInt_plane P.ear.disc] at hqI
    exact hqI.2 hd
  have cuff_arm {R : Graph V E} {t : V} (hR : IsGraphPathWithEnds S.G R q t) (hRF : R ≤ F)
      (ht : t ∈ V(N.G) → vertexPt D.Γ t ∉ interior P.pocket)
      (htP : t ∈ V(P.graph) ∩ critical → t ∈ N.Ω₀.bar) (hc : V(R) ∩ critical ⊆ {q, t}) :
      ∃ U x, U ≤ R ∧ IsGraphPathWithEnds N.G U q x ∧ x ∈ N.Ω₀.bar ∧
        Disjoint (V(U) \ {x}) N.Ω₀.bar ∧ ((V(U) \ N.Ω₀.bar) ∩ critical ⊆ {q}) ∧
        graphDrawingSubgraphU D.Γ U ⊆ P.pocket := by
    obtain ⟨U, x, hUR, hU, hx, hd, hUL, htn⟩ := clipped_arm_of_exiting_piece
      hcomp hclean P hR hqN hqI ht (fun hl => hsat (hl.mono hRF))
    have hx₀ : x ∈ N.Ω₀.bar := by
      rcases hx with hx | hx
      · exact hx
      · rcases hc ⟨hUR.vertexSet_mono hU.right_mem, hx.2⟩ with rfl | rfl
        · exact (hqP hx.1).elim
        · exact htP hx
    refine ⟨U, x, hUR, hU, hx₀, hd.mono_right subset_union_left, ?_, hUL⟩
    rintro v ⟨⟨hv, hn⟩, hvC⟩
    rcases hc ⟨hUR.vertexSet_mono hv, hvC⟩ with rfl | rfl
    · rfl
    · exact (htn ⟨hv, fun h => hn (h.symm ▸ hx₀)⟩).elim
  obtain ⟨U, x, hUA, hU, hx, hdU, hcU, hUL⟩ := cuff_arm hA hAF ha haP hcritA
  obtain ⟨W, y, hWB, hW, hy, hdW, hcW, hWL⟩ := cuff_arm hB hBF hb hbP hcritB
  have hUW : V(U) ∩ V(W) = {q} := subset_antisymm
    ((inter_subset_inter hUA.vertexSet_mono hWB.vertexSet_mono).trans hAB.subset)
    (singleton_subset_iff.mpr ⟨hU.left_mem, hW.left_mem⟩)
  obtain ⟨Q, hQg, hlt⟩ := smaller_return_of_two_cuff_arms_inside hclean P hU hW hUW hqI
    hx hy hdU hdW hUL hWL
  refine ⟨Q, ?_, ?_, hlt⟩
  · refine (Compatible.of_le_le (Q.path.le.trans hcomp.1.1.2.1) hFS).le_iff.mpr ?_
    rw [hQg, vertexSet_subgraphUnion, edgeSet_subgraphUnion hU.le hW.le]
    exact ⟨union_subset (hUA.trans hAF).vertexSet_mono (hWB.trans hBF).vertexSet_mono,
      union_subset (hUA.trans hAF).edgeSet_mono (hWB.trans hBF).edgeSet_mono⟩
  · rw [hQg, vertexSet_subgraphUnion]
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨⟨Or.inl hU.left_mem, hq₀⟩, hqC⟩)
    rintro v ⟨⟨hv | hv, hn⟩, hvC⟩
    · exact hcU ⟨⟨hv, hn⟩, hvC⟩
    · exact hcW ⟨⟨hv, hn⟩, hvC⟩

/-- In a pocket with at most one critical point on its return, a blocker
on a target piece gives an ordinary return inside the pocket. The piece's
ends must stay outside the open pocket. Minimality at a critical point
precludes a third arm from that point through the blocker. -/
theorem nested_ordinary_return_of_blocker {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D) (P : InnerReturn D)
    {critical : Set V} {F R : Graph V E} {a b q : V}
    (hFS : F ≤ S.G) (hPF : P.graph ≤ F) (hRF : R ≤ F)
    (hPone : ((V(P.graph) \ N.Ω₀.bar) ∩ critical).Subsingleton)
    (hmin : ∀ w ∈ (V(P.graph) \ N.Ω₀.bar) ∩ critical, ∀ Q : InnerReturn D,
      Q.graph ≤ F → (V(Q.graph) \ N.Ω₀.bar) ∩ critical = {w} → ¬ Q.pocket ⊂ P.pocket)
    (hR : IsGraphPathWithEnds S.G R a b) (hqR : q ∈ V(R))
    (hqN : q ∈ V(N.G)) (hqI : vertexPt D.Γ q ∈ interior P.pocket)
    (ha : a ∈ V(N.G) → vertexPt D.Γ a ∉ interior P.pocket)
    (hb : b ∈ V(N.G) → vertexPt D.Γ b ∉ interior P.pocket)
    (hsat : ∀ {e v u}, R.IsLink e v u → v ∈ V(P.graph) → v ∉ N.Ω₀.bar →
      v ∉ critical → e ∈ E(P.graph))
    (hcrit : V(R) ∩ critical ⊆ {a, b}) :
    ∃ Q : InnerReturn D, Q.graph ≤ R ∧ q ∈ V(Q.graph) ∧
      Disjoint (V(Q.graph) \ N.Ω₀.bar) critical ∧
      Q.pocket ⊆ P.pocket ∧ Q.pocket \ D.Δ₀ ⊆ interior P.pocket := by
  classical
  let Y := N.Ω₀.bar ∪ V(P.graph) ∪ critical
  have hq₀ : q ∉ N.Ω₀.bar := fun h => disjoint_left.mp P.ear.disjoint_interior hqI
    (discBd_subset _ (hclean.vertexPt_mem_discBd h))
  have hqP : q ∉ V(P.graph) := by
    intro h
    have hd : vertexPt D.Γ q ∈ discBd P.pocket := P.ear.bdL ▸
      Or.inr (vertexPt_mem_subgraphU D.Γ h P.path.le)
    rw [interior_eq_discInt_plane P.ear.disc] at hqI
    exact hqI.2 hd
  have hNG := hcomp.1.1.2.1
  have union_le {U W H : Graph V E} (hUN : U ≤ N.G) (hWN : W ≤ N.G)
      (hH : H ≤ S.G) (hUH : U ≤ H) (hWH : W ≤ H) : subgraphUnion N.G U W ≤ H := by
    refine (Compatible.of_le_le ((subgraphUnion_le hUN hWN).trans hNG) hH).le_iff.mpr ?_
    rw [vertexSet_subgraphUnion, edgeSet_subgraphUnion hUN hWN]
    exact ⟨union_subset hUH.vertexSet_mono hWH.vertexSet_mono,
      union_subset hUH.edgeSet_mono hWH.edgeSet_mono⟩
  have replace {A B : Graph V E} {w z : V} (hAR : A ≤ R) (hBR : B ≤ R)
      (hAB : V(A) ∩ V(B) = {q}) (hA : IsGraphPathWithEnds N.G A q w)
      (hB : IsGraphPathWithEnds N.G B q z) (hw : w ∈ (V(P.graph) \ N.Ω₀.bar) ∩ critical)
      (hz : z ∈ N.Ω₀.bar) (hdA : Disjoint (V(A) \ {w}) Y)
      (hdB : Disjoint (V(B) \ {z}) Y)
      (hAL : graphDrawingSubgraphU D.Γ A ⊆ P.pocket)
      (hBL : graphDrawingSubgraphU D.Γ B ⊆ P.pocket) : False := by
    let C := subgraphUnion N.G A B
    have hC : IsGraphPathWithEnds N.G C w z := hA.symm.subgraphUnion hB hAB
    have hCR := union_le hA.le hB.le hR.le hAR hBR
    have hCL : graphDrawingSubgraphU D.Γ C ⊆ P.pocket := by
      rw [show C = subgraphUnion N.G A B from rfl, graphDrawingSubgraphU_subgraphUnion D.Γ hA.le hB.le]
      exact union_subset hAL hBL
    have hdC : Disjoint (V(C) \ {z}) N.Ω₀.bar := by
      refine disjoint_left.mpr fun v ⟨hv, hn⟩ hv₀ => ?_
      rcases hv with hv | hv
      · by_cases h : v = w
        · exact hw.1.2 (h ▸ hv₀)
        · exact disjoint_left.mp hdA ⟨hv, h⟩ (Or.inl (Or.inl hv₀))
      · exact disjoint_left.mp hdB ⟨hv, hn⟩ (Or.inl (Or.inl hv₀))
    have hi : V(P.graph) ∩ V(C) ⊆ {w, z} := by
      rintro v ⟨hvP, hvC⟩
      rcases hvC with hvA | hvB
      · by_contra hn
        exact disjoint_left.mp hdA ⟨hvA, fun h => hn (Or.inl h)⟩ (Or.inl (Or.inr hvP))
      · by_cases h : v = z
        · exact Or.inr h
        · exact (disjoint_left.mp hdB ⟨hvB, h⟩ (Or.inl (Or.inr hvP))).elim
    obtain ⟨Q, hQV, hQE, hwQ, hlt⟩ := smaller_return_of_third_arm hclean P hw.1
      hC hz hdC hi hCL (Or.inl hA.left_mem) hqI
    have hQF : Q.graph ≤ F :=
      (Compatible.of_le_le (Q.path.le.trans hNG) hFS).le_iff.mpr
        ⟨hQV.trans (union_subset hPF.vertexSet_mono (hCR.trans hRF).vertexSet_mono),
          hQE.trans (union_subset hPF.edgeSet_mono (hCR.trans hRF).edgeSet_mono)⟩
    refine hmin w hw Q hQF (subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hwQ, hw.2⟩)) hlt
    rintro v ⟨⟨hvQ, hv₀⟩, hvc⟩
    rcases hQV hvQ with hvP | hvC
    · exact hPone ⟨⟨hvP, hv₀⟩, hvc⟩ hw
    · rcases hvC with hvA | hvB
      · by_contra hn
        exact disjoint_left.mp hdA ⟨hvA, hn⟩ (Or.inr hvc)
      · exact (disjoint_left.mp hdB ⟨hvB, fun h => hv₀ (h.symm ▸ hz)⟩ (Or.inr hvc)).elim
  obtain ⟨A, B, x, y, hAR, hBR, hAB, hA, hB, hx, hy, hdA, hdB, hAL, hBL⟩ :=
    clipped_arms_of_blocker hcomp hclean P hR hqR hqN hqI ha hb hsat hcrit
  have hxy : x ≠ y := fun h => hqP (by
    have hxq : x = q := mem_singleton_iff.mp (hAB ▸
      (show x ∈ V(A) ∩ V(B) from ⟨hA.right_mem, h.symm ▸ hB.right_mem⟩))
    rcases hx with hx | hx
    · exact (hq₀ (hxq ▸ hx)).elim
    · exact hxq ▸ hx.1)
  have hx₀ : x ∈ N.Ω₀.bar := by
    by_contra hn
    have hx' := hx.resolve_left hn
    rcases hy with hy | hy
    · exact replace hAR hBR hAB hA hB ⟨⟨hx'.1, hn⟩, hx'.2⟩ hy hdA hdB hAL hBL
    · by_cases hy₀ : y ∈ N.Ω₀.bar
      · exact replace hAR hBR hAB hA hB ⟨⟨hx'.1, hn⟩, hx'.2⟩ hy₀ hdA hdB hAL hBL
      · exact hxy (hPone ⟨⟨hx'.1, hn⟩, hx'.2⟩ ⟨⟨hy.1, hy₀⟩, hy.2⟩)
  have hy₀ : y ∈ N.Ω₀.bar := by
    by_contra hn
    have hy' := hy.resolve_left hn
    exact replace hBR hAR (by rw [inter_comm, hAB]) hB hA ⟨⟨hy'.1, hn⟩, hy'.2⟩ hx₀ hdB hdA hBL hAL
  obtain ⟨hne, hU, hqu, hUd⟩ := inner_return_of_two_arms hA hB hAB hq₀ hx₀ hy₀
    (hdA.mono_right (subset_union_left.trans subset_union_left))
    (hdB.mono_right (subset_union_left.trans subset_union_left))
  obtain ⟨Q, hQg, _, _⟩ := inner_return_of_return_path hclean hU hne hx₀ hy₀ hUd
  have hQL : graphDrawingSubgraphU D.Γ Q.graph ⊆ P.pocket := by
    rw [hQg, graphDrawingSubgraphU_subgraphUnion D.Γ hA.le hB.le]
    exact union_subset hAL hBL
  have hQE : Disjoint E(P.graph) E(Q.graph) := by
    have h_eA := disjoint_edgeSet_of_inter_singleton (z := x) hA P.path.le (fun _ h => by
      by_contra hn
      exact disjoint_left.mp hdA ⟨h.1, hn⟩ (Or.inl (Or.inr h.2)))
    have h_eB := disjoint_edgeSet_of_inter_singleton (z := y) hB P.path.le (fun _ h => by
      by_contra hn
      exact disjoint_left.mp hdB ⟨h.1, hn⟩ (Or.inl (Or.inr h.2)))
    rw [hQg, edgeSet_subgraphUnion hA.le hB.le]
    exact disjoint_union_right.mpr ⟨h_eA.symm, h_eB.symm⟩
  have hQinside : V(Q.graph) \ N.Ω₀.bar ⊆ (V(A) \ {x}) ∪ (V(B) \ {y}) := by
    rw [hQg, vertexSet_subgraphUnion]
    rintro v ⟨hvA | hvB, hn⟩
    · exact Or.inl ⟨hvA, fun h => hn (h.symm ▸ hx₀)⟩
    · exact Or.inr ⟨hvB, fun h => hn (h.symm ▸ hy₀)⟩
  have hQfree : Disjoint (V(Q.graph) \ N.Ω₀.bar) Y :=
    (disjoint_union_left.mpr ⟨hdA, hdB⟩).mono_left hQinside
  refine ⟨Q, hQg.symm ▸ union_le hA.le hB.le hR.le hAR hBR, hQg.symm ▸ hqu.1,
    hQfree.mono_right subset_union_right, nested_pocket_of_return_inside hclean P Q hQL ?_ hQE⟩
  intro v hv
  by_contra hn
  exact disjoint_left.mp hQfree ⟨hv.2, hn⟩ (Or.inl (Or.inr hv.1))

/-- A return extending beyond a ring gives a shortcut whose internal
vertices lie in the open pocket. The displaced segment uses an edge
off the prescribed rings. -/
theorem deep_return_has_inside_shortcut {V E : Type} {N : Neighborhood V E}
    {D : Presentation N} (P : InnerReturn D) {s : ℕ} {C : Fin s → Graph V E}
    (hC : N.IsNest D C) (j : Fin s) {K : Set EuclideanPlane}
    (hK : IsClosedDisc K) (hbd : discBd K = graphDrawingSubgraphU D.Γ (C j))
    (hinner : D.Δ₀ ⊆ interior K) {v : V} (hv : v ∈ V(P.graph))
    (hvK : vertexPt D.Γ v ∉ K) :
    ∃ (x y : V) (A B : Graph V E), x ≠ y ∧ A ≤ C j ∧ B ≤ P.graph ∧
      IsGraphPathWithEnds N.G A x y ∧ IsGraphPathWithEnds N.G B x y ∧
      V(A) ∩ V(P.graph) = {x, y} ∧
      (∀ q ∈ V(A) \ {x, y}, vertexPt D.Γ q ∈ interior P.pocket) ∧
      ∃ e ∈ E(B), ∀ k, e ∉ E(C k) := by
  have hvD : ¬ graphDrawingVertexSet D.Γ v ⊆ K :=
    fun h => hvK (h ((mem_vertexSet_iff D.Γ (P.path.le.vertexSet_mono hv)).mpr rfl))
  have ear := P.ear
  rw [← vertexEquiv_eq_vertexPt D.Γ ⟨P.a, P.path.le.vertexSet_mono P.path.left_mem⟩,
    ← vertexEquiv_eq_vertexPt D.Γ ⟨P.b, P.path.le.vertexSet_mono P.path.right_mem⟩] at ear
  obtain ⟨x, y, hxy, A, B, hAC, hBP, hA, hB, hi, hAL, he⟩ :=
    exists_shortcut_for_deep_return D.Γ hC.1 hC.2.1 hK hbd hinner P.path hv hvD ear
  refine ⟨x, y, A, B, hxy, hAC, hBP, hA, hB, hi, ?_, he⟩
  intro q hq
  have hqN := hA.le.vertexSet_mono hq.1
  have hqU := vertexPt_mem_subgraphU D.Γ hq.1 hA.le
  rw [interior_eq_discInt_plane P.ear.disc]
  refine ⟨hAL hqU, ?_⟩
  rw [P.ear.bdL]
  rintro (hqArc | hqPath)
  · have hqK := hinner (discBd_subset _ (P.ear.A_subset hqArc))
    rw [interior_eq_discInt_plane hK] at hqK
    exact hqK.2 (hbd.symm ▸ graphDrawingSubgraphU_mono D.Γ hAC hqU)
  · exact hq.2 (hi ▸ ⟨hq.1, mem_vertexSet_of_vertexPt_mem D.Γ P.path.le hqN hqPath⟩)

/-- The bounded-width screen applies to clean target returns. An
edge-minimal target supplies the blocker for each deep shortcut. The
clipping argument provides the required strictly nested ordinary return
on a single target piece. -/
theorem bounded_width_clean_target_returns {V : Type} [Finite V] {G : SimpleGraph V}
    {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition T N)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {s w r : ℕ} {C : Fin s → Graph V (Sym2 V)} (hC : N.IsNest D C)
    (K : Fin s → Set EuclideanPlane) (hK : ∀ j, IsClosedDisc (K j))
    (hbd : ∀ j, discBd (K j) = graphDrawingSubgraphU D.Γ (C j))
    (hinner : ∀ j, D.Δ₀ ⊆ interior (K j))
    (hnest : ∀ j k : Fin s, j < k → K j ⊆ interior (K k))
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w)
    {critical : Set V} {F : Graph V (Sym2 V)} (hFS : F ≤ S.G)
    {R : Fin r → Graph V (Sym2 V)} {a b : Fin r → V}
    (hRF : ∀ i, R i ≤ F) (hR : ∀ i, IsGraphPathWithEnds S.G (R i) (a i) (b i))
    (ha : ∀ i, a i ∈ critical) (hb : ∀ i, b i ∈ critical)
    (hcrit : ∀ i, V(R i) ∩ critical ⊆ {a i, b i})
    (valid : InnerReturn D → Prop)
    (hPF : ∀ P, valid P → P.graph ≤ F)
    (hone : ∀ P, valid P → ((V(P.graph) \ N.Ω₀.bar) ∩ critical).Subsingleton)
    (hmin : ∀ P, valid P → ∀ v ∈ (V(P.graph) \ N.Ω₀.bar) ∩ critical,
      ∀ Q : InnerReturn D, Q.graph ≤ F → (V(Q.graph) \ N.Ω₀.bar) ∩ critical = {v} →
        ¬ Q.pocket ⊂ P.pocket)
    (hout : ∀ P, valid P → ∀ v ∈ critical, v ∈ V(N.G) → vertexPt D.Γ v ∉ interior P.pocket)
    (hsat : ∀ P, valid P → ∀ i {e v u}, (R i).IsLink e v u → v ∈ V(P.graph) →
      v ∉ N.Ω₀.bar → v ∉ critical → e ∈ E(P.graph))
    (hblock : ∀ P, valid P → ∀ j {A B : Graph V (Sym2 V)} {x y : V},
      x ≠ y → A ≤ C j → B ≤ P.graph → IsGraphPathWithEnds N.G A x y → IsGraphPathWithEnds N.G B x y →
      V(A) ∩ V(P.graph) = {x, y} → (∀ q ∈ V(A) \ {x, y}, vertexPt D.Γ q ∈ interior P.pocket) →
      (∃ e ∈ E(B), ∀ k, e ∉ E(C k)) →
      ∃ i q, q ∈ V(A) \ {x, y} ∧ q ∈ V(R i))
    (hnew : ∀ P Q, valid P → ∀ i, Q.graph ≤ R i → Disjoint (V(Q.graph) \ N.Ω₀.bar) critical →
      Q.pocket \ D.Δ₀ ⊆ interior P.pocket → valid Q) :
    ∀ P, valid P → ∀ j : Fin s, 2 * w ≤ j.val → Disjoint V(P.graph) V(C j) := by
  refine bounded_width_returns_of_nested_extensions (hcomp.1.1.2.1.trans hSG) hclean hC
    K hK hbd hinner hnest hwidth valid ?_
  intro P hP j v hv hvK
  obtain ⟨x, y, A, B, hxy, hAC, hBP, hA, hB, hi, hAI, he⟩ :=
    deep_return_has_inside_shortcut P hC j (hK j) (hbd j) (hinner j) hv hvK
  obtain ⟨i, q, hqA, hqR⟩ := hblock P hP j hxy hAC hBP hA hB hi hAI he
  obtain ⟨Q, hQR, hqQ, hQcrit, hsub, hopen⟩ := nested_ordinary_return_of_blocker
    hcomp hclean P hFS (hPF P hP) (hRF i) (hone P hP) (hmin P hP) (hR i) hqR
    (hA.le.vertexSet_mono hqA.1) (hAI q hqA) (hout P hP _ (ha i)) (hout P hP _ (hb i))
    (hsat P hP i) (hcrit i)
  exact ⟨Q, hnew P Q hP i hQR hQcrit hopen, ⟨q, hqQ, hAC.vertexSet_mono hqA.1⟩,
    hsub, hopen⟩

end Paper2.ExtLinkages
