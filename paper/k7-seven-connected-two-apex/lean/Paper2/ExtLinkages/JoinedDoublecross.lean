module

public import Paper2.ExtLinkages.JoinedDoublecrossCap
public import Paper2.ExtLinkages.JoinedDoublecrossTemplate
public import Paper2.ExtLinkages.FiniteSocieties
import Paper2.ExtLinkages.TargetSweep
import Paper2.ExtLinkages.NestedSocieties
import Paper2.ExtLinkages.TemplatePaths

/-! Comb the separated doublecross whose connector joins two of the
bumps, then apply the verified rooted cap. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.Surface

private theorem joined_doublecross_in_strict_core_minor {V : Type} [Finite V] {G : SimpleGraph V}
    {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition T N) {w : ℕ}
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w) (hn : N.HasBreadthGe (2 * w + 8))
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse) {u v : Fin 4 → V} {a b : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hbar : S.Ω.bar = range u ∪ range v) {c : Fin 10 → V}
    (hc : joinedDoublecrossTemplate.Placement (joinedDoublecrossVertices u v a b) c)
    (P : SubdivisionPaths S.G c joinedDoublecrossTemplate.a joinedDoublecrossTemplate.b)
    (hcore : ∀ i ∉ joinedDoublecrossTemplate.leaves, c i ∈ V(T.G) \ N.Ω₀.bar) :
    IsMinor (clique 6) G := by
  classical
  have hsimple : IsSimpleGraph N.G := by
    have hNG := hcomp.1.1.2.1.trans hSG
    constructor
    · intro e _ v h
      have h' := h.mono hNG
      rw [Graph.ofSimpleGraph_isLink] at h'
      obtain ⟨rfl, hAdj⟩ := h'
      change G.Adj v v at hAdj
      exact hAdj.ne rfl
    · intro e _ f _ a b he hf
      have he' := he.mono hNG
      have hf' := hf.mono hNG
      rw [Graph.ofSimpleGraph_isLink] at he' hf'
      exact he'.1.trans hf'.1.symm
  obtain ⟨D, C, hC⟩ := hn
  obtain ⟨T', N', D', C', K, hcomp', hN', hΩ', hclean, hC', hK, hbd, hinner, hCo, hstrict, hTT'⟩ :=
    exists_clean_strict_exterior_with_core (d := 2 * w + 5) hcomp hsimple D hC (by omega)
  have hcore' (i : Fin 10) (hi : i ∉ joinedDoublecrossTemplate.leaves) : c i ∈ V(T'.G) \ N'.Ω₀.bar := by
    have hh := hcore i hi
    refine ⟨hTT'.vertexSet_mono hh.1, fun h => hh.2 ?_⟩
    have he : N.Ω₀.bar = V(T.G) ∩ V(N.G) := hcomp.2.2.1 ▸ hcomp.2.2.2
    exact he.symm ▸ ⟨hh.1, hN'.vertexSet_mono (N'.bar₀_subset h)⟩
  have hleaf (i : Fin 10) (hi : i ∈ joinedDoublecrossTemplate.leaves) :
      joinedDoublecrossVertices u v a b i ∈ N'.Ω.bar := by
    change i.val < 8 at hi
    rw [hΩ', hcomp.2.1, hbar]
    fin_cases i <;> first
      | exact Or.inl (mem_range_self _)
      | exact Or.inr (mem_range_self _)
      | simp at hi
  have hcentres (i : Fin 10) : c i ∈ N'.Ω.bar ∨ c i ∈ V(T'.G) \ N'.Ω₀.bar := by
    by_cases hi : i ∈ joinedDoublecrossTemplate.leaves
    · exact Or.inl ((hc.1 i hi).symm ▸ hleaf i hi)
    · exact Or.inr (hcore' i hi)
  obtain ⟨c', F, he, hmin⟩ := exists_minimal_subdivision_paths (G := S.G)
    (a := joinedDoublecrossTemplate.a) (b := joinedDoublecrossTemplate.b) (⋃ j, E(C' j))
    (fun x => x = c) ⟨c, rfl, ⟨P⟩⟩
  subst c'
  obtain ⟨_, hshared⟩ := TargetTemplate.meet_in_core_after_sweep hcomp' joinedDoublecrossTemplate
    hc F hleaf hcore'
  have hAvoid := bounded_width_ordinary_template_returns hSG hcomp' hclean hC' K hK hbd hinner
    hstrict hCo hwidth F hcentres hshared (joinedDoublecrossTemplate.path_edges_disjoint hc F) (hmin c rfl)
  let f (j : Fin 5) : Fin (2 * w + 5) := ⟨2 * w + j.val, by have := j.isLt; omega⟩
  have hfi : Function.Injective f := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun x => x.val) h))
  let C₅ := C' ∘ f
  have hC₅ : N'.IsNest D' C₅ := by
    obtain ⟨h, hd, W, hW, hWs, hm⟩ := hC'
    exact ⟨fun i => h (f i), fun _ _ h => hd (hfi.ne h), W ∘ f,
      fun i => hW (f i), fun i => hWs (f i), fun _ _ h => hm _ _ (Nat.add_le_add_left h _)⟩
  have hCi (j : Fin 5) : Disjoint V(C₅ j) N'.Ω₀.bar := by
    refine disjoint_left.mpr fun z hz hz₀ => ?_
    have h := hinner (f j) (discBd_subset _ (hclean.vertexPt_mem_discBd hz₀))
    rw [interior_eq_discInt_plane (hK (f j))] at h
    exact h.2 (hbd (f j) ▸ vertexPt_mem_subgraphU D'.Γ hz (hC₅.1 j).1)
  obtain ⟨hB, hdB, h8, h9, hQ, hQi, hPiece⟩ := joined_doublecross_bumps_of_template hbar hc F
  have h8c := hcore' 8 (show ¬ (8 : Fin 10).val < 8 by decide)
  have h9c := hcore' 9 (show ¬ (9 : Fin 10).val < 8 by decide)
  have not_on_return (R : InnerReturn D') {z : V} (hz : z ∈ V(T'.G) \ N'.Ω₀.bar) :
      z ∉ V(R.graph) := by
    intro h
    have he : N'.Ω₀.bar = V(T'.G) ∩ V(N'.G) := hcomp'.2.2.1 ▸ hcomp'.2.2.2
    exact hz.2 (he.symm ▸ ⟨hz.1, R.path.le.vertexSet_mono h⟩)
  have hNo (j : Fin 5) (R : InnerReturn D')
      (h : (∃ i, R.graph ≤ joinedDoublecrossBumps F i) ∨ R.graph ≤ F.path 6) :
      Disjoint V(R.graph) V(C₅ j) := by
    have hp : ∃ i, R.graph ≤ F.path i := by
      rcases h with ⟨i, hi⟩ | h
      · exact hPiece i (R.path.mono hcomp'.1.1.2.1) hi (not_on_return R h8c) (not_on_return R h9c)
      · exact ⟨6, h⟩
    obtain ⟨i, hi⟩ := hp
    exact hAvoid R (fun _ h => mem_iUnion.mpr ⟨i, hi.edgeSet_mono h⟩) (f j) (by dsimp [f]; omega)
  exact separated_doublecross_joined_bumps_minor_of_inner_attachments D' hcomp' hSG hclean hC₅
    (fun j => hCo (f j)) hCi hΩ hcw hB hdB hQ h8 h9 h8c h9c hQi hNo

/-- A connector joining the two bumps of an oriented separated
doublecross forces a `K₆` minor in a sufficiently deep nest. -/
theorem separated_doublecross_joined_bumps_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {Ω : CyclicPerm V} {u v : Fin 4 → V} {P : Fin 4 → Graph V (Sym2 V)}
      {Q : Graph V (Sym2 V)} {a b : V},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition T N → N.HasBreadthGe s →
      (Ω = S.Ω ∨ Ω = S.Ω.reverse) →
      Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] →
      (∀ i, IsBump S (P i) (u i) (v i)) →
      (Pairwise fun i j => Disjoint V(P i) V(P j)) →
      IsGraphPathWithEnds S.G Q a b → a ∈ V(P 0) → b ∈ V(P 2) →
      Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)) → IsMinor (clique 6) G := by
  obtain ⟨w, hw⟩ := bounded_width_nested_subdivision_allowing_singletons 17
  refine ⟨10 * (2 * w + 4) + (2 * w + 8), by omega, ?_⟩
  intro V _ G S T N s Ω u v P Q a b hs hSG hcomp hn hΩ hcw hP hPd hQ ha hb hQi
  let Y := range u ∪ range v
  have hY : Y ⊆ S.Ω.bar := union_subset
    (range_subset_iff.mpr fun i => (hP i).1.2.2.1) (range_subset_iff.mpr fun i => (hP i).1.2.2.2)
  let S' := S.restrictOmega Y hY
  have hbar : S'.Ω.bar = Y := S.Ω.restrict_bar hY
  obtain ⟨N', hcomp', _, ⟨D, C, hC⟩⟩ := nested_restrictOmega hcomp hn hY
  have hP' (i : Fin 4) : IsBump S' (P i) (u i) (v i) := by
    refine ⟨⟨(hP i).1.1, (hP i).1.2.1, hbar.symm ▸ Or.inl (mem_range_self i),
      hbar.symm ▸ Or.inr (mem_range_self i)⟩, ?_⟩
    exact (inter_subset_inter_right _ (hbar.symm ▸ hY)).trans (hP i).2
  let L := [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3]
  have hLY : ∀ z ∈ L, z ∈ S'.Ω.bar := by
    intro z hz
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
    rw [hbar]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (mem_range_self _) | exact Or.inr (mem_range_self _)
  have retain_word {l : List V} (hl : ∀ z ∈ l, z ∈ S'.Ω.bar)
      (hc : S.Ω.IsClockwiseSeq l) : S'.Ω.IsClockwiseSeq l :=
    (S.Ω.isRestriction_restrict hY).isClockwiseSeq_iff.mpr ⟨hl, hc⟩
  obtain ⟨Ψ, hΨ, hcw'⟩ : ∃ Ψ, (Ψ = S'.Ω ∨ Ψ = S'.Ω.reverse) ∧ Ψ.IsClockwiseSeq L := by
    rcases hΩ with h | h
    · exact ⟨S'.Ω, Or.inl rfl, retain_word hLY (h ▸ hcw)⟩
    · have hor : S.Ω.IsClockwiseSeq L.reverse :=
        (clockwiseSeq_reverse_iff (L := L.reverse)).mp
          (by simpa only [List.reverse_reverse] using h ▸ hcw)
      refine ⟨S'.Ω.reverse, Or.inr rfl, ?_⟩
      simpa only [List.reverse_reverse] using clockwiseSeq_reverse_iff.mpr
        (retain_word (fun z hz => hLY z (List.mem_reverse.mp hz)) hor)
  obtain ⟨hc, ⟨F⟩⟩ := joined_doublecross_template_of_witness hcw' hP' hPd hQ ha hb hQi
  let fixed := joinedDoublecrossVertices u v a b
  obtain ⟨J, N₁, D₁, hcomp₁, hC₁, hS₁G, hJG, _, hNΩ, _, hwJ, ⟨F₁⟩⟩ :=
    hw (S := S') hSG hcomp' hC (by decide : 10 + 7 ≤ 17) F
  let S₁ := restrictSocietyEdges S' J.edgeSet
  have hleaf (i : Fin 10) (hi : i ∈ joinedDoublecrossTemplate.leaves) : fixed i ∈ N₁.Ω.bar := by
    change i.val < 8 at hi
    rw [hNΩ, hcomp'.2.1, hbar]
    fin_cases i <;> first
      | exact Or.inl (mem_range_self _)
      | exact Or.inr (mem_range_self _)
      | simp at hi
  have hbar₁ : S₁.Ω.bar = range u ∪ range v := hbar
  have hΨ₁ : Ψ = S₁.Ω ∨ Ψ = S₁.Ω.reverse := hΨ
  obtain ⟨T₂, N₂, c, hcomp₂, _, _, hn₂, hc₂, _, ⟨F₂⟩, hcore⟩ := sweep_target_junctions_into_core
    hS₁G hcomp₁ joinedDoublecrossTemplate fixed hleaf hs hwJ ⟨D₁, C, hC₁⟩
      (fun _ => True) (fun _ _ _ _ _ => trivial) hc trivial F₁ (by
        intro T N hcomp _ _ D hclean c hc _ F hout
        have hrural : N.IsRural := ⟨D.Γ, D.Δ, D.Δ₀, D.isClosedDisc_Δ, D.Δ₀_subset_Δ,
          D.U_subset, D.mem_bd_Δ_iff, D.mem_bd_Δ₀_iff, D.agrees_Δ, D.agrees_Δ₀⟩
        exact joined_doublecross_template_special_return hcomp hrural hclean hΨ₁ hcw' hbar₁ hc F
          F.supportGraph_le F.path_le_supportGraph F.edgeSet_supportGraph.subset hout)
  obtain ⟨M⟩ := joined_doublecross_in_strict_core_minor hS₁G hcomp₂ hwJ hn₂ hΨ₁ hcw' hbar₁ hc₂ F₂ hcore
  exact ⟨widenMinorModel hJG M⟩

/-- The joined-bump case holds for every society, with arbitrary vertex
and edge types. -/
theorem separated_doublecross_joined_bumps_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E),
      IsNestedSociety S L → HasJoinedBumpSeparatedDoublecross S →
      IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨s, _, hm⟩ := separated_doublecross_joined_bumps_minor_of_deep_nest
  refine ⟨s + 2, by omega, joined_doublecross_minor_transfer (s := s) ?_⟩
  intro V _ G S hSG hn h
  obtain ⟨U, N, htr, D, C, _, hC⟩ := hn
  obtain ⟨T, hcomp, _⟩ := htr.exists_composition
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hi⟩ := h
  exact hm le_rfl hSG hcomp ⟨D, C, hC⟩ hΩ hcw hP hd hQ ha hb hi

end Paper2.ExtLinkages
