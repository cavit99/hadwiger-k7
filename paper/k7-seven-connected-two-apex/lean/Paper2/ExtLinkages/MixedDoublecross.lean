module

public import Paper2.ExtLinkages.MixedDoublecrossTemplate
import Paper2.ExtLinkages.JoinedDoublecrossCap
import Paper2.ExtLinkages.TargetSweep
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.Section9

/-! Comb a mixed separated doublecross whose free connector end
precedes the opposite cross. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09

private theorem mixed_fixed_leaves {V : Type} {u v : Fin 4 → V} {a b : V} {i : Fin 10}
    (hi : i ∈ mixedDoublecrossTemplate.leaves) :
    mixedDoublecrossVertices u v a b i ∈ (range u ∪ range v) ∪ {b} := by
  change i.val < 9 at hi
  fin_cases i <;> first
    | exact Or.inl (Or.inl (mem_range_self _))
    | exact Or.inl (Or.inr (mem_range_self _))
    | exact Or.inr rfl
    | exact ((show ¬ (9 : ℕ) < 9 from by decide) hi).elim

private theorem mixed_doublecross_in_strict_core_minor {V : Type} [Finite V] {G : SimpleGraph V}
    {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hcomp : S.IsComposition T N) {w : ℕ}
    (hwidth : GM10.treeWidthPlusOne (asHypergraph G) ≤ w) (hn : N.HasBreadthGe (2 * w + 8))
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse) {u v : Fin 4 → V} {a b : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hbar : S.Ω.bar = (range u ∪ range v) ∪ {b}) (hb : b ∈ Ω.interval (v 1) (u 2))
    {c : Fin 10 → V} (hc : mixedDoublecrossTemplate.Placement (mixedDoublecrossVertices u v a b) c)
    (hproper : c 9 ≠ c 8)
    (P : SubdivisionPaths S.G c mixedDoublecrossTemplate.a mixedDoublecrossTemplate.b)
    (hcore : ∀ i ∉ mixedDoublecrossTemplate.leaves, c i ∈ V(T.G) \ N.Ω₀.bar) :
    IsMinor (clique 6) G := by
  have hleaf (i : Fin 10) (hi : i ∈ mixedDoublecrossTemplate.leaves) :
      mixedDoublecrossVertices u v a b i ∈ N.Ω.bar := by
    rw [hcomp.2.1, hbar]
    exact mixed_fixed_leaves hi
  obtain ⟨T', N', D, C, F, hcomp', _, hclean, hC, hCo, hCi, hcore', _, _, hAvoid, _⟩ :=
    target_with_clear_rings_in_strict_core (s := 5) hSG hcomp hwidth hn
      mixedDoublecrossTemplate hc P hleaf hcore
  obtain ⟨hB, hd, hQ, hContact, _, hboff, hQi, hQO⟩ := mixed_doublecross_bumps_of_template hbar hc hproper F
  have ha : c 9 ∈ V(mixedDoublecrossBumps F 0) :=
    (hContact.symm ▸ mem_singleton (c 9) : c 9 ∈ V(mixedDoublecrossBumps F 0) ∩ V(F.path 5)).1
  have ha' := hcore' 9 (by change ¬ 9 < 9; decide)
  have hQO' : V(F.path 5) ∩ N'.Ω.bar ⊆ {b} := by
    rintro z ⟨hz, hzO⟩
    rcases hQO ⟨hz, hcomp'.2.1 ▸ hzO⟩ with rfl | hz
    · have h : N'.Ω₀.bar = V(T'.G) ∩ V(N'.G) := hcomp'.2.2.1 ▸ hcomp'.2.2.2
      exact (ha'.2 (h.symm ▸ ⟨ha'.1, N'.bar_subset hzO⟩)).elim
    · exact hz
  have hNo (j : Fin 5) (R : InnerReturn D)
      (h : (∃ i, R.graph ≤ mixedDoublecrossBumps F i) ∨ R.graph ≤ F.path 5) :
      Disjoint V(R.graph) V(C j) := hAvoid j R (by
    rcases h with ⟨i, hi⟩ | h
    · exact hi.edgeSet_mono.trans (mixed_doublecross_bump_edges_supported F i)
    · exact h.edgeSet_mono.trans (subset_iUnion (fun i => E(F.path i)) 5))
  exact separated_doublecross_joined_left_minor_of_inner_attachments D hcomp' hSG hclean hC hCo hCi
    hΩ hcw hB hd hQ ha ha' (Or.inr ⟨hb, hboff, hQO'⟩) hQi hNo

/-- The attached end of a mixed separated doublecross can be swept
behind the retained rings, with its free end fixed before the other cross. -/
theorem separated_doublecross_mixed_outer_gap_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {Ω : CyclicPerm V} {u v : Fin 4 → V} {P : Fin 4 → Graph V (Sym2 V)}
      {Q : Graph V (Sym2 V)} {a b : V},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition T N → N.HasBreadthGe s →
      (Ω = S.Ω ∨ Ω = S.Ω.reverse) →
      Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] →
      (∀ i, IsBump S (P i) (u i) (v i)) →
      (Pairwise fun i j => Disjoint V(P i) V(P j)) →
      IsGraphPathWithEnds S.G Q a b → a ∈ V(P 0) → b ∈ Ω.interval (v 1) (u 2) →
      Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)) → IsMinor (clique 6) G := by
  obtain ⟨w, hw⟩ := bounded_width_nested_subdivision_allowing_singletons 16
  refine ⟨10 * (2 * w + 4) + (2 * w + 8), by omega, ?_⟩
  intro V _ G S T N s Ω u v P Q a b hs hSG hcomp hn hΩ hcw hP hd hQ ha hb hQi
  let L := [u 0, u 1, v 0, v 1, b, u 2, u 3, v 2, v 3]
  have hL : Ω.IsClockwiseSeq L :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0]) (R := [u 3, v 2, v 3]) hcw hb
  have hbS : b ∈ S.Ω.bar := by rcases hΩ with rfl | rfl <;> exact hb.1.1
  have hboff : b ∉ ⋃ i, V(P i) := by
    intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    have he : b = u i ∨ b = v i := ((hP i).2 ⟨hi, hbS⟩).elim Or.inl
      (fun h => Or.inr (mem_singleton_iff.mp h))
    have hn : L.Nodup := hL.1
    fin_cases i <;> rcases he with h | h <;> simp [L, h] at hn
  let Y := (range u ∪ range v) ∪ {b}
  have hY : Y ⊆ S.Ω.bar := union_subset
    (union_subset (range_subset_iff.mpr fun i => (hP i).1.2.2.1)
      (range_subset_iff.mpr fun i => (hP i).1.2.2.2)) (singleton_subset_iff.mpr hbS)
  let S' := S.restrictOmega Y hY
  have hbar : S'.Ω.bar = Y := S.Ω.restrict_bar hY
  obtain ⟨N', hcomp', _, ⟨D, C, hC⟩⟩ := nested_restrictOmega hcomp hn hY
  have hP' (i : Fin 4) : IsBump S' (P i) (u i) (v i) := by
    refine ⟨⟨(hP i).1.1, (hP i).1.2.1, hbar.symm ▸ Or.inl (Or.inl (mem_range_self i)),
      hbar.symm ▸ Or.inl (Or.inr (mem_range_self i))⟩, ?_⟩
    exact (inter_subset_inter_right _ (hbar.symm ▸ hY)).trans (hP i).2
  have hLY : ∀ z ∈ L, z ∈ S'.Ω.bar := by
    intro z hz
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
    rw [hbar]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl (Or.inl (mem_range_self _))
      | exact Or.inl (Or.inr (mem_range_self _))
      | exact Or.inr rfl
  have retain_word {l : List V} (hl : ∀ z ∈ l, z ∈ S'.Ω.bar)
      (hc : S.Ω.IsClockwiseSeq l) : S'.Ω.IsClockwiseSeq l :=
    (S.Ω.isRestriction_restrict hY).isClockwiseSeq_iff.mpr ⟨hl, hc⟩
  obtain ⟨Ψ, hΨ, hL'⟩ : ∃ Ψ, (Ψ = S'.Ω ∨ Ψ = S'.Ω.reverse) ∧ Ψ.IsClockwiseSeq L := by
    rcases hΩ with h | h
    · exact ⟨S'.Ω, Or.inl rfl, retain_word hLY (h ▸ hL)⟩
    · have hor : S.Ω.IsClockwiseSeq L.reverse :=
        (clockwiseSeq_reverse_iff (L := L.reverse)).mp
          (by simpa only [List.reverse_reverse] using h ▸ hL)
      refine ⟨S'.Ω.reverse, Or.inr rfl, ?_⟩
      simpa only [List.reverse_reverse] using clockwiseSeq_reverse_iff.mpr
        (retain_word (fun z hz => hLY z (List.mem_reverse.mp hz)) hor)
  have hcw' : Ψ.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] :=
    hL'.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hb' : b ∈ Ψ.interval (v 1) (u 2) :=
    Ψ.mem_interval_of_lt hL' (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp [L])
  obtain ⟨hc, hproper, ⟨F⟩⟩ := mixed_doublecross_template_of_witness hcw' hP' hd hQ ha hboff hQi
  let fixed := mixedDoublecrossVertices u v a b
  obtain ⟨J, N₁, D₁, hcomp₁, hC₁, hS₁G, hJG, _, hNΩ, _, hwJ, ⟨F₁⟩⟩ :=
    hw (S := S') hSG hcomp' hC (by decide : 10 + 6 ≤ 16) F
  let S₁ := restrictSocietyEdges S' J.edgeSet
  have hleaf (i : Fin 10) (hi : i ∈ mixedDoublecrossTemplate.leaves) : fixed i ∈ N₁.Ω.bar := by
    rw [hNΩ, hcomp'.2.1, hbar]
    exact mixed_fixed_leaves hi
  have hbar₁ : S₁.Ω.bar = (range u ∪ range v) ∪ {b} := hbar
  have hΨ₁ : Ψ = S₁.Ω ∨ Ψ = S₁.Ω.reverse := hΨ
  obtain ⟨T₂, N₂, c, hcomp₂, _, _, hn₂, hc₂, hp₂, ⟨F₂⟩, hcore⟩ := sweep_target_junctions_into_core
    hS₁G hcomp₁ mixedDoublecrossTemplate fixed hleaf hs hwJ ⟨D₁, C, hC₁⟩
      (fun c => c 9 ≠ c 8) (fun hp i hi z hz => mixed_doublecross_proper_update hp i hi z hz) hc hproper F₁ (by
        intro T N hcomp _ _ D hclean c hc hp F hout
        have hrural : N.IsRural := ⟨D.Γ, D.Δ, D.Δ₀, D.isClosedDisc_Δ, D.Δ₀_subset_Δ,
          D.U_subset, D.mem_bd_Δ_iff, D.mem_bd_Δ₀_iff, D.agrees_Δ, D.agrees_Δ₀⟩
        exact mixed_doublecross_template_special_return hcomp hrural hclean hΨ₁ hcw' hbar₁ hb' hc hp F
          F.supportGraph_le F.path_le_supportGraph F.edgeSet_supportGraph.subset hout)
  obtain ⟨M⟩ := mixed_doublecross_in_strict_core_minor hS₁G hcomp₂ hwJ hn₂ hΨ₁ hcw' hbar₁ hb' hc₂ hp₂ F₂ hcore
  exact ⟨widenMinorModel hJG M⟩

end Paper2.ExtLinkages
