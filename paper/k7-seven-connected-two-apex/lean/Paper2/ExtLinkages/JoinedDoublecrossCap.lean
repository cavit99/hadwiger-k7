module

public import Paper2.ExtLinkages.SeparatedDoublecross
import Paper2.ExtLinkages.CapDecomposition
import Paper2.ExtLinkages.ExcursionWidth
import GraphMinor.GM09.Section10g
import GraphMinor.GM09.Section11b

/-! Assemble a separated doublecross whose bump and connector attachments
have been retained behind the radial paths of a nest. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09

/-- A separated doublecross cap disjoint from five rings, with the
prescribed radial paths to its feet, gives a six-clique minor. The flags
specify whether an extra rail is used for a free connector end. -/
theorem separated_doublecross_minor_of_clockwise_radial_cap {V : Type} {G : SimpleGraph V}
    {N : Neighborhood V (Sym2 V)} (D : Presentation N) (hN : N.G ≤ Graph.ofSimpleGraph G)
    (left right : Bool) {C : Fin 5 → Graph V (Sym2 V)}
    {L : Fin (separatedDoublecrossRailCount left right) → Graph V (Sym2 V)}
    {t f : Fin (separatedDoublecrossRailCount left right) → V}
    {Ω : CyclicPerm V} (hΩ : Ω = N.Ω ∨ Ω = N.Ω.reverse)
    (hcw : Ω.IsClockwiseSeq (List.ofFn t))
    (hC : N.IsNest D C) (hCo : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hCi : ∀ j, Disjoint V(C j) N.Ω₀.bar)
    (hL : ∀ i, IsFromToPathWithEnds N.G (L i) N.Ω.bar N.Ω₀.bar (t i) (f i))
    (hd : Pairwise fun i j => Disjoint V(L i) V(L j))
    (K : Set V) (hcK : ∀ j, Disjoint V(C j) K) (hlK : ∀ i, V(L i) ∩ K = {f i})
    (rail : Fin 8 → Fin (separatedDoublecrossRailCount left right))
    (hrail : ∀ k, separatedDoublecrossRailGroup left right (rail k) = k)
    (P : Fin 4 → Graph V (Sym2 V)) (Q : Graph V (Sym2 V)) (a b : V)
    (hP : ∀ i, IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P i)
      (f (rail (![0, 1, 4, 5] i))) (f (rail (![2, 3, 6, 7] i))))
    (hPF : ∀ i, V(P i) ∩ range f = {f (rail (![0, 1, 4, 5] i)), f (rail (![2, 3, 6, 7] i))})
    (hPK : ∀ i, V(P i) ⊆ K)
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds (Graph.ofSimpleGraph G) Q a b) (hQK : V(Q) ⊆ K)
    (ha : a ∈ V(P 0) \ {f (rail 2)} ∨
      ∃ j, separatedDoublecrossRailGroup left right j = 0 ∧ a = f j)
    (hb : b ∈ V(P 2) \ {f (rail 6)} ∨
      ∃ j, separatedDoublecrossRailGroup left right j = 4 ∧ b = f j)
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)))
    (hQF : Disjoint (V(Q) \ {a, b}) (range f)) : IsMinor (clique 6) G := by
  have hr : separatedDoublecrossRailCount left right = 7 ∨
      separatedDoublecrossRailCount left right = 8 ∨ separatedDoublecrossRailCount left right = 9 ∨
      separatedDoublecrossRailCount left right = 10 := by
    cases left <;> cases right <;> decide
  obtain ⟨R, hf, hfK⟩ := rooted_ring_grid_of_clockwise_radials_avoiding_cap
    D hN hr hΩ hcw hC hCo hCi hL hd K hcK hlK
  let X := ⋃ k, R.bag k
  have hX {Y : Set V} (hY : Y ⊆ K) : Y ∩ X = Y ∩ range f := by
    have hYK : Y ∩ K = Y := inter_eq_left.mpr hY
    rw [← hfK, ← inter_assoc, hYK]
  refine separated_doublecross_minor_of_ordered_rooted_cap left right R (X := X)
    (fun k => subset_iUnion R.bag k) (f ∘ rail) rail hrail (fun k => hf (rail k)) P Q a b
    hP (fun i => (hX (hPK i)).trans (hPF i)) hPd hQ ?_ ?_ hQi ?_
  · rcases ha with ha | ⟨j, hj, rfl⟩
    · exact Or.inl ha
    · exact Or.inr ⟨j, hj, hf j⟩
  · rcases hb with hb | ⟨j, hj, rfl⟩
    · exact Or.inl hb
    · exact Or.inr ⟨j, hj, hf j⟩
  · rw [disjoint_iff_inter_eq_empty, hX (sdiff_subset.trans hQK)]
    exact hQF.inter_eq

/-- If all returns of a path avoid an annular ring, no part of the path
between two core vertices meets that ring. -/
theorem path_between_core_vertices_avoids_ring {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N) {D : Presentation N}
    (hclean : IsCleanPresentation D) {P K : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds S.G P a b) (ha : a ∈ V(T.G)) (hb : b ∈ V(T.G))
    (hK : K ≤ N.G) (hKi : Disjoint V(K) N.Ω₀.bar)
    (hNo : ∀ R : InnerReturn D, R.graph ≤ P → Disjoint V(R.graph) V(K)) :
    Disjoint V(P) V(K) := by
  have hcuff : V(T.G) ∩ V(N.G) = N.Ω₀.bar := hcomp.2.2.1 ▸ hcomp.2.2.2.symm
  have first {H : Graph V E} {p z : V} (hH : IsGraphPathWithEnds S.G H p z)
      (hp : p ∈ V(N.G) \ N.Ω₀.bar) (hz : z ∈ V(T.G)) :
      ∃ (x : V) (U : Graph V E), x ∈ N.Ω₀.bar ∧ U ≤ H ∧
        IsGraphPathWithEnds N.G U p x := by
    rcases path_first_inner_or_le hcomp hH hp with ⟨hle, hd⟩ | ⟨x, U, hx, hU, hp, _⟩
    · exact (disjoint_left.mp hd hH.right_mem (hcuff ▸ ⟨hz, hle.vertexSet_mono hH.right_mem⟩)).elim
    · exact ⟨x, U, hx, hU, hp⟩
  refine disjoint_left.mpr fun z hzP hzK => ?_
  have hz : z ∈ V(N.G) \ N.Ω₀.bar := ⟨hK.vertexSet_mono hzK, disjoint_left.mp hKi hzK⟩
  obtain ⟨A, B, hAP, hBP, hA, hB, _, hAB, _⟩ := hP.exists_split_at hzP
  obtain ⟨x, U, hx, hUA, hU⟩ := first (hA.symm.mono hP.le) hz ha
  obtain ⟨y, W, hy, hWB, hW⟩ := first (hB.mono hP.le) hz hb
  have hUW : V(U) ∩ V(W) = {z} := subset_antisymm
    ((inter_subset_inter hUA.vertexSet_mono hWB.vertexSet_mono).trans hAB.subset)
    (singleton_subset_iff.mpr ⟨hU.left_mem, hW.left_mem⟩)
  have hU' := hU.mono hcomp.1.1.2.1
  have hW' := hW.mono hcomp.1.1.2.1
  have hpath := hU'.symm.subgraphUnion hW' hUW
  have hsub := (subgraphUnion_le_iff hU'.le hW'.le hP.le).mpr ⟨hUA.trans hAP, hWB.trans hBP⟩
  have havoid := middle_path_avoids_retained_ring (F := fun _ : Fin 1 => P) (i := 0)
    hcomp hclean hK hKi (fun R => hNo R.toInnerReturn R.sub) hpath hsub hx hy
  exact disjoint_left.mp havoid
    ((le_subgraphUnion_left hU'.le hW'.le).vertexSet_mono hU.left_mem) hzK

/-- A radial path in the annulus meets the core only at its foot. -/
theorem radial_path_inter_core {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) {L : Graph V E} {a b : V}
    (hL : IsFromToPathWithEnds N.G L N.Ω.bar N.Ω₀.bar a b) : V(L) ∩ V(T.G) = {b} := by
  have hcuff : V(T.G) ∩ V(N.G) = N.Ω₀.bar := hcomp.2.2.1 ▸ hcomp.2.2.2.symm
  refine subset_antisymm ?_ ?_
  · rintro z ⟨hzL, hzT⟩
    exact hL.2.2 ▸ ⟨hzL, hcuff ▸ ⟨hzT, hL.1.le.vertexSet_mono hzL⟩⟩
  · have hb : b ∈ V(L) ∩ N.Ω₀.bar := hL.2.2 ▸ mem_singleton b
    exact singleton_subset_iff.mpr ⟨hb.1, (hcuff.symm ▸ hb.2 : b ∈ V(T.G) ∩ V(N.G)).1⟩

/-- A clean path from the outer boundary to the core splits at its first
inner-cuff contact. The prefix forms a radial path. -/
theorem path_radial_split_to_core {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) (hd : Disjoint N.Ω.bar N.Ω₀.bar)
    {P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds S.G P a b)
    (ha : a ∈ N.Ω.bar) (hb : b ∈ V(T.G)) (hclean : V(P) ∩ N.Ω.bar ⊆ {a}) :
    ∃ (x : V) (L M : Graph V E),
      IsFromToPathWithEnds N.G L N.Ω.bar N.Ω₀.bar a x ∧
      IsGraphPathWithEnds S.G M x b ∧ L ≤ P ∧ M ≤ P ∧ V(L) ∩ V(M) = {x} := by
  have hcuff : V(T.G) ∩ V(N.G) = N.Ω₀.bar := hcomp.2.2.1 ▸ hcomp.2.2.2.symm
  have ha₀ := disjoint_left.mp hd ha
  have haT : a ∉ V(T.G) := fun h => ha₀ (hcuff ▸ ⟨h, N.bar_subset ha⟩)
  have hit : (V(P) ∩ N.Ω₀.bar).Nonempty := by
    rcases path_first_inner_or_le hcomp hP ⟨N.bar_subset ha, ha₀⟩ with ⟨hN, hdis⟩ | ⟨x, L, hx, hL, hLp, _⟩
    · exact (disjoint_left.mp hdis hP.right_mem (hcuff ▸ ⟨hb, hN.vertexSet_mono hP.right_mem⟩)).elim
    · exact ⟨x, hL.vertexSet_mono hLp.right_mem, hx⟩
  obtain ⟨x, hx, L, M, hLP, hMP, hL, hM, _, hi, _, hLd⟩ := hP.exists_first_split_at_mem hit
  have hL' := hL.mono hP.le
  have hsep : Disjoint (V(L) \ {a, x}) (V(T.G) ∩ V(N.G)) := by
    rw [hcuff]
    exact hLd.mono_left (sdiff_subset_sdiff_right (singleton_subset_iff.mpr (Or.inr rfl)))
  have hLN := (le_or_le_of_isGraphPathWithEnds hcomp.1.1 hL' hsep).resolve_left
    (fun h => haT (h.vertexSet_mono hL.left_mem))
  have hLo : V(L) ∩ N.Ω.bar = {a} := subset_antisymm
    (fun _ hz => hclean ⟨hLP.vertexSet_mono hz.1, hz.2⟩) (singleton_subset_iff.mpr ⟨hL.left_mem, ha⟩)
  have hLi : V(L) ∩ N.Ω₀.bar = {x} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hL.right_mem, hx.2⟩)
    rintro z ⟨hzL, hz⟩
    by_contra hn
    exact disjoint_left.mp hLd ⟨hzL, hn⟩ hz
  exact ⟨x, L, M, ⟨hL'.of_le hLN, hLo, hLi⟩, hM.mono hP.le, hLP, hMP, hi⟩

/-- Once the attached connector ends are strictly behind the inner cuff,
five rings avoiding returns suffice. A free connector end in the gap
before the second cross is treated as an additional radial path. -/
theorem separated_doublecross_joined_left_minor_of_inner_attachments
    {V : Type} {G : SimpleGraph V} {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (D : Presentation N) (hcomp : S.IsComposition T N) (hSG : S.G ≤ Graph.ofSimpleGraph G)
    (hclean : IsCleanPresentation D) {C : Fin 5 → Graph V (Sym2 V)}
    (hC : N.IsNest D C) (hCo : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hCi : ∀ j, Disjoint V(C j) N.Ω₀.bar)
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V (Sym2 V)}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    {Q : Graph V (Sym2 V)} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ V(P 0)) (ha' : a ∈ V(T.G) \ N.Ω₀.bar)
    (hb : (b ∈ V(P 2) ∧ b ∈ V(T.G) \ N.Ω₀.bar) ∨
      (b ∈ Ω.interval (v 1) (u 2) ∧ b ∉ ⋃ i, V(P i) ∧ V(Q) ∩ N.Ω.bar ⊆ {b}))
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)))
    (hNo : ∀ j (R : InnerReturn D), ((∃ i, R.graph ≤ P i) ∨ R.graph ≤ Q) →
      Disjoint V(R.graph) V(C j)) : IsMinor (clique 6) G := by
  classical
  have hrural : N.IsRural := ⟨D.Γ, D.Δ, D.Δ₀, D.isClosedDisc_Δ, D.Δ₀_subset_Δ,
    D.U_subset, D.mem_bd_Δ_iff, D.mem_bd_Δ₀_iff, D.agrees_Δ, D.agrees_Δ₀⟩
  have hd := disjoint_bar_bar₀_of_isNest hC (by decide : 2 ≤ 5)
  have hcr {x y z w : V} (h : Ω.Crosses x y z w) : S.Ω.Crosses x y z w := by
    rcases hΩ with rfl | rfl
    · exact h
    · exact crosses_reverse_iff.mp h
  have hc01 : S.Ω.Crosses (u 0) (v 0) (u 1) (v 1) := hcr (Or.inl (hcw.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hc23 : S.Ω.Crosses (u 2) (v 2) (u 3) (v 3) := hcr (Or.inl (hcw.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have partner {i j : Fin 4} (hne : i ≠ j) (h : S.Ω.Crosses (u j) (v j) (u i) (v i)) :
      S.OmegaPathsCross (P j) (P i) := ⟨hPd hne.symm, _, _, _, _, (hP j).1, (hP i).1, h⟩
  have hcross (i : Fin 4) : ∃ P', S.OmegaPathsCross P' (P i) := by
    fin_cases i
    · exact ⟨_, partner (by decide) hc01.symm⟩
    · exact ⟨_, partner (by decide) hc01⟩
    · exact ⟨_, partner (by decide) hc23.symm⟩
    · exact ⟨_, partner (by decide) hc23⟩
  have hs (i : Fin 4) := crossed_path_radial_decomposition hcomp hrural hd (hP i).1
    (subset_antisymm (hP i).2 (by
      rintro _ (rfl | rfl)
      · exact ⟨(hP i).1.1.left_mem, (hP i).1.2.2.1⟩
      · exact ⟨(hP i).1.1.right_mem, (hP i).1.2.2.2⟩)) (hcross i)
  choose L M R x y _ hL hR hM hLP hMP hRP hLR hLM hRM hUnion using hs
  let a₀ : Fin 4 ⊕ Fin 4 → V := Sum.elim u v
  let f₀ : Fin 4 ⊕ Fin 4 → V := Sum.elim x y
  let W : Fin 4 ⊕ Fin 4 → Graph V (Sym2 V) := Sum.elim L R
  let idx₁ : Fin 4 → Fin 8 := ![0, 1, 4, 5]
  let idx₂ : Fin 4 → Fin 8 := ![2, 3, 6, 7]
  let K (Qc : Graph V (Sym2 V)) := V(Qc) ∪ ⋃ i, V(M i)
  have hW (k : Fin 4 ⊕ Fin 4) :
      IsFromToPathWithEnds N.G (W k) N.Ω.bar N.Ω₀.bar (a₀ k) (f₀ k) := by
    rcases k with i | i
    · exact hL i
    · exact hR i
  have hWd : Pairwise fun i j => Disjoint V(W i) V(W j) := by
    rintro (i | i) (j | j) hn
    · exact (hPd (fun h => hn (congrArg Sum.inl h))).mono (hLP i).vertexSet_mono (hLP j).vertexSet_mono
    · by_cases h : i = j
      · subst j
        exact hLR i
      · exact (hPd h).mono (hLP i).vertexSet_mono (hRP j).vertexSet_mono
    · by_cases h : i = j
      · subst j
        exact (hLR i).symm
      · exact (hPd h).mono (hRP i).vertexSet_mono (hLP j).vertexSet_mono
    · exact (hPd (fun h => hn (congrArg Sum.inr h))).mono (hRP i).vertexSet_mono (hRP j).vertexSet_mono
  have hWx (k : Fin 4 ⊕ Fin 4) : f₀ k ∈ N.Ω₀.bar :=
    ((hW k).2.2 ▸ mem_singleton (f₀ k) : f₀ k ∈ V(W k) ∩ N.Ω₀.bar).2
  have foot (k : Fin 4 ⊕ Fin 4) : f₀ k ∈ ⋃ i, V(M i) := by
    rcases k with i | i
    · exact mem_iUnion.mpr ⟨i, (hM i).left_mem⟩
    · exact mem_iUnion.mpr ⟨i, (hM i).right_mem⟩
  have hWa (k : Fin 4 ⊕ Fin 4) : a ∉ V(W k) := by
    intro h
    have hh := mem_singleton_iff.mp ((radial_path_inter_core hcomp (hW k)).subset ⟨h, ha'.1⟩)
    exact ha'.2 (hh.symm ▸ hWx k)
  have hWb (k : Fin 4 ⊕ Fin 4) : b ∉ V(W k) := by
    intro h
    rcases hb with ⟨_, hb'⟩ | ⟨_, hboff, _⟩
    · have hh := mem_singleton_iff.mp ((radial_path_inter_core hcomp (hW k)).subset ⟨h, hb'.1⟩)
      exact hb'.2 (hh.symm ▸ hWx k)
    · apply hboff
      rcases k with i | i
      · exact mem_iUnion.mpr ⟨i, (hLP i).vertexSet_mono h⟩
      · exact mem_iUnion.mpr ⟨i, (hRP i).vertexSet_mono h⟩
  have hWQ (k : Fin 4 ⊕ Fin 4) : Disjoint V(W k) V(Q) := by
    refine disjoint_left.mpr fun z hzW hzQ => ?_
    have hne : z ∉ ({a, b} : Set V) := by
      rintro (rfl | rfl)
      · exact hWa k hzW
      · exact hWb k hzW
    apply disjoint_left.mp hQi ⟨hzQ, hne⟩
    rcases k with i | i
    · exact mem_iUnion.mpr ⟨i, (hLP i).vertexSet_mono hzW⟩
    · exact mem_iUnion.mpr ⟨i, (hRP i).vertexSet_mono hzW⟩
  have meet {U Qc : Graph V (Sym2 V)} {i : Fin 4} {s : V} (hUP : U ≤ P i)
      (hUM : V(U) ∩ V(M i) = {s}) (hUQ : Disjoint V(U) V(Qc)) : V(U) ∩ K Qc = {s} := by
    refine subset_antisymm ?_ (hUM ▸ inter_subset_inter_right _ ?_)
    · rintro z ⟨hzU, hzQ | hzM⟩
      · exact (disjoint_left.mp hUQ hzU hzQ).elim
      · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzM
        by_cases h : i = j
        · subst j
          exact hUM ▸ ⟨hzU, hzj⟩
        · exact (disjoint_left.mp (hPd h) (hUP.vertexSet_mono hzU) ((hMP j).vertexSet_mono hzj)).elim
    · exact (subset_iUnion (fun i => V(M i)) i).trans subset_union_right
  have hWK {Qc : Graph V (Sym2 V)} (hQc : Qc ≤ Q) (k : Fin 4 ⊕ Fin 4) :
      V(W k) ∩ K Qc = {f₀ k} := by
    rcases k with i | i
    · exact meet (hLP i) (hLM i) ((hWQ (Sum.inl i)).mono_right hQc.vertexSet_mono)
    · exact meet (hRP i) (hRM i) ((hWQ (Sum.inr i)).mono_right hQc.vertexSet_mono)
  have hCK {Qc : Graph V (Sym2 V)} {b' : V} (hQc : Qc ≤ Q)
      (hQp : IsGraphPathWithEnds S.G Qc a b') (hbT : b' ∈ V(T.G)) (j : Fin 5) :
      Disjoint V(C j) (K Qc) := by
    apply disjoint_union_right.mpr
    refine ⟨(path_between_core_vertices_avoids_ring hcomp hclean hQp ha'.1 hbT
      (hC.1 j).1 (hCi j) (fun B hB => hNo j B (Or.inr (hB.trans hQc)))).symm, ?_⟩
    rw [disjoint_iUnion_right]
    intro i
    have hx : x i ∈ N.Ω₀.bar := hWx (Sum.inl i)
    have hy : y i ∈ N.Ω₀.bar := hWx (Sum.inr i)
    exact (middle_path_avoids_retained_ring hcomp hclean (hC.1 j).1 (hCi j)
      (fun B : LinkageReturn D P => hNo j B.toInnerReturn (Or.inl ⟨B.index, B.sub⟩))
      (hM i) (hMP i) hx hy).symm
  have hcenter {z : V} {i : Fin 4} (hz : z ∈ V(P i)) (hWz : ∀ k, z ∉ V(W k)) : z ∈ V(M i) := by
    have hf : V(L i) ∪ (V(M i) ∪ V(R i)) = V(P i) := by
      rw [← hUnion i, vertexSet_subgraphUnion, vertexSet_subgraphUnion]
    have hv : z ∈ V(L i) ∪ (V(M i) ∪ V(R i)) := hf.symm ▸ hz
    exact (hv.resolve_left (hWz (Sum.inl i))).resolve_right (hWz (Sum.inr i))
  have hF (i : Fin 4) : V(M i) ∩ range f₀ = {x i, y i} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz, ⟨j | j, rfl⟩⟩
      · by_cases hij : i = j
        · exact Or.inl (congrArg x hij.symm)
        · exact (disjoint_left.mp (hPd hij) ((hMP i).vertexSet_mono hz)
            ((hMP j).vertexSet_mono (hM j).left_mem)).elim
      · by_cases hij : i = j
        · exact Or.inr (congrArg y hij.symm)
        · exact (disjoint_left.mp (hPd hij) ((hMP i).vertexSet_mono hz)
            ((hMP j).vertexSet_mono (hM j).right_mem)).elim
    · rintro _ (rfl | rfl)
      · exact ⟨(hM i).left_mem, ⟨Sum.inl i, rfl⟩⟩
      · exact ⟨(hM i).right_mem, ⟨Sum.inr i, rfl⟩⟩
  have hQF : Disjoint V(Q) (range f₀) := by
    refine disjoint_left.mpr ?_
    rintro z hz ⟨k, rfl⟩
    exact disjoint_left.mp (hWQ k) (hW k).1.right_mem hz
  have hMPd : Pairwise fun i j => Disjoint V(M i) V(M j) :=
    fun i j hij => (hPd hij).mono (hMP i).vertexSet_mono (hMP j).vertexSet_mono
  have hMC {Qc : Graph V (Sym2 V)} (i : Fin 4) : V(M i) ⊆ K Qc :=
    (subset_iUnion (fun j => V(M j)) i).trans subset_union_right
  have hN := hcomp.1.1.2.1.trans hSG
  have hΩ' : Ω = N.Ω ∨ Ω = N.Ω.reverse := hcomp.2.1.symm ▸ hΩ
  have haM := hcenter ha hWa
  have haM' : a ∈ V(M 0) \ {y 0} :=
    ⟨haM, fun h => ha'.2 ((mem_singleton_iff.mp h).symm ▸ hWx (Sum.inr 0))⟩
  rcases hb with ⟨hb, hb'⟩ | ⟨hb, hboff, hQclean⟩
  · let e : Fin 8 → Fin 4 ⊕ Fin 4 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1,
      Sum.inl 2, Sum.inl 3, Sum.inr 2, Sum.inr 3]
    have he : Function.Injective e := by decide
    have heS : Function.Surjective e := by decide
    have he₁ (i : Fin 4) : e (idx₁ i) = Sum.inl i := by fin_cases i <;> rfl
    have he₂ (i : Fin 4) : e (idx₂ i) = Sum.inr i := by fin_cases i <;> rfl
    let t := a₀ ∘ e
    let f := f₀ ∘ e
    have hf : range f = range f₀ := by
      rw [show f = f₀ ∘ e from rfl, range_comp, heS.range_eq, image_univ]
    have hc : Ω.IsClockwiseSeq (List.ofFn t) := by
      simpa [t, a₀, e, List.ofFn_succ] using hcw
    have hrail (k : Fin 8) : separatedDoublecrossRailGroup false false k = k := by fin_cases k <;> rfl
    refine separated_doublecross_minor_of_clockwise_radial_cap (t := t) (f := f) (L := W ∘ e)
      D hN false false hΩ' hc hC hCo hCi
      (fun i => hW (e i)) (fun _ _ hn => hWd (he.ne hn)) (K Q) (hCK le_rfl hQ hb'.1)
      (fun i => hWK le_rfl (e i)) id hrail M Q a b ?_ ?_ hMC hMPd
      (hQ.mono hSG) subset_union_left (Or.inl haM') ?_
      (hQi.mono_right (iUnion_mono fun i => (hMP i).vertexSet_mono)) (hf.symm ▸ hQF.mono_left sdiff_subset)
    · intro i
      change IsGraphPathWithEnds (Graph.ofSimpleGraph G) (M i) (f (idx₁ i)) (f (idx₂ i))
      simpa only [f, Function.comp_apply, he₁, he₂, f₀, Sum.elim_inl, Sum.elim_inr] using (hM i).mono hSG
    · intro i
      change V(M i) ∩ range f = {f (idx₁ i), f (idx₂ i)}
      simpa only [hf, f, Function.comp_apply, he₁, he₂, f₀, Sum.elim_inl, Sum.elim_inr] using hF i
    · exact Or.inl ⟨hcenter hb hWb, fun h => hb'.2 ((mem_singleton_iff.mp h).symm ▸ hWx (Sum.inr 2))⟩
  · have hbo : b ∈ N.Ω.bar := by rcases hΩ' with rfl | rfl <;> exact hb.1.1
    obtain ⟨z, A, Qc, hA, hQc, hAQ, hQcQ, hi⟩ :=
      path_radial_split_to_core hcomp hd hQ.symm hbo ha'.1 hQclean
    have haA : a ∉ V(A) := by
      intro h
      have hh := mem_singleton_iff.mp ((radial_path_inter_core hcomp hA).subset ⟨h, ha'.1⟩)
      have hz : z ∈ N.Ω₀.bar := (hA.2.2 ▸ mem_singleton z : z ∈ V(A) ∩ N.Ω₀.bar).2
      exact ha'.2 (hh.symm ▸ hz)
    have hzT : z ∈ V(T.G) :=
      ((radial_path_inter_core hcomp hA).symm ▸ mem_singleton z : z ∈ V(A) ∩ V(T.G)).2
    have hAP (i : Fin 4) : Disjoint V(A) V(P i) := by
      refine disjoint_left.mpr fun q hqA hqP => ?_
      have hq : q ∈ ⋃ j, V(P j) := mem_iUnion.mpr ⟨i, hqP⟩
      refine disjoint_left.mp hQi ⟨hAQ.vertexSet_mono hqA, ?_⟩ hq
      rintro (rfl | rfl)
      · exact haA hqA
      · exact hboff hq
    have hAK : V(A) ∩ K Qc = {z} := by
      have hdis : Disjoint V(A) (⋃ i, V(M i)) :=
        disjoint_iUnion_right.mpr fun i => (hAP i).mono_right (hMP i).vertexSet_mono
      change V(A) ∩ (V(Qc) ∪ ⋃ i, V(M i)) = {z}
      rw [inter_union_distrib_left, hi, hdis.inter_eq, union_empty]
    have hAW (k : Fin 4 ⊕ Fin 4) : Disjoint V(A) V(W k) := by
      rcases k with i | i
      · exact (hAP i).mono_right (hLP i).vertexSet_mono
      · exact (hAP i).mono_right (hRP i).vertexSet_mono
    let e : Fin 9 → Option (Fin 4 ⊕ Fin 4) := ![some (Sum.inl 0), some (Sum.inl 1),
      some (Sum.inr 0), some (Sum.inr 1), none, some (Sum.inl 2), some (Sum.inl 3),
      some (Sum.inr 2), some (Sum.inr 3)]
    have he : Function.Injective e := by decide
    have heS : Function.Surjective e := by decide
    let rail : Fin 8 → Fin 9 := ![0, 1, 2, 3, 5, 6, 7, 8]
    have he₁ (i : Fin 4) : e (rail (idx₁ i)) = some (Sum.inl i) := by fin_cases i <;> rfl
    have he₂ (i : Fin 4) : e (rail (idx₂ i)) = some (Sum.inr i) := by fin_cases i <;> rfl
    have hrail (k : Fin 8) : separatedDoublecrossRailGroup false true (rail k) = k := by fin_cases k <;> rfl
    let U (k : Option (Fin 4 ⊕ Fin 4)) := k.elim A W
    let t₁ (k : Option (Fin 4 ⊕ Fin 4)) := k.elim b a₀
    let f₁ (k : Option (Fin 4 ⊕ Fin 4)) := k.elim z f₀
    let t := t₁ ∘ e
    let f := f₁ ∘ e
    have hU (k : Option (Fin 4 ⊕ Fin 4)) :
        IsFromToPathWithEnds N.G (U k) N.Ω.bar N.Ω₀.bar (t₁ k) (f₁ k) := by
      cases k with
      | none => exact hA
      | some k => exact hW k
    have hUK (k : Option (Fin 4 ⊕ Fin 4)) : V(U k) ∩ K Qc = {f₁ k} := by
      cases k with
      | none => exact hAK
      | some k => exact hWK hQcQ k
    have hUd : Pairwise fun i j => Disjoint V(U i) V(U j) := by
      intro i j h
      cases i with
      | none =>
        cases j with
        | none => exact (h rfl).elim
        | some j => exact hAW j
      | some i =>
        cases j with
        | none => exact (hAW i).symm
        | some j => exact hWd (fun he => h (congrArg some he))
    have hf : range f = {z} ∪ range f₀ := by
      have hh : range f = range f₁ := by
        rw [show f = f₁ ∘ e from rfl, range_comp, heS.range_eq, image_univ]
      rw [hh]
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        cases k with
        | none => exact Or.inl rfl
        | some k => exact Or.inr ⟨k, rfl⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some k, rfl⟩
    have hF' (i : Fin 4) : V(M i) ∩ range f = {x i, y i} := by
      have hz : Disjoint V(M i) ({z} : Set V) := by
        refine disjoint_left.mpr ?_
        rintro w hw rfl
        exact disjoint_left.mp (hAP i) hA.1.right_mem ((hMP i).vertexSet_mono hw)
      rw [hf, inter_union_distrib_left, hz.inter_eq, empty_union, hF]
    have hQ'F : Disjoint (V(Qc) \ {a, z}) (range f) := by
      rw [hf, disjoint_union_right]
      refine ⟨disjoint_left.mpr (fun _ hw hz => hw.2 (Or.inr (mem_singleton_iff.mp hz))),
        hQF.mono_left (sdiff_subset.trans hQcQ.vertexSet_mono)⟩
    have hQi' : Disjoint (V(Qc) \ {a, z}) (⋃ i, V(M i)) := by
      refine disjoint_left.mpr ?_
      rintro w ⟨hwQ, hne⟩ hwM
      obtain ⟨i, hwi⟩ := mem_iUnion.mp hwM
      have hwP : w ∈ ⋃ i, V(P i) := mem_iUnion.mpr ⟨i, (hMP i).vertexSet_mono hwi⟩
      refine disjoint_left.mp hQi ⟨hQcQ.vertexSet_mono hwQ, ?_⟩ hwP
      rintro (rfl | rfl)
      · exact hne (Or.inl rfl)
      · exact hboff hwP
    have hc : Ω.IsClockwiseSeq (List.ofFn t) := by
      have h := insert_in_clockwise_gap (L := [u 0, u 1, v 0]) (R := [u 3, v 2, v 3]) hcw hb
      simpa [t, t₁, a₀, e, List.ofFn_succ] using h
    refine separated_doublecross_minor_of_clockwise_radial_cap (t := t) (f := f) (L := U ∘ e)
      D hN false true hΩ' hc hC hCo hCi (fun i => hU (e i)) (fun _ _ hn => hUd (he.ne hn))
      (K Qc) (hCK hQcQ hQc.symm hzT) (fun i => hUK (e i)) rail hrail M Qc a z ?_ ?_ hMC hMPd
      (hQc.symm.mono hSG) subset_union_left (Or.inl haM') (Or.inr ⟨(4 : Fin 9), rfl, rfl⟩) hQi' hQ'F
    · intro i
      change IsGraphPathWithEnds (Graph.ofSimpleGraph G) (M i) (f (rail (idx₁ i))) (f (rail (idx₂ i)))
      simpa only [f, Function.comp_apply, he₁, he₂, f₁, Option.elim_some, f₀, Sum.elim_inl, Sum.elim_inr]
        using (hM i).mono hSG
    · intro i
      change V(M i) ∩ range f = {f (rail (idx₁ i)), f (rail (idx₂ i))}
      simpa only [f, Function.comp_apply, he₁, he₂, f₁, Option.elim_some, f₀, Sum.elim_inl, Sum.elim_inr]
        using hF' i

/-- The case with both connector ends on bumps, as retained in the core. -/
theorem separated_doublecross_joined_bumps_minor_of_inner_attachments
    {V : Type} {G : SimpleGraph V} {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (D : Presentation N) (hcomp : S.IsComposition T N) (hSG : S.G ≤ Graph.ofSimpleGraph G)
    (hclean : IsCleanPresentation D) {C : Fin 5 → Graph V (Sym2 V)}
    (hC : N.IsNest D C) (hCo : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hCi : ∀ j, Disjoint V(C j) N.Ω₀.bar)
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V (Sym2 V)}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    {Q : Graph V (Sym2 V)} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ V(P 0)) (hb : b ∈ V(P 2)) (ha' : a ∈ V(T.G) \ N.Ω₀.bar)
    (hb' : b ∈ V(T.G) \ N.Ω₀.bar)
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)))
    (hNo : ∀ j (R : InnerReturn D), ((∃ i, R.graph ≤ P i) ∨ R.graph ≤ Q) →
      Disjoint V(R.graph) V(C j)) : IsMinor (clique 6) G :=
  separated_doublecross_joined_left_minor_of_inner_attachments
    D hcomp hSG hclean hC hCo hCi hΩ hcw hP hPd hQ ha ha' (Or.inl ⟨hb, hb'⟩) hQi hNo

/-- The mixed outer-gap case with the right connector end attached is
obtained by rotating the two crossing pairs and reversing the connector. -/
theorem separated_doublecross_joined_right_minor_of_inner_attachment
    {V : Type} {G : SimpleGraph V} {S T : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (D : Presentation N) (hcomp : S.IsComposition T N) (hSG : S.G ≤ Graph.ofSimpleGraph G)
    (hclean : IsCleanPresentation D) {C : Fin 5 → Graph V (Sym2 V)}
    (hC : N.IsNest D C) (hCo : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hCi : ∀ j, Disjoint V(C j) N.Ω₀.bar)
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V (Sym2 V)}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    {Q : Graph V (Sym2 V)} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ Ω.interval (v 3) (u 0)) (ha' : a ∉ ⋃ i, V(P i))
    (hQclean : V(Q) ∩ N.Ω.bar ⊆ {a}) (hb : b ∈ V(P 2)) (hb' : b ∈ V(T.G) \ N.Ω₀.bar)
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)))
    (hNo : ∀ j (R : InnerReturn D), ((∃ i, R.graph ≤ P i) ∨ R.graph ≤ Q) →
      Disjoint V(R.graph) V(C j)) : IsMinor (clique 6) G := by
  let rot : Equiv.Perm (Fin 4) := ⟨fun i => i + 2, fun i => i + 2, by decide, by decide⟩
  have hc : Ω.IsClockwiseSeq [u 2, u 3, v 2, v 3, u 0, u 1, v 0, v 1] :=
    (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1] ++ [u 2, u 3, v 2, v 3]) from hcw).append_comm
  have hall : (⋃ i, V((P ∘ rot) i)) = ⋃ i, V(P i) := by
    refine subset_antisymm ?_ ?_
    · rintro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨rot i, hi⟩
    · rintro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨rot.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩
  refine separated_doublecross_joined_left_minor_of_inner_attachments
    (u := u ∘ rot) (v := v ∘ rot) (P := P ∘ rot) D hcomp hSG hclean hC hCo hCi hΩ hc
    (fun i => hP (rot i)) (fun _ _ hn => hPd (rot.injective.ne hn)) hQ.symm hb hb'
    (Or.inr ⟨ha, hall.symm ▸ ha', hQclean⟩) ?_ ?_
  · rwa [hall, pair_comm]
  · intro j R hR
    rcases hR with ⟨i, hi⟩ | hQR
    · exact hNo j R (Or.inl ⟨rot i, hi⟩)
    · exact hNo j R (Or.inr hQR)

end Paper2.ExtLinkages
