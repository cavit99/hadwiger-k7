module

public import Paper2.ExtLinkages.CrossedPaths
public import Paper2.ExtLinkages.LargeSociety
import Paper2.ExtLinkages.CapDecomposition
import Paper2.ExtLinkages.FiniteSocieties
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section9

/-! A mixed connector in a separated doublecross gives a gridlet in one
gap. In the other gap, paths joining the toes of the joined component
must leave the rural annulus. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09

private theorem inner_gap_gridlet_paths {V E : Type} {S : Society V E}
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {Q : Graph V E} {a b : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ V(P 0)) (hb : b ∈ Ω.interval (u 2) (u 3))
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))) :
    ∃ (x y : Fin 4 → V) (F : Fin 4 → Graph V E),
      S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 1, x 3, y 0, y 3, y 2] ∧
      (∀ i, S.IsOmegaPathWithEnds (F i) (x i) (y i)) ∧
      (Pairwise fun i j => Disjoint V(F i) V(F j)) := by
  have hi : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, b, u 3, v 2, v 3] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0, v 1]) (R := [v 2, v 3]) hcw hb
  let A := [u 0, u 1, v 0, v 1, u 2]
  let B := [u 3, v 2, v 3]
  have hnone : b ∉ A ++ B := by
    have hn := List.nodup_append.mp (show (A ++ b :: B).Nodup from hi.1)
    intro hm
    rcases List.mem_append.mp hm with h | h
    · exact hn.2.2 b h b List.mem_cons_self rfl
    · exact (List.nodup_cons.mp hn.2.1).1 h
  have hbΩ : b ∈ S.Ω.bar := by
    rcases hΩ with rfl | rfl <;> exact hb.1.1
  have hU (i : Fin 4) : u i ∈ A ++ B := by
    fin_cases i <;> simp [A, B]
  have hV (i : Fin 4) : v i ∈ A ++ B := by
    fin_cases i <;> simp [A, B]
  have hbP (i : Fin 4) : b ∉ V(P i) := by
    intro h
    apply hnone
    rcases (hP i).2 ⟨h, hbΩ⟩ with h | h
    · exact h.symm ▸ hU i
    · exact h.symm ▸ hV i
  obtain ⟨T, hTP, _, hT⟩ := (hP 0).1.1.exists_subpath ha (hP 0).1.1.right_mem
  have hQT : V(Q) ∩ V(T) = {a} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hQ.left_mem, hT.left_mem⟩)
    rintro z ⟨hzQ, hzT⟩
    have hzP := hTP.vertexSet_mono hzT
    by_contra hza
    have hzb : z ≠ b := fun h => hbP 0 (h ▸ hzP)
    exact Set.disjoint_left.mp hQi ⟨hzQ, fun h => h.elim hza hzb⟩ (mem_iUnion.mpr ⟨0, hzP⟩)
  let W := subgraphUnion S.G Q T
  have hbv : b ≠ v 0 := fun h => hbP 0 (h.symm ▸ (hP 0).1.1.right_mem)
  have hW : S.IsOmegaPathWithEnds W b (v 0) :=
    ⟨hQ.symm.subgraphUnion hT hQT, hbv, hbΩ, (hP 0).1.2.2.2⟩
  have hWd (i : Fin 4) (hne : i ≠ 0) : Disjoint V(W) V(P i) := by
    change Disjoint V(subgraphUnion S.G Q T) V(P i)
    rw [vertexSet_subgraphUnion]
    refine disjoint_union_left.mpr ⟨?_, (hPd hne.symm).mono_left hTP.vertexSet_mono⟩
    refine Set.disjoint_left.mpr fun z hzQ hzP => ?_
    have hza : z ≠ a := fun h => Set.disjoint_left.mp (hPd hne.symm) ha (h ▸ hzP)
    have hzb : z ≠ b := fun h => hbP i (h ▸ hzP)
    exact Set.disjoint_left.mp hQi ⟨hzQ, fun h => h.elim hza hzb⟩ (mem_iUnion.mpr ⟨i, hzP⟩)
  have symm {F : Graph V E} {p q : V} (h : S.IsOmegaPathWithEnds F p q) :
      S.IsOmegaPathWithEnds F q p :=
    ⟨h.1.symm, h.2.1.symm, h.2.2.2, h.2.2.1⟩
  have hs : Ω.IsClockwiseSeq [u 1, v 0, v 1, u 2, b, u 3, v 2, v 3] :=
    hi.sublist ((List.Sublist.refl _).cons _)
  rcases hΩ with rfl | rfl
  · have hc : S.Ω.IsClockwiseSeq [b, u 3, v 2, v 3, u 1, v 0, v 1, u 2] :=
      (show S.Ω.IsClockwiseSeq ([u 1, v 0, v 1, u 2] ++ [b, u 3, v 2, v 3]) from hs).append_comm
    refine ⟨![b, u 3, v 2, u 1], ![v 0, v 3, u 2, v 1], ![W, P 3, P 2, P 1], hc, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hW
      · exact (hP 3).1
      · exact symm (hP 2).1
      · exact (hP 1).1
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hWd _ (by decide) |
          exact (hWd _ (by decide)).symm | exact hPd (by decide)
  · have hr : S.Ω.IsClockwiseSeq [v 3, v 2, u 3, b, u 2, v 1, v 0, u 1] :=
      (clockwiseSeq_reverse_iff (L := [v 3, v 2, u 3, b, u 2, v 1, v 0, u 1])).mp hs
    have hc : S.Ω.IsClockwiseSeq [u 2, v 1, v 0, u 1, v 3, v 2, u 3, b] :=
      (show S.Ω.IsClockwiseSeq ([v 3, v 2, u 3, b] ++ [u 2, v 1, v 0, u 1]) from hr).append_comm
    refine ⟨![u 2, v 1, v 0, v 3], ![v 2, u 1, b, u 3], ![P 2, P 1, W, P 3], hc, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact (hP 2).1
      · exact symm (hP 1).1
      · exact symm hW
      · exact symm (hP 3).1
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact hWd _ (by decide) |
          exact (hWd _ (by decide)).symm | exact hPd (by decide)

private theorem mixed_inner_gap_gridlet_paths {V E : Type} {S : Society V E}
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {Q : Graph V E} {a b : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds S.G Q a b)
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)))
    (h : (a ∈ V(P 0) ∧ b ∈ Ω.interval (u 2) (u 3)) ∨
      (b ∈ V(P 2) ∧ a ∈ Ω.interval (u 0) (u 1))) :
    ∃ (x y : Fin 4 → V) (F : Fin 4 → Graph V E),
      S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 1, x 3, y 0, y 3, y 2] ∧
      (∀ i, S.IsOmegaPathWithEnds (F i) (x i) (y i)) ∧
      (Pairwise fun i j => Disjoint V(F i) V(F j)) := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact inner_gap_gridlet_paths hΩ hcw hP hPd hQ ha hb hQi
  · let σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
    have hinj : Function.Injective σ := by decide
    have hrot : Ω.IsClockwiseSeq ([u 2, u 3, v 2, v 3] ++ [u 0, u 1, v 0, v 1]) :=
      (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1] ++ [u 2, u 3, v 2, v 3]) from hcw).append_comm
    have hQi' : Disjoint (V(Q) \ {b, a}) (⋃ i : Fin 4, V(P (σ i))) := by
      rw [pair_comm b a]
      exact hQi.mono_right (iUnion_subset fun i => subset_iUnion (fun k => V(P k)) (σ i))
    exact inner_gap_gridlet_paths (u := u ∘ σ) (v := v ∘ σ)
      (P := P ∘ σ) hΩ hrot (fun i => hP (σ i)) (fun _ _ hij => hPd (hinj.ne hij))
      hQ.symm hb ha hQi'

/-- In a sufficiently deep nest, either mixed placement where the free
connector end lies between the initial toes of the opposite cross pair
forces a six-clique minor. -/
theorem separated_doublecross_inner_gap_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      {Ω : CyclicPerm V} {u v : Fin 4 → V} {P : Fin 4 → Graph V (Sym2 V)}
      {Q : Graph V (Sym2 V)} {a b : V},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (Ω = S.Ω ∨ Ω = S.Ω.reverse) →
      Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] →
      (∀ i, IsBump S (P i) (u i) (v i)) →
      (Pairwise fun i j => Disjoint V(P i) V(P j)) →
      IsGraphPathWithEnds S.G Q a b →
      Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)) →
      ((a ∈ V(P 0) ∧ b ∈ Ω.interval (u 2) (u 3)) ∨
        (b ∈ V(P 2) ∧ a ∈ Ω.interval (u 0) (u 1))) →
      IsMinor (clique 6) G := by
  obtain ⟨L, hL, hminor⟩ := gridlet_minor_of_deep_nest
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s Ω u v P Q a b hs hSG hcomp hn hΩ hcw hP hPd hQ hQi h
  obtain ⟨x, y, F, hc, hF, hd⟩ := mixed_inner_gap_gridlet_paths hΩ hcw hP hPd hQ hQi h
  exact hminor x y F hs hSG hcomp hn (Or.inl hc) hF
    (fun i j hij w hw => (Set.disjoint_left.mp (hd hij) hw.1 hw.2).elim)

/-- A mixed connector whose free end is between the initial toes of the
opposite cross pair yields a six-clique minor in any deep nested society. -/
theorem separated_doublecross_inner_gap_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E)
      {Ω : CyclicPerm V} {u v : Fin 4 → V} {P : Fin 4 → Graph V E}
      {Q : Graph V E} {a b : V},
      IsNestedSociety S L → (Ω = S.Ω ∨ Ω = S.Ω.reverse) →
      Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] →
      (∀ i, IsBump S (P i) (u i) (v i)) →
      (Pairwise fun i j => Disjoint V(P i) V(P j)) →
      IsGraphPathWithEnds S.G Q a b →
      Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)) →
      ((a ∈ V(P 0) ∧ b ∈ Ω.interval (u 2) (u 3)) ∨
        (b ∈ V(P 2) ∧ a ∈ Ω.interval (u 0) (u 1))) →
      IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨L, hL, hm⟩ := crossed_paths_or_gridlet_minor_of_nested_society
  refine ⟨L, hL, ?_⟩
  intro V E S Ω u v P Q a b hnest hΩ hcw hP hPd hQ hQi h
  obtain ⟨x, y, F, hc, hF, hd⟩ := mixed_inner_gap_gridlet_paths hΩ hcw hP hPd hQ hQi h
  obtain ⟨U, N, htr, D, C, _, hC⟩ := hnest
  obtain ⟨T, hcomp, _⟩ := htr.exists_composition
  have hrural : N.IsRural := ⟨D.Γ, D.Δ, D.Δ₀, D.isClosedDisc_Δ, D.Δ₀_subset_Δ, D.U_subset,
    D.mem_bd_Δ_iff, D.mem_bd_Δ₀_iff, D.agrees_Δ, D.agrees_Δ₀⟩
  have hcross : S.Ω.Crosses (x 0) (y 0) (x 2) (y 2) :=
    Or.inl (hc.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hF₀ : ¬ F 0 ≤ N.G := by
    intro hle
    exact (isSeparatingOmegaPath_of_isRural hcomp hrural hle ⟨_, _, hF 0⟩).2
      ⟨F 2, hd (by decide : (2 : Fin 4) ≠ 0), _, _, _, _, hF 2, hF 0, hcross.symm⟩
  obtain ⟨_, w, hw, _, _, _⟩ := exists_subpath_to_left_of_not_le_right hcomp (hF 0).1
    (hF 0).2.1 hF₀ (hcomp.2.1.symm ▸ (hF 0).2.2.1)
  let M := [x 0, x 1, x 2, y 1, x 3, y 0, y 3, y 2]
  let Y : Set V := {z | z ∈ M}
  have hY : Y ⊆ S.Ω.bar := fun z hz => hc.2.1 z hz
  let S' := S.restrictOmega Y hY
  have hbar : S'.Ω.bar = Y := S.Ω.restrict_bar hY
  have hx (i : Fin 4) : x i ∈ Y := by
    change x i ∈ M
    fin_cases i <;> simp [M]
  have hy (i : Fin 4) : y i ∈ Y := by
    change y i ∈ M
    fin_cases i <;> simp [M]
  have mark {z : V} (hz : z ∈ Y) : z ∈ range x ∪ range y := by
    change z ∈ M at hz
    simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (mem_range_self _) | exact Or.inr (mem_range_self _)
  have hB (i : Fin 4) : IsBump S' (F i) (x i) (y i) := by
    refine ⟨⟨(hF i).1, (hF i).2.1, hbar.symm ▸ hx i, hbar.symm ▸ hy i⟩, ?_⟩
    rintro z ⟨hz, hzY⟩
    rcases mark (hbar ▸ hzY) with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · by_cases hji : j = i
      · exact Or.inl (congrArg x hji)
      · exact (Set.disjoint_left.mp (hd (Ne.symm hji)) hz (hF j).1.left_mem).elim
    · by_cases hji : j = i
      · exact Or.inr (congrArg y hji)
      · exact (Set.disjoint_left.mp (hd (Ne.symm hji)) hz (hF j).1.right_mem).elim
  have hcw' : S'.Ω.IsClockwiseSeq M :=
    (S.Ω.isRestriction_restrict hY).isClockwiseSeq_iff.mpr ⟨hbar.symm ▸ Subset.rfl, hc⟩
  have hg : HasGridlet S' :=
    ⟨x, y, F, Or.inl hcw', hB, fun i j hij w hw => (Set.disjoint_left.mp (hd hij) hw.1 hw.2).elim⟩
  obtain ⟨N', hcomp', _, D', C', hC'⟩ := nested_restrictOmega hcomp ⟨D, C, hC⟩ hY
  have hw' : w ∈ N'.Ω₀.bar := (hcomp.2.2.1.trans hcomp'.2.2.1.symm) ▸ hw
  have hdisc' : GraphMinor.Surface.IsClosedDisc D'.Δ₀ := by
    rcases D'.agrees_Δ₀ with ⟨_, hempty⟩ | ⟨hdisc, _⟩
    · exact (notMem_empty _ (hempty ▸ hw')).elim
    · exact hdisc
  have htr' : IsPlanarTruncation S' T N' :=
    ⟨hcomp'.1.1.1, hcomp'.1.1.2.1, IsGraphSeparation.subgraphUnion_eq hcomp'.1.1,
      hcomp'.2.1, hcomp'.2.2.1,
      hcomp'.2.2.2.symm, ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ, D'.U_subset,
        D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩⟩
  exact hm S' ⟨T, N', htr', D', C', hdisc', hC'⟩ (Or.inr hg)

/-- When the free connector end is just before the opposite cross, the
remaining two crossed bumps prevent any pair of joined toes from being
connected wholly within the rural annulus. -/
theorem separated_doublecross_mixed_toes_leave_annulus {V E : Type}
    {S T : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    (hrural : N.IsRural) {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {b : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i)) (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hb : b ∈ Ω.interval (v 1) (u 2))
    {A : Graph V E} (i j : Fin 3) (hij : i ≠ j)
    (hA : S.IsOmegaPathWithEnds A (![u 0, v 0, b] i) (![u 0, v 0, b] j))
    (hA₁ : Disjoint V(A) V(P 1)) (hA₃ : Disjoint V(A) V(P 3)) : ¬ A ≤ N.G := by
  let toe : Fin 3 → V := ![u 0, v 0, b]
  let near : Fin 3 → V := ![u 1, v 1, v 3]
  let far : Fin 3 → V := ![v 1, u 1, u 3]
  let side : Fin 3 → Fin 4 := ![1, 1, 3]
  have move {a b c d : V} (h : Ω.Crosses a b c d) : S.Ω.Crosses a b c d := by
    rcases hΩ with rfl | rfl
    · exact h
    · exact crosses_reverse_iff.mp h
  have first {p q : Fin 4} (h : p ≠ q) (hc : Ω.Crosses (u p) (v p) (u q) (v q)) :
      ¬ P p ≤ N.G := by
    intro hp
    exact (isSeparatingOmegaPath_of_isRural hcomp hrural hp ⟨_, _, (hP p).1⟩).2
      ⟨P q, hd h.symm, _, _, _, _, (hP q).1, (hP p).1, (move hc).symm⟩
  have hn₁ : ¬ P 1 ≤ N.G := first (q := 0) (by decide) ((show Ω.Crosses (u 0) (v 0) (u 1) (v 1) from
    Or.inl (hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).symm)
  have hn₃ : ¬ P 3 ≤ N.G := first (q := 2) (by decide) ((show Ω.Crosses (u 2) (v 2) (u 3) (v 3) from
    Or.inl (hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).symm)
  have hblock (k : Fin 3) : S.IsOmegaPathWithEnds (P (side k)) (near k) (far k) := by
    fin_cases k
    · exact (hP 1).1
    · exact ⟨(hP 1).1.1.symm, (hP 1).1.2.1.symm, (hP 1).1.2.2.2, (hP 1).1.2.2.1⟩
    · exact ⟨(hP 3).1.1.symm, (hP 3).1.2.1.symm, (hP 3).1.2.2.2, (hP 3).1.2.2.1⟩
  have hout (k : Fin 3) : ¬ P (side k) ≤ N.G := by
    fin_cases k <;> first | exact hn₁ | exact hn₃
  have hdA (k : Fin 3) : Disjoint V(A) V(P (side k)) := by
    fin_cases k <;> first | exact hA₁ | exact hA₃
  have hseq : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, b, u 2, u 3, v 2, v 3] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0]) (R := [u 3, v 2, v 3]) hcw hb
  have horder {p q : Fin 3} (h : p < q) : Ω.Crosses (toe p) (toe q) (near p) (near q) := by
    refine Or.inl ?_
    fin_cases p <;> fin_cases q
    all_goals first
      | exact (not_lt_of_ge (by decide) h).elim
      | exact hseq.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hcr : Ω.Crosses (toe i) (toe j) (near i) (near j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact horder h
    · exact (horder h).swap_left.swap_right
  intro hle
  exact not_both_not_le_right_of_crosses_in_rural hcomp hrural hle hA
    (hblock i).1 (hblock i).2.1 (hblock i).2.2.1 (hblock j).1 (hblock j).2.1 (hblock j).2.2.1
    (hdA i) (hdA j) (move hcr) (hout i) (hout j)

/-- The mixed joined-toes exclusion after rotating the two crossed pairs. -/
theorem separated_doublecross_mixed_toes_leave_annulus_rotated {V E : Type}
    {S T : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    (hrural : N.IsRural) {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {a : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i)) (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (ha : a ∈ Ω.interval (v 3) (u 0))
    {A : Graph V E} (i j : Fin 3) (hij : i ≠ j)
    (hA : S.IsOmegaPathWithEnds A (![u 2, v 2, a] i) (![u 2, v 2, a] j))
    (hA₁ : Disjoint V(A) V(P 1)) (hA₃ : Disjoint V(A) V(P 3)) : ¬ A ≤ N.G := by
  let σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hinj : Function.Injective σ := by decide
  have hrot : Ω.IsClockwiseSeq ([u 2, u 3, v 2, v 3] ++ [u 0, u 1, v 0, v 1]) :=
    (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1] ++ [u 2, u 3, v 2, v 3]) from hcw).append_comm
  exact separated_doublecross_mixed_toes_leave_annulus hcomp hrural hΩ
    (u := u ∘ σ) (v := v ∘ σ) (P := P ∘ σ) hrot (fun k => hP (σ k))
    (fun _ _ h => hd (hinj.ne h)) ha i j hij hA hA₃ hA₁

/-- If the junction in a mixed separated doublecross is in the annulus
off the inner cuff and the free end precedes the opposite cross, two
arms of the junction give a return to the inner cuff. -/
theorem separated_doublecross_mixed_bump_has_special_return {V E : Type}
    {S T : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    (hrural : N.IsRural) {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i)) (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (hQa : V(P 0) ∩ V(Q) = {a}) (hQ₁ : Disjoint V(Q) V(P 1)) (hQ₃ : Disjoint V(Q) V(P 3))
    (hb : b ∈ Ω.interval (v 1) (u 2)) (ha : a ∈ V(N.G) \ N.Ω₀.bar) :
    ∃ (R : Graph V E) (x y : V), x ∈ N.Ω₀.bar ∧ y ∈ N.Ω₀.bar ∧ x ≠ y ∧
      IsGraphPathWithEnds N.G R x y ∧ Disjoint (V(R) \ {x, y}) N.Ω₀.bar ∧
      a ∈ V(R) \ {x, y} ∧ R ≤ subgraphUnion S.G (P 0) Q := by
  classical
  have haP : a ∈ V(P 0) := (show a ∈ V(P 0) ∩ V(Q) from hQa.symm ▸ mem_singleton a).1
  obtain ⟨c, hc, L, M, hLP, hMP, hL, hM, _, hi, _, _⟩ :=
    (hP 0).1.1.exists_first_split_at_mem (Y := {a}) ⟨a, haP, rfl⟩
  obtain rfl := mem_singleton_iff.mp hc.2
  let F : Fin 3 → Graph V E := ![L, M, Q]
  let toe : Fin 3 → V := ![u 0, v 0, b]
  have hpath (i : Fin 3) : IsGraphPathWithEnds S.G (F i) c (toe i) := by
    fin_cases i
    · exact hL.symm.mono (hP 0).1.1.le
    · exact hM.mono (hP 0).1.1.le
    · exact hQ
  have hLQ : V(L) ∩ V(Q) = {c} := subset_antisymm
    ((inter_subset_inter_left _ hLP.vertexSet_mono).trans hQa.subset)
    (singleton_subset_iff.mpr ⟨hL.right_mem, hQ.left_mem⟩)
  have hMQ : V(M) ∩ V(Q) = {c} := subset_antisymm
    ((inter_subset_inter_left _ hMP.vertexSet_mono).trans hQa.subset)
    (singleton_subset_iff.mpr ⟨hM.left_mem, hQ.left_mem⟩)
  have meet (i j : Fin 3) (hij : i ≠ j) : V(F i) ∩ V(F j) = {c} := by
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hi | exact hLQ | exact hMQ |
        exact (inter_comm _ _).trans hi | exact (inter_comm _ _).trans hLQ |
        exact (inter_comm _ _).trans hMQ
  have hseq : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, b, u 2, u 3, v 2, v 3] :=
    insert_in_clockwise_gap (L := [u 0, u 1, v 0]) (R := [u 3, v 2, v 3]) hcw hb
  have htoe : Ω.IsClockwiseSeq [u 0, v 0, b] := hseq.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hinj : Function.Injective toe :=
    List.nodup_ofFn.mp (show ([u 0, v 0, b] : List V).Nodup from htoe.1)
  have hbar (i : Fin 3) : toe i ∈ S.Ω.bar := by
    rcases hΩ with rfl | rfl <;>
      exact htoe.2.1 (toe i) (by fin_cases i <;> simp [toe])
  have hdisj₁ (i : Fin 3) : Disjoint V(F i) V(P 1) := by
    fin_cases i
    · exact (hd (show (0 : Fin 4) ≠ 1 by decide)).mono_left hLP.vertexSet_mono
    · exact (hd (show (0 : Fin 4) ≠ 1 by decide)).mono_left hMP.vertexSet_mono
    · exact hQ₁
  have hdisj₃ (i : Fin 3) : Disjoint V(F i) V(P 3) := by
    fin_cases i
    · exact (hd (show (0 : Fin 4) ≠ 3 by decide)).mono_left hLP.vertexSet_mono
    · exact (hd (show (0 : Fin 4) ≠ 3 by decide)).mono_left hMP.vertexSet_mono
    · exact hQ₃
  have hout (i j : Fin 3) (hn : i ≠ j) (hi : F i ≤ N.G) (hj : F j ≤ N.G) : False := by
    let W := subgraphUnion S.G (F i) (F j)
    have hW : S.IsOmegaPathWithEnds W (toe i) (toe j) :=
      ⟨(hpath i).symm.subgraphUnion (hpath j) (meet i j hn), hinj.ne hn, hbar i, hbar j⟩
    have hW₁ : Disjoint V(W) V(P 1) := by
      change Disjoint V(subgraphUnion S.G (F i) (F j)) V(P 1)
      rw [vertexSet_subgraphUnion]
      exact disjoint_union_left.mpr ⟨hdisj₁ i, hdisj₁ j⟩
    have hW₃ : Disjoint V(W) V(P 3) := by
      change Disjoint V(subgraphUnion S.G (F i) (F j)) V(P 3)
      rw [vertexSet_subgraphUnion]
      exact disjoint_union_left.mpr ⟨hdisj₃ i, hdisj₃ j⟩
    exact separated_doublecross_mixed_toes_leave_annulus hcomp hrural hΩ hcw hP hd hb
      i j hn hW hW₁ hW₃ ((subgraphUnion_le_iff (hpath i).le (hpath j).le hcomp.1.1.2.1).mpr ⟨hi, hj⟩)
  let First (i : Fin 3) := ∃ (x : V) (A : Graph V E), x ∈ N.Ω₀.bar ∧ A ≤ F i ∧
    IsGraphPathWithEnds N.G A c x ∧ Disjoint (V(A) \ {x}) N.Ω₀.bar
  have first (i : Fin 3) : (F i ≤ N.G ∧ Disjoint V(F i) N.Ω₀.bar) ∨ First i := by
    rcases path_first_inner_or_le hcomp (hpath i) ha with h | ⟨x, A, hx, hA, hAp, hAi, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, A, hx, hA, hAp, hAi⟩
  obtain ⟨i, j, hij, ⟨x, A, hx, hA, hAp, hAi⟩, ⟨y, B, hy, hB, hBp, hBi⟩⟩ :
      ∃ i j : Fin 3, i ≠ j ∧ First i ∧ First j := by
    rcases first 0 with h0 | h0 <;> rcases first 1 with h1 | h1
    · exact (hout 0 1 (by decide) h0.1 h1.1).elim
    · rcases first 2 with h2 | h2
      · exact (hout 0 2 (by decide) h0.1 h2.1).elim
      · exact ⟨1, 2, by decide, h1, h2⟩
    · rcases first 2 with h2 | h2
      · exact (hout 1 2 (by decide) h1.1 h2.1).elim
      · exact ⟨0, 2, by decide, h0, h2⟩
    · exact ⟨0, 1, by decide, h0, h1⟩
  have hAB : V(A) ∩ V(B) = {c} := subset_antisymm
    ((inter_subset_inter hA.vertexSet_mono hB.vertexSet_mono).trans (meet i j hij).subset)
    (singleton_subset_iff.mpr ⟨hAp.left_mem, hBp.left_mem⟩)
  obtain ⟨hne, hR, hcr, hRi⟩ := inner_return_of_two_arms hAp hBp hAB ha.2 hx hy hAi hBi
  have hsub (i : Fin 3) : F i ≤ subgraphUnion S.G (P 0) Q := by
    fin_cases i
    · exact hLP.trans (le_subgraphUnion_left (hP 0).1.1.le hQ.le)
    · exact hMP.trans (le_subgraphUnion_left (hP 0).1.1.le hQ.le)
    · exact le_subgraphUnion_right (hP 0).1.1.le hQ.le
  refine ⟨_, x, y, hx, hy, hne, hR, hRi, hcr, ?_⟩
  have hAS := hA.trans (hsub i)
  have hBS := hB.trans (hsub j)
  refine ⟨union_subset hAS.vertexSet_mono hBS.vertexSet_mono, ?_⟩
  intro e z t h
  rw [subgraphUnion_isLink hAp.le hBp.le] at h
  exact h.elim (fun h => h.mono hAS) (fun h => h.mono hBS)

end Paper2.ExtLinkages
