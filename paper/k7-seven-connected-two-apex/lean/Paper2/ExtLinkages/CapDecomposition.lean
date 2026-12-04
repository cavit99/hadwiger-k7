module

public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10c
import GraphMinor.GM09.Section11b

/-! Split a crossed boundary path into two radial legs and the path left
between their feet. The middle path may include returns into the annulus. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09

/-- A path starting in the annulus off the inner boundary either avoids
that boundary and stays in the annulus, or has a first-contact prefix there. -/
theorem path_first_inner_or_le {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) {P : Graph V E} {a b : V}
    (hP : IsGraphPathWithEnds S.G P a b) (ha : a ∈ V(N.G) \ N.Ω₀.bar) :
    (P ≤ N.G ∧ Disjoint V(P) N.Ω₀.bar) ∨
      ∃ (x : V) (R : Graph V E), x ∈ N.Ω₀.bar ∧ R ≤ P ∧
        IsGraphPathWithEnds N.G R a x ∧ Disjoint (V(R) \ {x}) N.Ω₀.bar ∧
        b ∉ V(R) \ {x} := by
  have hV₀ : N.Ω₀.bar = V(T.G) ∩ V(N.G) := hcomp.2.2.1 ▸ hcomp.2.2.2
  have haT : a ∉ V(T.G) := fun h => ha.2 (hV₀.symm ▸ ⟨h, ha.1⟩)
  have inAnnulus {R : Graph V E} {x : V} (hR : IsGraphPathWithEnds S.G R a x)
      (hd : Disjoint (V(R) \ {x}) N.Ω₀.bar) : R ≤ N.G := by
    apply (le_or_le_of_isGraphPathWithEnds hcomp.1.1 hR ?_).resolve_left
      (fun h => haT (h.vertexSet_mono hR.left_mem))
    rw [← hV₀]
    exact hd.mono_left (sdiff_subset_sdiff_right
      (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_singleton _))))
  classical
  by_cases hit : (V(P) ∩ N.Ω₀.bar).Nonempty
  · obtain ⟨x, hx, R, _, hRP, _, hR, htail, _, hi, _, hd⟩ := hP.exists_first_split_at_mem hit
    have hR' := hR.mono hP.le
    exact Or.inr ⟨x, R, hx.2, hRP, hR'.of_le (inAnnulus hR' hd), hd,
      fun h => h.2 (hi ▸ ⟨h.1, htail.right_mem⟩)⟩
  · have hd : Disjoint V(P) N.Ω₀.bar := by
      exact disjoint_left.mpr fun _ hv hi => hit ⟨_, hv, hi⟩
    exact Or.inl ⟨inAnnulus hP (hd.mono_left sdiff_subset), hd⟩

/-- Two arms that meet only at their common start give an inner-boundary
return when both arms reach that boundary from within the annulus. -/
theorem inner_return_of_two_arms {V E : Type} {N : Neighborhood V E}
    {A B : Graph V E} {a x y : V} (hA : IsGraphPathWithEnds N.G A a x)
    (hB : IsGraphPathWithEnds N.G B a y) (hAB : V(A) ∩ V(B) = {a})
    (ha : a ∉ N.Ω₀.bar) (hx : x ∈ N.Ω₀.bar) (hy : y ∈ N.Ω₀.bar)
    (hAi : Disjoint (V(A) \ {x}) N.Ω₀.bar)
    (hBi : Disjoint (V(B) \ {y}) N.Ω₀.bar) :
    let R := subgraphUnion N.G A B
    x ≠ y ∧ IsGraphPathWithEnds N.G R x y ∧ a ∈ V(R) \ {x, y} ∧
      Disjoint (V(R) \ {x, y}) N.Ω₀.bar := by
  have hax : a ≠ x := fun h => ha (h ▸ hx)
  have hay : a ≠ y := fun h => ha (h ▸ hy)
  refine ⟨?_, hA.symm.subgraphUnion hB hAB, ?_, ?_⟩
  · rintro rfl
    exact hax (mem_singleton_iff.mp (hAB ▸ ⟨hA.right_mem, hB.right_mem⟩)).symm
  · rw [vertexSet_subgraphUnion]
    exact ⟨Or.inl hA.left_mem, fun h => h.elim hax hay⟩
  · rw [vertexSet_subgraphUnion]
    refine disjoint_left.mpr fun z hz hi => ?_
    rcases hz.1 with hzA | hzB
    · exact disjoint_left.mp hAi ⟨hzA, fun h => hz.2 (Or.inl h)⟩ hi
    · exact disjoint_left.mp hBi ⟨hzB, fun h => hz.2 (Or.inr h)⟩ hi

/-- For two branching points joined by a path, an exterior branching
point gives a return through one branching point only, provided that
the two corresponding pairs of arms and every path between the pairs
leave the annulus. The other branching point may be a return endpoint. -/
theorem special_return_of_joined_arms {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    {A B : Fin 2 → Graph V E} {Q : Graph V E} {a b : V} {u v : Fin 2 → V}
    (hA : ∀ i, IsGraphPathWithEnds S.G (A i) a (u i))
    (hB : ∀ i, IsGraphPathWithEnds S.G (B i) b (v i))
    (hQ : IsGraphPathWithEnds S.G Q a b)
    (hAA : V(A 0) ∩ V(A 1) = {a}) (hBB : V(B 0) ∩ V(B 1) = {b})
    (hAQ : ∀ i, V(A i) ∩ V(Q) = {a}) (hAB : ∀ i j, Disjoint V(A i) V(B j))
    (houtA : ¬ subgraphUnion S.G (A 0) (A 1) ≤ N.G)
    (houtB : ¬ subgraphUnion S.G (B 0) (B 1) ≤ N.G)
    (hout : ∀ i j, ¬ subgraphUnion S.G (A i) (subgraphUnion S.G Q (B j)) ≤ N.G)
    (ha : a ∈ V(N.G) \ N.Ω₀.bar) :
    ∃ (R : Graph V E) (x y : V), x ∈ N.Ω₀.bar ∧ y ∈ N.Ω₀.bar ∧ x ≠ y ∧
      IsGraphPathWithEnds N.G R x y ∧ Disjoint (V(R) \ {x, y}) N.Ω₀.bar ∧
      ((a ∈ V(R) \ {x, y} ∧ b ∉ V(R) \ {x, y}) ∨
        (b ∈ V(R) \ {x, y} ∧ a ∉ V(R) \ {x, y})) ∧
      R ≤ subgraphUnion S.G (subgraphUnion S.G (A 0) (A 1))
        (subgraphUnion S.G Q (subgraphUnion S.G (B 0) (B 1))) := by
  classical
  let F := subgraphUnion S.G (subgraphUnion S.G (A 0) (A 1))
    (subgraphUnion S.G Q (subgraphUnion S.G (B 0) (B 1)))
  have hA' := subgraphUnion_le (hA 0).le (hA 1).le
  have hB' := subgraphUnion_le (hB 0).le (hB 1).le
  have hQB := subgraphUnion_le hQ.le hB'
  have hFS : F ≤ S.G := subgraphUnion_le hA' hQB
  have hAF (i : Fin 2) : A i ≤ F := by
    apply le_trans ?_ (le_subgraphUnion_left hA' hQB)
    fin_cases i
    · exact le_subgraphUnion_left (hA 0).le (hA 1).le
    · exact le_subgraphUnion_right (hA 0).le (hA 1).le
  have hBF (i : Fin 2) : B i ≤ F := by
    apply le_trans ?_ ((le_subgraphUnion_right hQ.le hB').trans
      (le_subgraphUnion_right hA' hQB))
    fin_cases i
    · exact le_subgraphUnion_left (hB 0).le (hB 1).le
    · exact le_subgraphUnion_right (hB 0).le (hB 1).le
  have hQF := (le_subgraphUnion_left hQ.le hB').trans (le_subgraphUnion_right hA' hQB)
  have subA {i : Fin 2} : b ∉ V(A i) :=
    fun h => disjoint_left.mp (hAB i 0) h (hB 0).left_mem
  have subB {i : Fin 2} : a ∉ V(B i) :=
    fun h => disjoint_left.mp (hAB 0 i) (hA 0).left_mem h
  let First (P : Graph V E) (z w : V) :=
    ∃ (x : V) (L : Graph V E), x ∈ N.Ω₀.bar ∧ L ≤ P ∧
      IsGraphPathWithEnds N.G L z x ∧ Disjoint (V(L) \ {x}) N.Ω₀.bar ∧
      w ∉ V(L) \ {x}
  have arms {C : Fin 2 → Graph V E} {z : V} {f : Fin 2 → V}
      (hC : ∀ i, IsGraphPathWithEnds S.G (C i) z (f i))
      (hiz : z ∈ V(N.G) \ N.Ω₀.bar) (hCout : ¬ subgraphUnion S.G (C 0) (C 1) ≤ N.G) :
      (First (C 0) z (f 0) ∧ First (C 1) z (f 1)) ∨
        ∃ i : Fin 2, (C i ≤ N.G ∧ Disjoint V(C i) N.Ω₀.bar) ∧
          First (C (1 - i)) z (f (1 - i)) := by
    rcases path_first_inner_or_le hcomp (hC 0) hiz with h0 | h0 <;>
      rcases path_first_inner_or_le hcomp (hC 1) hiz with h1 | h1
    · exact (hCout ((subgraphUnion_le_iff (hC 0).le (hC 1).le hcomp.1.1.2.1).mpr
        ⟨h0.1, h1.1⟩)).elim
    · exact Or.inr ⟨0, h0, h1⟩
    · exact Or.inr ⟨1, h1, h0⟩
    · exact Or.inl ⟨h0, h1⟩
  have avoid {C : Graph V E} {z p w : V} (h : First C z p) (hw : w ∉ V(C)) :
      First C z w := by
    obtain ⟨x, L, hx, hL, hLp, hLi, _⟩ := h
    exact ⟨x, L, hx, hL, hLp, hLi, fun h => hw (hL.vertexSet_mono h.1)⟩
  suffices join : ∀ {C D : Graph V E} {z w : V},
      First C z w → First D z w → V(C) ∩ V(D) = {z} → z ∉ N.Ω₀.bar → C ≤ F → D ≤ F →
      ∃ (R : Graph V E) (x y : V), x ∈ N.Ω₀.bar ∧ y ∈ N.Ω₀.bar ∧ x ≠ y ∧
        IsGraphPathWithEnds N.G R x y ∧ Disjoint (V(R) \ {x, y}) N.Ω₀.bar ∧
        z ∈ V(R) \ {x, y} ∧ w ∉ V(R) \ {x, y} ∧ R ≤ F by
    rcases arms hA ha houtA with ⟨h0, h1⟩ | ⟨i, hi, h'i⟩
    · obtain ⟨R, x, y, hx, hy, hn, hR, hRi, hz, hw, hRF⟩ :=
        join (avoid h0 subA) (avoid h1 subA) hAA ha.2 (hAF 0) (hAF 1)
      exact ⟨R, x, y, hx, hy, hn, hR, hRi, Or.inl ⟨hz, hw⟩, hRF⟩
    rcases path_first_inner_or_le hcomp hQ ha with hq | hq
    · have hb : b ∈ V(N.G) \ N.Ω₀.bar :=
        ⟨hq.1.vertexSet_mono hQ.right_mem, fun h => disjoint_left.mp hq.2 hQ.right_mem h⟩
      rcases arms hB hb houtB with ⟨h0, h1⟩ | ⟨j, hj, _⟩
      · obtain ⟨R, x, y, hx, hy, hn, hR, hRi, hz, hw, hRF⟩ :=
          join (avoid h0 subB) (avoid h1 subB) hBB hb.2 (hBF 0) (hBF 1)
        exact ⟨R, x, y, hx, hy, hn, hR, hRi, Or.inr ⟨hz, hw⟩, hRF⟩
      · apply (hout i j ?_).elim
        exact (subgraphUnion_le_iff (hA i).le (subgraphUnion_le hQ.le (hB j).le)
          hcomp.1.1.2.1).mpr ⟨hi.1, (subgraphUnion_le_iff hQ.le (hB j).le
            hcomp.1.1.2.1).mpr ⟨hq.1, hj.1⟩⟩
    · obtain ⟨R, x, y, hx, hy, hn, hR, hRi, hz, hw, hRF⟩ :=
        join (avoid h'i subA) hq (hAQ _) ha.2 (hAF _) hQF
      exact ⟨R, x, y, hx, hy, hn, hR, hRi, Or.inl ⟨hz, hw⟩, hRF⟩
  intro C D z w hC hD hi hz hCF hDF
  obtain ⟨x, L, hx, hL, hLp, hLi, hwL⟩ := hC
  obtain ⟨y, M, hy, hM, hMp, hMi, hwM⟩ := hD
  have hLM : V(L) ∩ V(M) = {z} := subset_antisymm
    ((inter_subset_inter hL.vertexSet_mono hM.vertexSet_mono).trans hi.subset)
    (singleton_subset_iff.mpr ⟨hLp.left_mem, hMp.left_mem⟩)
  obtain ⟨hne, hR, hzr, hRi⟩ := inner_return_of_two_arms hLp hMp hLM hz hx hy hLi hMi
  refine ⟨subgraphUnion N.G L M, x, y, hx, hy, hne, hR, hRi, hzr, ?_, ?_⟩
  · intro hw
    rcases hw.1 with hw | hw
    · exact hwL ⟨hw, fun h => ‹w ∈ V(subgraphUnion N.G L M) \ {x, y}›.2 (Or.inl h)⟩
    · exact hwM ⟨hw, fun h => ‹w ∈ V(subgraphUnion N.G L M) \ {x, y}›.2 (Or.inr h)⟩
  · refine (Compatible.of_le_le (hR.le.trans hcomp.1.1.2.1) hFS).le_iff.mpr ⟨?_, ?_⟩
    · rw [vertexSet_subgraphUnion]
      exact union_subset (hL.trans hCF).vertexSet_mono (hM.trans hDF).vertexSet_mono
    · rw [edgeSet_subgraphUnion hLp.le hMp.le]
      exact union_subset (hL.trans hCF).edgeSet_mono (hM.trans hDF).edgeSet_mono

/-- A clean boundary path that leaves the annulus has separate first
and last contacts with the inner boundary. -/
theorem path_radial_decomposition_of_not_le {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N)
    (hd : Disjoint N.Ω.bar N.Ω₀.bar) {P : Graph V E} {a b : V}
    (hP : S.IsOmegaPathWithEnds P a b) (hclean : V(P) ∩ S.Ω.bar = {a, b})
    (hPout : ¬ P ≤ N.G) :
    ∃ (L M R : Graph V E) (x y : V), x ≠ y ∧
      IsFromToPathWithEnds N.G L N.Ω.bar N.Ω₀.bar a x ∧
      IsFromToPathWithEnds N.G R N.Ω.bar N.Ω₀.bar b y ∧
      IsGraphPathWithEnds S.G M x y ∧
      L ≤ P ∧ M ≤ P ∧ R ≤ P ∧
      Disjoint V(L) V(R) ∧ V(L) ∩ V(M) = {x} ∧ V(R) ∩ V(M) = {y} ∧
      subgraphUnion S.G L (subgraphUnion S.G M R) = P := by
  classical
  have hSep := hcomp.1.1
  have hV₀ : N.Ω₀.bar = V(S₀.G) ∩ V(N.G) := hcomp.2.2.1 ▸ hcomp.2.2.2
  have ha : a ∈ N.Ω.bar := hcomp.2.1 ▸ hP.2.2.1
  have hb : b ∈ N.Ω.bar := hcomp.2.1 ▸ hP.2.2.2
  have hcore {v : V} (hv : v ∈ N.Ω.bar) : v ∉ V(S₀.G) := fun h =>
    disjoint_left.mp hd hv (hV₀.symm ▸ ⟨h, N.bar_subset hv⟩)
  have hleg {U : Graph V E} {u v : V} (hU : IsGraphPathWithEnds S.G U u v)
      (hu : u ∈ N.Ω.bar) (hUd : Disjoint (V(U) \ {v}) N.Ω₀.bar) :
      U ≤ N.G := by
    have hsepU : Disjoint (V(U) \ {u, v}) (V(S₀.G) ∩ V(N.G)) := by
      rw [← hV₀]
      exact hUd.mono_left (sdiff_subset_sdiff_right
        (singleton_subset_iff.mpr (mem_insert_of_mem _ (mem_singleton _))))
    exact (le_or_le_of_isGraphPathWithEnds hSep hU hsepU).resolve_left
      (fun h => hcore hu (h.vertexSet_mono hU.left_mem))
  have hhit : (V(P) ∩ N.Ω₀.bar).Nonempty := by
    by_contra hn
    exact hPout (hleg hP.1 ha (disjoint_left.mpr fun z hz hz₀ => hn ⟨z, hz.1, hz₀⟩))
  obtain ⟨x, hx, L, A, hLP, hAP, hL, hA, hLA, hLAi, _, hLd⟩ :=
    hP.1.exists_first_split_at_mem hhit
  have hL' := hL.mono hP.1.le
  have hLN := hleg hL' ha hLd
  obtain ⟨y, hy, R, M, hRA, hMA, hR, hM, hRM, hRMi, _, hRd⟩ :=
    hA.symm.exists_first_split_at_mem ⟨x, hA.left_mem, hx.2⟩
  have hR' := hR.mono (hAP.trans hP.1.le)
  have hRN := hleg hR' hb hRd
  have hxy : x ≠ y := by
    rintro rfl
    have hMR := hM.eq_of_same_ends
    have hAR : A ≤ R := by
      apply (Compatible.of_le_le hA.le (hRA.trans hAP)).le_iff.mpr
      refine ⟨?_, ?_⟩
      · rw [← hRM, vertexSet_subgraphUnion, hMR.1]
        exact union_subset subset_rfl (singleton_subset_iff.mpr hR.right_mem)
      · rw [← hRM, edgeSet_subgraphUnion hRA hMA, hMR.2, union_empty]
    apply hPout
    apply (Compatible.of_le_le hP.1.le hSep.2.1).le_iff.mpr
    have hAN := hAR.trans hRN
    refine ⟨?_, ?_⟩
    · rw [← hLA, vertexSet_subgraphUnion]
      exact union_subset hLN.vertexSet_mono hAN.vertexSet_mono
    · rw [← hLA, edgeSet_subgraphUnion hLP hAP]
      exact union_subset hLN.edgeSet_mono hAN.edgeSet_mono
  have hxR : x ∉ V(R) := fun h => by
    have hm : x ∈ ({y} : Set V) := hRMi ▸ ⟨h, hM.right_mem⟩
    exact hxy (mem_singleton_iff.mp hm)
  have hLR : Disjoint V(L) V(R) := by
    refine disjoint_left.mpr fun z hzL hzR => ?_
    have hm : z ∈ ({x} : Set V) := hLAi ▸ ⟨hzL, hRA.vertexSet_mono hzR⟩
    exact hxR (mem_singleton_iff.mp hm ▸ hzR)
  have hLM : V(L) ∩ V(M) = {x} := subset_antisymm
    ((inter_subset_inter_right _ hMA.vertexSet_mono).trans hLAi.subset)
    (singleton_subset_iff.mpr ⟨hL.right_mem, hM.right_mem⟩)
  have ho : V(P) ∩ N.Ω.bar = {a, b} := hcomp.2.1 ▸ hclean
  have hbL : b ∉ V(L) := fun h => by
    have hm : b ∈ ({x} : Set V) := hLAi ▸ ⟨h, hA.right_mem⟩
    exact disjoint_left.mp hd hb ((mem_singleton_iff.mp hm).symm ▸ hx.2)
  have haR : a ∉ V(R) := fun h => disjoint_left.mp hLR hL.left_mem h
  have hBound {U : Graph V E} {u v : V} (hU : IsGraphPathWithEnds N.G U u v)
      (hu : u ∈ N.Ω.bar) (hv : v ∈ N.Ω₀.bar)
      (hout : V(U) ∩ N.Ω.bar ⊆ {u})
      (hin : Disjoint (V(U) \ {v}) N.Ω₀.bar) :
      IsFromToPathWithEnds N.G U N.Ω.bar N.Ω₀.bar u v := by
    refine ⟨hU, subset_antisymm hout (singleton_subset_iff.mpr ⟨hU.left_mem, hu⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.right_mem, hv⟩)⟩
    rintro z ⟨hz, hz₀⟩
    by_contra hn
    exact disjoint_left.mp hin ⟨hz, hn⟩ hz₀
  have hLo : V(L) ∩ N.Ω.bar ⊆ {a} := by
    rintro z ⟨hz, hzΩ⟩
    have h : z ∈ ({a, b} : Set V) := ho ▸ ⟨hLP.vertexSet_mono hz, hzΩ⟩
    rcases h with rfl | rfl
    · rfl
    · exact (hbL hz).elim
  have hRo : V(R) ∩ N.Ω.bar ⊆ {b} := by
    rintro z ⟨hz, hzΩ⟩
    have h : z ∈ ({a, b} : Set V) := ho ▸ ⟨(hRA.trans hAP).vertexSet_mono hz, hzΩ⟩
    rcases h with rfl | rfl
    · exact (haR hz).elim
    · rfl
  have hM' := hM.mono (hAP.trans hP.1.le)
  refine ⟨L, M, R, x, y, hxy, hBound (hL'.of_le hLN) ha hx.2 hLo hLd,
    hBound (hR'.of_le hRN) hb hy.2 hRo hRd, hM'.symm, hLP, hMA.trans hAP,
    hRA.trans hAP, hLR, hLM, hRMi, ?_⟩
  have hMAeq : subgraphUnion S.G M R = A := by
    apply (Compatible.of_le_le (subgraphUnion_le hM'.le hR'.le) (hAP.trans hP.1.le)).ext
    · rw [vertexSet_subgraphUnion, union_comm, ← vertexSet_subgraphUnion A R M, hRM]
    · rw [edgeSet_subgraphUnion hM'.le hR'.le, union_comm, ← edgeSet_subgraphUnion hRA hMA, hRM]
  rw [hMAeq]
  apply (Compatible.of_le_le (subgraphUnion_le hL'.le (hAP.trans hP.1.le)) hP.1.le).ext
  · rw [vertexSet_subgraphUnion, ← vertexSet_subgraphUnion P L A, hLA]
  · rw [edgeSet_subgraphUnion hL'.le (hAP.trans hP.1.le), ← edgeSet_subgraphUnion hLP hAP, hLA]

/-- A crossed, clean boundary path has two radial legs in the annulus
and a middle path between their distinct feet. -/
theorem crossed_path_radial_decomposition {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N) (hRural : N.IsRural)
    (hd : Disjoint N.Ω.bar N.Ω₀.bar) {P : Graph V E} {a b : V}
    (hP : S.IsOmegaPathWithEnds P a b) (hclean : V(P) ∩ S.Ω.bar = {a, b})
    (hcross : ∃ P', S.OmegaPathsCross P' P) :
    ∃ (L M R : Graph V E) (x y : V), x ≠ y ∧
      IsFromToPathWithEnds N.G L N.Ω.bar N.Ω₀.bar a x ∧
      IsFromToPathWithEnds N.G R N.Ω.bar N.Ω₀.bar b y ∧
      IsGraphPathWithEnds S.G M x y ∧
      L ≤ P ∧ M ≤ P ∧ R ≤ P ∧
      Disjoint V(L) V(R) ∧ V(L) ∩ V(M) = {x} ∧ V(R) ∩ V(M) = {y} ∧
      subgraphUnion S.G L (subgraphUnion S.G M R) = P :=
  path_radial_decomposition_of_not_le hcomp hd hP hclean (fun h =>
    (isSeparatingOmegaPath_of_isRural hcomp hRural h ⟨a, b, hP⟩).2 hcross)

end Paper2.ExtLinkages
