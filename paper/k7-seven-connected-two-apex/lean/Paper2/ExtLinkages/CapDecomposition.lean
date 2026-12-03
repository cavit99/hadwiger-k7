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
