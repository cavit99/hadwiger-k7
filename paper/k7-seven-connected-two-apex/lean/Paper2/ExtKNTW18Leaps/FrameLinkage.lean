module

public import Paper2.ExtKNTW18
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section3c
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09

variable {V E : Type} {S : Society V E}

/-- A set of at least (k) vertices can be linked to any frame containing
the boundary, up to the connectivity of the society. -/
theorem exists_linkage_to_frame {X F : Set V} {k c : ℕ}
    (hX : X ⊆ V(S.G)) (hF : F ⊆ V(S.G)) (hΩ : S.Ω.bar ⊆ F)
    (hk : k ≤ X.ncard) (hkc : k ≤ c) (hc : S.IsKConnected c) :
    ∃ Q : Fin k → Graph V E, (Pairwise fun i j => Disjoint V(Q i) V(Q j)) ∧
      ∀ i, IsFromToPath S.G (Q i) X F := by
  have : Finite V(S.G) := S.finite_V.to_subtype
  rcases exists_fromToPaths_or_graphSeparation hX hF k with h | ⟨A, B, hsep, _, hA, hB, hcard⟩
  · exact h
  · have hnot : V(B) ≠ V(S.G) := by
      intro he
      have hsub : X ⊆ V(A) ∩ V(B) := subset_inter hA (he.symm ▸ hX)
      have hfin : (V(A) ∩ V(B)).Finite := S.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono)
      exact (not_lt_of_ge (hk.trans (ncard_le_ncard hsub hfin))) hcard
    exact (hc _ (hcard.trans_le hkc) A B ⟨⟨hsep, hΩ.trans hB⟩, le_rfl, hnot⟩).elim

/-- Extend the prescribed terminals of a linkage from a circuit to the
frame of an orderly transaction. The labels at both ends survive as sets.
For the three spokes of KNTW Lemma 4.11 this adds a fourth spoke when the
circuit has at least four vertices. -/
theorem extend_linkage_to_frame {X F X₀ F₀ : Set V} {k c : ℕ}
    (hX : X ⊆ V(S.G)) (hF : F ⊆ V(S.G)) (hΩ : S.Ω.bar ⊆ F)
    (hk : k ≤ X.ncard) (hkc : k ≤ c) (hc : S.IsKConnected c)
    (hsmall : X₀.ncard ≤ k) (hred : RedirectsTo S.G X F X₀ F₀) :
    ∃ X₁ F₁ : Set V, X₀ ⊆ X₁ ∧ F₀ ⊆ F₁ ∧ X₁.ncard = k ∧ F₁.ncard = k ∧
      RedirectsTo S.G X F X₁ F₁ := by
  have : Finite V(S.G) := S.finite_V.to_subtype
  obtain ⟨X₁, F₁, _, _, hX₁, hF₁, hXc, hFc, hR⟩ :=
    theorem_2_2_proof hX hF (exists_linkage_to_frame hX hF hΩ hk hkc hc)
      hred.1 hred.2.1 hred.2.2.1 hsmall hred
  exact ⟨X₁, F₁, hX₁, hF₁, hXc, hFc, hR⟩

/-- The circuit and third spoke in KNTW Lemma 4.9. The first meeting of
the two exposure paths determines the branch point of the third spoke. -/
theorem circuit_of_intersecting_exposure_paths {G P J K : Graph V E}
    {u v x y a b : V} (hP : IsGraphPathWithEnds G P u v)
    (hJ : IsGraphPathWithEnds G J x a) (hK : IsGraphPathWithEnds G K y b)
    (hJP : V(J) ∩ V(P) = {x}) (hKP : V(K) ∩ V(P) = {y})
    (hxy : x ≠ y) (hJK : (V(K) ∩ V(J)).Nonempty) :
    ∃ C R T w, IsGraphCircuit G C ∧ T ≤ P ∧ IsGraphPathWithEnds G T x y ∧
      V(C) ∩ V(P) = V(T) ∧ R ≤ J ∧ IsGraphPathWithEnds G R w a ∧
      V(R) ∩ V(C) = {w} ∧ Disjoint V(R) V(P) ∧
      V(C) ⊆ V(P) ∪ V(J) ∪ V(K) := by
  have hJP' := hJP.subset
  have hKP' := hKP.subset
  have hxP : x ∈ V(P) := ((hJP.symm ▸ mem_singleton x : x ∈ V(J) ∩ V(P))).2
  have hyP : y ∈ V(P) := ((hKP.symm ▸ mem_singleton y : y ∈ V(K) ∩ V(P))).2
  obtain ⟨T, hTP, _, hT⟩ := hP.exists_subpath hxP hyP
  obtain ⟨w, hw, D, _, hDK, _, hD', _, _, _, _, hDJ⟩ := hK.exists_first_split_at_mem hJK
  obtain ⟨A, R, hAJ, hRJ, hA', hR', _, hAR, _⟩ := hJ.exists_split_at hw.2
  have hA := hA'.mono hJ.le
  have hD := hD'.mono hK.le
  have hR := hR'.mono hJ.le
  have hxw : x ≠ w := by
    rintro rfl
    exact hxy (hKP ▸ ⟨hw.1, hxP⟩ : x ∈ ({y} : Set V))
  have hDJ' : V(D) ∩ V(J) ⊆ {w} := by
    intro z hz
    by_contra hz'
    exact Set.disjoint_left.mp hDJ ⟨hz.1, hz'⟩ hz.2
  have hAD : V(A) ∩ V(D) = {w} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hA.right_mem, hD.right_mem⟩)
    intro z hz
    exact hDJ' ⟨hz.2, hAJ.vertexSet_mono hz.1⟩
  let L := subgraphUnion G A D
  have hL : IsGraphPathWithEnds G L x y := hA.subgraphUnion hD.symm hAD
  have hLP : V(L) ∩ V(P) = {x, y} := by
    rw [vertexSet_subgraphUnion, union_inter_distrib_right]
    refine subset_antisymm ?_ ?_
    · exact union_subset
        (fun z hz => Or.inl (hJP' ⟨hAJ.vertexSet_mono hz.1, hz.2⟩))
        (fun z hz => Or.inr (hKP' ⟨hDK.vertexSet_mono hz.1, hz.2⟩))
    · rintro z (rfl | rfl)
      · exact Or.inl ⟨hA.left_mem, hxP⟩
      · exact Or.inr ⟨hD.left_mem, hyP⟩
  have hLT : V(L) ∩ V(T) = {x, y} := by
    refine subset_antisymm (fun z hz => hLP ▸ ⟨hz.1, hTP.vertexSet_mono hz.2⟩) ?_
    rintro z (rfl | rfl)
    · exact ⟨hL.left_mem, hT.left_mem⟩
    · exact ⟨hL.right_mem, hT.right_mem⟩
  have hELT : Disjoint E(L) E(T) := by
    rw [edgeSet_subgraphUnion hA.le hD.le, disjoint_union_left]
    exact ⟨disjoint_edgeSet_of_inter_singleton hA hT.le
      (fun z hz => hJP' ⟨hAJ.vertexSet_mono hz.1, hTP.vertexSet_mono hz.2⟩),
      disjoint_edgeSet_of_inter_singleton hD hT.le
      (fun z hz => hKP' ⟨hDK.vertexSet_mono hz.1, hTP.vertexSet_mono hz.2⟩)⟩
  let C := subgraphUnion G L T
  have hC : IsGraphCircuit G C := isGraphCircuit_subgraphUnion hL hT hxy hLT hELT
  have hRP : Disjoint V(R) V(P) := by
    rw [Set.disjoint_left]
    intro z hzR hzP
    have hzx : z = x := hJP' ⟨hRJ.vertexSet_mono hzR, hzP⟩
    subst z
    exact hxw (hAR ▸ ⟨hA.left_mem, hzR⟩ : x ∈ ({w} : Set V))
  refine ⟨C, R, T, w, hC, hTP, hT, ?_, hRJ, hR, ?_, hRP, ?_⟩
  · rw [vertexSet_subgraphUnion, union_inter_distrib_right, hLP, inter_eq_left.mpr hTP.vertexSet_mono]
    apply union_eq_right.mpr
    rintro z (rfl | rfl)
    · exact hT.left_mem
    · exact hT.right_mem
  · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, inter_union_distrib_left,
      inter_union_distrib_left, inter_comm V(R) V(A), hAR,
      (hRP.mono_right hTP.vertexSet_mono).inter_eq, union_empty]
    exact union_eq_left.mpr fun z hz => hDJ' ⟨hz.2, hRJ.vertexSet_mono hz.1⟩
  · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion]
    exact union_subset
      (union_subset (hAJ.vertexSet_mono.trans (subset_union_right.trans subset_union_left))
        (hDK.vertexSet_mono.trans subset_union_right))
      (hTP.vertexSet_mono.trans (subset_union_left.trans subset_union_left))

end Paper2.ExtKNTW18Leaps
