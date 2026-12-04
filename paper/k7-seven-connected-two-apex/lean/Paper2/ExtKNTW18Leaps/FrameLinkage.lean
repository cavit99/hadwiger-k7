module

public import Paper2.ExtKNTW18
import Paper2.ExtKNTW18Leaps.ExposureContacts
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
      V(C) ⊆ V(P) ∪ V(J) ∪ V(K) ∧
      V(C) ⊆ V(P) ∪ (V(J) \ {a}) ∪ (V(K) \ {b}) ∪ {w} := by
  have hJP' := hJP.subset
  have hKP' := hKP.subset
  have hxP : x ∈ V(P) := ((hJP.symm ▸ mem_singleton x : x ∈ V(J) ∩ V(P))).2
  have hyP : y ∈ V(P) := ((hKP.symm ▸ mem_singleton y : y ∈ V(K) ∩ V(P))).2
  obtain ⟨T, hTP, _, hT⟩ := hP.exists_subpath hxP hyP
  obtain ⟨w, hw, D, F, hDK, _, hD', hF', _, hDF, _, hDJ⟩ := hK.exists_first_split_at_mem hJK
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
  refine ⟨C, R, T, w, hC, hTP, hT, ?_, hRJ, hR, ?_, hRP, ?_, ?_⟩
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
  · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion]
    rintro z ((hz | hz) | hz)
    · by_cases ha : z = a
      · exact Or.inr (hAR ▸ ⟨hz, ha.symm ▸ hR.right_mem⟩ : z ∈ ({w} : Set V))
      · exact Or.inl (Or.inl (Or.inr ⟨hAJ.vertexSet_mono hz, ha⟩))
    · by_cases hb : z = b
      · exact Or.inr (hDF ▸ ⟨hz, hb.symm ▸ hF'.right_mem⟩ : z ∈ ({w} : Set V))
      · exact Or.inl (Or.inr ⟨hDK.vertexSet_mono hz, hb⟩)
    · exact Or.inl (Or.inl (Or.inl (hTP.vertexSet_mono hz)))

/-- Intersecting exposures at two distinct vertices give the circuit and
three frame spokes of KNTW Lemma 4.9. The first two spokes are pieces of
the original crossing bump, and the third retains the first exposure's
frame terminal. -/
theorem three_spokes_of_intersecting_exposures {G P J K : Graph V E}
    {F : Set V} {u v x y a b : V}
    (hP : IsGraphPathWithEnds G P u v)
    (hu : u ∈ F) (hv : v ∈ F) (hF : V(P) ∩ F ⊆ {u, v})
    (hJ : IsFromToPathWithEnds G J V(P) F x a)
    (hK : IsFromToPathWithEnds G K V(P) F y b)
    (hxy : x ≠ y) (hmeet : (V(K) ∩ V(J)).Nonempty) :
    ∃ (C X Y R M : Graph V E) (w f g : V),
      ((f = u ∧ g = v) ∨ (f = v ∧ g = u)) ∧ IsGraphCircuit G C ∧
      IsGraphPathWithEnds P M x y ∧ V(C) ∩ V(P) = V(M) ∧
      x ≠ w ∧ y ≠ w ∧ V(C) ∩ F ⊆ {x, y, w} ∧ X ≤ P ∧ Y ≤ P ∧
      IsFromToPathWithEnds G X F V(C) f x ∧ IsFromToPathWithEnds G Y F V(C) g y ∧
      IsFromToPathWithEnds G R F V(C) a w ∧
      Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) := by
  obtain ⟨C, R, T, w, hC, hTP, hT, hCT, hRJ, hR, hRC, hRP, _, hCsub⟩ :=
    circuit_of_intersecting_exposure_paths hP hJ.1 hK.1 hJ.2.1 hK.2.1 hxy hmeet
  obtain ⟨X, Y, M, f, g, hfg, hX, hY, hM, hd, hMX, hMY⟩ :=
    path_sections_at_distinct_vertices hP hJ.left_mem_X hK.left_mem_X hxy
  have he := eq_of_isGraphPathWithEnds_le hP hT hTP (hM.mono hP.le) hM.le
  rw [he] at hCT
  have x_in_C : x ∈ V(C) := (show x ∈ V(C) ∩ V(P) from hCT.symm ▸ hM.left_mem).1
  have y_in_C : y ∈ V(C) := (show y ∈ V(C) ∩ V(P) from hCT.symm ▸ hM.right_mem).1
  have fw : w ∉ V(P) := Set.disjoint_left.mp hRP hR.left_mem
  have fg_eq : ({u, v} : Set V) = {f, g} := by
    rcases hfg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm _ _
  have hf : f ∈ F := by rcases hfg with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hg : g ∈ F := by rcases hfg with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hXC : V(X) ∩ V(C) = {x} :=
    subset_antisymm (fun z hz => hMX ⟨hCT ▸ ⟨hz.2, hX.le.vertexSet_mono hz.1⟩, hz.1⟩)
      (singleton_subset_iff.mpr ⟨hX.left_mem, x_in_C⟩)
  have hYC : V(Y) ∩ V(C) = {y} :=
    subset_antisymm (fun z hz => hMY ⟨hCT ▸ ⟨hz.2, hY.le.vertexSet_mono hz.1⟩, hz.1⟩)
      (singleton_subset_iff.mpr ⟨hY.left_mem, y_in_C⟩)
  have hXF : V(X) ∩ F = {f} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hX.right_mem, hf⟩)
    intro z hz
    rcases (fg_eq ▸ hF ⟨hX.le.vertexSet_mono hz.1, hz.2⟩ : z ∈ ({f, g} : Set V)) with rfl | rfl
    · exact mem_singleton _
    · exact (Set.disjoint_left.mp hd hz.1 hY.right_mem).elim
  have hYF : V(Y) ∩ F = {g} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hY.right_mem, hg⟩)
    intro z hz
    rcases (fg_eq ▸ hF ⟨hY.le.vertexSet_mono hz.1, hz.2⟩ : z ∈ ({f, g} : Set V)) with rfl | rfl
    · exact (Set.disjoint_left.mp hd hX.right_mem hz.1).elim
    · exact mem_singleton _
  have hRF : V(R) ∩ F = {a} := subset_antisymm
    (fun _ hz => hJ.2.2 ▸ ⟨hRJ.vertexSet_mono hz.1, hz.2⟩)
    (singleton_subset_iff.mpr ⟨hR.right_mem, hJ.right_mem_Y⟩)
  refine ⟨C, X, Y, R, M, w, f, g, hfg, hC, hM, hCT,
    fun e => fw (e ▸ hJ.left_mem_X), fun e => fw (e ▸ hK.left_mem_X),
    ?_, hX.le, hY.le, ⟨hX.symm.mono hP.le, hXF, hXC⟩,
    ⟨hY.symm.mono hP.le, hYF, hYC⟩, ⟨hR.symm, hRF, hRC⟩, hd,
    hRP.symm.mono_left hX.le.vertexSet_mono, hRP.symm.mono_left hY.le.vertexSet_mono⟩
  intro z hz
  rcases hCsub hz.1 with ((hzP | hzJ) | hzK) | hzW
  · rcases (fg_eq ▸ hF ⟨hzP, hz.2⟩ : z ∈ ({f, g} : Set V)) with rfl | rfl
    · have hm := show _ ∈ V(X) ∩ V(C) from ⟨hX.right_mem, hz.1⟩
      rw [hXC] at hm
      exact Or.inl hm
    · have hm := show _ ∈ V(Y) ∩ V(C) from ⟨hY.right_mem, hz.1⟩
      rw [hYC] at hm
      exact Or.inr (Or.inl hm)
  · exact (hzJ.2 (hJ.2.2 ▸ ⟨hzJ.1, hz.2⟩)).elim
  · exact (hzK.2 (hK.2.2 ▸ ⟨hzK.1, hz.2⟩)).elim
  · exact Or.inr (Or.inr hzW)

end Paper2.ExtKNTW18Leaps
