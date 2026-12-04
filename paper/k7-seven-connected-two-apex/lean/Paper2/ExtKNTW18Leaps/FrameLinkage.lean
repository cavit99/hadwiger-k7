module

public import Paper2.ExtKNTW18
import Paper2.ExtKNTW18Leaps.ExposureContacts
import GraphMinor.GM09.Section11b
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section3c
import GraphMinor.GM09.Section9
import GraphMinor.GM16.Section5Degree
import Mathlib.Combinatorics.Graph.Simple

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

private theorem link_of_two_vertex_path {G P : Graph V E} {x y : V}
    (hP : IsGraphPathWithEnds G P x y) (hxy : x ≠ y) (hV : V(P) ⊆ {x, y}) :
    ∃ e, P.IsLink e x y := by
  obtain ⟨_, W, hs, _, _⟩ := hP
  cases W with
  | nil => exact (hxy rfl).elim
  | @cons _ z _ e he W =>
    have hzx : z ≠ x := fun eq => (List.nodup_cons.mp hs).1 (eq ▸ W.start_mem_support)
    rcases hV he.right_mem with h | h
    · exact (hzx h).elim
    · exact ⟨e, h ▸ he⟩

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
      V(C) ⊆ V(P) ∪ (V(J) \ {a}) ∪ (V(K) \ {b}) ∪ {w} ∧
      (IsTriangle G C → ∃ e f g, J.IsLink e x w ∧ K.IsLink f y w ∧ T.IsLink g x y ∧
        e ∈ E(C) ∧ f ∈ E(C) ∧ g ∈ E(C)) := by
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
  refine ⟨C, R, T, w, hC, hTP, hT, ?_, hRJ, hR, ?_, hRP, ?_, ?_, ?_⟩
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
  · intro htriangle
    have hyw : y ≠ w := fun e => Set.disjoint_left.mp hRP hR.left_mem (e ▸ hyP)
    have hTC : T ≤ C := le_subgraphUnion_right hL.le hT.le
    have hCA : A ≤ C := (le_subgraphUnion_left hA.le hD.le).trans
      (le_subgraphUnion_left hL.le hT.le)
    have hCD : D ≤ C := (le_subgraphUnion_right hA.le hD.le).trans
      (le_subgraphUnion_left hL.le hT.le)
    obtain ⟨i, j, k, _, _, _, _, _, _, _, _, _, hverts, _, _⟩ :=
      htriangle.exists_verts_and_edges
    have hcard : V(C).ncard ≤ 3 := by
      rw [hverts]
      exact (ncard_insert_le _ _).trans ((Nat.add_le_add_right (ncard_insert_le _ _) 1).trans (by simp))
    have hsub : ({x, y, w} : Set V) ⊆ V(C) := by
      rintro z (rfl | rfl | rfl)
      · exact hCA.vertexSet_mono hA.left_mem
      · exact hCD.vertexSet_mono hD.left_mem
      · exact hCA.vertexSet_mono hA.right_mem
    have hVC : V(C) = {x, y, w} := by
      symm
      refine eq_of_subset_of_ncard_le hsub ?_ (hverts.symm ▸ ((finite_singleton k).insert j).insert i)
      rwa [ncard_insert_of_notMem (by simp [hxy, hxw]), ncard_pair hyw]
    obtain ⟨e, he⟩ := link_of_two_vertex_path hA hxw (by
      intro z hz
      rcases (hVC ▸ hCA.vertexSet_mono hz : z ∈ ({x, y, w} : Set V)) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hxy (hJP' ⟨hAJ.vertexSet_mono hz, hyP⟩).symm).elim
      · exact Or.inr rfl)
    obtain ⟨f, hf⟩ := link_of_two_vertex_path hD hyw (by
      intro z hz
      rcases (hVC ▸ hCD.vertexSet_mono hz : z ∈ ({x, y, w} : Set V)) with rfl | rfl | rfl
      · exact (hxy (hKP' ⟨hDK.vertexSet_mono hz, hxP⟩)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl)
    obtain ⟨g, hg⟩ := link_of_two_vertex_path hT hxy (by
      intro z hz
      rcases (hVC ▸ hTC.vertexSet_mono hz : z ∈ ({x, y, w} : Set V)) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (Set.disjoint_left.mp hRP hR.left_mem (hTP.vertexSet_mono hz)).elim)
    exact ⟨e, f, g, he.mono hAJ, hf.mono hDK, hg, hCA.edgeSet_mono he.edge_mem,
      hCD.edgeSet_mono hf.edge_mem, hTC.edgeSet_mono hg.edge_mem⟩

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
      Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) ∧
      (IsTriangle G C → ∃ e f g, J.IsLink e x w ∧ K.IsLink f y w ∧ M.IsLink g x y ∧
        e ∈ E(C) ∧ f ∈ E(C) ∧ g ∈ E(C)) := by
  obtain ⟨C, R, T, w, hC, hTP, hT, hCT, hRJ, hR, hRC, hRP, _, hCsub, hCedges⟩ :=
    circuit_of_intersecting_exposure_paths hP hJ.1 hK.1 hJ.2.1 hK.2.1 hxy hmeet
  obtain ⟨X, Y, M, f, g, hfg, hX, hY, hM, hd, hMX, hMY⟩ :=
    path_sections_at_distinct_vertices hP hJ.left_mem_X hK.left_mem_X hxy
  have he := eq_of_isGraphPathWithEnds_le hP hT hTP (hM.mono hP.le) hM.le
  rw [he] at hCT hCedges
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
    hRP.symm.mono_left hX.le.vertexSet_mono, hRP.symm.mono_left hY.le.vertexSet_mono, hCedges⟩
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

/-- If the original exposures form a triangle, remove its edge from the
second contact to the branch point. A replacement second exposure that
still meets the first one yields a nontriangular circuit and three spokes.
Simplicity ensures that the replacement cannot use a parallel edge. -/
theorem nontriangle_frame_of_replacement_exposure {G P J K : Graph V E}
    {F : Set V} {u v x y w a b : V} {e f : E}
    (hG : G.Simple) (hP : IsGraphPathWithEnds G P u v)
    (hu : u ∈ F) (hv : v ∈ F) (hF : V(P) ∩ F ⊆ {u, v})
    (hJ : IsFromToPathWithEnds G J V(P) F x a)
    (hK : IsFromToPathWithEnds G K V(P) F y b)
    (hJedge : J.IsLink e x w) (hKedge : G.IsLink f y w) (hdelete : f ∉ E(K))
    (hxy : x ≠ y) (hmeet : (V(K) ∩ V(J)).Nonempty) :
    ∃ (C X Y R : Graph V E) (w' p q : V),
      ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) ∧ IsGraphCircuit G C ∧ ¬ IsTriangle G C ∧
      V(C) ∩ F ⊆ {x, y, w'} ∧ IsFromToPathWithEnds G X F V(C) p x ∧
      IsFromToPathWithEnds G Y F V(C) q y ∧ IsFromToPathWithEnds G R F V(C) a w' ∧
      Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) := by
  obtain ⟨C, X, Y, R, _, w', p, q, hpq, hC, _, _, _, _, hCF,
    _, _, hX, hY, hR, hXY, hXR, hYR, htriangle⟩ :=
    three_spokes_of_intersecting_exposures hP hu hv hF hJ hK hxy hmeet
  refine ⟨C, X, Y, R, w', p, q, hpq, hC, ?_, hCF, hX, hY, hR, hXY, hXR, hYR⟩
  intro ht
  obtain ⟨e', f', _, he, hf, _, _, _, _⟩ := htriangle ht
  have heq : w' = w :=
    GraphMinor.GM16.path_start_neighbors_subsingleton hJ.1 ⟨e', he⟩ ⟨e, hJedge⟩
  exact hdelete ((hG.eq_of_isLink (heq ▸ hf.mono hK.1.le) hKedge) ▸ hf.edge_mem)

end Paper2.ExtKNTW18Leaps
