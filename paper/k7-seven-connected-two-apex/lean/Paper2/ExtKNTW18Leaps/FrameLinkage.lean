module

public import Paper2.ExtKNTW18
public import Paper2.ExtKNTW18Leaps.ExposureContacts
public import Paper2.ExtKNTW18Leaps.JumpContacts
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

open Set Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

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
    (hJ : IsGraphPathWithEnds G J x a) (hK : IsGraphPathWithEnds G K y b)
    (hJP : V(J) ∩ V(P) = {x}) (hKP : V(K) ∩ V(P) = {y})
    (hJF : V(J) ∩ F ⊆ {x, a}) (hKF : V(K) ∩ F ⊆ {y, b}) (ha : a ∈ F)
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
    circuit_of_intersecting_exposure_paths hP hJ hK hJP hKP hxy hmeet
  have hxP := (show x ∈ V(J) ∩ V(P) from hJP.symm ▸ mem_singleton x).2
  have hyP := (show y ∈ V(K) ∩ V(P) from hKP.symm ▸ mem_singleton y).2
  obtain ⟨X, Y, M, f, g, hfg, hX, hY, hM, hd, hMX, hMY⟩ :=
    path_sections_at_distinct_vertices hP hxP hyP hxy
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
  have hRF : V(R) ∩ F = {a} := subset_antisymm (fun _ hz =>
    (hJF ⟨hRJ.vertexSet_mono hz.1, hz.2⟩).resolve_left
      (fun eq => Set.disjoint_left.mp hRP hz.1 (eq.symm ▸ hxP)))
    (singleton_subset_iff.mpr ⟨hR.right_mem, ha⟩)
  refine ⟨C, X, Y, R, M, w, f, g, hfg, hC, hM, hCT,
    fun e => fw (e ▸ hxP), fun e => fw (e ▸ hyP),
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
  · exact Or.inl ((hJF ⟨hzJ.1, hz.2⟩).resolve_right hzJ.2)
  · exact Or.inr (Or.inl ((hKF ⟨hzK.1, hz.2⟩).resolve_right hzK.2))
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
    three_spokes_of_intersecting_exposures hP hu hv hF hJ.1 hK.1 hJ.2.1 hK.2.1
      (fun _ h => Or.inr (hJ.2.2 ▸ h)) (fun _ h => Or.inr (hK.2.2 ▸ h)) hJ.right_mem_Y hxy hmeet
  refine ⟨C, X, Y, R, w', p, q, hpq, hC, ?_, hCF, hX, hY, hR, hXY, hXR, hYR⟩
  intro ht
  obtain ⟨e', f', _, he, hf, _, _, _, _⟩ := htriangle ht
  have heq : w' = w :=
    GraphMinor.GM16.path_start_neighbors_subsingleton hJ.1 ⟨e', he⟩ ⟨e, hJedge⟩
  exact hdelete ((hG.eq_of_isLink (heq ▸ hf.mono hK.1.le) hKedge) ▸ hf.edge_mem)

private theorem subpath_containing_one_of_three {G P : Graph V E} {u v x y z : V}
    (hP : IsGraphPathWithEnds G P u v) (hx : x ∈ V(P)) (hy : y ∈ V(P)) (hz : z ∈ V(P)) :
    (∃ T, IsGraphPathWithEnds P T x y ∧ z ∈ V(T)) ∨
    (∃ T, IsGraphPathWithEnds P T x z ∧ y ∈ V(T)) ∨
    (∃ T, IsGraphPathWithEnds P T y z ∧ x ∈ V(T)) := by
  let first (P : Graph V E) (x y z : V) :=
    ∃ T, IsGraphPathWithEnds P T x y ∧ z ∈ V(T)
  have cut {A B : Graph V E} {a b : V}
      (hA : IsGraphPathWithEnds P A a x) (hB : IsGraphPathWithEnds P B x b)
      (hAB : V(A) ∩ V(B) = {x}) (hy : y ∈ V(A)) (hz : z ∈ V(A) ∪ V(B)) :
      first P x y z ∨ first P x z y ∨ first P y z x := by
    obtain ⟨I, J, _, hJ, hIpath, hJpath, hunion, hinter, _⟩ := hA.exists_split_at hy
    rcases hz with hzA | hzB
    · have hzIJ : z ∈ V(I) ∪ V(J) := by
        rwa [← vertexSet_subgraphUnion A I J, hunion]
      rcases hzIJ with hzI | hzJ
      · obtain ⟨_, R, _, hR, _, hRpath, _, _, _⟩ := hIpath.exists_split_at hzI
        have hRJ : V(R) ∩ V(J) = {y} := subset_antisymm
          (fun _ hz => hinter ▸ ⟨hR.vertexSet_mono hz.1, hz.2⟩)
          (singleton_subset_iff.mpr ⟨hRpath.right_mem, hJpath.left_mem⟩)
        have ha := (hRpath.mono (hIpath.le.trans hA.le)).subgraphUnion
          (hJpath.mono hA.le) hRJ
        exact Or.inr (Or.inl ⟨_, ha.symm, Or.inl hRpath.right_mem⟩)
      · exact Or.inl ⟨J, hJpath.symm.mono hA.le, hzJ⟩
    · obtain ⟨K, _, hK, _, hKpath, _, _, _, _⟩ := hB.exists_split_at hzB
      have hJK : V(J) ∩ V(K) = {x} := subset_antisymm
        (fun _ hz => hAB ▸ ⟨hJ.vertexSet_mono hz.1, hK.vertexSet_mono hz.2⟩)
        (singleton_subset_iff.mpr ⟨hJpath.right_mem, hKpath.left_mem⟩)
      have hp := (hJpath.mono hA.le).subgraphUnion (hKpath.mono hB.le) hJK
      exact Or.inr (Or.inr ⟨_, hp, Or.inl hJpath.right_mem⟩)
  obtain ⟨A, B, hA, hB, hp, hq, hall, hinter, _⟩ := hP.exists_split_at hx
  have hverts : V(A) ∪ V(B) = V(P) :=
    (vertexSet_subgraphUnion P A B).symm.trans (congrArg Graph.vertexSet hall)
  rcases (hverts.symm ▸ hy : y ∈ V(A) ∪ V(B)) with hyA | hyB
  · exact cut hp hq hinter hyA (hverts.symm ▸ hz)
  · exact cut hq.symm hp.symm ((inter_comm _ _).trans hinter) hyB
      (union_comm V(A) V(B) ▸ hverts.symm ▸ hz)

private theorem nontriangle_frame_of_three_contacts {G P J K L : Graph V E}
    {F : Set V} {u v x y z a b c : V}
    (hP : IsGraphPathWithEnds G P u v)
    (hu : u ∈ F) (hv : v ∈ F) (hF : V(P) ∩ F ⊆ {u, v})
    (hJ : IsGraphPathWithEnds G J x a ∧ V(J) ∩ V(P) = {x} ∧ V(J) ∩ F ⊆ {x, a} ∧ a ∈ F)
    (hK : IsGraphPathWithEnds G K y b ∧ V(K) ∩ V(P) = {y} ∧ V(K) ∩ F ⊆ {y, b} ∧ b ∈ F)
    (hL : IsGraphPathWithEnds G L z c ∧ V(L) ∩ V(P) = {z} ∧ V(L) ∩ F ⊆ {z, c} ∧ c ∈ F)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hKJ : (V(K) ∩ V(J)).Nonempty) (hLJ : (V(L) ∩ V(J)).Nonempty)
    (hLK : (V(L) ∩ V(K)).Nonempty) :
    ∃ (C X Y R : Graph V E) (p q r w s t : V),
      ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) ∧ r ∈ ({a, b, c} : Set V) ∧
      IsGraphCircuit G C ∧ ¬ IsTriangle G C ∧ V(C) ∩ F ⊆ {s, t, w} ∧
      IsFromToPathWithEnds G X F V(C) p s ∧ IsFromToPathWithEnds G Y F V(C) q t ∧
      IsFromToPathWithEnds G R F V(C) r w ∧
      Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) := by
  have build {D₁ D₂ T : Graph V E} {i j o d₁ d₂ : V}
      (h₁ : IsGraphPathWithEnds G D₁ i d₁ ∧ V(D₁) ∩ V(P) = {i} ∧ V(D₁) ∩ F ⊆ {i, d₁} ∧ d₁ ∈ F)
      (h₂ : IsGraphPathWithEnds G D₂ j d₂ ∧ V(D₂) ∩ V(P) = {j} ∧ V(D₂) ∩ F ⊆ {j, d₂} ∧ d₂ ∈ F)
      (hi : i ≠ j) (ho₁ : o ≠ i) (ho₂ : o ≠ j)
      (hmeet : (V(D₂) ∩ V(D₁)).Nonempty)
      (hT : IsGraphPathWithEnds P T i j) (ho : o ∈ V(T))
      (hd₁ : d₁ ∈ ({a, b, c} : Set V)) :
      ∃ (C X Y R : Graph V E) (p q r w s t : V),
        ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) ∧ r ∈ ({a, b, c} : Set V) ∧
        IsGraphCircuit G C ∧ ¬ IsTriangle G C ∧ V(C) ∩ F ⊆ {s, t, w} ∧
        IsFromToPathWithEnds G X F V(C) p s ∧ IsFromToPathWithEnds G Y F V(C) q t ∧
        IsFromToPathWithEnds G R F V(C) r w ∧
        Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) := by
    obtain ⟨C, X, Y, R, M, w, p, q, hpq, hC, hM, _, _, _, hCF,
      _, _, hX, hY, hR, hXY, hXR, hYR, htriangle⟩ :=
      three_spokes_of_intersecting_exposures hP hu hv hF h₁.1 h₂.1 h₁.2.1 h₂.2.1
        h₁.2.2.1 h₂.2.2.1 h₁.2.2.2 hi hmeet
    refine ⟨C, X, Y, R, p, q, d₁, w, i, j, hpq, hd₁, hC, ?_, hCF, hX, hY, hR, hXY, hXR, hYR⟩
    intro ht
    obtain ⟨_, _, e, _, _, he, _, _, _⟩ := htriangle ht
    have hEdge := (isGraphPathWithEnds_singleEdgeSubgraph hi he).mono
      ((singleEdgeSubgraph_le M e).trans hM.le)
    have heq := eq_of_isGraphPathWithEnds_le hP (hT.mono hP.le) hT.le
      (hEdge.mono hP.le) hEdge.le
    rw [heq, vertexSet_singleEdgeSubgraph_eq_pair he] at ho
    exact ho.elim ho₁ ho₂
  have start_mem {Q : Graph V E} {t : V} (h : V(Q) ∩ V(P) = {t}) : t ∈ V(P) :=
    (show t ∈ V(Q) ∩ V(P) from h.symm ▸ mem_singleton t).2
  rcases subpath_containing_one_of_three hP (start_mem hJ.2.1) (start_mem hK.2.1) (start_mem hL.2.1) with
    ⟨T, hT, hz⟩ | ⟨T, hT, hy⟩ | ⟨T, hT, hx⟩
  · exact build hJ hK hxy hxz.symm hyz.symm hKJ hT hz (Or.inl rfl)
  · exact build hJ hL hxz hxy.symm hyz hLJ hT hy (Or.inl rfl)
  · exact build hK hL hyz hxy hxz hLK hT hx (Or.inr (Or.inl rfl))

/-- Three exposed vertices with pairwise intersecting exposure paths
provide a nontriangular circuit with three disjoint frame spokes. -/
theorem nontriangle_frame_of_three_intersecting_exposures {G P J K L : Graph V E}
    {F : Set V} {u v x y z a b c : V}
    (hP : IsGraphPathWithEnds G P u v)
    (hu : u ∈ F) (hv : v ∈ F) (hF : V(P) ∩ F ⊆ {u, v})
    (hJ : IsFromToPathWithEnds G J V(P) F x a)
    (hK : IsFromToPathWithEnds G K V(P) F y b)
    (hL : IsFromToPathWithEnds G L V(P) F z c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hKJ : (V(K) ∩ V(J)).Nonempty) (hLJ : (V(L) ∩ V(J)).Nonempty)
    (hLK : (V(L) ∩ V(K)).Nonempty) :
    ∃ (C X Y R : Graph V E) (p q r w s t : V),
      ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) ∧ r ∈ ({a, b, c} : Set V) ∧
      IsGraphCircuit G C ∧ ¬ IsTriangle G C ∧ V(C) ∩ F ⊆ {s, t, w} ∧
      IsFromToPathWithEnds G X F V(C) p s ∧ IsFromToPathWithEnds G Y F V(C) q t ∧
      IsFromToPathWithEnds G R F V(C) r w ∧
      Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) :=
  nontriangle_frame_of_three_contacts hP hu hv hF
    ⟨hJ.1, hJ.2.1, fun _ h => Or.inr (hJ.2.2 ▸ h), hJ.right_mem_Y⟩
    ⟨hK.1, hK.2.1, fun _ h => Or.inr (hK.2.2 ▸ h), hK.right_mem_Y⟩
    ⟨hL.1, hL.2.1, fun _ h => Or.inr (hL.2.2 ▸ h), hL.right_mem_Y⟩ hxy hxz hyz hKJ hLJ hLK

/-- The boundary and ordinary bumps of a leap, used as the source
frame for its circuit spokes. -/
def Leap.ordinaryFrame {k : ℕ} (L : Leap S k) : Set V :=
  S.Ω.bar ∪ ⋃ i : {i : Fin (k + 1) // i ≠ 0}, V(L.path i)

/-- An exposure path joins the crossing bump to the middle region,
with its interior outside the frame. -/
structure Leap.IsExposurePath {k : ℕ} (L : Leap S k) (Q : Graph V E) (x a : V) : Prop where
  start : x ∈ V(L.path 0)
  path : IsGraphPathWithEnds S.G Q x a
  interior : Disjoint (V(Q) \ {x, a}) L.frame
  contact : L.MiddleContact 1 (Fin.last k) a

private theorem Leap.IsExposurePath.frame_intersections {k : ℕ} {L : Leap S k}
    (hk : 4 ≤ k) {Q : Graph V E} {p q : V} (h : L.IsExposurePath Q p q) :
    V(Q) ∩ V(L.path 0) = {p} ∧ V(Q) ∩ L.ordinaryFrame ⊆ {p, q} ∧ q ∈ L.ordinaryFrame := by
  have h1val : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h1 : (0 : Fin (k + 1)) < 1 := by change 0 < (1 : Fin (k + 1)).val; omega
  have h1last : (1 : Fin (k + 1)) < Fin.last k := by change (1 : Fin (k + 1)).val < k; omega
  have ordinary_in_frame : L.ordinaryFrame ⊆ L.frame :=
    union_subset_union Subset.rfl (fun _ h => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨i.val, hi⟩)
  have hq : q ∈ L.ordinaryFrame ∧ q ∉ V(L.path 0) := by
    rcases h.contact with hb | ⟨i, h1i, _, hi⟩
    · have hb' := L.middle_boundary_not_mem_extremes h1 h1last hb
      exact ⟨Or.inl hb'.1, hb'.2.1⟩
    · have hi0 := (h1.trans h1i).ne'
      exact ⟨Or.inr (mem_iUnion.mpr ⟨⟨i, hi0⟩, hi⟩),
        Set.disjoint_left.mp (L.disjoint hi0) hi⟩
  have hit {z : V} (hz : z ∈ V(Q)) (hz' : z ∈ L.frame) : z ∈ ({p, q} : Set V) := by
    by_contra hh
    exact Set.disjoint_left.mp h.interior ⟨hz, hh⟩ hz'
  refine ⟨subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h.path.left_mem, h.start⟩),
    fun _ hz => hit hz.1 (ordinary_in_frame hz.2), hq.1⟩
  intro z hz
  exact (hit hz.1 (Or.inr (mem_iUnion.mpr ⟨0, hz.2⟩))).resolve_right
    (fun eq => hq.2 (eq ▸ hz.2))

private theorem Leap.crossing_inter_ordinaryFrame {k : ℕ} (L : Leap S k) :
    V(L.path 0) ∩ L.ordinaryFrame ⊆ {L.left 0, L.right 0} := by
  rintro z ⟨hz, hzbar | hzi⟩
  · exact (L.bump 0).2 ⟨hz, hzbar⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hzi
    exact (Set.disjoint_left.mp (L.disjoint i.property) hi hz).elim

/-- Two exposed vertices of a leap of length at least four give the
three-spoke circuit of KNTW Lemma 4.9 in the absence of an obstruction.
The exposed vertices may themselves be the feet of the crossing bump. -/
theorem Leap.three_spokes_of_exposed_vertices {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {J K : Graph V E} {x y a b : V}
    (hx : x ∈ V(L.path 0)) (hy : y ∈ V(L.path 0)) (hxy : x ≠ y)
    (hJ : IsGraphPathWithEnds S.G J x a) (hK : IsGraphPathWithEnds S.G K y b)
    (hJi : Disjoint (V(J) \ {x, a}) L.frame)
    (hKi : Disjoint (V(K) \ {y, b}) L.frame)
    (ha : L.MiddleContact 1 (Fin.last k) a) (hb : L.MiddleContact 1 (Fin.last k) b) :
    ∃ (C X Y R M : Graph V E) (w f g : V),
      ((f = L.left 0 ∧ g = L.right 0) ∨ (f = L.right 0 ∧ g = L.left 0)) ∧
      IsGraphCircuit S.G C ∧ IsGraphPathWithEnds (L.path 0) M x y ∧ V(C) ∩ V(L.path 0) = V(M) ∧
      x ≠ w ∧ y ≠ w ∧ V(C) ∩ L.ordinaryFrame ⊆ {x, y, w} ∧
      X ≤ L.path 0 ∧ Y ≤ L.path 0 ∧
      IsFromToPathWithEnds S.G X L.ordinaryFrame V(C) f x ∧
      IsFromToPathWithEnds S.G Y L.ordinaryFrame V(C) g y ∧
      IsFromToPathWithEnds S.G R L.ordinaryFrame V(C) a w ∧
      Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) ∧
      (IsTriangle S.G C → ∃ e₁ e₂ e₃, J.IsLink e₁ x w ∧ K.IsLink e₂ y w ∧ M.IsLink e₃ x y ∧
        e₁ ∈ E(C) ∧ e₂ ∈ E(C) ∧ e₃ ∈ E(C)) := by
  obtain ⟨hJP, hJF, haF⟩ := Leap.IsExposurePath.frame_intersections hk ⟨hx, hJ, hJi, ha⟩
  obtain ⟨hKP, hKF, _⟩ := Leap.IsExposurePath.frame_intersections hk ⟨hy, hK, hKi, hb⟩
  have hmeet : (V(K) ∩ V(J)).Nonempty :=
    not_disjoint_iff_nonempty_inter.mp (fun hd =>
      L.not_disjoint_central_contacts hk hno hx hy hJ hK hJi hKi ha hb hd.symm)
  exact three_spokes_of_intersecting_exposures (L.bump 0).1.1 (Or.inl (L.bump 0).1.2.2.1)
    (Or.inl (L.bump 0).1.2.2.2) L.crossing_inter_ordinaryFrame hJ hK hJP hKP hJF hKF haF hxy hmeet

private theorem circuit_vertex_card_eq_edge_card {G C : Graph V E} (hC : IsGraphCircuit G C) :
    V(C).ncard = E(C).ncard := by
  classical
  obtain ⟨_, u, W, hW, hpos, hV, hE⟩ := hC
  have card {α : Type} {l : List α} (hl : l.Nodup) : {a | a ∈ l}.ncard = l.length := by
    have hset : {a | a ∈ l} = (↑l.toFinset : Set α) := by ext a; simp
    rw [hset, ncard_coe_finset, List.card_toFinset, List.dedup_eq_self.mpr hl]
  have htail : {x | x ∈ W.support} = {x | x ∈ W.support.tail} := by
    cases W with
    | nil => simp [GraphWalk.length] at hpos
    | cons _ Q =>
      ext x
      change x ∈ u :: Q.support ↔ x ∈ Q.support
      refine ⟨?_, List.mem_cons_of_mem _⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Q.end_mem_support
      · exact hx
  rw [hV, htail, card hW.1, hE, card hW.2, List.length_tail,
    GraphMinor.GM11.length_support, Nat.add_sub_cancel, GraphWalk.length]

/-- The triangle case of the circuit construction is destroyed if one
of its two exposure edges is deleted and its endpoint still has an
exposure. The replacement produces a circuit with at least four
vertices and three frame spokes, as required for a diverse leap. -/
theorem Leap.diverse_frame_of_replacement_exposure {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    (hsimple : S.G.Simple) (hno : ¬ HasSocietyObstruction S)
    {J K : Graph V E} {x y w a b : V} {e f : E}
    (hx : x ∈ V(L.path 0)) (hy : y ∈ V(L.path 0)) (hxy : x ≠ y)
    (hJ : IsGraphPathWithEnds S.G J x a) (hK : IsGraphPathWithEnds S.G K y b)
    (hJi : Disjoint (V(J) \ {x, a}) L.frame) (hKi : Disjoint (V(K) \ {y, b}) L.frame)
    (ha : L.MiddleContact 1 (Fin.last k) a) (hb : L.MiddleContact 1 (Fin.last k) b)
    (he : J.IsLink e x w) (hf : S.G.IsLink f y w) (hdelete : f ∉ E(K)) :
    ∃ (C X Y R : Graph V E) (p q w' : V),
      ((p = L.left 0 ∧ q = L.right 0) ∨ (p = L.right 0 ∧ q = L.left 0)) ∧
      IsGraphCircuit S.G C ∧ 4 ≤ V(C).ncard ∧ V(C) ∩ L.ordinaryFrame ⊆ {x, y, w'} ∧
      IsFromToPathWithEnds S.G X L.ordinaryFrame V(C) p x ∧
      IsFromToPathWithEnds S.G Y L.ordinaryFrame V(C) q y ∧
      IsFromToPathWithEnds S.G R L.ordinaryFrame V(C) a w' ∧
      Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) := by
  obtain ⟨C, X, Y, R, _, w', p, q, hpq, hC, _, _, hxw, hyw, hCF, _, _,
    hX, hY, hR, hXY, hXR, hYR, htriangle⟩ :=
    L.three_spokes_of_exposed_vertices hk hno hx hy hxy hJ hK hJi hKi ha hb
  refine ⟨C, X, Y, R, p, q, w', hpq, hC, ?_, hCF, hX, hY, hR, hXY, hXR, hYR⟩
  have hnt : ¬ IsTriangle S.G C := by
    intro ht
    obtain ⟨e', f', _, he', hf', _, _, _, _⟩ := htriangle ht
    have hw : w' = w :=
      GraphMinor.GM16.path_start_neighbors_subsingleton hJ ⟨e', he'⟩ ⟨e, he⟩
    exact hdelete ((hsimple.eq_of_isLink (hw ▸ hf'.mono hK.le) hf) ▸ hf'.edge_mem)
  have hsub : ({x, y, w'} : Set V) ⊆ V(C) := by
    rintro z (rfl | rfl | rfl)
    · exact hX.right_mem_Y
    · exact hY.right_mem_Y
    · exact hR.right_mem_Y
  have hcard := ncard_le_ncard hsub (S.finite_V.subset hC.1.vertexSet_mono)
  rw [ncard_insert_of_notMem (by simp [hxy, hxw]), ncard_pair hyw] at hcard
  have hne : V(C).ncard ≠ 3 := fun eq => hnt ⟨hC, (circuit_vertex_card_eq_edge_card hC).symm.trans eq⟩
  omega

/-- A diverse leap admits a circuit of at least four vertices with
disjoint spokes to the crossing feet and the middle region. -/
def Leap.IsDiverse {k : ℕ} (L : Leap S k) : Prop :=
  ∃ (C X Y R : Graph V E) (x y w a : V),
    IsGraphCircuit S.G C ∧ 4 ≤ V(C).ncard ∧ V(C) ∩ L.ordinaryFrame ⊆ {x, y, w} ∧
    IsFromToPathWithEnds S.G X L.ordinaryFrame V(C) (L.left 0) x ∧
    IsFromToPathWithEnds S.G Y L.ordinaryFrame V(C) (L.right 0) y ∧
    IsFromToPathWithEnds S.G R L.ordinaryFrame V(C) a w ∧
    L.MiddleContact 1 (Fin.last k) a ∧
    Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R)

private theorem Leap.isDiverse_of_spokes {k : ℕ} (L : Leap S k)
    {C X Y R : Graph V E} {x y w a p q : V}
    (hpq : (p = L.left 0 ∧ q = L.right 0) ∨ (p = L.right 0 ∧ q = L.left 0))
    (hC : IsGraphCircuit S.G C) (hnt : ¬ IsTriangle S.G C)
    (hCF : V(C) ∩ L.ordinaryFrame ⊆ {x, y, w})
    (hX : IsFromToPathWithEnds S.G X L.ordinaryFrame V(C) p x)
    (hY : IsFromToPathWithEnds S.G Y L.ordinaryFrame V(C) q y)
    (hR : IsFromToPathWithEnds S.G R L.ordinaryFrame V(C) a w)
    (ha : L.MiddleContact 1 (Fin.last k) a)
    (hXY : Disjoint V(X) V(Y)) (hXR : Disjoint V(X) V(R)) (hYR : Disjoint V(Y) V(R)) :
    L.IsDiverse := by
  have hxy : x ≠ y := fun e => Set.disjoint_left.mp hXY hX.1.right_mem (e.symm ▸ hY.1.right_mem)
  have hxw : x ≠ w := fun e => Set.disjoint_left.mp hXR hX.1.right_mem (e.symm ▸ hR.1.right_mem)
  have hyw : y ≠ w := fun e => Set.disjoint_left.mp hYR hY.1.right_mem (e.symm ▸ hR.1.right_mem)
  have hsub : ({x, y, w} : Set V) ⊆ V(C) := by
    rintro z (rfl | rfl | rfl)
    · exact hX.right_mem_Y
    · exact hY.right_mem_Y
    · exact hR.right_mem_Y
  have hcard := ncard_le_ncard hsub (S.finite_V.subset hC.1.vertexSet_mono)
  rw [ncard_insert_of_notMem (by simp [hxy, hxw]), ncard_pair hyw] at hcard
  have hn : V(C).ncard ≠ 3 := fun e =>
    hnt ⟨hC, (circuit_vertex_card_eq_edge_card hC).symm.trans e⟩
  have hlarge : 4 ≤ V(C).ncard := by omega
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨C, X, Y, R, x, y, w, a, hC, hlarge, hCF, hX, hY, hR, ha, hXY, hXR, hYR⟩
  · rw [show ({x, y, w} : Set V) = {y, x, w} from insert_comm x y {w}] at hCF
    exact ⟨C, Y, X, R, y, x, w, a, hC, hlarge, hCF, hY, hX, hR, ha, hXY.symm, hYR, hXR⟩

/-- Three distinct exposure starts give a diverse leap. The construction
also permits a crossing foot to be an exposure start. -/
theorem Leap.isDiverse_of_three_exposures {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {J K Q : Graph V E} {x y z a b c : V}
    (hJ : L.IsExposurePath J x a) (hK : L.IsExposurePath K y b) (hQ : L.IsExposurePath Q z c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    L.IsDiverse := by
  have meet {D T : Graph V E} {p q r t : V}
      (hD : L.IsExposurePath D p q) (hT : L.IsExposurePath T r t) :
      (V(D) ∩ V(T)).Nonempty :=
    not_disjoint_iff_nonempty_inter.mp (L.not_disjoint_central_contacts hk hno
      hD.start hT.start hD.path hT.path hD.interior hT.interior hD.contact hT.contact)
  obtain ⟨C, X, Y, R, p, q, r, w, s, t, hpq, hr, hC, hnt, hCF, hX, hY, hR, hXY, hXR, hYR⟩ :=
    nontriangle_frame_of_three_contacts (L.bump 0).1.1 (Or.inl (L.bump 0).1.2.2.1)
      (Or.inl (L.bump 0).1.2.2.2) L.crossing_inter_ordinaryFrame
      ⟨hJ.path, hJ.frame_intersections hk⟩ ⟨hK.path, hK.frame_intersections hk⟩
      ⟨hQ.path, hQ.frame_intersections hk⟩ hxy hxz hyz (meet hK hJ) (meet hQ hJ) (meet hQ hK)
  have hr' : L.MiddleContact 1 (Fin.last k) r := by
    rcases hr with rfl | rfl | rfl
    · exact hJ.contact
    · exact hK.contact
    · exact hQ.contact
  exact L.isDiverse_of_spokes hpq hC hnt hCF hX hY hR hr' hXY hXR hYR

private theorem Leap.isDiverse_of_replacement_exposure {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    (hsimple : S.G.Simple) (hno : ¬ HasSocietyObstruction S) {J K : Graph V E} {x y a b w : V}
    {e f : E} (hJ : L.IsExposurePath J x a) (hK : L.IsExposurePath K y b)
    (hxy : x ≠ y) (he : J.IsLink e x w) (hf : S.G.IsLink f y w) (hfK : f ∉ E(K)) :
    L.IsDiverse := by
  obtain ⟨C, X, Y, R, p, q, w', hpq, hC, hc, hCF, hX, hY, hR, hXY, hXR, hYR⟩ :=
    L.diverse_frame_of_replacement_exposure hk hsimple hno hJ.start hK.start hxy hJ.path hK.path
      hJ.interior hK.interior hJ.contact hK.contact he hf hfK
  have hnt : ¬ IsTriangle S.G C := fun ht => by
    have hsize := (circuit_vertex_card_eq_edge_card hC).trans ht.2
    omega
  exact L.isDiverse_of_spokes hpq hC hnt hCF hX hY hR hJ.contact hXY hXR hYR

/-- Without a diverse frame, the two edges from the crossing bump to
the third vertex of an exposure triangle meet every exposure path.
Each such path starts at the crossing end of the edge it uses. -/
theorem Leap.exposures_use_triangle_edges {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    (hsimple : S.G.Simple) (hno : ¬ HasSocietyObstruction S) (hdiv : ¬ L.IsDiverse)
    {J K Q : Graph V E} {x y z a b c w : V} {e f : E}
    (hJ : L.IsExposurePath J x a) (hK : L.IsExposurePath K y b) (hxy : x ≠ y)
    (he : J.IsLink e x w) (hf : K.IsLink f y w) (hQ : L.IsExposurePath Q z c) :
    (z = x ∧ e ∈ E(Q)) ∨ (z = y ∧ f ∈ E(Q)) := by
  by_cases hzx : z = x
  · subst z
    refine Or.inl ⟨rfl, ?_⟩
    by_contra h
    exact hdiv (L.isDiverse_of_replacement_exposure hk hsimple hno hK hQ
      hxy.symm hf (he.mono hJ.path.le) h)
  by_cases hzy : z = y
  · subst z
    refine Or.inr ⟨rfl, ?_⟩
    by_contra h
    exact hdiv (L.isDiverse_of_replacement_exposure hk hsimple hno hJ hQ
      hxy he (hf.mono hK.path.le) h)
  exact (hdiv (L.isDiverse_of_three_exposures hk hno hJ hK hQ hxy
    (fun e => hzx e.symm) (fun e => hzy e.symm))).elim

/-- In the absence of diversity, the circuit obtained from two
exposures is a triangle, and no exposure path survives its edge deletion. -/
theorem Leap.triangle_meets_all_exposures {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    (hsimple : S.G.Simple) (hno : ¬ HasSocietyObstruction S) (hdiv : ¬ L.IsDiverse)
    {J K : Graph V E} {x y a b : V}
    (hJ : L.IsExposurePath J x a) (hK : L.IsExposurePath K y b) (hxy : x ≠ y) :
    ∃ (C X Y R M : Graph V E) (w p q : V),
      ((p = L.left 0 ∧ q = L.right 0) ∨ (p = L.right 0 ∧ q = L.left 0)) ∧
      IsTriangle S.G C ∧ IsGraphPathWithEnds (L.path 0) M x y ∧ V(C) ∩ V(L.path 0) = V(M) ∧
      V(C) ∩ L.ordinaryFrame ⊆ {x, y, w} ∧
      X ≤ L.path 0 ∧ Y ≤ L.path 0 ∧
      IsFromToPathWithEnds S.G X L.ordinaryFrame V(C) p x ∧
      IsFromToPathWithEnds S.G Y L.ordinaryFrame V(C) q y ∧
      IsFromToPathWithEnds S.G R L.ordinaryFrame V(C) a w ∧
      Disjoint V(X) V(Y) ∧ Disjoint V(X) V(R) ∧ Disjoint V(Y) V(R) ∧
      ∃ e f, J.IsLink e x w ∧ K.IsLink f y w ∧ e ∈ E(C) ∧ f ∈ E(C) ∧
        ∀ (Q : Graph V E) (z c : V), L.IsExposurePath Q z c →
          (z = x ∧ e ∈ E(Q)) ∨ (z = y ∧ f ∈ E(Q)) := by
  obtain ⟨C, X, Y, R, M, w, p, q, hpq, hC, hM, hCM, _, _, hCF, hx, hy,
    hX, hY, hR, hXY, hXR, hYR, ht⟩ :=
    L.three_spokes_of_exposed_vertices hk hno hJ.start hK.start hxy hJ.path hK.path
      hJ.interior hK.interior hJ.contact hK.contact
  have htri : IsTriangle S.G C := by
    by_contra hnt
    exact hdiv (L.isDiverse_of_spokes hpq hC hnt hCF hX hY hR hJ.contact hXY hXR hYR)
  obtain ⟨e, f, _, he, hf, _, heC, hfC, _⟩ := ht htri
  exact ⟨C, X, Y, R, M, w, p, q, hpq, htri, hM, hCM, hCF, hx, hy, hX, hY, hR,
    hXY, hXR, hYR, e, f, he, hf, heC, hfC,
    fun _ _ _ hQ => L.exposures_use_triangle_edges hk hsimple hno hdiv hJ hK hxy he hf hQ⟩

end Paper2.ExtKNTW18Leaps
