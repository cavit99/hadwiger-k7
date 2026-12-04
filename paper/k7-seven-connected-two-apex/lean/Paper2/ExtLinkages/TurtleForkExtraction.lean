module

public import Paper2.ExtLinkages.TurtleFork
public import Paper2.ExtLinkages.TargetWidth
import Paper2.ExtLinkages.FiniteSocieties
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section4a
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10
import GraphMinor.GM09.Section10g
import GraphMinor.GM07.CuffSegments
import GraphMinor.Kruskal.ForestSimple
import GraphMinor.Mader.Circuits

/-! Extract the surviving boundary paths of a chord through the two
arms of a turtle whose fork attaches to opposite legs. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11 GraphMinor.Surface

/-- A path crossed by a disjoint boundary path leaves a rural
neighbourhood. -/
theorem crossed_boundary_path_leaves_neighborhood {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N) (hrural : N.IsRural)
    {P R : Graph V E} {x y z t : V} (hP : S.IsOmegaPathWithEnds P x y)
    (hR : S.IsOmegaPathWithEnds R z t) (hd : Disjoint V(P) V(R))
    (hc : S.Ω.Crosses x y z t) : ¬ P ≤ N.G := by
  intro hle
  exact (isSeparatingOmegaPath_of_isRural hcomp hrural hle ⟨x, y, hP⟩).2
    ⟨R, hd.symm, z, t, x, y, hR, hP, hc.symm⟩

private theorem union_le_of_parts_le {V E : Type} {G H X Y : Graph V E}
    (hXG : X ≤ G) (hYG : Y ≤ G) (hXH : X ≤ H) (hYH : Y ≤ H) :
    subgraphUnion G X Y ≤ H := by
  refine ⟨union_subset hXH.vertexSet_mono hYH.vertexSet_mono, ?_⟩
  intro e x y h
  rcases (subgraphUnion_isLink hXG hYG).mp h with hl | hr
  · exact hl.mono hXH
  · exact hr.mono hYH

private theorem forest_path_edge_subset {V E : Type} {F P Q : Graph V E} {x y : V}
    (hF : IsGraphForest F) (hP : IsGraphPathWithEnds F P x y)
    (hQ : IsGraphPathWithEnds F Q x y) : E(P) ⊆ E(Q) := by
  intro e he
  by_contra hne
  obtain ⟨hPF, WP, hWP, _, hEP⟩ := hP
  obtain ⟨hQF, WQ, _, _, hEQ⟩ := hQ
  obtain ⟨U, hsU, heU⟩ := exists_walk_up_of_le hPF WP
  obtain ⟨W, _, heW⟩ := exists_walk_up_of_le hQF WQ
  have hU : U.IsSimple := by
    unfold GraphWalk.IsSimple
    rwa [hsU]
  have heU' : e ∈ U.edges := by
    rw [hEP] at he
    exact heU.symm ▸ he
  have heW' : e ∉ W.edges := by
    intro h
    apply hne
    rw [hEQ]
    exact heW ▸ h
  obtain ⟨s, t, I, hlink, J, hsplit⟩ := GraphMinor.GM07.exists_split_at_edge U heU'
  have hnd : (I.edges ++ e :: J.edges).Nodup := by
    simpa only [hsplit, GraphWalk.edges_append, GraphWalk.edges_cons] using hU.edges_nodup
  have heI : e ∉ I.edges := fun h => List.disjoint_of_nodup_append hnd h List.mem_cons_self
  have heJ : e ∉ J.edges := (List.nodup_cons.mp (List.nodup_append'.mp hnd).2.1).1
  let K := I.reverse.append (W.append J.reverse)
  have heK : e ∉ K.edges := by
    simp [K, GraphWalk.edges_append, GraphWalk.edges_reverse, heI, heW', heJ]
  obtain ⟨K', hK', _, heK'⟩ := exists_isSimple_subwalk K
  have hc : (GraphWalk.cons hlink.symm K').IsSimpleClosed := by
    refine ⟨hK', ?_⟩
    rw [GraphWalk.edges_cons, List.nodup_cons]
    exact ⟨fun h => heK (heK' e h), hK'.edges_nodup⟩
  have hlen := hF t (GraphWalk.cons hlink.symm K') hc
  simp at hlen

/-- The two ends determine a path subgraph in a labelled forest. -/
theorem graph_path_unique_in_forest {V E : Type} {F P Q : Graph V E} {x y : V}
    (hF : IsGraphForest F) (hP : IsGraphPathWithEnds F P x y)
    (hQ : IsGraphPathWithEnds F Q x y) : P = Q := by
  have hcompat := Compatible.of_le_le hP.le hQ.le
  by_cases hxy : x = y
  · subst y
    exact hcompat.ext (hP.eq_of_same_ends.1.trans hQ.eq_of_same_ends.1.symm)
      (hP.eq_of_same_ends.2.trans hQ.eq_of_same_ends.2.symm)
  have he := forest_path_edge_subset hF hP hQ
  apply hQ.eq_of_le_of_same_ends hP (hcompat.le_iff.mpr ⟨?_, he⟩)
  intro z hz
  obtain ⟨_, _, _, hl⟩ := hP.exists_inc_of_mem_of_ne hxy hz
  exact ((hQ.le.isLink_iff (he hl.edge_mem)).mpr (hl.mono hP.le)).left_mem

/-- The graph of a path has no circuit. -/
theorem path_is_graph_forest {V E : Type} {G P : Graph V E} {x y : V}
    (hP : IsGraphPathWithEnds G P x y) : IsGraphForest P := by
  rw [GraphMinor.Mader.isGraphForest_iff_no_circuit]
  rintro ⟨C, hC⟩
  obtain ⟨e, he⟩ := hC.edgeSet_nonempty
  obtain ⟨v, w, hvw⟩ := C.exists_isLink_of_mem_edgeSet he
  have hvw' : v ≠ w := by
    intro h
    subst w
    exact hP.not_isLoopAt (hC.1.edgeSet_mono he) v (hvw.mono (hC.1.trans hP.le))
  obtain ⟨A, B, hAC, hBC, hA, hB, hE, _, _, hd, _⟩ :=
    hC.exists_two_paths hvw.left_mem hvw.right_mem hvw'
  have heq : A = B := eq_of_isGraphPathWithEnds_le hP (hA.mono hP.le) (hAC.trans hC.1)
    (hB.mono hP.le) (hBC.trans hC.1)
  obtain ⟨f, hf⟩ := hE
  exact disjoint_left.mp hd hf (heq ▸ hf)

/-- Gluing two labelled forests along at most one vertex preserves
acyclicity. This applies to a path arm meeting a piece at its attachment. -/
theorem graph_forest_subgraph_union_of_inter_subset_singleton {V E : Type} {G A B : Graph V E}
    {w : V} (hA : A ≤ G) (hB : B ≤ G) (hFA : IsGraphForest A) (hFB : IsGraphForest B)
    (hI : V(A) ∩ V(B) ⊆ {w}) : IsGraphForest (subgraphUnion G A B) := by
  classical
  let _ : A.Loopless := GraphMinor.Kruskal.forest_loopless hFA
  let _ : B.Loopless := GraphMinor.Kruskal.forest_loopless hFB
  have hdAB : Disjoint E(A) E(B) := by
    refine disjoint_left.mpr fun e heA heB => ?_
    obtain ⟨u, v, huv⟩ := A.exists_isLink_of_mem_edgeSet heA
    have huvB := (hB.isLink_iff heB).mpr (huv.mono hA)
    exact huv.ne ((mem_singleton_iff.mp (hI ⟨huv.left_mem, huvB.left_mem⟩)).trans
      (mem_singleton_iff.mp (hI ⟨huv.right_mem, huvB.right_mem⟩)).symm)
  let H := subgraphUnion G A B
  have hsep : IsGraphSeparation H A B :=
    ⟨le_subgraphUnion_left hA hB, le_subgraphUnion_right hA hB, rfl,
      (edgeSet_subgraphUnion hA hB).symm, hdAB⟩
  rw [GraphMinor.Mader.isGraphForest_iff_no_circuit]
  rintro ⟨C, hC⟩
  have hc : (V(C) ∩ (V(A) ∩ V(B))).ncard ≤ 1 := by
    have hsub : V(C) ∩ (V(A) ∩ V(B)) ⊆ {w} := inter_subset_right.trans hI
    exact (ncard_le_ncard hsub (finite_singleton _)).trans (by simp)
  have hside : V(C) ⊆ V(A) ∨ V(C) ⊆ V(B) := by
    by_contra hn
    obtain ⟨x, hx, hxA⟩ := not_subset.mp (not_or.mp hn).1
    obtain ⟨y, hy, hyB⟩ := not_subset.mp (not_or.mp hn).2
    obtain ⟨P, _, hP, hd⟩ := exists_path_in_circuit_avoiding_of_ncard_le_one hC hc hx hy
      (fun h => hxA h.1) (fun h => hyB h.2)
    rcases le_or_le_of_isGraphPathWithEnds hsep hP (hd.mono_left sdiff_subset) with hPA | hPB
    · exact hxA (hPA.vertexSet_mono hP.left_mem)
    · exact hyB (hPB.vertexSet_mono hP.right_mem)
  have halt {X Y : Graph V E} (hXY : V(X) ∩ V(Y) ⊆ {w}) [Y.Loopless]
      (hXC : V(C) ⊆ V(X))
      (hlinks : ∀ {e u v}, H.IsLink e u v → X.IsLink e u v ∨ Y.IsLink e u v) : C ≤ X := by
    refine ⟨hXC, fun e u v h => ?_⟩
    rcases hlinks (h.mono hC.1) with hX | hY
    · exact hX
    · exact (hY.ne ((mem_singleton_iff.mp (hXY ⟨hXC h.left_mem, hY.left_mem⟩)).trans
        (mem_singleton_iff.mp (hXY ⟨hXC h.right_mem, hY.right_mem⟩)).symm)).elim
  rcases hside with hCA | hCB
  · exact (GraphMinor.Mader.isGraphForest_iff_no_circuit _).mp hFA
      ⟨C, (halt hI hCA fun h => (subgraphUnion_isLink hA hB).mp h), hC.2⟩
  · exact (GraphMinor.Mader.isGraphForest_iff_no_circuit _).mp hFB
      ⟨C, (halt (inter_comm V(A) V(B) ▸ hI) hCB fun h => ((subgraphUnion_isLink hA hB).mp h).symm), hC.2⟩

/-- Assemble the component containing both legs of an opposite-leg fork.
The neck is disjoint, and the only contacts with the old boundary are the
four leg toes and the single body start. -/
theorem opposite_leg_fork_component {V E : Type} {S : Society V E}
    {L₀ L₁ K A B C : Graph V E} {u₀ u₁ v₀ v₁ a w p q : V}
    (hL₀ : IsBump S L₀ u₀ v₀) (hL₁ : IsBump S L₁ u₁ v₁) (hd : Disjoint V(L₀) V(L₁))
    (hA : IsGraphPathWithEnds S.G A w a) (hB : IsGraphPathWithEnds S.G B w p)
    (hC : IsGraphPathWithEnds S.G C w q)
    (hAB : V(A) ∩ V(B) = {w}) (hAC : V(A) ∩ V(C) = {w}) (hBC : V(B) ∩ V(C) = {w})
    (hApure : V(A) ∩ S.Ω.bar ⊆ {a}) (hBpure : V(B) ∩ S.Ω.bar ⊆ {w, p})
    (hCpure : V(C) ∩ S.Ω.bar ⊆ {w, q})
    (hAL₀ : Disjoint V(A) V(L₀)) (hAL₁ : Disjoint V(A) V(L₁))
    (hBL₀ : V(B) ∩ V(L₀) = {p}) (hBL₁ : Disjoint V(B) V(L₁))
    (hCL₀ : Disjoint V(C) V(L₀)) (hCL₁ : V(C) ∩ V(L₁) = {q})
    (hKL₀ : Disjoint V(K) V(L₀)) (hKL₁ : Disjoint V(K) V(L₁))
    (hKA : Disjoint V(K) V(A)) (hKB : Disjoint V(K) V(B)) (hKC : Disjoint V(K) V(C)) :
    ∃ F : Graph V E, F ≤ S.G ∧ IsGraphForest F ∧ Disjoint V(F) V(K) ∧
      V(F) ∩ S.Ω.bar ⊆ ({u₀, v₀} : Set V) ∪ {u₁, v₁} ∪ {a} ∧
      L₀ ≤ F ∧ L₁ ≤ F ∧ A ≤ F ∧ B ≤ F ∧ C ≤ F := by
  let X := subgraphUnion S.G B L₀
  let Y := subgraphUnion S.G C L₁
  let R := subgraphUnion S.G X Y
  let F := subgraphUnion S.G R A
  have hX := subgraphUnion_le hB.le hL₀.1.1.le
  have hY := subgraphUnion_le hC.le hL₁.1.1.le
  have hR := subgraphUnion_le hX hY
  have hXf : IsGraphForest X := graph_forest_subgraph_union_of_inter_subset_singleton
    hB.le hL₀.1.1.le (path_is_graph_forest hB) (path_is_graph_forest hL₀.1.1) hBL₀.subset
  have hYf : IsGraphForest Y := graph_forest_subgraph_union_of_inter_subset_singleton
    hC.le hL₁.1.1.le (path_is_graph_forest hC) (path_is_graph_forest hL₁.1.1) hCL₁.subset
  have hXY : V(X) ∩ V(Y) ⊆ {w} := by
    rintro z ⟨hzB | hz₀, hzC | hz₁⟩
    · exact hBC ▸ ⟨hzB, hzC⟩
    · exact (disjoint_left.mp hBL₁ hzB hz₁).elim
    · exact (disjoint_left.mp hCL₀ hzC hz₀).elim
    · exact (disjoint_left.mp hd hz₀ hz₁).elim
  have hRA : V(R) ∩ V(A) ⊆ {w} := by
    rintro z ⟨(hzB | hz₀) | (hzC | hz₁), hzA⟩
    · exact hAB ▸ ⟨hzA, hzB⟩
    · exact (disjoint_left.mp hAL₀ hzA hz₀).elim
    · exact hAC ▸ ⟨hzA, hzC⟩
    · exact (disjoint_left.mp hAL₁ hzA hz₁).elim
  have hRf : IsGraphForest R := graph_forest_subgraph_union_of_inter_subset_singleton hX hY hXf hYf hXY
  have hXF := (le_subgraphUnion_left hX hY).trans (le_subgraphUnion_left hR hA.le)
  have hYF := (le_subgraphUnion_right hX hY).trans (le_subgraphUnion_left hR hA.le)
  refine ⟨F, subgraphUnion_le hR hA.le,
    graph_forest_subgraph_union_of_inter_subset_singleton hR hA.le hRf (path_is_graph_forest hA) hRA,
    ?_, ?_, (le_subgraphUnion_right hB.le hL₀.1.1.le).trans hXF,
    (le_subgraphUnion_right hC.le hL₁.1.1.le).trans hYF, le_subgraphUnion_right hR hA.le,
    (le_subgraphUnion_left hB.le hL₀.1.1.le).trans hXF, (le_subgraphUnion_left hC.le hL₁.1.1.le).trans hYF⟩
  · exact (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hKB, hKL₀⟩, disjoint_union_right.mpr ⟨hKC, hKL₁⟩⟩, hKA⟩).symm
  · have hp : p ∈ V(L₀) := (hBL₀.symm ▸ mem_singleton p : p ∈ V(B) ∩ V(L₀)).2
    have hq : q ∈ V(L₁) := (hCL₁.symm ▸ mem_singleton q : q ∈ V(C) ∩ V(L₁)).2
    rintro z ⟨((hzB | hz₀) | (hzC | hz₁)) | hzA, hzbar⟩
    · rcases hBpure ⟨hzB, hzbar⟩ with rfl | rfl
      · exact Or.inr (hApure ⟨hA.left_mem, hzbar⟩)
      · exact Or.inl (Or.inl (hL₀.2 ⟨hp, hzbar⟩))
    · exact Or.inl (Or.inl (hL₀.2 ⟨hz₀, hzbar⟩))
    · rcases hCpure ⟨hzC, hzbar⟩ with rfl | rfl
      · exact Or.inr (hApure ⟨hA.left_mem, hzbar⟩)
      · exact Or.inl (Or.inr (hL₁.2 ⟨hq, hzbar⟩))
    · exact Or.inl (Or.inr (hL₁.2 ⟨hz₁, hzbar⟩))
    · exact Or.inr (hApure ⟨hzA, hzbar⟩)

/-- Trimming at the common junction leaves the original starts as
boundary vertices only on the arm leading to the surviving start. -/
theorem turtle_trimmed_arms_boundary {V E : Type} {S : Society V E}
    {Q : Fin 2 → Graph V E} {a b : Fin 2 → V} {w : V} {A B C : Graph V E}
    (hQ : ∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i))
    (hQpure : ∀ i, V(Q i) ∩ S.Ω.bar ⊆ {a i, b i})
    (hA : IsGraphPathWithEnds S.G A w (a 1)) (hB : IsGraphPathWithEnds S.G B w (b 0))
    (hC : IsGraphPathWithEnds S.G C w (b 1)) (hAQ : A ≤ Q 1) (hBQ : B ≤ Q 0) (hCQ : C ≤ Q 1)
    (hw : w ≠ b 1) (hAC : V(A) ∩ V(C) = {w}) :
    V(A) ∩ S.Ω.bar ⊆ {a 1} ∧ V(B) ∩ S.Ω.bar ⊆ {w, b 0} ∧ V(C) ∩ S.Ω.bar ⊆ {w, b 1} := by
  have hA' : b 1 ∉ V(A) := by
    intro h
    exact hw.symm (mem_singleton_iff.mp (hAC ▸ ⟨h, hC.right_mem⟩))
  have hitB : a 0 ∈ V(B) → a 0 = w := by
    intro ha
    obtain ⟨P, R, _, hR, hPends, hRends, _, hPR, _⟩ :=
      (hQ 0).exists_split_at (hBQ.vertexSet_mono hB.left_mem)
    have heq : B = R := eq_of_isGraphPathWithEnds_le (hQ 0) hB hBQ
      (hRends.mono (hQ 0).le) hR
    exact mem_singleton_iff.mp (hPR ▸ ⟨hPends.left_mem, heq ▸ ha⟩)
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz, hzbar⟩
    rcases hQpure 1 ⟨hAQ.vertexSet_mono hz, hzbar⟩ with rfl | rfl
    · exact mem_singleton _
    · exact (hA' hz).elim
  · rintro z ⟨hz, hzbar⟩
    rcases hQpure 0 ⟨hBQ.vertexSet_mono hz, hzbar⟩ with rfl | rfl
    · exact Or.inl (hitB hz)
    · exact Or.inr rfl
  · rintro z ⟨hz, hzbar⟩
    rcases hQpure 1 ⟨hCQ.vertexSet_mono hz, hzbar⟩ with rfl | rfl
    · exact Or.inl (mem_singleton_iff.mp (hAC ▸ ⟨hA.right_mem, hz⟩))
    · exact Or.inr rfl

/-- For a proper outer chord connecting selected toes of opposite legs,
split the legs at their junctions with the fork. Uniqueness of paths in
the target identifies the chord, preserving the other two leg ends, the
fork's start and the neck as disjoint paths on the retained side. -/
theorem turtle_opposite_leg_fork_tails_of_chord
    {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    {F J L₀ L₁ K A B C : Graph V E} {x y z₀ z₁ n₀ n₁ p q w a : V}
    (hcomp : S.IsComposition T N) (hrural : N.IsRural)
    (hunique : ∀ {Q R : Graph V E}, IsGraphPathWithEnds F Q x y →
      IsGraphPathWithEnds F R x y → Q = R)
    (hJF : J ≤ F) (hJ : IsGraphPathWithEnds N.G J x y)
    (hL₀ : IsBump S L₀ x z₀) (hL₁ : IsBump S L₁ y z₁)
    (hL₀F : L₀ ≤ F) (hL₁F : L₁ ≤ F)
    (hlegs : S.Ω.Crosses x z₀ y z₁) (hdL : Disjoint V(L₀) V(L₁))
    (hK : IsBump S K n₀ n₁) (hbody : S.Ω.Crosses n₀ n₁ x a)
    (hA : IsGraphPathWithEnds S.G A w a)
    (hB : IsGraphPathWithEnds S.G B w p) (hBF : B ≤ F)
    (hC : IsGraphPathWithEnds S.G C w q) (hCF : C ≤ F)
    (hAB : V(A) ∩ V(B) = {w}) (hAC : V(A) ∩ V(C) = {w}) (hBC : V(B) ∩ V(C) = {w})
    (hApure : V(A) ∩ S.Ω.bar ⊆ {a})
    (hAL₀ : Disjoint V(A) V(L₀)) (hAL₁ : Disjoint V(A) V(L₁))
    (hBL₀ : V(B) ∩ V(L₀) = {p}) (hBL₁ : Disjoint V(B) V(L₁))
    (hCL₀ : Disjoint V(C) V(L₀)) (hCL₁ : V(C) ∩ V(L₁) = {q})
    (hKL₀ : Disjoint V(K) V(L₀)) (hKL₁ : Disjoint V(K) V(L₁))
    (hKA : Disjoint V(K) V(A)) (hKB : Disjoint V(K) V(B)) (hKC : Disjoint V(K) V(C)) :
    ∃ (J₀ J₁ : Graph V E) (P₀ : TurtleForkTail S N J p z₀)
      (P₁ : TurtleForkTail S N J q z₁) (P₂ : TurtleForkTail S N J w a)
      (P₃ : TurtleForkTail S N J n₀ n₁),
      IsGraphPathWithEnds N.G J₀ x w ∧ IsGraphPathWithEnds N.G J₁ w y ∧
      J₀ ≤ J ∧ J₁ ≤ J ∧ y ∉ V(J₀) ∧ x ∉ V(J₁) ∧ p ∈ V(J₀) ∧ q ∈ V(J₁) ∧
      Pairwise (fun i j : Fin 4 => Disjoint
        V((![P₀.path, P₁.path, P₂.path, P₃.path] : Fin 4 → Graph V E) i)
        V((![P₀.path, P₁.path, P₂.path, P₃.path] : Fin 4 → Graph V E) j)) := by
  have hp : p ∈ V(L₀) := (hBL₀.symm ▸ mem_singleton p : p ∈ V(B) ∩ V(L₀)).2
  have hq : q ∈ V(L₁) := (hCL₁.symm ▸ mem_singleton q : q ∈ V(C) ∩ V(L₁)).2
  obtain ⟨X, X', hXL, hX'L, hX, hX', hXunion, hXX', _⟩ := hL₀.1.1.exists_split_at hp
  obtain ⟨Y, Y', hYL, hY'L, hY, hY', hYunion, hYY', _⟩ := hL₁.1.1.exists_split_at hq
  let U := subgraphUnion S.G X B
  let W := subgraphUnion S.G C Y
  have hXmeet : V(X) ∩ V(B) = {p} := by
    refine subset_antisymm (fun z hz => hBL₀ ▸ ⟨hz.2, hXL.vertexSet_mono hz.1⟩)
      (singleton_subset_iff.mpr ⟨hX.right_mem, hB.right_mem⟩)
  have hYmeet : V(C) ∩ V(Y) = {q} := by
    refine subset_antisymm (fun z hz => hCL₁ ▸ ⟨hz.1, hYL.vertexSet_mono hz.2⟩)
      (singleton_subset_iff.mpr ⟨hC.right_mem, hY.right_mem⟩)
  have hU : IsGraphPathWithEnds S.G U x w := (hX.mono hL₀.1.1.le).subgraphUnion hB.symm hXmeet
  have hW : IsGraphPathWithEnds S.G W w y := hC.subgraphUnion (hY.symm.mono hL₁.1.1.le) hYmeet
  have hUV : V(U) = V(X) ∪ V(B) := vertexSet_subgraphUnion _ _ _
  have hWV : V(W) = V(C) ∪ V(Y) := vertexSet_subgraphUnion _ _ _
  have hUW : V(U) ∩ V(W) = {w} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.right_mem, hW.left_mem⟩)
    rw [hUV, hWV]
    rintro z ⟨hXz | hBz, hCz | hYz⟩
    · exact (disjoint_left.mp hCL₀ hCz (hXL.vertexSet_mono hXz)).elim
    · exact (disjoint_left.mp hdL (hXL.vertexSet_mono hXz) (hYL.vertexSet_mono hYz)).elim
    · exact hBC ▸ ⟨hBz, hCz⟩
    · exact (disjoint_left.mp hBL₁ hBz (hYL.vertexSet_mono hYz)).elim
  have hUle : U ≤ F := union_le_of_parts_le (hXL.trans hL₀.1.1.le) hB.le (hXL.trans hL₀F) hBF
  have hWle : W ≤ F := union_le_of_parts_le hC.le (hYL.trans hL₁.1.1.le) hCF (hYL.trans hL₁F)
  have hJunion : J = subgraphUnion S.G U W :=
    hunique (hJ.of_le hJF) ((hU.subgraphUnion hW hUW).of_le (union_le_of_parts_le hU.le hW.le hUle hWle))
  have hUJ : U ≤ J := hJunion.symm ▸ le_subgraphUnion_left hU.le hW.le
  have hWJ : W ≤ J := hJunion.symm ▸ le_subgraphUnion_right hU.le hW.le
  have hJV : V(J) = (V(X) ∪ V(B)) ∪ (V(C) ∪ V(Y)) := by
    rw [hJunion, vertexSet_subgraphUnion, hUV, hWV]
  have hxW : x ∉ V(W) := by
    rw [hWV]
    rintro (h | h)
    · exact disjoint_left.mp hCL₀ h hL₀.1.1.left_mem
    · exact disjoint_left.mp hdL hL₀.1.1.left_mem (hYL.vertexSet_mono h)
  have hyU : y ∉ V(U) := by
    rw [hUV]
    rintro (h | h)
    · exact disjoint_left.mp hdL (hXL.vertexSet_mono h) hL₁.1.1.left_mem
    · exact disjoint_left.mp hBL₁ h hL₁.1.1.left_mem
  have hn₀ := crossed_boundary_path_leaves_neighborhood hcomp hrural hL₀.1 hL₁.1 hdL hlegs
  have hn₁ := crossed_boundary_path_leaves_neighborhood hcomp hrural hL₁.1 hL₀.1 hdL.symm hlegs.symm
  have hXN : X ≤ N.G := (le_subgraphUnion_left (hX.le.trans hL₀.1.1.le) hB.le).trans
    (hUJ.trans hJ.le)
  have hYN : Y ≤ N.G := (le_subgraphUnion_right hC.le (hY.le.trans hL₁.1.1.le)).trans
    (hWJ.trans hJ.le)
  have hX'out : ¬ X' ≤ N.G := by
    intro h
    apply hn₀
    rw [← hXunion]
    exact union_le_of_parts_le hXL hX'L hXN h
  have hY'out : ¬ Y' ≤ N.G := by
    intro h
    apply hn₁
    rw [← hYunion]
    exact union_le_of_parts_le hYL hY'L hYN h
  have hxX' : x ∈ V(X') → x = p := fun h =>
    mem_singleton_iff.mp (hXX' ▸ ⟨hX.left_mem, h⟩ : x ∈ ({p} : Set V))
  have hyY' : y ∈ V(Y') → y = q := fun h =>
    mem_singleton_iff.mp (hYY' ▸ ⟨hY.left_mem, h⟩ : y ∈ ({q} : Set V))
  let P₀ : TurtleForkTail S N J p z₀ := ⟨X', hX'.mono hL₀.1.1.le, hX'out, by
    rw [hJV]
    rintro z ⟨hz, (hXz | hBz) | hCz | hYz⟩
    · exact hXX' ▸ ⟨hXz, hz⟩
    · exact hBL₀ ▸ ⟨hBz, hX'L.vertexSet_mono hz⟩
    · exact (disjoint_left.mp hCL₀ hCz (hX'L.vertexSet_mono hz)).elim
    · exact (disjoint_left.mp hdL (hX'L.vertexSet_mono hz) (hYL.vertexSet_mono hYz)).elim, by
    rintro z ⟨hz, hzbar⟩
    rcases hL₀.2 ⟨hX'L.vertexSet_mono hz, hzbar⟩ with rfl | h
    · exact Or.inl (hxX' hz)
    · exact Or.inr h⟩
  let P₁ : TurtleForkTail S N J q z₁ := ⟨Y', hY'.mono hL₁.1.1.le, hY'out, by
    rw [hJV]
    rintro z ⟨hz, (hXz | hBz) | hCz | hYz⟩
    · exact (disjoint_left.mp hdL (hXL.vertexSet_mono hXz) (hY'L.vertexSet_mono hz)).elim
    · exact (disjoint_left.mp hBL₁ hBz (hY'L.vertexSet_mono hz)).elim
    · exact hCL₁ ▸ ⟨hCz, hY'L.vertexSet_mono hz⟩
    · exact hYY' ▸ ⟨hYz, hz⟩, by
    rintro z ⟨hz, hzbar⟩
    rcases hL₁.2 ⟨hY'L.vertexSet_mono hz, hzbar⟩ with rfl | h
    · exact Or.inl (hyY' hz)
    · exact Or.inr h⟩
  have hUA : V(U) ∩ V(A) = {w} := by
    rw [hUV]
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr hB.left_mem, hA.left_mem⟩)
    rintro z ⟨hXz | hBz, hAz⟩
    · exact (disjoint_left.mp hAL₀ hAz (hXL.vertexSet_mono hXz)).elim
    · exact hAB ▸ ⟨hAz, hBz⟩
  let M := subgraphUnion S.G U A
  have hM : IsGraphPathWithEnds S.G M x a := hU.subgraphUnion hA hUA
  have hMbar : S.IsOmegaPathWithEnds M x a := by
    rcases S.Ω.crosses_iff_interval.mp hbody with ⟨hx, ha⟩ | ⟨ha, hx⟩
    · exact ⟨hM, fun e => disjoint_left.mp (S.Ω.disjoint_interval_swap n₀ n₁) hx (e ▸ ha),
        hx.1.1, ha.1.1⟩
    · exact ⟨hM, fun e => disjoint_left.mp (S.Ω.disjoint_interval_swap n₀ n₁) (e.symm ▸ ha) hx,
        hx.1.1, ha.1.1⟩
  have hKM : Disjoint V(K) V(M) := by
    rw [show V(M) = V(U) ∪ V(A) from vertexSet_subgraphUnion _ _ _, hUV]
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hKL₀.mono_right hXL.vertexSet_mono, hKB⟩, hKA⟩
  have hMout := crossed_boundary_path_leaves_neighborhood hcomp hrural hMbar hK.1 hKM.symm hbody.symm
  have hAout : ¬ A ≤ N.G := fun h => hMout (union_le_of_parts_le hU.le hA.le (hUJ.trans hJ.le) h)
  have hKout := crossed_boundary_path_leaves_neighborhood hcomp hrural hK.1 hMbar hKM hbody
  let P₂ : TurtleForkTail S N J w a := ⟨A, hA, hAout, by
    rw [hJV]
    rintro z ⟨hz, (hXz | hBz) | hCz | hYz⟩
    · exact (disjoint_left.mp hAL₀ hz (hXL.vertexSet_mono hXz)).elim
    · exact hAB ▸ ⟨hz, hBz⟩
    · exact hAC ▸ ⟨hz, hCz⟩
    · exact (disjoint_left.mp hAL₁ hz (hYL.vertexSet_mono hYz)).elim,
    fun _ hz => Or.inr (hApure hz)⟩
  let P₃ : TurtleForkTail S N J n₀ n₁ := ⟨K, hK.1.1, hKout, by
    rw [hJV]
    rintro z ⟨hz, (hXz | hBz) | hCz | hYz⟩
    · exact (disjoint_left.mp hKL₀ hz (hXL.vertexSet_mono hXz)).elim
    · exact (disjoint_left.mp hKB hz hBz).elim
    · exact (disjoint_left.mp hKC hz hCz).elim
    · exact (disjoint_left.mp hKL₁ hz (hYL.vertexSet_mono hYz)).elim, hK.2⟩
  have h₀₁ := hdL.mono hX'L.vertexSet_mono hY'L.vertexSet_mono
  have h₀₂ := (hAL₀.mono_right hX'L.vertexSet_mono).symm
  have h₀₃ := (hKL₀.mono_right hX'L.vertexSet_mono).symm
  have h₁₂ := (hAL₁.mono_right hY'L.vertexSet_mono).symm
  have h₁₃ := (hKL₁.mono_right hY'L.vertexSet_mono).symm
  have h₂₃ := hKA.symm
  refine ⟨U, W, P₀, P₁, P₂, P₃, hU.of_le (hUJ.trans hJ.le), hW.of_le (hWJ.trans hJ.le),
    hUJ, hWJ, hyU, hxW, hUV.symm ▸ Or.inl hX.right_mem, hWV.symm ▸ Or.inr hY.right_mem, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact h₀₁ | exact h₀₁.symm | exact h₀₂ | exact h₀₂.symm |
      exact h₀₃ | exact h₀₃.symm | exact h₁₂ | exact h₁₂.symm | exact h₁₃ | exact h₁₃.symm |
      exact h₂₃ | exact h₂₃.symm

/-- A proper outer chord joining opposite legs of a turtle with a fork
gives a clique minor if it avoids the rings needed for the nested
three-crossed-paths and gridlet theorems. -/
theorem turtle_opposite_leg_fork_chord_minor_of_nested_society :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} {S T : Society V E} {N : Neighborhood V E}
      {D : Presentation N} {F J L₀ L₁ K A B C : Graph V E}
      {x y z₀ z₁ n₀ n₁ p q w a u₀ u₁ v₀ v₁ : V} {R : Fin L → Graph V E},
      S.IsComposition T N → N.IsRural → IsClosedDisc D.Δ₀ → N.IsNest D R →
      D.Γ.drawing.U ∩ subBd D.Δ ⊆ ⋃ v ∈ N.Ω.bar, graphDrawingVertexSet D.Γ v →
      (∀ i, Disjoint V(J) V(R i)) →
      (∀ {P Q : Graph V E}, IsGraphPathWithEnds F P x y → IsGraphPathWithEnds F Q x y → P = Q) →
      J ≤ F → IsGraphPathWithEnds N.G J x y → V(J) ∩ N.Ω.bar ⊆ {x, y} →
      N.Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, n₀, a, n₁] →
      ((x = u₀ ∧ z₀ = v₀) ∨ (x = v₀ ∧ z₀ = u₀)) →
      ((y = u₁ ∧ z₁ = v₁) ∨ (y = v₁ ∧ z₁ = u₁)) →
      IsBump S L₀ x z₀ → IsBump S L₁ y z₁ → L₀ ≤ F → L₁ ≤ F →
      Disjoint V(L₀) V(L₁) → IsBump S K n₀ n₁ →
      IsGraphPathWithEnds S.G A w a → IsGraphPathWithEnds S.G B w p → B ≤ F →
      IsGraphPathWithEnds S.G C w q → C ≤ F → p ≠ w → q ≠ w →
      V(A) ∩ V(B) = {w} → V(A) ∩ V(C) = {w} → V(B) ∩ V(C) = {w} →
      V(A) ∩ S.Ω.bar ⊆ {a} → Disjoint V(A) V(L₀) → Disjoint V(A) V(L₁) →
      V(B) ∩ V(L₀) = {p} → Disjoint V(B) V(L₁) →
      Disjoint V(C) V(L₀) → V(C) ∩ V(L₁) = {q} →
      Disjoint V(K) V(L₀) → Disjoint V(K) V(L₁) →
      Disjoint V(K) V(A) → Disjoint V(K) V(B) → Disjoint V(K) V(C) →
      IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨L, hL, hminor⟩ := crossed_paths_or_gridlet_minor_of_nested_society
  refine ⟨L, hL, ?_⟩
  intro V E S T N D F J L₀ L₁ K A B C x y z₀ z₁ n₀ n₁ p q w a u₀ u₁ v₀ v₁ R
    hcomp hrural hD hR hclean hdR hunique hJF hJ hJbar horder hx hy hL₀ hL₁ hL₀F hL₁F
    hdL hK hA hB hBF hC hCF hpw hqw hAB hAC hBC hApure hAL₀ hAL₁ hBL₀ hBL₁ hCL₀ hCL₁
    hKL₀ hKL₁ hKA hKB hKC
  have oldLegCross : N.Ω.Crosses u₀ v₀ u₁ v₁ := Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hlegCross : S.Ω.Crosses x z₀ y z₁ := hcomp.2.1 ▸ (by
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact oldLegCross
    · exact oldLegCross.swap_right
    · exact oldLegCross.swap_left
    · exact oldLegCross.swap_left.swap_right)
  have hbodyCross : S.Ω.Crosses n₀ n₁ x a := hcomp.2.1 ▸ (by
    rcases hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      exact (show N.Ω.Crosses x a n₀ n₁ from Or.inl (horder.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).symm)
  obtain ⟨J₀, J₁, P₀, P₁, P₂, P₃, hJ₀, hJ₁, h₀J, h₁J, hy₀, hx₁, hp₀, hq₁, hd⟩ :=
    turtle_opposite_leg_fork_tails_of_chord hcomp hrural hunique hJF hJ hL₀ hL₁ hL₀F hL₁F
      hlegCross hdL hK hbodyCross hA hB hBF hC hCF hAB hAC hBC hApure hAL₀ hAL₁ hBL₀
      hBL₁ hCL₀ hCL₁ hKL₀ hKL₁ hKA hKB hKC
  obtain ⟨hR, hdRings, Δ, hΔ, hΔs, hm⟩ := hR
  have hx' : x ∈ N.Ω.bar := hcomp.2.1.symm ▸ hL₀.1.2.2.1
  have hy' : y ∈ N.Ω.bar := hcomp.2.1.symm ▸ hL₁.1.2.2.1
  have hxy : x ≠ y := fun he => disjoint_left.mp hdL hL₀.1.1.left_mem (he ▸ hL₁.1.1.left_mem)
  have hΔJ (i : Fin L) : Disjoint (Δ i) (graphDrawingSubgraphU D.Γ J) :=
    disjoint_ring_disc_of_chord D hJ hx' (hR i).1 (hdR i) (hΔ i).1 (hΔs i).2 (hΔ i).2
  let i : Fin L := ⟨0, hL⟩
  obtain ⟨cut⟩ := exists_cuffChordCut D hD hJ hxy
    (chord_boundary_of_outer_clean D hclean hJ hx' hy' hJbar) ((hΔJ i).mono_left (hΔs i).1)
  have hN := cut.retains_nest hR hdRings hΔ hΔs hm hΔJ
  have hinner : IsClosedDisc cut.retainedPresentation.Δ₀ := cut.inner_disc.symm ▸ hD
  obtain ⟨T', hT', _, hsep, hint⟩ := cut.compose hcomp
  have ha : a ∈ cut.retained.Ω.bar := chord_old_toe_retained cut hcomp hT'
    (horder.2.1 a (by simp)) ((P₂.retained_le cut hsep hint).vertexSet_mono P₂.ends.right_mem)
  have hz₀ : z₀ ∈ cut.retained.Ω.bar := chord_old_toe_retained cut hcomp hT'
    (hcomp.2.1.symm ▸ hL₀.1.2.2.2) ((P₀.retained_le cut hsep hint).vertexSet_mono P₀.ends.right_mem)
  have hxw : x ≠ w := fun he => hx₁ (he.symm ▸ hJ₁.left_mem)
  have hwy : w ≠ y := fun he => hy₀ (he ▸ hJ₀.right_mem)
  rcases cut.turtle_fork_compatible_gap hJ (h₀J.vertexSet_mono hJ₀.right_mem) hxw hwy hJbar
    ha hz₀ horder hx hy with ho | ho | ho
  · exact turtle_fork_chord_minor_of_nested_society hminor cut R P₀ P₁ P₂ P₃ hcomp hinner hN hJ
      hJ₀ hJ₁ h₀J h₁J hy₀ hx₁ hp₀ hq₁ hpw hqw.symm hJbar hd (Or.inr (Or.inl ho))
  · have hd' : Pairwise (fun i j : Fin 4 => Disjoint
        V((![P₁.path, P₀.path, P₂.path, P₃.path] : Fin 4 → Graph V E) i)
        V((![P₁.path, P₀.path, P₂.path, P₃.path] : Fin 4 → Graph V E) j)) := by
      let f : Fin 4 → Fin 4 := ![1, 0, 2, 3]
      have hf : Function.Injective f := by decide
      have hpaths : (![P₁.path, P₀.path, P₂.path, P₃.path] : Fin 4 → Graph V E) =
          (fun t => (![P₀.path, P₁.path, P₂.path, P₃.path] : Fin 4 → Graph V E) (f t)) := by
        funext t
        fin_cases t <;> rfl
      rw [hpaths]
      exact fun i j hij => hd (hf.ne hij)
    exact turtle_fork_chord_minor_of_nested_society hminor cut.reverse R P₁ P₀ P₂ P₃ hcomp hinner hN
      hJ.symm hJ₁.symm hJ₀.symm h₁J h₀J hx₁ hy₀ hq₁ hp₀ hqw hpw.symm (pair_comm _ _ ▸ hJbar)
      hd' (Or.inl ho)
  · exact turtle_fork_chord_minor_of_nested_society hminor cut R P₀ P₁ P₂ P₃ hcomp hinner hN hJ
      hJ₀ hJ₁ h₀J h₁J hy₀ hx₁ hp₀ hq₁ hpw hqw.symm hJbar hd (Or.inr (Or.inr ho))

/-- A path in the exterior portion of an opposite-leg fork can only join
toes of different legs. Every such path is clean on the outer boundary. -/
theorem opposite_leg_fork_exterior_path {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} {F L₀ L₁ K J : Graph V E}
    {u₀ u₁ v₀ v₁ n₀ a n₁ x y : V}
    (hcomp : S.IsComposition T N) (hrural : N.IsRural)
    (horder : S.Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, n₀, a, n₁])
    (hF : IsGraphForest F) (hFK : Disjoint V(F) V(K))
    (hFbar : V(F) ∩ S.Ω.bar ⊆ ({u₀, v₀} : Set V) ∪ {u₁, v₁} ∪ {a})
    (hL₀ : IsBump S L₀ u₀ v₀) (hL₁ : IsBump S L₁ u₁ v₁)
    (hL₀F : L₀ ≤ F) (hL₁F : L₁ ≤ F) (hd : Disjoint V(L₀) V(L₁))
    (hK : IsBump S K n₀ n₁) (hJ : IsGraphPathWithEnds N.G J x y) (hJF : J ≤ F)
    (hx : x ∈ S.Ω.bar) (hy : y ∈ S.Ω.bar) (hxy : x ≠ y) :
    ((x ∈ ({u₀, v₀} : Set V) ∧ y ∈ ({u₁, v₁} : Set V)) ∨
      (x ∈ ({u₁, v₁} : Set V) ∧ y ∈ ({u₀, v₀} : Set V))) ∧
    V(J) ∩ S.Ω.bar ⊆ {x, y} := by
  let P₀ : Set V := {u₀, v₀}
  let P₁ : Set V := {u₁, v₁}
  have hP₀ : P₀ ⊆ V(L₀) := by
    rintro z (rfl | rfl)
    · exact hL₀.1.1.left_mem
    · exact hL₀.1.1.right_mem
  have hP₁ : P₁ ⊆ V(L₁) := by
    rintro z (rfl | rfl)
    · exact hL₁.1.1.left_mem
    · exact hL₁.1.1.right_mem
  have hdP : Disjoint P₀ P₁ := hd.mono hP₀ hP₁
  have hCross : S.Ω.Crosses u₀ v₀ u₁ v₁ := Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hout₀ := crossed_boundary_path_leaves_neighborhood hcomp hrural hL₀.1 hL₁.1 hd hCross
  have hout₁ := crossed_boundary_path_leaves_neighborhood hcomp hrural hL₁.1 hL₀.1 hd.symm hCross.symm
  have noSame {L H : Graph V E} {u v r s : V}
      (hL : IsGraphPathWithEnds F L u v) (hout : ¬ L ≤ N.G)
      (hH : IsGraphPathWithEnds N.G H r s) (hHF : H ≤ F)
      (hr : r ∈ ({u, v} : Set V)) (hs : s ∈ ({u, v} : Set V)) (hne : r ≠ s) : False := by
    have hH' := hH.of_le hHF
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact hne rfl
    · exact hout ((graph_path_unique_in_forest hF hL hH').symm ▸ hH.le)
    · exact hout ((graph_path_unique_in_forest hF hL hH'.symm).symm ▸ hH.le)
    · exact hne rfl
  have neckCross {z : V} (hz : z ∈ P₀ ∪ P₁) : S.Ω.Crosses z a n₀ n₁ := by
    rcases hz with hz | hz
    · rcases hz with rfl | rfl <;> exact Or.inl (horder.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    · rcases hz with rfl | rfl <;> exact Or.inl (horder.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have noNeck {H : Graph V E} {z : V} (hH : IsGraphPathWithEnds N.G H z a)
      (hHF : H ≤ F) (hz : z ∈ P₀ ∪ P₁) (hz' : z ∈ S.Ω.bar) (hne : z ≠ a) : False := by
    have hΩH : S.IsOmegaPathWithEnds H z a :=
      ⟨hH.mono hcomp.1.1.2.1, hne, hz', horder.2.1 _ (by simp)⟩
    exact crossed_boundary_path_leaves_neighborhood hcomp hrural hΩH hK.1
      (hFK.mono_left hHF.vertexSet_mono) (neckCross hz) hH.le
  have orderOfEnds {H : Graph V E} {r s : V} (hH : IsGraphPathWithEnds N.G H r s)
      (hHF : H ≤ F) (hr : r ∈ S.Ω.bar) (hs : s ∈ S.Ω.bar) (hne : r ≠ s) :
      (r ∈ P₀ ∧ s ∈ P₁) ∨ (r ∈ P₁ ∧ s ∈ P₀) := by
    have hr' := hFbar ⟨hHF.vertexSet_mono hH.left_mem, hr⟩
    have hs' := hFbar ⟨hHF.vertexSet_mono hH.right_mem, hs⟩
    rcases hr' with hr' | rfl
    · rcases hs' with hs' | rfl
      · rcases hr' with hr' | hr' <;> rcases hs' with hs' | hs'
        · exact (noSame (hL₀.1.1.of_le hL₀F) hout₀ hH hHF hr' hs' hne).elim
        · exact Or.inl ⟨hr', hs'⟩
        · exact Or.inr ⟨hr', hs'⟩
        · exact (noSame (hL₁.1.1.of_le hL₁F) hout₁ hH hHF hr' hs' hne).elim
      · exact (noNeck hH hHF hr' hr hne).elim
    · rcases hs' with hs' | rfl
      · exact (noNeck hH.symm hHF hs' hs hne.symm).elim
      · exact (hne rfl).elim
  have hside := orderOfEnds hJ hJF hx hy hxy
  refine ⟨hside, ?_⟩
  rintro z ⟨hz, hz'⟩
  by_contra hn
  have hxz : x ≠ z := fun e => hn (Or.inl e.symm)
  have hyz : y ≠ z := fun e => hn (Or.inr e.symm)
  obtain ⟨X, hXJ, _, hX⟩ := hJ.exists_subpath hJ.left_mem hz
  obtain ⟨Y, hYJ, _, hY⟩ := hJ.exists_subpath hJ.right_mem hz
  have hsideX := orderOfEnds hX (hXJ.trans hJF) hx hz' hxz
  have hsideY := orderOfEnds hY (hYJ.trans hJF) hy hz' hyz
  have distinct : ∀ t, t ∈ P₀ → t ∈ P₁ → False := fun _ ht₀ ht₁ => Set.disjoint_left.mp hdP ht₀ ht₁
  rcases hside with ⟨hx₀, hy₁⟩ | ⟨hx₁, hy₀⟩
  · rcases hsideX with ⟨_, hz₁⟩ | ⟨hx₁, _⟩
    · rcases hsideY with ⟨hy₀, _⟩ | ⟨_, hz₀⟩
      · exact distinct y hy₀ hy₁
      · exact distinct z hz₀ hz₁
    · exact distinct x hx₀ hx₁
  · rcases hsideX with ⟨hx₀, _⟩ | ⟨_, hz₀⟩
    · exact distinct x hx₀ hx₁
    · rcases hsideY with ⟨_, hz₁⟩ | ⟨hy₁, _⟩
      · exact distinct z hz₀ hz₁
      · exact distinct y hy₀ hy₁

/-- Past a reserve of sufficiently many inner rings, an opposite-leg
fork either gives a clique minor or has no exterior path connecting
distinct boundary vertices of the fork component. -/
theorem turtle_opposite_leg_fork_outer_dichotomy :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} {S T : Society V E} {N : Neighborhood V E}
      {D : Presentation N} {s : ℕ} {R : Fin s → Graph V E} {i : Fin s}
      (cut : NestCut D R i) {F L₀ L₁ K A B C : Graph V E}
      {u₀ u₁ v₀ v₁ n₀ a n₁ w p q : V},
      L ≤ i.val → S.IsComposition T N → IsClosedDisc D.Δ₀ → N.IsNest D R →
      S.Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, n₀, a, n₁] →
      IsGraphForest F → Disjoint V(F) V(K) →
      V(F) ∩ S.Ω.bar ⊆ ({u₀, v₀} : Set V) ∪ {u₁, v₁} ∪ {a} →
      IsBump S L₀ u₀ v₀ → IsBump S L₁ u₁ v₁ → L₀ ≤ F → L₁ ≤ F →
      Disjoint V(L₀) V(L₁) → IsBump S K n₀ n₁ →
      IsGraphPathWithEnds S.G A w a → IsGraphPathWithEnds S.G B w p →
      IsGraphPathWithEnds S.G C w q → A ≤ F → B ≤ F → C ≤ F → p ≠ w → q ≠ w →
      V(A) ∩ V(B) = {w} → V(A) ∩ V(C) = {w} → V(B) ∩ V(C) = {w} →
      V(A) ∩ S.Ω.bar ⊆ {a} → Disjoint V(A) V(L₀) → Disjoint V(A) V(L₁) →
      V(B) ∩ V(L₀) = {p} → Disjoint V(B) V(L₁) →
      Disjoint V(C) V(L₀) → V(C) ∩ V(L₁) = {q} →
      IsMinor (clique 6) S.G.toSimpleGraph ∨
        ∀ {J : Graph V E} {x y : V}, J ≤ F → IsGraphPathWithEnds cut.outer.G J x y →
          x ∈ S.Ω.bar → y ∈ S.Ω.bar → x = y := by
  classical
  obtain ⟨L, hL, hk₆⟩ := turtle_opposite_leg_fork_chord_minor_of_nested_society
  refine ⟨L, hL, ?_⟩
  intro V E S T N D s R i cut F L₀ L₁ K A B C u₀ u₁ v₀ v₁ n₀ a n₁ w p q
    hLi hcomp hD hR horder hF hFK hFbar hL₀ hL₁ hL₀F hL₁F hd hK hA hB hC hAF hBF hCF hpw hqw
    hAB hAC hBC hApure hAL₀ hAL₁ hBL₀ hBL₁ hCL₀ hCL₁
  by_cases hm : IsMinor (clique 6) S.G.toSimpleGraph
  · exact Or.inl hm
  right
  intro J x y hJF hJ hx hy
  by_contra hxy
  obtain ⟨T', hcomp', _, _, _⟩ := cut.compose hcomp
  have rural (M : Neighborhood V E) (P : Presentation M) : M.IsRural :=
    ⟨P.Γ, P.Δ, P.Δ₀, P.isClosedDisc_Δ, P.Δ₀_subset_Δ, P.U_subset,
      P.mem_bd_Δ_iff, P.mem_bd_Δ₀_iff, P.agrees_Δ, P.agrees_Δ₀⟩
  obtain ⟨hside, hpure⟩ := opposite_leg_fork_exterior_path hcomp' (rural _ cut.outerPresentation)
    horder hF hFK hFbar hL₀ hL₁ hL₀F hL₁F hd hK hJ hJF hx hy hxy
  let j (k : Fin L) : Fin s := ⟨k.val, (k.isLt.trans_le hLi).trans i.isLt⟩
  have hj : StrictMono j := fun _ _ h => h
  have hR' : N.IsNest D (R ∘ j) := by
    obtain ⟨hcir, hdis, D', hD', hD's, hmon⟩ := hR
    exact ⟨fun k => hcir (j k), fun _ _ h => hdis (hj.injective.ne h), D' ∘ j,
      fun k => hD' (j k), fun k => hD's (j k), fun k l h => hmon (j k) (j l) (hj.monotone h)⟩
  have havoid (k : Fin L) : Disjoint V(J) V((R ∘ j) k) := by
    have hin : R (j k) ≤ cut.inner.G :=
      (cut.inner_nest.1 ⟨k.val, k.isLt.trans_le hLi⟩).1
    have hne : j k ≠ i := fun he => (ne_of_lt (k.isLt.trans_le hLi)) (congrArg Fin.val he)
    refine disjoint_left.mpr fun z hz hzR => ?_
    exact disjoint_left.mp (hR.2.1 hne) hzR
      (cut.interface ▸ ⟨hin.vertexSet_mono hzR, hJ.le.vertexSet_mono hz⟩)
  obtain ⟨D', hD', hR'', hclean⟩ := exists_outer_clean_nest D hD hR'
  have hk {z t : V} (hJ' : IsGraphPathWithEnds cut.outer.G J z t)
      (hbar : V(J) ∩ S.Ω.bar ⊆ {z, t}) (hz : z ∈ ({u₀, v₀} : Set V))
      (ht : t ∈ ({u₁, v₁} : Set V)) : IsMinor (clique 6) S.G.toSimpleGraph := by
    have reverseBump {P : Graph V E} {u v : V} (h : IsBump S P u v) : IsBump S P v u :=
      ⟨⟨h.1.1.symm, h.1.2.1.symm, h.1.2.2.2, h.1.2.2.1⟩, pair_comm u v ▸ h.2⟩
    obtain ⟨z₀, hz', hL₀'⟩ : ∃ z₀, ((z = u₀ ∧ z₀ = v₀) ∨ (z = v₀ ∧ z₀ = u₀)) ∧
        IsBump S L₀ z z₀ := by
      rcases hz with rfl | rfl
      · exact ⟨v₀, Or.inl ⟨rfl, rfl⟩, hL₀⟩
      · exact ⟨u₀, Or.inr ⟨rfl, rfl⟩, reverseBump hL₀⟩
    obtain ⟨z₁, ht', hL₁'⟩ : ∃ z₁, ((t = u₁ ∧ z₁ = v₁) ∨ (t = v₁ ∧ z₁ = u₁)) ∧
        IsBump S L₁ t z₁ := by
      rcases ht with rfl | rfl
      · exact ⟨v₁, Or.inl ⟨rfl, rfl⟩, hL₁⟩
      · exact ⟨u₁, Or.inr ⟨rfl, rfl⟩, reverseBump hL₁⟩
    exact hk₆ hcomp (rural _ D') hD' hR'' hclean.subset havoid
      (fun hP hQ => graph_path_unique_in_forest hF hP hQ) hJF
      (hJ'.mono cut.separation.2.1) (hcomp.2.1.symm ▸ hbar) (hcomp.2.1.symm ▸ horder)
      hz' ht' hL₀' hL₁' hL₀F hL₁F hd hK hA hB hBF hC hCF hpw hqw hAB hAC hBC hApure
      hAL₀ hAL₁ hBL₀ hBL₁ hCL₀ hCL₁ (hFK.mono_left hL₀F.vertexSet_mono).symm
      (hFK.mono_left hL₁F.vertexSet_mono).symm (hFK.mono_left hAF.vertexSet_mono).symm
      (hFK.mono_left hBF.vertexSet_mono).symm (hFK.mono_left hCF.vertexSet_mono).symm
  exact hm (hside.elim (fun ⟨hx', hy'⟩ => hk hJ hpure hx' hy')
    (fun ⟨hx', hy'⟩ => hk hJ.symm (pair_comm x y ▸ hpure) hy' hx'))

/-- Glue a subdivided cap to a combed nest. The first `r` centres are
the ends of the radial paths, in their prescribed cyclic order. The
remaining centres are the interior junctions of the cap. -/
theorem minor_of_subdivision_on_clockwise_radials {V W : Type} {G : SimpleGraph V}
    {F : SimpleGraph W} {N : Neighborhood V (Sym2 V)} (D : Presentation N)
    (hN : N.G ≤ Graph.ofSimpleGraph G) {r j k : ℕ} [Nonempty (Fin (r + j))]
    (hr : r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10)
    {C : Fin 5 → Graph V (Sym2 V)} {L : Fin r → Graph V (Sym2 V)} {t f : Fin r → V}
    {Ω : CyclicPerm V} (hΩ : Ω = N.Ω ∨ Ω = N.Ω.reverse)
    (hcw : Ω.IsClockwiseSeq (List.ofFn t))
    (hC : N.IsNest D C) (hCo : ∀ i, Disjoint V(C i) N.Ω.bar)
    (hCi : ∀ i, Disjoint V(C i) N.Ω₀.bar)
    (hL : ∀ i, IsFromToPathWithEnds N.G (L i) N.Ω.bar N.Ω₀.bar (t i) (f i))
    (hd : Pairwise fun i l => Disjoint V(L i) V(L l))
    (K : Set V) (hcK : ∀ i, Disjoint V(C i) K) (hlK : ∀ i, V(L i) ∩ K = {f i})
    {c : Fin (r + j) → V} (hc : Function.Injective c) (hcK' : ∀ i, c i ∈ K)
    (hf : ∀ i, c (i.castAdd j) = f i)
    (a b : Fin k → Fin (r + j)) (P : SubdivisionPaths (Graph.ofSimpleGraph G) c a b)
    (hPK : ∀ i, V(P.path i) ⊆ K)
    (certificate : IsMinor F (cappedCylinder (rails := r) (junctions := j)
      (List.ofFn fun i => (a i, b i)))) : IsMinor F G := by
  obtain ⟨R, hfR, hKR⟩ := rooted_ring_grid_of_clockwise_radials_avoiding_cap
    D hN hr hΩ hcw hC hCo hCi hL hd K hcK hlK
  let edges := List.ofFn fun i => (a i, b i)
  have hmatch (e : (capGraph edges).edgeSet) : ∃ i : Fin k, e.val = s(a i, b i) := by
    obtain ⟨d, hd⟩ := e
    induction d using Sym2.inductionOn with
    | _ u v =>
      have h : (capGraph edges).Adj u v := hd
      rcases h.2 with h | h
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
        exact ⟨i, congrArg (fun q => s(q.1, q.2)) hi.symm⟩
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
        exact ⟨i, Sym2.eq_swap.trans (congrArg (fun q => s(q.1, q.2)) hi.symm)⟩
  choose m hm using hmatch
  refine minor_of_subdivided_cap_on_rooted_model (X := K) (S := ⋃ l, R.bag l)
    (edges := edges) R (fun k => subset_iUnion R.bag k) c hc hcK' f hf hfR hKR.subset
    (fun e => P.path (m e)) (fun e => hPK (m e)) ?_ ?_ certificate
  · exact fun e => ⟨a (m e), b (m e), hm e, P.ends (m e), P.centres (m e)⟩
  · intro e g hne
    have hne' : m e ≠ m g := fun e' => hne (Subtype.ext ((hm e).trans (e' ▸ (hm g).symm)))
    exact P.meet hne'


/-- The trimmed body arms meet the two legs only at the specified
far endpoints, and all three arms avoid the chosen path neck. The
chosen neck may be a subgraph of the original two-legged neck. -/
theorem turtle_trimmed_arms_attachments {V E : Type} {S : Society V E}
    {L₀ L₁ K K' A B C : Graph V E} {Q : Fin 2 → Graph V E} {a b : Fin 2 → V}
    {u₀ u₁ v₀ v₁ n₀ n₁ w : V}
    (hcw : S.Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, n₀, a 1, n₁])
    (hL₀ : IsBump S L₀ u₀ v₀) (hL₁ : IsBump S L₁ u₁ v₁) (hK : IsBump S K n₀ n₁)
    (hK' : K ≤ K') (h₀K : Disjoint V(L₀) V(K)) (h₁K : Disjoint V(L₁) V(K))
    (ha : ∀ i, a i ∈ S.Ω.bar)
    (hb : ∀ i, b i ∈ (V(L₀) ∪ V(L₁) ∪ closedSocietyInterval S.Ω n₁ n₀) \ {n₀, n₁})
    (hQ : ∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i))
    (hQi : ∀ i, Disjoint (V(Q i) \ {a i, b i}) (V(L₀) ∪ V(L₁) ∪ V(K') ∪ S.Ω.bar))
    (hA : IsGraphPathWithEnds S.G A w (a 1)) (hB : IsGraphPathWithEnds S.G B w (b 0))
    (hC : IsGraphPathWithEnds S.G C w (b 1)) (hAQ : A ≤ Q 1) (hBQ : B ≤ Q 0) (hCQ : C ≤ Q 1)
    (hw : w ≠ b 1) (hAC : V(A) ∩ V(C) = {w}) :
    V(A) ∩ S.Ω.bar ⊆ {a 1} ∧ V(B) ∩ S.Ω.bar ⊆ {w, b 0} ∧ V(C) ∩ S.Ω.bar ⊆ {w, b 1} ∧
    Disjoint V(A) V(L₀) ∧ Disjoint V(A) V(L₁) ∧ Disjoint V(A) V(K) ∧
    V(B) ∩ V(L₀) ⊆ {b 0} ∧ V(B) ∩ V(L₁) ⊆ {b 0} ∧ Disjoint V(B) V(K) ∧
    V(C) ∩ V(L₀) ⊆ {b 1} ∧ V(C) ∩ V(L₁) ⊆ {b 1} ∧ Disjoint V(C) V(K) := by
  let X := V(L₀) ∪ V(L₁) ∪ V(K') ∪ S.Ω.bar
  have pure (i : Fin 2) : V(Q i) ∩ X ⊆ {a i, b i} := by
    intro z hz
    by_contra hn
    exact disjoint_left.mp (hQi i) ⟨hz.1, hn⟩ hz.2
  obtain ⟨hAbar, hBbar, hCbar⟩ := turtle_trimmed_arms_boundary hQ
    (fun i => (inter_subset_inter Subset.rfl subset_union_right).trans (pure i))
    hA hB hC hAQ hBQ hCQ hw hAC
  have neTop {z : V} (hz : z ∈ ({u₀, u₁, v₀, v₁, n₀, n₁} : Set V)) : a 1 ≠ z := by
    rintro rfl
    have hnd := hcw.1
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hnd
  have h₀ : a 1 ∉ V(L₀) := fun h => neTop ((hL₀.2 ⟨h, ha 1⟩).elim
    (fun e => Or.inl e) (fun e => Or.inr (Or.inr (Or.inl e)))) rfl
  have h₁ : a 1 ∉ V(L₁) := fun h => neTop ((hL₁.2 ⟨h, ha 1⟩).elim
    (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr (Or.inr (Or.inl e))))) rfl
  have hKtop : a 1 ∉ V(K) := fun h => neTop ((hK.2 ⟨h, ha 1⟩).elim
    (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
    (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))) rfl
  have hKfar (i : Fin 2) : b i ∉ V(K) := by
    intro h
    rcases (hb i).1 with (h' | h') | ((h' | h') | h')
    · exact disjoint_left.mp h₀K h' h
    · exact disjoint_left.mp h₁K h' h
    · exact (hb i).2 (Or.inr h')
    · exact (hb i).2 (Or.inl h')
    · rcases hK.2 ⟨h, h'.1.1⟩ with e | e
      · exact (hb i).2 (Or.inl e)
      · exact (hb i).2 (Or.inr e)
  have hpureA : V(A) ∩ X ⊆ {a 1} := by
    intro z hz
    rcases pure 1 ⟨hAQ.vertexSet_mono hz.1, hz.2⟩ with e | e
    · exact e
    · exact (hw.symm (mem_singleton_iff.mp (hAC ▸
        (show b 1 ∈ V(A) ∩ V(C) from ⟨e ▸ hz.1, hC.right_mem⟩)))).elim
  have hpureB : V(B) ∩ X ⊆ {w, b 0} := by
    intro z hz
    rcases pure 0 ⟨hBQ.vertexSet_mono hz.1, hz.2⟩ with e | e
    · exact hBbar ⟨hz.1, e.symm ▸ ha 0⟩
    · exact Or.inr e
  have hpureC : V(C) ∩ X ⊆ {w, b 1} := by
    intro z hz
    rcases pure 1 ⟨hCQ.vertexSet_mono hz.1, hz.2⟩ with e | e
    · exact hCbar ⟨hz.1, e.symm ▸ ha 1⟩
    · exact Or.inr e
  have excludingA {U : Set V} (hU : U ⊆ X) (hn : a 1 ∉ U) : Disjoint V(A) U := by
    refine disjoint_left.mpr fun z hz hzu => hn ?_
    exact (mem_singleton_iff.mp (hpureA ⟨hz, hU hzu⟩)) ▸ hzu
  have leg₀ : V(L₀) ⊆ X := fun _ hz => Or.inl (Or.inl (Or.inl hz))
  have leg₁ : V(L₁) ⊆ X := fun _ hz => Or.inl (Or.inl (Or.inr hz))
  have neck : V(K) ⊆ X := fun _ hz => Or.inl (Or.inr (hK'.vertexSet_mono hz))
  have hA₀ := excludingA leg₀ h₀
  have hA₁ := excludingA leg₁ h₁
  have hAK := excludingA neck hKtop
  have keepFar {R : Graph V E} {z : V} {U : Set V}
      (hR : V(R) ∩ X ⊆ {w, z}) (hU : U ⊆ X) (hd : Disjoint V(A) U) : V(R) ∩ U ⊆ {z} := by
    intro t ht
    rcases hR ⟨ht.1, hU ht.2⟩ with e | e
    · exact (disjoint_left.mp hd hA.left_mem (e ▸ ht.2)).elim
    · exact e
  have hBK : Disjoint V(B) V(K) := disjoint_left.mpr fun z hz hzK =>
    hKfar 0 ((mem_singleton_iff.mp (keepFar hpureB neck hAK ⟨hz, hzK⟩)) ▸ hzK)
  have hCK : Disjoint V(C) V(K) := disjoint_left.mpr fun z hz hzK =>
    hKfar 1 ((mem_singleton_iff.mp (keepFar hpureC neck hAK ⟨hz, hzK⟩)) ▸ hzK)
  exact ⟨hAbar, hBbar, hCbar, hA₀, hA₁, hAK, keepFar hpureB leg₀ hA₀, keepFar hpureB leg₁ hA₁,
    hBK, keepFar hpureC leg₀ hA₀, keepFar hpureC leg₁ hA₁, hCK⟩

end Paper2.ExtLinkages
