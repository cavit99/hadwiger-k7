module

public import Paper2.ExtLinkages.TurtleFork
import Paper2.ExtLinkages.FiniteSocieties
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section4a
import GraphMinor.GM09.Section9
import GraphMinor.GM07.CuffSegments

/-! Extract the surviving boundary paths of a chord through the two
arms of a turtle whose fork attaches to opposite legs. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09 GraphMinor.GM11 GraphMinor.Surface

private theorem crossed_boundary_path_leaves_neighborhood {V E : Type} {S T : Society V E}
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

end Paper2.ExtLinkages
