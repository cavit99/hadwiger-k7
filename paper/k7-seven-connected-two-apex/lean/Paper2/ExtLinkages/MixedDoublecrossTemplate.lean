module

public import Paper2.ExtLinkages.DoublecrossMatching
public import Paper2.ExtLinkages.JoinedDoublecrossTemplate
public import Paper2.ExtLinkages.TemplatePaths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! The tree with three marked leaves at the attached cross, together
with the other three bump edges of a mixed separated doublecross. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

/-- The first index of each template edge. -/
def mixedDoublecrossEdgeStart : Fin 6 → Fin 10 := ![0, 9, 1, 4, 5, 9]

/-- The second index of each template edge. -/
def mixedDoublecrossEdgeEnd : Fin 6 → Fin 10 := ![9, 2, 3, 6, 7, 8]
private def mixedLeafEdge : Fin 10 → Fin 6 := ![0, 2, 1, 2, 3, 4, 3, 4, 5, 0]

private theorem mixed_leaf_edge : ∀ (v : Fin 10) (e : Fin 6), v.val < 9 →
    ((mixedDoublecrossEdgeStart e = v ∨ mixedDoublecrossEdgeEnd e = v) ↔ e = mixedLeafEdge v) := by decide

private theorem mixed_only_junction (v : Fin 10) (h : ¬ v.val < 9) : v = 9 :=
  Fin.ext (by have := v.isLt; omega)

/-- The mixed template's three-armed tree and its three isolated edges form a forest. -/
theorem mixed_doublecross_template_acyclic :
    (SimpleGraph.fromEdgeSet (range fun e => s(mixedDoublecrossEdgeStart e, mixedDoublecrossEdgeEnd e))).IsAcyclic := by
  let H := SimpleGraph.fromEdgeSet (range fun e => s(mixedDoublecrossEdgeStart e, mixedDoublecrossEdgeEnd e))
  have leaf {v x y : Fin 10} (hv : v.val < 9) (hx : H.Adj v x) (hy : H.Adj v y) : x = y := by
    obtain ⟨⟨i, hi⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hx
    obtain ⟨⟨j, hj⟩, hn⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hy
    have hii := (mixed_leaf_edge v i hv).mp ((Sym2.eq_iff.mp hi).elim
      (fun h => Or.inl h.1) (fun h => Or.inr h.2))
    have hjj := (mixed_leaf_edge v j hv).mp ((Sym2.eq_iff.mp hj).elim
      (fun h => Or.inl h.1) (fun h => Or.inr h.2))
    have he : i = j := hii.trans hjj.symm
    rw [← he] at hj
    exact (Sym2.eq_iff.mp (hi.symm.trans hj)).elim And.right (fun h => (hn h.1).elim)
  intro u p hp
  have internal (v : Fin 10) (hv : v ∈ p.support) : v = 9 := by
    refine mixed_only_junction v fun hl => ?_
    have hsub : (p.toSubgraph.neighborSet v).Subsingleton := fun x hx y hy => leaf hl hx.adj_sub hy.adj_sub
    have h := Set.ncard_le_one_iff_subsingleton.mpr hsub
    rw [hp.ncard_neighborSet_toSubgraph_eq_two hv] at h
    omega
  have hsub : (p.toSubgraph.neighborSet u).Subsingleton := by
    intro x hx y hy
    exact (internal x (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hx.symm))).trans
      (internal y (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy.symm))).symm
  have h := Set.ncard_le_one_iff_subsingleton.mpr hsub
  rw [hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support] at h
  omega

/-- The ninth leaf marks the free end of the connector. The only
trivalent vertex is its attachment on the first bump. -/
def mixedDoublecrossTemplate : TargetTemplate 10 6 where
  a := mixedDoublecrossEdgeStart
  b := mixedDoublecrossEdgeEnd
  leaves := {v | v.val < 9}
  noLoop := by decide
  edgesInjective := by
    have h : ∀ i j : Fin 6, s(mixedDoublecrossEdgeStart i, mixedDoublecrossEdgeEnd i) = s(mixedDoublecrossEdgeStart j, mixedDoublecrossEdgeEnd j) → i = j := by decide
    exact fun {i j} => h i j
  leafEdge := by
    intro v hv
    exact ⟨mixedLeafEdge v, (mixed_leaf_edge v _ hv).mpr rfl,
      fun e he => (mixed_leaf_edge v e hv).mp he⟩
  star := by
    intro v hv
    have hv' := mixed_only_junction v hv
    subst v
    let e : Fin 3 ↪ Fin 6 := ⟨![0, 1, 5], by decide⟩
    refine ⟨e, ?_⟩
    ext i
    change (∃ j : Fin 3, e j = i) ↔ (mixedDoublecrossEdgeStart i = 9 ∨ mixedDoublecrossEdgeEnd i = 9)
    fin_cases i <;> decide
  forest := mixed_doublecross_template_acyclic

/-- The eight bump toes, then the free connector end, then the attachment. -/
def mixedDoublecrossVertices {V : Type} (u v : Fin 4 → V) (a b : V) : Fin 10 → V :=
  ![u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3, b, a]

private def mixedGroup : Fin 10 → Fin 5 := ![0, 1, 0, 1, 2, 3, 2, 3, 4, 0]
private def mixedToeA : Fin 4 → Fin 10 := ![0, 1, 4, 5]
private def mixedToeB : Fin 4 → Fin 10 := ![2, 3, 6, 7]
private def mixedPieceBump : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]

private theorem mixed_piece_groups : ∀ k : Fin 5,
    mixedGroup (mixedDoublecrossEdgeStart k.castSucc) = (mixedPieceBump k).castSucc ∧
    mixedGroup (mixedDoublecrossEdgeEnd k.castSucc) = (mixedPieceBump k).castSucc := by decide

private theorem mixed_group_eq_of_eq {V : Type} {fixed c : Fin 10 → V}
    (hc : mixedDoublecrossTemplate.Placement fixed c) (hproper : c 9 ≠ c 8)
    {i j : Fin 10} (he : c i = c j) : mixedGroup i = mixedGroup j := by
  by_cases h : i = j
  · exact congrArg _ h
  · obtain ⟨_, e, hjoin⟩ := hc.2 i j h he
    have test : ∀ (i j : Fin 10) (e : Fin 6),
        ((mixedDoublecrossEdgeStart e = i ∧ mixedDoublecrossEdgeEnd e = j) ∨ (mixedDoublecrossEdgeStart e = j ∧ mixedDoublecrossEdgeEnd e = i)) →
        mixedGroup i = mixedGroup j ∨ (i = 9 ∧ j = 8) ∨ (i = 8 ∧ j = 9) := by decide
    rcases test i j e hjoin with hh | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hh
    · exact (hproper he).elim
    · exact (hproper he.symm).elim

private theorem mixed_index (k : Fin 6) : k = 5 ∨ ∃ l : Fin 5, k = l.castSucc := by
  by_cases h : k = 5
  · exact Or.inl h
  have hn : k.val ≠ 5 := fun h' => h (Fin.ext h')
  exact Or.inr ⟨⟨k.val, by have := k.isLt; omega⟩, Fin.ext rfl⟩

private theorem mixed_connector_not_bump (k : Fin 5) : (5 : Fin 6) ≠ k.castSucc := by
  intro h
  have hh := congrArg Fin.val h
  change 5 = k.val at hh
  have := k.isLt
  omega

/-- Split the first bump at the connector attachment and mark the free
connector end as a separate leaf. -/
theorem mixed_doublecross_template_of_witness {V E : Type} {S : Society V E} {Ω : CyclicPerm V}
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {Q : Graph V E} {a b : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds S.G Q a b) (ha : a ∈ V(P 0))
    (hboff : b ∉ ⋃ i, V(P i))
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))) :
    let c := mixedDoublecrossVertices u v a b
    mixedDoublecrossTemplate.Placement c c ∧ c 9 ≠ c 8 ∧
      Nonempty (SubdivisionPaths S.G c mixedDoublecrossTemplate.a mixedDoublecrossTemplate.b) := by
  classical
  dsimp only
  let c := mixedDoublecrossVertices u v a b
  have hproper : c 9 ≠ c 8 := by
    intro h
    change a = b at h
    exact hboff (mem_iUnion.mpr ⟨0, h ▸ ha⟩)
  have hcv (i : Fin 10) (hi : i ≠ 8) :
      ∃ k : Fin 4, mixedGroup i = k.castSucc ∧ c i ∈ V(P k) := by
    fin_cases i
    · exact ⟨0, rfl, (hP 0).1.1.left_mem⟩
    · exact ⟨1, rfl, (hP 1).1.1.left_mem⟩
    · exact ⟨0, rfl, (hP 0).1.1.right_mem⟩
    · exact ⟨1, rfl, (hP 1).1.1.right_mem⟩
    · exact ⟨2, rfl, (hP 2).1.1.left_mem⟩
    · exact ⟨3, rfl, (hP 3).1.1.left_mem⟩
    · exact ⟨2, rfl, (hP 2).1.1.right_mem⟩
    · exact ⟨3, rfl, (hP 3).1.1.right_mem⟩
    · exact (hi rfl).elim
    · exact ⟨0, rfl, ha⟩
  have eq_group {i j : Fin 10} (h : c i = c j) : mixedGroup i = mixedGroup j := by
    by_cases hi : i = 8 <;> by_cases hj : j = 8
    · exact congrArg _ (hi.trans hj.symm)
    · subst i
      obtain ⟨k, _, hk⟩ := hcv j hj
      change b = c j at h
      exact (hboff (mem_iUnion.mpr ⟨k, h.symm ▸ hk⟩)).elim
    · subst j
      obtain ⟨k, _, hk⟩ := hcv i hi
      change c i = b at h
      exact (hboff (mem_iUnion.mpr ⟨k, h ▸ hk⟩)).elim
    · obtain ⟨k, hk, hki⟩ := hcv i hi
      obtain ⟨l, hl, hlj⟩ := hcv j hj
      have he : k = l := by
        by_contra hn
        exact disjoint_left.mp (hd hn) hki (h.symm ▸ hlj)
      exact hk.trans ((congrArg Fin.castSucc he).trans hl.symm)
  have htoes : Function.Injective (fun i : Fin 8 => c (i.castAdd 2)) := by
    apply List.nodup_ofFn.mp
    convert hcw.1 using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have hleaves {i j : Fin 10} (hi : i.val < 9) (hj : j.val < 9) (h : c i = c j) : i = j := by
    have hg := eq_group h
    by_cases hi' : i.val < 8 <;> by_cases hj' : j.val < 8
    · have he := htoes (show c ((⟨i.val, hi'⟩ : Fin 8).castAdd 2) =
          c ((⟨j.val, hj'⟩ : Fin 8).castAdd 2) from h)
      exact Fin.ext (congrArg (fun e : Fin 8 => e.val) he)
    · have h' : j = 8 := Fin.ext (by omega)
      have test : ∀ k : Fin 10, k.val < 8 → mixedGroup k ≠ 4 := by decide
      exact (test i hi' (hg.trans (congrArg mixedGroup h'))).elim
    · have h' : i = 8 := Fin.ext (by omega)
      have test : ∀ k : Fin 10, k.val < 8 → mixedGroup k ≠ 4 := by decide
      exact (test j hj' (hg.symm.trans (congrArg mixedGroup h'))).elim
    · exact Fin.ext (by omega)
  have hc : mixedDoublecrossTemplate.Placement c c := by
    refine ⟨fun _ _ => rfl, fun i j hij he => ?_⟩
    have hg := eq_group he
    change ((i.val < 9 ∧ ¬ j.val < 9) ∨ (j.val < 9 ∧ ¬ i.val < 9)) ∧
      ∃ e, (mixedDoublecrossEdgeStart e = i ∧ mixedDoublecrossEdgeEnd e = j) ∨ (mixedDoublecrossEdgeStart e = j ∧ mixedDoublecrossEdgeEnd e = i)
    by_cases hi : i.val < 9 <;> by_cases hj : j.val < 9
    · exact (hij (hleaves hi hj he)).elim
    · have test : ∀ (i j : Fin 10), i.val < 9 → ¬ j.val < 9 → mixedGroup i = mixedGroup j →
          ∃ e, (mixedDoublecrossEdgeStart e = i ∧ mixedDoublecrossEdgeEnd e = j) ∨ (mixedDoublecrossEdgeStart e = j ∧ mixedDoublecrossEdgeEnd e = i) := by decide
      exact ⟨Or.inl ⟨hi, hj⟩, test _ _ hi hj hg⟩
    · have test : ∀ (i j : Fin 10), j.val < 9 → ¬ i.val < 9 → mixedGroup i = mixedGroup j →
          ∃ e, (mixedDoublecrossEdgeStart e = i ∧ mixedDoublecrossEdgeEnd e = j) ∨ (mixedDoublecrossEdgeStart e = j ∧ mixedDoublecrossEdgeEnd e = i) := by decide
      exact ⟨Or.inr ⟨hj, hi⟩, test _ _ hj hi hg⟩
    · exact (hij ((mixed_only_junction i hi).trans (mixed_only_junction j hj).symm)).elim
  obtain ⟨A, B, hAP, hBP, hA, hB, _, hAB, _⟩ := (hP 0).1.1.exists_split_at ha
  let R : Fin 6 → Graph V E := ![A, B, P 1, P 2, P 3, Q]
  have hR (i : Fin 6) : IsGraphPathWithEnds S.G (R i) (c (mixedDoublecrossEdgeStart i)) (c (mixedDoublecrossEdgeEnd i)) := by
    fin_cases i
    · exact hA.mono (hP 0).1.1.le
    · exact hB.mono (hP 0).1.1.le
    · exact (hP 1).1.1
    · exact (hP 2).1.1
    · exact (hP 3).1.1
    · exact hQ
  have base (i : Fin 5) : R i.castSucc ≤ P (mixedPieceBump i) := by
    fin_cases i
    · exact hAP
    · exact hBP
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
  have hQtest {i : Fin 4} {x : V} (hx : x ∈ V(Q)) (hi : x ∈ V(P i)) : x = a := by
    have hm : x ∈ ⋃ i, V(P i) := mem_iUnion.mpr ⟨i, hi⟩
    have he : x ∈ ({a, b} : Set V) := by
      by_contra hn
      exact disjoint_left.mp hQi ⟨hx, hn⟩ hm
    exact he.elim id (fun h => (hboff (h ▸ hm)).elim)
  have hcontact : ∀ ⦃i j⦄, i ≠ j →
      V(R i) ∩ V(R j) ⊆ {c (mixedDoublecrossEdgeStart i), c (mixedDoublecrossEdgeEnd i)} := by
    intro i j hij x hx
    rcases mixed_index i with rfl | ⟨k, rfl⟩ <;> rcases mixed_index j with rfl | ⟨l, rfl⟩
    · exact (hij rfl).elim
    · exact Or.inl (hQtest hx.1 ((base l).vertexSet_mono hx.2))
    · have he := hQtest hx.2 ((base k).vertexSet_mono hx.1)
      have hg : mixedPieceBump k = 0 := by
        by_contra hn
        exact disjoint_left.mp (hd hn) (he ▸ ((base k).vertexSet_mono hx.1)) ha
      have test : ∀ k : Fin 5, mixedPieceBump k = 0 → k = 0 ∨ k = 1 := by decide
      rcases test k hg with rfl | rfl
      · exact Or.inr he
      · exact Or.inl he
    · by_cases hg : mixedPieceBump k = mixedPieceBump l
      · have test : ∀ k l : Fin 5, k ≠ l → mixedPieceBump k = mixedPieceBump l →
            (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) := by decide
        rcases test k l (fun h => hij (congrArg Fin.castSucc h)) hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (mem_singleton_iff.mp (hAB ▸ (show x ∈ V(A) ∩ V(B) from hx)))
        · exact Or.inl (mem_singleton_iff.mp (hAB ▸ (show x ∈ V(A) ∩ V(B) from ⟨hx.2, hx.1⟩)))
      · exact (disjoint_left.mp (hd hg) ((base k).vertexSet_mono hx.1)
          ((base l).vertexSet_mono hx.2)).elim
  exact ⟨hc, hproper, ⟨mixedDoublecrossTemplate.subdivisionPaths_of_piece_contacts R hR hcontact⟩⟩

/-- Glue the two arms of the first bump in a later realisation. -/
noncomputable def mixedDoublecrossBumps {V E : Type} {G : Graph V E} {c : Fin 10 → V}
    (P : SubdivisionPaths G c mixedDoublecrossTemplate.a mixedDoublecrossTemplate.b) :
    Fin 4 → Graph V E :=
  ![subgraphUnion G (P.path 0) (P.path 1), P.path 2, P.path 3, P.path 4]

private theorem mixed_bump_piece {V E : Type} {G : Graph V E} {c : Fin 10 → V}
    (P : SubdivisionPaths G c mixedDoublecrossTemplate.a mixedDoublecrossTemplate.b)
    {i : Fin 4} {x : V} (hx : x ∈ V(mixedDoublecrossBumps P i)) :
    ∃ k : Fin 5, mixedPieceBump k = i ∧ x ∈ V(P.path k.castSucc) := by
  fin_cases i
  · change x ∈ V(P.path 0) ∪ V(P.path 1) at hx
    exact hx.elim (fun h => ⟨0, rfl, h⟩) (fun h => ⟨1, rfl, h⟩)
  · exact ⟨2, rfl, hx⟩
  · exact ⟨3, rfl, hx⟩
  · exact ⟨4, rfl, hx⟩

/-- Each recovered bump uses only the realised template edges. -/
theorem mixed_doublecross_bump_edges_supported {V E : Type} {G : Graph V E} {c : Fin 10 → V}
    (P : SubdivisionPaths G c mixedDoublecrossTemplate.a mixedDoublecrossTemplate.b) (i : Fin 4) :
    E(mixedDoublecrossBumps P i) ⊆ ⋃ k, E(P.path k) := by
  fin_cases i
  · change E(subgraphUnion G (P.path 0) (P.path 1)) ⊆ ⋃ k, E(P.path k)
    rw [edgeSet_subgraphUnion (P.ends 0).le (P.ends 1).le]
    exact union_subset (subset_iUnion (fun k => E(P.path k)) 0) (subset_iUnion (fun k => E(P.path k)) 1)
  · exact subset_iUnion (fun k => E(P.path k)) 2
  · exact subset_iUnion (fun k => E(P.path k)) 3
  · exact subset_iUnion (fun k => E(P.path k)) 4

/-- Recover the four bumps and the connector incidence with the first
bump, including when the attachment coincides with a toe of that bump. -/
theorem mixed_doublecross_bumps_of_template {V E : Type} {S : Society V E}
    {u v : Fin 4 → V} {a b : V} {c : Fin 10 → V}
    (hbar : S.Ω.bar = (range u ∪ range v) ∪ {b})
    (hc : mixedDoublecrossTemplate.Placement (mixedDoublecrossVertices u v a b) c)
    (hproper : c 9 ≠ c 8)
    (P : SubdivisionPaths S.G c mixedDoublecrossTemplate.a mixedDoublecrossTemplate.b) :
    let B := mixedDoublecrossBumps P
    let Q := P.path 5
    (∀ i, IsBump S (B i) (u i) (v i)) ∧
      Pairwise (fun i j => Disjoint V(B i) V(B j)) ∧
      IsGraphPathWithEnds S.G Q (c 9) b ∧
      V(B 0) ∩ V(Q) = {c 9} ∧
      (∀ i, i ≠ 0 → Disjoint V(Q) V(B i)) ∧
      b ∉ ⋃ i, V(B i) ∧
      Disjoint (V(Q) \ {c 9, b}) (⋃ i, V(B i)) ∧
      V(Q) ∩ S.Ω.bar ⊆ {c 9, b} := by
  classical
  dsimp only
  let B := mixedDoublecrossBumps P
  let Q := P.path 5
  have htoeA (i : Fin 4) : c (mixedToeA i) = u i := by
    fin_cases i
    · exact hc.1 0 (by change 0 < 9; decide)
    · exact hc.1 1 (by change 1 < 9; decide)
    · exact hc.1 4 (by change 4 < 9; decide)
    · exact hc.1 5 (by change 5 < 9; decide)
  have htoeB (i : Fin 4) : c (mixedToeB i) = v i := by
    fin_cases i
    · exact hc.1 2 (by change 2 < 9; decide)
    · exact hc.1 3 (by change 3 < 9; decide)
    · exact hc.1 6 (by change 6 < 9; decide)
    · exact hc.1 7 (by change 7 < 9; decide)
  have hb : c 8 = b := hc.1 8 (by change 8 < 9; decide)
  have hbar' {x : V} (hx : x ∈ S.Ω.bar) : ∃ j : Fin 10, j.val < 9 ∧ c j = x := by
    rcases (show x ∈ (range u ∪ range v) ∪ {b} from hbar ▸ hx) with (⟨k, hk⟩ | ⟨k, hk⟩) | hk
    · exact ⟨mixedToeA k, (show ∀ t : Fin 4, (mixedToeA t).val < 9 from by decide) k, (htoeA k).trans hk⟩
    · exact ⟨mixedToeB k, (show ∀ t : Fin 4, (mixedToeB t).val < 9 from by decide) k, (htoeB k).trans hk⟩
    · exact ⟨8, by decide, hb.trans (mem_singleton_iff.mp hk).symm⟩
  have leaf_ne {i j : Fin 10} (hi : i.val < 9) (hj : j.val < 9) (hne : i ≠ j) : c i ≠ c j := by
    intro he
    have h := (hc.2 i j hne he).1
    exact h.elim (fun h => h.2 hj) (fun h => h.2 hi)
  have meet₀ : V(P.path 0) ∩ V(P.path 1) = {c 9} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨(P.ends 0).right_mem, (P.ends 1).left_mem⟩)
    intro x hx
    have hxr := P.meet (by decide : (0 : Fin 6) ≠ 1) hx
    rcases (P.centres 0).subset ⟨hx.1, hxr⟩ with h | h
    · rcases (P.centres 1).subset ⟨hx.2, hxr⟩ with h' | h'
      · exact h'
      · exact (leaf_ne (i := 0) (j := 2) (by decide) (by decide) (by decide) (h.symm.trans h')).elim
    · exact h
  have hBP (i : Fin 4) : IsGraphPathWithEnds S.G (B i) (c (mixedToeA i)) (c (mixedToeB i)) := by
    fin_cases i
    · exact (P.ends 0).subgraphUnion (P.ends 1) meet₀
    · exact P.ends 2
    · exact P.ends 3
    · exact P.ends 4
  have point_group {i : Fin 4} {x : V} (hx : x ∈ V(B i)) (hx' : x ∈ range c) :
      ∃ j, c j = x ∧ mixedGroup j = i.castSucc := by
    obtain ⟨k, hk, hxp⟩ := mixed_bump_piece P hx
    have hend := mixed_piece_groups k
    rcases (P.centres k.castSucc).subset ⟨hxp, hx'⟩ with h | h
    · exact ⟨mixedDoublecrossEdgeStart k.castSucc, h.symm, hend.1.trans (congrArg Fin.castSucc hk)⟩
    · exact ⟨mixedDoublecrossEdgeEnd k.castSucc, h.symm, hend.2.trans (congrArg Fin.castSucc hk)⟩
  have hB (i : Fin 4) : IsBump S (B i) (u i) (v i) := by
    refine ⟨⟨?_, ?_, hbar.symm ▸ Or.inl (Or.inl (mem_range_self i)),
      hbar.symm ▸ Or.inl (Or.inr (mem_range_self i))⟩, ?_⟩
    · simpa only [htoeA, htoeB] using hBP i
    · have h := leaf_ne (i := mixedToeA i) (j := mixedToeB i)
        ((show ∀ k : Fin 4, (mixedToeA k).val < 9 from by decide) i)
        ((show ∀ k : Fin 4, (mixedToeB k).val < 9 from by decide) i)
        ((show ∀ k : Fin 4, mixedToeA k ≠ mixedToeB k from by decide) i)
      simpa only [htoeA, htoeB] using h
    · rintro x ⟨hx, hxb⟩
      obtain ⟨j, hj, hjx⟩ := hbar' hxb
      obtain ⟨k, hkx, hg⟩ := point_group hx ⟨j, hjx⟩
      have hg' := (mixed_group_eq_of_eq hc hproper (hjx.trans hkx.symm)).trans hg
      have test : ∀ (i : Fin 4) (j : Fin 10), j.val < 9 → mixedGroup j = i.castSucc →
          j = mixedToeA i ∨ j = mixedToeB i := by decide
      rcases test i j hj hg' with he | he
      · exact Or.inl (hjx.symm.trans ((congrArg c he).trans (htoeA i)))
      · exact Or.inr (hjx.symm.trans ((congrArg c he).trans (htoeB i)))
  have hBd : Pairwise (fun i j => Disjoint V(B i) V(B j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨k, hk, hxk⟩ := mixed_bump_piece P hi
    obtain ⟨l, hl, hxl⟩ := mixed_bump_piece P hj
    have hkl : k.castSucc ≠ l.castSucc := by
      intro h
      have he : k = l := Fin.ext (congrArg (fun e : Fin 6 => e.val) h)
      exact hij (hk.symm.trans ((congrArg mixedPieceBump he).trans hl))
    have hxr := P.meet hkl ⟨hxk, hxl⟩
    obtain ⟨p, hp, hgp⟩ := point_group hi hxr
    obtain ⟨q, hq, hgq⟩ := point_group hj hxr
    have he := hgp.symm.trans ((mixed_group_eq_of_eq hc hproper (hp.trans hq.symm)).trans hgq)
    exact hij (Fin.ext (congrArg (fun k : Fin 5 => k.val) he))
  have hboff {i : Fin 4} (h : b ∈ V(B i)) : False := by
    obtain ⟨p, hp, hgp⟩ := point_group h ⟨8, hb⟩
    have hg := (mixed_group_eq_of_eq hc hproper (hb.trans hp.symm)).trans hgp
    have hv := congrArg Fin.val hg
    change 4 = i.val at hv
    omega
  have hQend {i : Fin 4} {x : V} (hx : x ∈ V(Q)) (hi : x ∈ V(B i)) : x = c 9 := by
    obtain ⟨k, _, hk⟩ := mixed_bump_piece P hi
    rcases (P.centres 5).subset ⟨hx, P.meet (mixed_connector_not_bump k) ⟨hx, hk⟩⟩ with h | h
    · exact h
    · exact (hboff ((h.trans hb) ▸ hi)).elim
  have ha : c 9 ∈ V(B 0) := Or.inl (P.ends (0 : Fin 6)).right_mem
  refine ⟨hB, hBd, hb ▸ P.ends 5, ?_, ?_, ?_, ?_, ?_⟩
  · exact subset_antisymm (fun _ h => hQend h.2 h.1)
      (singleton_subset_iff.mpr ⟨ha, (P.ends 5).left_mem⟩)
  · intro i hi
    exact disjoint_left.mpr fun _ hx hxB => disjoint_left.mp (hBd hi) ((hQend hx hxB) ▸ hxB) ha
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hboff hi
  · refine disjoint_left.mpr fun x hx hi => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hi
    exact hx.2 (Or.inl (hQend hx.1 hi))
  · rintro x ⟨hx, hxS⟩
    obtain ⟨i, _, hi⟩ := hbar' hxS
    have hm := (P.centres 5).subset ⟨hx, i, hi⟩
    exact hm.elim Or.inl (fun h => Or.inr (h.trans hb))

/-- Rerouting the attachment to a fresh vertex preserves separation
from the fixed free end of the connector. -/
theorem mixed_doublecross_proper_update {V : Type} {c : Fin 10 → V} (_h : c 9 ≠ c 8)
    (i : Fin 10) (hi : i ∉ mixedDoublecrossTemplate.leaves) (z : V) (hz : z ∉ range c) :
    Function.update c i z 9 ≠ Function.update c i z 8 := by
  classical
  have hi' : i = 9 := mixed_only_junction i hi
  subst i
  rw [Function.update_self, Function.update_of_ne (by decide : (8 : Fin 10) ≠ 9)]
  exact fun h' => hz ⟨8, h'.symm⟩

/-- An exterior attachment in the mixed template yields an inner return
whose only labelled vertex off the inner cuff is that attachment. -/
theorem mixed_doublecross_template_special_return {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N) (hrural : N.IsRural)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {a b : V} {c : Fin 10 → V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hbar : S.Ω.bar = (range u ∪ range v) ∪ {b})
    (hb : b ∈ Ω.interval (v 1) (u 2))
    (hc : mixedDoublecrossTemplate.Placement (mixedDoublecrossVertices u v a b) c)
    (hproper : c 9 ≠ c 8)
    (P : SubdivisionPaths S.G c mixedDoublecrossTemplate.a mixedDoublecrossTemplate.b)
    {F : Graph V E} (hFS : F ≤ S.G) (hFP : ∀ i, P.path i ≤ F) (hFE : E(F) ⊆ ⋃ i, E(P.path i))
    (hout : ∃ i ∉ mixedDoublecrossTemplate.leaves, c i ∈ V(N.G) \ N.Ω₀.bar) :
    ∃ (R : InnerReturn D) (w : Fin 10), w ∉ mixedDoublecrossTemplate.leaves ∧
      R.graph ≤ F ∧ (V(R.graph) \ N.Ω₀.bar) ∩ range c = {c w} := by
  let B := mixedDoublecrossBumps P
  obtain ⟨hB, hd, hQ, hQ9, hQother, _, _, _⟩ := mixed_doublecross_bumps_of_template hbar hc hproper P
  obtain ⟨w, hw, hwo⟩ := hout
  have hw' : w = 9 := mixed_only_junction w hw
  subst w
  obtain ⟨R, x, y, hx, hy, hxy, hR, hR₀, h9, hRS⟩ :=
    separated_doublecross_mixed_bump_has_special_return hcomp hrural hΩ hcw hB hd hQ hQ9
      (hQother 1 (by decide)) (hQother 3 (by decide)) hb hwo
  have hB₀ : B 0 ≤ F :=
    (subgraphUnion_le_iff (P.ends 0).le (P.ends 1).le hFS).mpr ⟨hFP 0, hFP 1⟩
  have hRF := hRS.trans ((subgraphUnion_le_iff (hB 0).1.1.le hQ.le hFS).mpr ⟨hB₀, hFP 5⟩)
  have only_junction {z : V} (hz : z ∈ (V(R) \ {x, y}) ∩ range c) : z = c 9 := by
    by_contra hn
    obtain ⟨i, hi⟩ := hz.2
    have hil : i ∈ mixedDoublecrossTemplate.leaves := by
      by_contra h
      have h' := mixed_only_junction i h
      exact hn (hi.symm.trans (congrArg c h'))
    have isolate (j : Fin 10) (hj : j ≠ i) (he : c j = c i) : False := by
      have hp := (hc.2 j i hj he).1
      have hjl : j ∉ mixedDoublecrossTemplate.leaves := hp.elim (fun h => (h.2 hil).elim) And.right
      have h' := mixed_only_junction j hjl
      exact hn ((hi.symm.trans he.symm).trans (congrArg c h'))
    exact (mixedDoublecrossTemplate.unmerged_leaf_not_internal P hil isolate
      (hR.mono hcomp.1.1.2.1) (hRF.edgeSet_mono.trans hFE) (hi.symm ▸ hz.1))
  obtain ⟨R', hR'g, _, _⟩ := inner_return_of_return_path hclean hR hxy hx hy hR₀
  refine ⟨R', 9, by change ¬ 9 < 9; decide, hR'g.symm ▸ hRF, ?_⟩
  rw [hR'g]
  refine subset_antisymm ?_ (singleton_subset_iff.mpr
    ⟨⟨h9.1, fun h => disjoint_left.mp hR₀ h9 h⟩, mem_range_self 9⟩)
  rintro z ⟨hz, hzc⟩
  exact only_junction ⟨⟨hz.1, fun h => h.elim (fun h => hz.2 (h.symm ▸ hx))
    (fun h => hz.2 (h.symm ▸ hy))⟩, hzc⟩

end Paper2.ExtLinkages
