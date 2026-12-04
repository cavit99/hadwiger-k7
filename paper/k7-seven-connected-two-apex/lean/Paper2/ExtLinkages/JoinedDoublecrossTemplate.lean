module

public import Paper2.ExtLinkages.TargetTemplate
public import Paper2.ExtLinkages.SeparatedDoublecross
public import Paper2.ExtLinkages.SpecialPockets
import GraphMinor.GM09.Section11b
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! The forest template of a separated doublecross whose connector
attaches to both bumps. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09

def joinedA : Fin 7 → Fin 10 := ![0, 8, 1, 4, 9, 5, 8]

def joinedB : Fin 7 → Fin 10 := ![8, 2, 3, 9, 6, 7, 9]

private def joinedLeafEdge : Fin 10 → Fin 7 := ![0, 2, 1, 2, 3, 5, 4, 5, 0, 3]

private theorem joined_leaf_edge : ∀ (v : Fin 10) (e : Fin 7), v.val < 8 →
    ((joinedA e = v ∨ joinedB e = v) ↔ e = joinedLeafEdge v) := by decide

private theorem joined_template_acyclic :
    (SimpleGraph.fromEdgeSet (range fun e => s(joinedA e, joinedB e))).IsAcyclic := by
  let H := SimpleGraph.fromEdgeSet (range fun e => s(joinedA e, joinedB e))
  have hleaf {v x y : Fin 10} (hv : v.val < 8) (hx : H.Adj v x) (hy : H.Adj v y) : x = y := by
    obtain ⟨⟨i, hi⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hx
    obtain ⟨⟨j, hj⟩, hn⟩ := (SimpleGraph.fromEdgeSet_adj _).mp hy
    have hii := (joined_leaf_edge v i hv).mp ((Sym2.eq_iff.mp hi).elim
      (fun h => Or.inl h.1) (fun h => Or.inr h.2))
    have hjj := (joined_leaf_edge v j hv).mp ((Sym2.eq_iff.mp hj).elim
      (fun h => Or.inl h.1) (fun h => Or.inr h.2))
    have he : i = j := hii.trans hjj.symm
    rw [← he] at hj
    exact (Sym2.eq_iff.mp (hi.symm.trans hj)).elim And.right (fun h => (hn h.1).elim)
  intro u p hp
  have outside_leaves (v : Fin 10) (hv : v ∈ p.support) : v = 8 ∨ v = 9 := by
    by_contra h
    have hl : v.val < 8 := by
      fin_cases v <;> first | decide | exact (h (by decide)).elim
    have hsub : (p.toSubgraph.neighborSet v).Subsingleton :=
      fun x hx y hy => hleaf hl hx.adj_sub hy.adj_sub
    have hl' := Set.ncard_le_one_iff_subsingleton.mpr hsub
    rw [hp.ncard_neighborSet_toSubgraph_eq_two hv] at hl'
    omega
  have hsub : (p.toSubgraph.neighborSet u).Subsingleton := by
    intro x hx y hy
    have hx' := outside_leaves x (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hx.symm))
    have hy' := outside_leaves y (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy.symm))
    have hu := outside_leaves u p.start_mem_support
    have hux := hx.adj_sub.ne
    have huy := hy.adj_sub.ne
    rcases hu with rfl | rfl <;> rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
      first | rfl | exact (hux rfl).elim | exact (huy rfl).elim
  have hl' := Set.ncard_le_one_iff_subsingleton.mpr hsub
  rw [hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support] at hl'
  omega

/-- The connector joins two trivalent vertices. Each is adjacent to
the two toes of its bump, and the other two bumps are single edges. -/
def joinedDoublecrossTemplate : TargetTemplate 10 7 where
  a := joinedA
  b := joinedB
  leaves := {v | v.val < 8}
  noLoop := by decide
  edgesInjective := by
    have h : ∀ i j : Fin 7, s(joinedA i, joinedB i) = s(joinedA j, joinedB j) → i = j := by decide
    exact fun {i j} => h i j
  leafEdge := by
    intro v hv
    exact ⟨joinedLeafEdge v, (joined_leaf_edge v _ hv).mpr rfl,
      fun e he => (joined_leaf_edge v e hv).mp he⟩
  star := by
    intro v hv
    have hv' : v = 8 ∨ v = 9 := by
      change ¬ v.val < 8 at hv
      fin_cases v <;> first | decide | exact (hv (by decide)).elim
    rcases hv' with rfl | rfl
    · let e : Fin 3 ↪ Fin 7 := ⟨![0, 1, 6], by decide⟩
      refine ⟨e, ?_⟩
      ext i
      change (∃ j : Fin 3, e j = i) ↔ (joinedA i = 8 ∨ joinedB i = 8)
      fin_cases i <;> decide
    · let e : Fin 3 ↪ Fin 7 := ⟨![3, 4, 6], by decide⟩
      refine ⟨e, ?_⟩
      ext i
      change (∃ j : Fin 3, e j = i) ↔ (joinedA i = 9 ∨ joinedB i = 9)
      fin_cases i <;> decide
  forest := by exact joined_template_acyclic

/-- The first eight indices are the toes in clockwise order. The last
two indices name the connector attachments. -/
def joinedDoublecrossVertices {V : Type} (u v : Fin 4 → V) (a b : V) : Fin 10 → V :=
  ![u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3, a, b]

private def joinedBumpOf : Fin 10 → Fin 4 := ![0, 1, 0, 1, 2, 3, 2, 3, 0, 2]

private def joinedToeA : Fin 4 → Fin 10 := ![0, 1, 4, 5]

private def joinedToeB : Fin 4 → Fin 10 := ![2, 3, 6, 7]

private def joinedPieceBump : Fin 6 → Fin 4 := ![0, 0, 1, 2, 2, 3]

private theorem joined_piece_ends : ∀ i : Fin 6,
    joinedBumpOf (joinedA i.castSucc) = joinedPieceBump i ∧
    joinedBumpOf (joinedB i.castSucc) = joinedPieceBump i := by decide

private theorem joined_related (i j : Fin 10) (e : Fin 7) :
    (i.val < 8 ∨ j.val < 8) → joinedDoublecrossTemplate.Joins e i j →
    joinedBumpOf i = joinedBumpOf j := by
  have h : ∀ (i j : Fin 10) (e : Fin 7), (i.val < 8 ∨ j.val < 8) →
      ((joinedA e = i ∧ joinedB e = j) ∨ (joinedA e = j ∧ joinedB e = i)) →
      joinedBumpOf i = joinedBumpOf j := by decide
  exact h i j e

private theorem joined_group_eq_of_eq {V : Type} {fixed c : Fin 10 → V}
    (hc : joinedDoublecrossTemplate.Placement fixed c) {i j : Fin 10} (he : c i = c j) :
    joinedBumpOf i = joinedBumpOf j := by
  by_cases h : i = j
  · exact congrArg _ h
  · obtain ⟨hl, e, hjoin⟩ := hc.2 i j h he
    exact joined_related i j e (hl.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hjoin

/-- Splitting each joined bump at its attachment realises the template.
The path to a coincident toe is allowed to be a singleton. -/
theorem joined_doublecross_template_of_witness {V E : Type} {S : Society V E} {Ω : CyclicPerm V}
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {Q : Graph V E} {a b : V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds S.G Q a b) (ha : a ∈ V(P 0)) (hb : b ∈ V(P 2))
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))) :
    let c := joinedDoublecrossVertices u v a b
    joinedDoublecrossTemplate.Placement c c ∧
      Nonempty (SubdivisionPaths S.G c joinedDoublecrossTemplate.a joinedDoublecrossTemplate.b) := by
  classical
  dsimp only
  let c := joinedDoublecrossVertices u v a b
  have hcv (i : Fin 10) : c i ∈ V(P (joinedBumpOf i)) := by
    fin_cases i
    · exact (hP 0).1.1.left_mem
    · exact (hP 1).1.1.left_mem
    · exact (hP 0).1.1.right_mem
    · exact (hP 1).1.1.right_mem
    · exact (hP 2).1.1.left_mem
    · exact (hP 3).1.1.left_mem
    · exact (hP 2).1.1.right_mem
    · exact (hP 3).1.1.right_mem
    · exact ha
    · exact hb
  have eq_group {i j : Fin 10} (h : c i = c j) : joinedBumpOf i = joinedBumpOf j := by
    by_contra hn
    exact disjoint_left.mp (hd hn) (hcv i) (h.symm ▸ hcv j)
  have hleaves : Function.Injective (fun i : Fin 8 => c (i.castAdd 2)) := by
    apply List.nodup_ofFn.mp
    convert hcw.1 using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have hc : joinedDoublecrossTemplate.Placement c c := by
    refine ⟨fun _ _ => rfl, fun i j hij he => ?_⟩
    have hg := eq_group he
    change ((i.val < 8 ∧ ¬ j.val < 8) ∨ (j.val < 8 ∧ ¬ i.val < 8)) ∧
      ∃ e, (joinedA e = i ∧ joinedB e = j) ∨ (joinedA e = j ∧ joinedB e = i)
    by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
    · have h := hleaves (show c ((⟨i.val, hi⟩ : Fin 8).castAdd 2) =
          c ((⟨j.val, hj⟩ : Fin 8).castAdd 2) from he)
      exact (hij (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) h))).elim
    · refine ⟨Or.inl ⟨hi, hj⟩, ?_⟩
      have test : ∀ (i j : Fin 10), i.val < 8 → ¬ j.val < 8 → joinedBumpOf i = joinedBumpOf j →
          ∃ e, (joinedA e = i ∧ joinedB e = j) ∨ (joinedA e = j ∧ joinedB e = i) := by decide
      exact test _ _ hi hj hg
    · refine ⟨Or.inr ⟨hj, hi⟩, ?_⟩
      have test : ∀ (i j : Fin 10), j.val < 8 → ¬ i.val < 8 → joinedBumpOf i = joinedBumpOf j →
          ∃ e, (joinedA e = i ∧ joinedB e = j) ∨ (joinedA e = j ∧ joinedB e = i) := by decide
      exact test _ _ hj hi hg
    · have test : ∀ (i j : Fin 10), ¬ i.val < 8 → ¬ j.val < 8 →
          joinedBumpOf i = joinedBumpOf j → i = j := by decide
      exact (hij (test _ _ hi hj hg)).elim
  obtain ⟨A, B, hAP, hBP, hA, hB, _, hAB, _⟩ := (hP 0).1.1.exists_split_at ha
  obtain ⟨C, D, hCP, hDP, hC, hD, _, hCD, _⟩ := (hP 2).1.1.exists_split_at hb
  let R : Fin 7 → Graph V E := ![A, B, P 1, C, D, P 3, Q]
  have hR (i : Fin 7) : IsGraphPathWithEnds S.G (R i) (c (joinedA i)) (c (joinedB i)) := by
    fin_cases i
    · exact hA.mono (hP 0).1.1.le
    · exact hB.mono (hP 0).1.1.le
    · exact (hP 1).1.1
    · exact hC.mono (hP 2).1.1.le
    · exact hD.mono (hP 2).1.1.le
    · exact (hP 3).1.1
    · exact hQ
  have base (i : Fin 6) : R i.castSucc ≤ P (joinedPieceBump i) := by
    fin_cases i
    · exact hAP
    · exact hBP
    · exact le_rfl
    · exact hCP
    · exact hDP
    · exact le_rfl
  have hQtest {i : Fin 4} {x : V} (hx : x ∈ V(Q)) (hi : x ∈ V(P i)) : x ∈ ({a, b} : Set V) := by
    by_contra hn
    exact disjoint_left.mp hQi ⟨hx, hn⟩ (mem_iUnion.mpr ⟨i, hi⟩)
  have index (k : Fin 7) : k = 6 ∨ ∃ l : Fin 6, k = l.castSucc := by
    by_cases h : k = 6
    · exact Or.inl h
    have hlt := k.isLt
    have hn : k.val ≠ 6 := fun h' => h (Fin.ext h')
    exact Or.inr ⟨⟨k.val, by omega⟩, Fin.ext rfl⟩
  refine ⟨hc, ⟨R, hR, ?_, ?_⟩⟩
  · intro i
    refine subset_antisymm ?_ ?_
    · rintro x ⟨hx, ⟨j, rfl⟩⟩
      rcases index i with rfl | ⟨k, rfl⟩
      · exact hQtest hx (hcv j)
      · have hgk : joinedBumpOf j = joinedPieceBump k := by
          by_contra hn
          exact disjoint_left.mp (hd hn) (hcv j) ((base k).vertexSet_mono hx)
        have test : ∀ (k : Fin 6) (j : Fin 10), joinedBumpOf j = joinedPieceBump k →
            (j = joinedA k.castSucc ∨ j = joinedB k.castSucc) ∨
            (k = 0 ∧ j = 2) ∨ (k = 1 ∧ j = 0) ∨ (k = 3 ∧ j = 6) ∨ (k = 4 ∧ j = 4) := by decide
        rcases test _ _ hgk with (rfl | rfl) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr (mem_singleton_iff.mp (hAB ▸ (show v 0 ∈ V(A) ∩ V(B) from ⟨hx, hB.right_mem⟩)))
        · exact Or.inl (mem_singleton_iff.mp (hAB ▸ (show u 0 ∈ V(A) ∩ V(B) from ⟨hA.left_mem, hx⟩)))
        · exact Or.inr (mem_singleton_iff.mp (hCD ▸ (show v 2 ∈ V(C) ∩ V(D) from ⟨hx, hD.right_mem⟩)))
        · exact Or.inl (mem_singleton_iff.mp (hCD ▸ (show u 2 ∈ V(C) ∩ V(D) from ⟨hC.left_mem, hx⟩)))
    · rintro x (rfl | rfl)
      · exact ⟨(hR i).left_mem, mem_range_self _⟩
      · exact ⟨(hR i).right_mem, mem_range_self _⟩
  · intro i j hij x hx
    rcases index i with rfl | ⟨k, rfl⟩ <;> rcases index j with rfl | ⟨l, rfl⟩
    · exact (hij rfl).elim
    · exact (hQtest hx.1 ((base l).vertexSet_mono hx.2)).elim
        (fun h => ⟨8, h.symm⟩) (fun h => ⟨9, h.symm⟩)
    · exact (hQtest hx.2 ((base k).vertexSet_mono hx.1)).elim
        (fun h => ⟨8, h.symm⟩) (fun h => ⟨9, h.symm⟩)
    · by_cases hgroup : joinedPieceBump k = joinedPieceBump l
      · have hkl : k ≠ l := fun h => hij (congrArg Fin.castSucc h)
        have test : ∀ k l : Fin 6, k ≠ l → joinedPieceBump k = joinedPieceBump l →
            (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) ∨ (k = 3 ∧ l = 4) ∨ (k = 4 ∧ l = 3) := by decide
        rcases test _ _ hkl hgroup with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨8, (mem_singleton_iff.mp (hAB ▸ (show x ∈ V(A) ∩ V(B) from hx))).symm⟩
        · exact ⟨8, (mem_singleton_iff.mp (hAB ▸ (show x ∈ V(A) ∩ V(B) from ⟨hx.2, hx.1⟩))).symm⟩
        · exact ⟨9, (mem_singleton_iff.mp (hCD ▸ (show x ∈ V(C) ∩ V(D) from hx))).symm⟩
        · exact ⟨9, (mem_singleton_iff.mp (hCD ▸ (show x ∈ V(C) ∩ V(D) from ⟨hx.2, hx.1⟩))).symm⟩
      · exact (disjoint_left.mp (hd hgroup) ((base k).vertexSet_mono hx.1)
          ((base l).vertexSet_mono hx.2)).elim

/-- Glue the two pieces of each joined bump in a later realisation. -/
noncomputable def joinedDoublecrossBumps {V E : Type} {G : Graph V E} {c : Fin 10 → V}
    (P : SubdivisionPaths G c joinedDoublecrossTemplate.a joinedDoublecrossTemplate.b) :
    Fin 4 → Graph V E :=
  ![subgraphUnion G (P.path 0) (P.path 1), P.path 2,
    subgraphUnion G (P.path 3) (P.path 4), P.path 5]

private theorem joined_bump_piece {V E : Type} {G : Graph V E} {c : Fin 10 → V}
    (P : SubdivisionPaths G c joinedDoublecrossTemplate.a joinedDoublecrossTemplate.b)
    {i : Fin 4} {x : V} (hx : x ∈ V(joinedDoublecrossBumps P i)) :
    ∃ k : Fin 6, joinedPieceBump k = i ∧ x ∈ V(P.path k.castSucc) := by
  fin_cases i
  · change x ∈ V(P.path 0) ∪ V(P.path 1) at hx
    exact hx.elim (fun h => ⟨0, rfl, h⟩) (fun h => ⟨1, rfl, h⟩)
  · exact ⟨2, rfl, hx⟩
  · change x ∈ V(P.path 3) ∪ V(P.path 4) at hx
    exact hx.elim (fun h => ⟨3, rfl, h⟩) (fun h => ⟨4, rfl, h⟩)
  · exact ⟨5, rfl, hx⟩

/-- Every placement of the joined template with the same leaves gives
the four original bump pairings and a connector with the same incidences.
Restricting the boundary to the fixed toes ensures the bumps are clean. -/
theorem joined_doublecross_bumps_of_template {V E : Type} {S : Society V E}
    {u v : Fin 4 → V} {a b : V} {c : Fin 10 → V}
    (hbar : S.Ω.bar = range u ∪ range v)
    (hc : joinedDoublecrossTemplate.Placement (joinedDoublecrossVertices u v a b) c)
    (P : SubdivisionPaths S.G c joinedDoublecrossTemplate.a joinedDoublecrossTemplate.b) :
    let B := joinedDoublecrossBumps P
    (∀ i, IsBump S (B i) (u i) (v i)) ∧
      Pairwise (fun i j => Disjoint V(B i) V(B j)) ∧
      c 8 ∈ V(B 0) ∧ c 9 ∈ V(B 2) ∧
      IsGraphPathWithEnds S.G (P.path 6) (c 8) (c 9) ∧
      Disjoint (V(P.path 6) \ {c 8, c 9}) (⋃ i, V(B i)) ∧
      (∀ (i : Fin 4) {F : Graph V E} {x y : V}, IsGraphPathWithEnds S.G F x y →
        F ≤ B i → c 8 ∉ V(F) → c 9 ∉ V(F) → ∃ k, F ≤ P.path k) := by
  classical
  dsimp only
  let B := joinedDoublecrossBumps P
  have htoeA (i : Fin 4) : c (joinedToeA i) = u i := by
    fin_cases i
    · exact hc.1 0 (show (0 : Fin 10).val < 8 from by decide)
    · exact hc.1 1 (show (1 : Fin 10).val < 8 from by decide)
    · exact hc.1 4 (show (4 : Fin 10).val < 8 from by decide)
    · exact hc.1 5 (show (5 : Fin 10).val < 8 from by decide)
  have htoeB (i : Fin 4) : c (joinedToeB i) = v i := by
    fin_cases i
    · exact hc.1 2 (show (2 : Fin 10).val < 8 from by decide)
    · exact hc.1 3 (show (3 : Fin 10).val < 8 from by decide)
    · exact hc.1 6 (show (6 : Fin 10).val < 8 from by decide)
    · exact hc.1 7 (show (7 : Fin 10).val < 8 from by decide)
  have leaf_ne {i j : Fin 10} (hi : i.val < 8) (hj : j.val < 8) (hne : i ≠ j) : c i ≠ c j := by
    intro he
    have h := (hc.2 i j hne he).1
    exact h.elim (fun h => h.2 hj) (fun h => h.2 hi)
  have meet_arms {A C : Graph V E} {p q w : Fin 10}
      (hp : p.val < 8) (hq : q.val < 8) (hne : p ≠ q)
      (hA : IsGraphPathWithEnds S.G A (c p) (c w)) (hC : IsGraphPathWithEnds S.G C (c w) (c q))
      (hAc : V(A) ∩ range c = {c p, c w}) (hCc : V(C) ∩ range c = {c w, c q})
      (hd : V(A) ∩ V(C) ⊆ range c) : V(A) ∩ V(C) = {c w} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hA.right_mem, hC.left_mem⟩)
    intro x hx
    have hxr := hd hx
    rcases hAc.subset ⟨hx.1, hxr⟩ with h | h
    · rcases hCc.subset ⟨hx.2, hxr⟩ with h' | h'
      · exact h'
      · exact (leaf_ne hp hq hne (h.symm.trans h')).elim
    · exact h
  have meet₀ : V(P.path 0) ∩ V(P.path 1) = {c 8} :=
    meet_arms (p := 0) (q := 2) (w := 8) (by decide) (by decide) (by decide)
      (P.ends 0) (P.ends 1) (P.centres 0) (P.centres 1)
      (P.meet (by decide : (0 : Fin 7) ≠ 1))
  have meet₂ : V(P.path 3) ∩ V(P.path 4) = {c 9} :=
    meet_arms (p := 4) (q := 6) (w := 9) (by decide) (by decide) (by decide)
      (P.ends 3) (P.ends 4) (P.centres 3) (P.centres 4)
      (P.meet (by decide : (3 : Fin 7) ≠ 4))
  have hBP (i : Fin 4) : IsGraphPathWithEnds S.G (B i) (c (joinedToeA i)) (c (joinedToeB i)) := by
    fin_cases i
    · exact (P.ends 0).subgraphUnion (P.ends 1) meet₀
    · exact P.ends 2
    · exact (P.ends 3).subgraphUnion (P.ends 4) meet₂
    · exact P.ends 5
  have point_group {i : Fin 4} {x : V} (hx : x ∈ V(B i)) (hx' : x ∈ range c) :
      ∃ j, c j = x ∧ joinedBumpOf j = i := by
    obtain ⟨k, hk, hxp⟩ := joined_bump_piece P hx
    have hend := joined_piece_ends k
    rcases (P.centres k.castSucc).subset ⟨hxp, hx'⟩ with h | h
    · exact ⟨joinedA k.castSucc, h.symm, hend.1.trans hk⟩
    · exact ⟨joinedB k.castSucc, h.symm, hend.2.trans hk⟩
  have hB (i : Fin 4) : IsBump S (B i) (u i) (v i) := by
    refine ⟨⟨?_, ?_, hbar.symm ▸ Or.inl (mem_range_self i),
      hbar.symm ▸ Or.inr (mem_range_self i)⟩, ?_⟩
    · simpa only [htoeA, htoeB] using hBP i
    · have h := leaf_ne (i := joinedToeA i) (j := joinedToeB i)
        ((show ∀ k : Fin 4, (joinedToeA k).val < 8 from by decide) i)
        ((show ∀ k : Fin 4, (joinedToeB k).val < 8 from by decide) i)
        ((show ∀ k : Fin 4, joinedToeA k ≠ joinedToeB k from by decide) i)
      simpa only [htoeA, htoeB] using h
    · rintro x ⟨hx, hxb⟩
      obtain ⟨j, hj, hjx⟩ : ∃ j : Fin 10, j.val < 8 ∧ c j = x := by
        have hxb' : x ∈ range u ∪ range v := hbar ▸ hxb
        rcases hxb' with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨joinedToeA k, (show ∀ t : Fin 4, (joinedToeA t).val < 8 from by decide) k,
            (htoeA k).trans hk⟩
        · exact ⟨joinedToeB k, (show ∀ t : Fin 4, (joinedToeB t).val < 8 from by decide) k,
            (htoeB k).trans hk⟩
      obtain ⟨k, hkx, hg⟩ := point_group hx ⟨j, hjx⟩
      have hg' := (joined_group_eq_of_eq hc (hjx.trans hkx.symm)).trans hg
      have test : ∀ (i : Fin 4) (j : Fin 10), j.val < 8 → joinedBumpOf j = i →
          j = joinedToeA i ∨ j = joinedToeB i := by decide
      rcases test i j hj hg' with he | he
      · exact Or.inl (hjx.symm.trans ((congrArg c he).trans (htoeA i)))
      · exact Or.inr (hjx.symm.trans ((congrArg c he).trans (htoeB i)))
  have hBd : Pairwise (fun i j => Disjoint V(B i) V(B j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hi hj => ?_
    obtain ⟨k, hk, hxk⟩ := joined_bump_piece P hi
    obtain ⟨l, hl, hxl⟩ := joined_bump_piece P hj
    have hkl : k.castSucc ≠ l.castSucc := by
      intro h
      have he : k = l := Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) h)
      exact hij (hk.symm.trans ((congrArg joinedPieceBump he).trans hl))
    have hxr := P.meet hkl ⟨hxk, hxl⟩
    obtain ⟨p, hp, hgp⟩ := point_group hi hxr
    obtain ⟨q, hq, hgq⟩ := point_group hj hxr
    exact hij (hgp.symm.trans ((joined_group_eq_of_eq hc (hp.trans hq.symm)).trans hgq))
  refine ⟨hB, hBd, Or.inl (P.ends (0 : Fin 7)).right_mem, Or.inl (P.ends (3 : Fin 7)).right_mem,
    P.ends 6, disjoint_left.mpr ?_, ?_⟩
  · intro x hx hxb
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxb
    obtain ⟨k, _, hk⟩ := joined_bump_piece P hi
    have hn : (6 : Fin 7) ≠ k.castSucc := by
      intro h
      have hv := congrArg Fin.val h
      have ht := k.isLt
      change 6 = k.val at hv
      omega
    exact hx.2 ((P.centres 6).subset ⟨hx.1, P.meet hn ⟨hx.1, hk⟩⟩)
  · have split {i j : Fin 7} {w : V} (hne : i ≠ j) (hw : V(P.path i) ∩ V(P.path j) = {w})
        {F : Graph V E} {x y : V} (hF : IsGraphPathWithEnds S.G F x y)
        (hFU : F ≤ subgraphUnion S.G (P.path i) (P.path j)) (hf : w ∉ V(F)) :
        ∃ k, F ≤ P.path k := by
      have hi := (P.ends i).le
      have hj := (P.ends j).le
      have hsep : IsGraphSeparation (subgraphUnion S.G (P.path i) (P.path j)) (P.path i) (P.path j) :=
        ⟨le_subgraphUnion_left hi hj, le_subgraphUnion_right hi hj, rfl, (edgeSet_subgraphUnion hi hj).symm,
          joinedDoublecrossTemplate.path_edges_disjoint hc P hne⟩
      have hdis : Disjoint (V(F) \ {x, y}) (V(P.path i) ∩ V(P.path j)) := by
        rw [hw]
        exact disjoint_left.mpr (fun z hz h => hf ((mem_singleton_iff.mp h) ▸ hz.1))
      exact (le_or_le_of_isGraphPathWithEnds hsep (hF.of_le hFU) hdis).elim
        (fun h => ⟨i, h⟩) (fun h => ⟨j, h⟩)
    intro i F x y hF hFB h8 h9
    fin_cases i
    · exact split (by decide) meet₀ hF hFB h8
    · exact ⟨2, hFB⟩
    · exact split (by decide) meet₂ hF hFB h9
    · exact ⟨5, hFB⟩

/-- A fixed leaf at a location distinct from every other label cannot
be internal to a path supported on the target. -/
theorem TargetTemplate.unmerged_leaf_not_internal {V E : Type} {G : Graph V E} {n r : ℕ}
    (J : TargetTemplate n r) {c : Fin n → V} (P : SubdivisionPaths G c J.a J.b)
    {v : Fin n} (hv : v ∈ J.leaves) (hd : ∀ w : Fin n, w ≠ v → c w ≠ c v)
    {R : Graph V E} {x y : V} (hR : IsGraphPathWithEnds G R x y)
    (hRE : E(R) ⊆ ⋃ i, E(P.path i)) : c v ∉ V(R) \ {x, y} := by
  intro h
  obtain ⟨k, hk', hk⟩ := J.leafEdge v hv
  have belongs {e : E} (he : R.Inc e (c v)) : (P.path k).Inc e (c v) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hRE he.edge_mem)
    obtain ⟨t, ht⟩ := he
    have hiLink := ((P.ends i).le.isLink_iff hi).mpr (ht.mono hR.le)
    have hcv := (P.centres i).subset ⟨hiLink.left_mem, mem_range_self v⟩
    have hiK : i = k := by
      rcases hcv with h₁ | h₁
      · have h' : J.a i = v := by
          by_contra hn
          exact hd (J.a i) hn h₁.symm
        exact hk i (Or.inl h')
      · have h' : J.b i = v := by
          by_contra hn
          exact hd (J.b i) hn h₁.symm
        exact hk i (Or.inr h')
    exact hiK ▸ ⟨t, hiLink⟩
  obtain ⟨L, M, hLR, hMR, hL, hM, _, _, hLM⟩ := hR.exists_split_at h.1
  obtain ⟨e, he, hev⟩ := hL.symm.exists_inc_left_of_ne (fun hn => h.2 (Or.inl hn))
  obtain ⟨f, hf, hfv⟩ := hM.exists_inc_left_of_ne (fun hn => h.2 (Or.inr hn))
  have he' := belongs (hev.mono hLR)
  have hf' := belongs (hfv.mono hMR)
  have hsame {z : V} (hp : IsGraphPathWithEnds G (P.path k) (c v) z) : e = f :=
    hp.inc_left_unique he'.edge_mem hf'.edge_mem he' hf'
  have hef : e = f := hk'.elim (fun h => hsame (h ▸ P.ends k)) (fun h => hsame (h ▸ (P.ends k).symm))
  exact disjoint_left.mp hLM he (hef.symm ▸ hf)

/-- An exterior connector junction in the joined doublecross produces
a return through exactly one junction. A toe coincident with that
junction represents the same vertex of the return. -/
theorem joined_doublecross_template_special_return {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N) (hrural : N.IsRural)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {a b : V} {c : Fin 10 → V}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hbar : S.Ω.bar = range u ∪ range v)
    (hc : joinedDoublecrossTemplate.Placement (joinedDoublecrossVertices u v a b) c)
    (P : SubdivisionPaths S.G c joinedDoublecrossTemplate.a joinedDoublecrossTemplate.b)
    {F : Graph V E} (hFS : F ≤ S.G) (hFP : ∀ i, P.path i ≤ F) (hFE : E(F) ⊆ ⋃ i, E(P.path i))
    (hout : ∃ i ∉ joinedDoublecrossTemplate.leaves, c i ∈ V(N.G) \ N.Ω₀.bar) :
    ∃ (R : InnerReturn D) (w : Fin 10), w ∉ joinedDoublecrossTemplate.leaves ∧
      R.graph ≤ F ∧ (V(R.graph) \ N.Ω₀.bar) ∩ range c = {c w} := by
  let B := joinedDoublecrossBumps P
  let Q := P.path 6
  obtain ⟨hB, hd, h8, h9, hQ, hQi, _⟩ := joined_doublecross_bumps_of_template hbar hc P
  have hQend {i : Fin 4} {x : V} (hx : x ∈ V(Q)) (hi : x ∈ V(B i)) :
      x ∈ ({c 8, c 9} : Set V) := by
    by_contra hn
    exact disjoint_left.mp hQi ⟨hx, hn⟩ (mem_iUnion.mpr ⟨i, hi⟩)
  have hQ8 : V(B 0) ∩ V(Q) = {c 8} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h8, hQ.left_mem⟩)
    rintro x ⟨hxB, hxQ⟩
    rcases hQend hxQ hxB with rfl | rfl
    · rfl
    · exact (disjoint_left.mp (hd (by decide : (0 : Fin 4) ≠ 2)) hxB h9).elim
  have hQ9 : V(B 2) ∩ V(Q) = {c 9} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h9, hQ.right_mem⟩)
    rintro x ⟨hxB, hxQ⟩
    rcases hQend hxQ hxB with rfl | rfl
    · exact (disjoint_left.mp (hd (by decide : (2 : Fin 4) ≠ 0)) hxB h8).elim
    · rfl
  have hQother (i : Fin 4) (hi : i ≠ 0) (hj : i ≠ 2) : Disjoint V(Q) V(B i) := by
    refine disjoint_left.mpr fun x hxQ hxB => ?_
    rcases hQend hxQ hxB with rfl | rfl
    · exact disjoint_left.mp (hd hi) hxB h8
    · exact disjoint_left.mp (hd hj) hxB h9
  have hBS (i : Fin 4) : B i ≤ F := by
    fin_cases i
    · exact (subgraphUnion_le_iff (P.ends 0).le (P.ends 1).le hFS).mpr ⟨hFP 0, hFP 1⟩
    · exact hFP 2
    · exact (subgraphUnion_le_iff (P.ends 3).le (P.ends 4).le hFS).mpr ⟨hFP 3, hFP 4⟩
    · exact hFP 5
  have hUnion (i j : Fin 4) : subgraphUnion S.G (B i) (subgraphUnion S.G Q (B j)) ≤ F :=
    (subgraphUnion_le_iff (hB i).1.1.le (subgraphUnion_le hQ.le (hB j).1.1.le)
      hFS).mpr ⟨hBS i, (subgraphUnion_le_iff hQ.le (hB j).1.1.le hFS).mpr ⟨hFP 6, hBS j⟩⟩
  obtain ⟨w, hwj, hwo⟩ := hout
  have hwo' : c 8 ∈ V(N.G) \ N.Ω₀.bar ∨ c 9 ∈ V(N.G) \ N.Ω₀.bar := by
    have h : w = 8 ∨ w = 9 := by
      change ¬ w.val < 8 at hwj
      fin_cases w <;> first | decide | exact (hwj (by decide)).elim
    rcases h with rfl | rfl
    · exact Or.inl hwo
    · exact Or.inr hwo
  have raw : ∃ (R : Graph V E) (x y : V), x ∈ N.Ω₀.bar ∧ y ∈ N.Ω₀.bar ∧ x ≠ y ∧
      IsGraphPathWithEnds N.G R x y ∧ Disjoint (V(R) \ {x, y}) N.Ω₀.bar ∧
      ((c 8 ∈ V(R) \ {x, y} ∧ c 9 ∉ V(R) \ {x, y}) ∨
        (c 9 ∈ V(R) \ {x, y} ∧ c 8 ∉ V(R) \ {x, y})) ∧ R ≤ F := by
    rcases hwo' with h | h
    · obtain ⟨R, x, y, hx, hy, hxy, hR, hR₀, hc', hRle⟩ :=
        separated_doublecross_joined_bumps_have_special_return hcomp hrural hΩ hcw hB hd hQ hQ8 hQ9
          (hQother 1 (by decide) (by decide)) (hQother 3 (by decide) (by decide)) h
      exact ⟨R, x, y, hx, hy, hxy, hR, hR₀, hc', hRle.trans (hUnion 0 2)⟩
    · let σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
      have hσ : Function.Injective σ := by
        have test : ∀ i j : Fin 4, σ i = σ j → i = j := by
          dsimp only [σ]
          decide
        exact fun {i j} => test i j
      have hcw' : Ω.IsClockwiseSeq
          [(u ∘ σ) 0, (u ∘ σ) 1, (v ∘ σ) 0, (v ∘ σ) 1,
            (u ∘ σ) 2, (u ∘ σ) 3, (v ∘ σ) 2, (v ∘ σ) 3] :=
        (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1] ++ [u 2, u 3, v 2, v 3]) from hcw).append_comm
      obtain ⟨R, x, y, hx, hy, hxy, hR, hR₀, hc', hRle⟩ :=
        separated_doublecross_joined_bumps_have_special_return (P := B ∘ σ) hcomp hrural hΩ hcw'
          (fun i => hB (σ i)) (fun _ _ hn => hd (hσ.ne hn)) hQ.symm hQ9 hQ8
          (hQother 3 (by decide) (by decide)) (hQother 1 (by decide) (by decide)) h
      exact ⟨R, x, y, hx, hy, hxy, hR, hR₀, hc'.symm, hRle.trans (hUnion 2 0)⟩
  obtain ⟨R, x, y, hx, hy, hxy, hR, hR₀, hs, hRF⟩ := raw
  have only_centres {z : V} (hz : z ∈ (V(R) \ {x, y}) ∩ range c) : z = c 8 ∨ z = c 9 := by
    by_cases h8' : z = c 8
    · exact Or.inl h8'
    by_cases h9' : z = c 9
    · exact Or.inr h9'
    obtain ⟨i, hi⟩ := hz.2
    have hil : i ∈ joinedDoublecrossTemplate.leaves := by
      change i.val < 8
      fin_cases i <;> first | decide | exact (h8' hi.symm).elim | exact (h9' hi.symm).elim
    have isolate (j : Fin 10) (hj : j ≠ i) (he : c j = c i) : False := by
      have ht := (hc.2 j i hj he).1
      have hjl : j ∉ joinedDoublecrossTemplate.leaves := ht.elim (fun h => (h.2 hil).elim) And.right
      have h : j = 8 ∨ j = 9 := by
        change ¬ j.val < 8 at hjl
        fin_cases j <;> first | decide | exact (hjl (by decide)).elim
      rcases h with rfl | rfl
      · exact h8' (hi.symm.trans he.symm)
      · exact h9' (hi.symm.trans he.symm)
    exact (joinedDoublecrossTemplate.unmerged_leaf_not_internal P hil isolate
      (hR.mono hcomp.1.1.2.1) (hRF.edgeSet_mono.trans hFE) (hi.symm ▸ hz.1)).elim
  obtain ⟨R', hR'g, _, _⟩ := inner_return_of_return_path hclean hR hxy hx hy hR₀
  have to_inner {z : V} (hz : z ∈ V(R) \ {x, y}) : z ∈ V(R) \ N.Ω₀.bar :=
    ⟨hz.1, fun h => disjoint_left.mp hR₀ hz h⟩
  have from_inner {z : V} (hz : z ∈ V(R) \ N.Ω₀.bar) : z ∈ V(R) \ {x, y} :=
    ⟨hz.1, fun h => h.elim (fun h => hz.2 (h.symm ▸ hx)) (fun h => hz.2 (h.symm ▸ hy))⟩
  have finish (i j : Fin 10) (hil : i ∉ joinedDoublecrossTemplate.leaves)
      (hi : c i ∈ V(R) \ {x, y}) (hj : c j ∉ V(R) \ {x, y})
      (hall : ∀ z ∈ (V(R) \ {x, y}) ∩ range c, z = c i ∨ z = c j) :
      ∃ (w : Fin 10), w ∉ joinedDoublecrossTemplate.leaves ∧
        (V(R'.graph) \ N.Ω₀.bar) ∩ range c = {c w} := by
    refine ⟨i, hil, ?_⟩
    rw [hR'g]
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨to_inner hi, mem_range_self i⟩)
    rintro z ⟨hz, hzc⟩
    rcases hall z ⟨from_inner hz, hzc⟩ with h | h
    · exact h
    · exact (hj (h ▸ from_inner hz)).elim
  rcases hs with ⟨h8', h9'⟩ | ⟨h9', h8'⟩
  · obtain ⟨w, hw, he⟩ := finish 8 9 (show ¬ (8 : Fin 10).val < 8 from by decide)
      h8' h9' (fun _ => only_centres)
    exact ⟨R', w, hw, hR'g.symm ▸ hRF, he⟩
  · obtain ⟨w, hw, he⟩ := finish 9 8 (show ¬ (9 : Fin 10).val < 8 from by decide)
      h9' h8' (fun _ h => (only_centres h).symm)
    exact ⟨R', w, hw, hR'g.symm ▸ hRF, he⟩

end Paper2.ExtLinkages
