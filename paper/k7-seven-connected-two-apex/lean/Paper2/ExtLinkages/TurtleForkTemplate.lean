module

public import Paper2.ExtLinkages.TemplatePaths
public import Paper2.ExtLinkages.CylinderCertificates
public import Paper2.ExtLinkages.LargeSociety
public import Paper2.ExtLinkages.TurtleSplit
import GraphMinor.GM09.Section3c
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! The opposite-leg template and the boundary orders for the far ends
of an intersecting turtle's trimmed body fork. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

theorem fork_pattern_acyclic {k l : ℕ} (a b : Fin k → Fin 10)
    (hleaf : ∀ v : Fin 10, v.val < l → ∃! e, a e = v ∨ b e = v)
    (hone : ∀ u x y : Fin 10, l ≤ u.val → u ≠ 9 → l ≤ x.val → l ≤ y.val →
      (∃ i, (a i = u ∧ b i = x) ∨ (a i = x ∧ b i = u)) →
      (∃ i, (a i = u ∧ b i = y) ∨ (a i = y ∧ b i = u)) → x = y) :
    (SimpleGraph.fromEdgeSet (range fun i => s(a i, b i))).IsAcyclic := by
  let H := SimpleGraph.fromEdgeSet (range fun i => s(a i, b i))
  have adj {u v : Fin 10} (h : H.Adj u v) :
      ∃ i, (a i = u ∧ b i = v) ∨ (a i = v ∧ b i = u) := by
    obtain ⟨⟨i, hi⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).mp h
    exact ⟨i, Sym2.eq_iff.mp hi⟩
  have leaf_neighbors {u x y : Fin 10} (hu : u.val < l) (hx : H.Adj u x) (hy : H.Adj u y) : x = y := by
    obtain ⟨i, hi⟩ := adj hx
    obtain ⟨j, hj⟩ := adj hy
    obtain ⟨e, _, he⟩ := hleaf u hu
    have h : i = j := (he i (hi.elim (fun t => Or.inl t.1) (fun t => Or.inr t.2))).trans
      (he j (hj.elim (fun t => Or.inl t.1) (fun t => Or.inr t.2))).symm
    subst j
    rcases hi with ⟨hi₁, hi₂⟩ | ⟨hi₁, hi₂⟩ <;> rcases hj with ⟨hj₁, hj₂⟩ | ⟨hj₁, hj₂⟩
    · exact hi₂.symm.trans hj₂
    · exact (hx.ne (hj₂.symm.trans hi₂)).elim
    · exact (hx.ne (hj₁.symm.trans hi₁)).elim
    · exact hi₁.symm.trans hj₁
  intro u p hp
  have outside_leaves (v : Fin 10) (hv : v ∈ p.support) : l ≤ v.val := by
    by_contra hn
    have hsub : (p.toSubgraph.neighborSet v).Subsingleton := fun _ hx _ hy =>
      leaf_neighbors (Nat.lt_of_not_ge hn) hx.adj_sub hy.adj_sub
    have hcard := ncard_le_one_iff_subsingleton.mpr hsub
    rw [hp.ncard_neighborSet_toSubgraph_eq_two hv] at hcard
    omega
  have only_last (v : Fin 10) (hv : v ∈ p.support) : v = 9 := by
    by_contra hn
    have hsub : (p.toSubgraph.neighborSet v).Subsingleton := by
      intro x hx y hy
      exact hone v x y (outside_leaves v hv) hn
        (outside_leaves x (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hx.symm)))
        (outside_leaves y (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy.symm)))
        (adj hx.adj_sub) (adj hy.adj_sub)
    have hcard := ncard_le_one_iff_subsingleton.mpr hsub
    rw [hp.ncard_neighborSet_toSubgraph_eq_two hv] at hcard
    omega
  have hsub : (p.toSubgraph.neighborSet u).Subsingleton := fun x hx y hy =>
    (only_last x (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hx.symm))).trans
      (only_last y (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy.symm))).symm
  have hcard := ncard_le_one_iff_subsingleton.mpr hsub
  rw [hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support] at hcard
  omega

/-- Construct a fork template from its leaf incidence and junction
tables. Every junction other than the last has at most one junction
neighbour. -/
def forkTemplate {k : ℕ} (l : ℕ) (a b : Fin k → Fin 10)
    (hloop : ∀ e, a e ≠ b e)
    (hinj : ∀ i j, s(a i, b i) = s(a j, b j) → i = j)
    (leafEdge : Fin 10 → Fin k) (starEdge : Fin 10 → Fin 3 → Fin k)
    (hleaf : ∀ v e, v.val < l → ((a e = v ∨ b e = v) ↔ e = leafEdge v))
    (hstar : ∀ v, l ≤ v.val → ∀ i j, starEdge v i = starEdge v j → i = j)
    (hstar' : ∀ v e, l ≤ v.val → ((∃ i, starEdge v i = e) ↔ a e = v ∨ b e = v))
    (hone : ∀ u x y : Fin 10, l ≤ u.val → u ≠ 9 → l ≤ x.val → l ≤ y.val →
      (∃ i, (a i = u ∧ b i = x) ∨ (a i = x ∧ b i = u)) →
      (∃ i, (a i = u ∧ b i = y) ∨ (a i = y ∧ b i = u)) → x = y) : TargetTemplate 10 k where
  a := a
  b := b
  leaves := {v | v.val < l}
  noLoop := hloop
  edgesInjective := fun {i j} => hinj i j
  leafEdge := fun v hv => ⟨leafEdge v, (hleaf v _ hv).mpr rfl, fun e he => (hleaf v e hv).mp he⟩
  star := fun v hv => ⟨⟨starEdge v, fun {i j} => hstar v (Nat.le_of_not_gt hv) i j⟩,
    Set.ext fun e => hstar' v e (Nat.le_of_not_gt hv)⟩
  forest := fork_pattern_acyclic a b
    (fun v hv => ⟨leafEdge v, (hleaf v _ hv).mpr rfl, fun e he => (hleaf v e hv).mp he⟩) hone

def oppositeA : Fin 8 → Fin 10 := ![0, 7, 1, 8, 4, 5, 9, 9]
def oppositeB : Fin 8 → Fin 10 := ![7, 2, 8, 3, 6, 9, 7, 8]
def oppositeLeaves : Fin 10 → Fin 8 := ![0, 2, 1, 3, 4, 5, 4, 0, 0, 0]
def oppositeStars (v : Fin 10) : Fin 3 → Fin 8 :=
  if v = 7 then ![0, 1, 6] else if v = 8 then ![2, 3, 7] else ![5, 6, 7]

/-- Both body arms attach to legs, so the target has three junctions. -/
def oppositeLegForkTemplate : TargetTemplate 10 8 :=
  forkTemplate 7 oppositeA oppositeB (by decide) (by decide) oppositeLeaves oppositeStars
    (by decide) (by decide) (by decide) (by decide)

theorem oppositeLegForkTemplate_edges :
    List.ofFn (fun i => (oppositeLegForkTemplate.a i, oppositeLegForkTemplate.b i)) = oppositeLegForkCap := rfl

private theorem placement_of_groups {V : Type} {k l : ℕ} {T : TargetTemplate 10 k} (hl : l ≤ 10)
    (hleaves : T.leaves = {i | i.val < l}) {c : Fin 10 → V}
    (hfixed : Function.Injective fun i : Fin l => c ⟨i.val, by omega⟩)
    {group : Fin 10 → Fin 4} {U : Fin 4 → Set V} (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hcu : ∀ i, c i ∈ U (group i))
    (h' : ∀ i j, i ≠ j → group i = group j →
      (i.val < l ∧ j.val < l) ∨
        ((i.val < l ∧ ¬ j.val < l) ∨ (j.val < l ∧ ¬ i.val < l)) ∧ ∃ e, T.Joins e i j) :
    T.Placement c c := by
  refine ⟨fun _ _ => rfl, fun i j hij heq => ?_⟩
  have hg : group i = group j := by
    by_contra hn
    exact disjoint_left.mp (hU hn) (hcu i) (heq.symm ▸ hcu j)
  rcases h' i j hij hg with ⟨hi, hj⟩ | h
  · have he : (⟨i.val, hi⟩ : Fin l) = ⟨j.val, hj⟩ := hfixed heq
    exact (hij (Fin.ext (congrArg (Fin.val : Fin l → ℕ) he))).elim
  · simpa only [hleaves, mem_ofPred_eq] using h


private theorem overlap_at {V : Type} {X Y : Set V} {w a b c d : V}
    (h : X ∩ Y ⊆ {w}) (h₀ : w ∈ ({a, b} : Set V)) (h₁ : w ∈ ({c, d} : Set V)) :
    X ∩ Y ⊆ ({a, b} : Set V) ∩ {c, d} := by
  intro x hx
  have he := mem_singleton_iff.mp (h hx)
  exact ⟨he.symm ▸ h₀, he.symm ▸ h₁⟩

private theorem overlap_of_disjoint {V : Type} {X Y Z : Set V} (h : Disjoint X Y) :
    X ∩ Y ⊆ Z := fun _ hx => (disjoint_left.mp h hx.1 hx.2).elim

private theorem both_overlap_of_lt {V E : Type} {n k : ℕ} {c : Fin n → V} {a b : Fin k → Fin n}
    {P : Fin k → Graph V E}
    (h : ∀ i j, i < j → V(P i) ∩ V(P j) ⊆
      ({c (a i), c (b i)} : Set V) ∩ {c (a j), c (b j)}) :
    ∀ ⦃i j⦄, i ≠ j → V(P i) ∩ V(P j) ⊆ {c (a i), c (b i)} := by
  intro i j hij x hx
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (h i j hlt hx).1
  · exact (h j i hgt ⟨hx.2, hx.1⟩).2

private theorem disjoint_fork_groups {V : Type} {U₀ U₁ U₂ U₃ : Set V}
    (h₀₁ : Disjoint U₀ U₁) (h₀₂ : Disjoint U₀ U₂) (h₀₃ : Disjoint U₀ U₃)
    (h₁₂ : Disjoint U₁ U₂) (h₁₃ : Disjoint U₁ U₃) (h₂₃ : Disjoint U₂ U₃) :
    Pairwise fun i j : Fin 4 => Disjoint (![U₀, U₁, U₂, U₃] i) (![U₀, U₁, U₂, U₃] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact h₀₁
    | exact h₀₂
    | exact h₀₃
    | exact h₁₂
    | exact h₁₃
    | exact h₂₃
    | exact h₀₁.symm
    | exact h₀₂.symm
    | exact h₀₃.symm
    | exact h₁₂.symm
    | exact h₁₃.symm
    | exact h₂₃.symm

/-- The four leg toes, the neck start, the body start and the neck end
occur first. The last three indices record the two attachments and
the body junction. -/
def oppositeLegForkVertices {V : Type} (u₀ u₁ v₀ v₁ n₀ a n₁ p q w : V) : Fin 10 → V :=
  ![u₀, u₁, v₀, v₁, n₀, a, n₁, p, q, w]

private def oppositeGroup : Fin 10 → Fin 4 := ![0, 1, 0, 1, 2, 3, 2, 0, 1, 3]

/-- Splitting each leg at its attachment gives the opposite-leg
template, allowing the attachment to coincide with a toe. -/
theorem opposite_leg_fork_template_of_witness {V E : Type} {S : Society V E}
    {L₀ L₁ K A B C : Graph V E} {u₀ u₁ v₀ v₁ n₀ a n₁ p q w : V}
    (hcw : S.Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, n₀, a, n₁])
    (hL₀ : IsBump S L₀ u₀ v₀) (hL₁ : IsBump S L₁ u₁ v₁) (hK : IsBump S K n₀ n₁)
    (hA : IsGraphPathWithEnds S.G A w a) (hB : IsGraphPathWithEnds S.G B w p)
    (hC : IsGraphPathWithEnds S.G C w q)
    (hAB : V(A) ∩ V(B) = {w}) (hAC : V(A) ∩ V(C) = {w}) (hBC : V(B) ∩ V(C) = {w})
    (h₀₁ : Disjoint V(L₀) V(L₁)) (h₀K : Disjoint V(L₀) V(K)) (h₁K : Disjoint V(L₁) V(K))
    (hA₀ : Disjoint V(A) V(L₀)) (hA₁ : Disjoint V(A) V(L₁)) (hAK : Disjoint V(A) V(K))
    (hB₀ : V(B) ∩ V(L₀) = {p}) (hB₁ : Disjoint V(B) V(L₁)) (hBK : Disjoint V(B) V(K))
    (hC₀ : Disjoint V(C) V(L₀)) (hC₁ : V(C) ∩ V(L₁) = {q}) (hCK : Disjoint V(C) V(K)) :
    let c := oppositeLegForkVertices u₀ u₁ v₀ v₁ n₀ a n₁ p q w
    oppositeLegForkTemplate.Placement c c ∧
      Nonempty (SubdivisionPaths S.G c oppositeLegForkTemplate.a oppositeLegForkTemplate.b) := by
  let c := oppositeLegForkVertices u₀ u₁ v₀ v₁ n₀ a n₁ p q w
  have hp : p ∈ V(L₀) := (hB₀.symm ▸ mem_singleton p : p ∈ V(B) ∩ V(L₀)).2
  have hq : q ∈ V(L₁) := (hC₁.symm ▸ mem_singleton q : q ∈ V(C) ∩ V(L₁)).2
  have hfixed : Function.Injective fun i : Fin 7 => c (i.castAdd 3) := by
    apply List.nodup_ofFn.mp
    convert hcw.1 using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have hcu (i : Fin 10) : c i ∈ (![V(L₀), V(L₁), V(K), V(A)] : Fin 4 → Set V) (oppositeGroup i) := by
    fin_cases i
    · exact hL₀.1.1.left_mem
    · exact hL₁.1.1.left_mem
    · exact hL₀.1.1.right_mem
    · exact hL₁.1.1.right_mem
    · exact hK.1.1.left_mem
    · exact hA.right_mem
    · exact hK.1.1.right_mem
    · exact hp
    · exact hq
    · exact hA.left_mem
  have hplace : oppositeLegForkTemplate.Placement c c := by
    apply placement_of_groups (by decide : 7 ≤ 10) rfl hfixed
      (disjoint_fork_groups h₀₁ h₀K hA₀.symm h₁K hA₁.symm hAK.symm) hcu
    change ∀ i j : Fin 10, i ≠ j → oppositeGroup i = oppositeGroup j →
      (i.val < 7 ∧ j.val < 7) ∨
        ((i.val < 7 ∧ ¬ j.val < 7) ∨ (j.val < 7 ∧ ¬ i.val < 7)) ∧
          ∃ e, (oppositeA e = i ∧ oppositeB e = j) ∨ (oppositeA e = j ∧ oppositeB e = i)
    decide
  obtain ⟨U₀, V₀, hU₀, hV₀, hu₀, hv₀, _, hU₀V₀, _⟩ := hL₀.1.1.exists_split_at hp
  obtain ⟨U₁, V₁, hU₁, hV₁, hu₁, hv₁, _, hU₁V₁, _⟩ := hL₁.1.1.exists_split_at hq
  let P : Fin 8 → Graph V E := ![U₀, V₀, U₁, V₁, K, A, B, C]
  have hP (i : Fin 8) : IsGraphPathWithEnds S.G (P i) (c (oppositeA i)) (c (oppositeB i)) := by
    fin_cases i
    · exact hu₀.mono hL₀.1.1.le
    · exact hv₀.mono hL₀.1.1.le
    · exact hu₁.mono hL₁.1.1.le
    · exact hv₁.mono hL₁.1.1.le
    · exact hK.1.1
    · exact hA.symm
    · exact hB
    · exact hC
  refine ⟨hplace, ⟨oppositeLegForkTemplate.subdivisionPaths_of_piece_contacts P hP
    (both_overlap_of_lt (a := oppositeA) (b := oppositeB) ?_)⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (not_lt_of_ge (by decide) hij).elim
  · exact overlap_at hU₀V₀.subset (Or.inr rfl) (Or.inl rfl)
  · exact overlap_of_disjoint (h₀₁.mono hU₀.vertexSet_mono hU₁.vertexSet_mono)
  · exact overlap_of_disjoint (h₀₁.mono hU₀.vertexSet_mono hV₁.vertexSet_mono)
  · exact overlap_of_disjoint (h₀K.mono_left hU₀.vertexSet_mono)
  · exact overlap_of_disjoint (hA₀.symm.mono_left hU₀.vertexSet_mono)
  · exact overlap_at ((inter_subset_inter hU₀.vertexSet_mono Subset.rfl).trans (inter_comm _ _ ▸ hB₀).subset)
      (Or.inr rfl) (Or.inr rfl)
  · exact overlap_of_disjoint (hC₀.symm.mono_left hU₀.vertexSet_mono)
  · exact overlap_of_disjoint (h₀₁.mono hV₀.vertexSet_mono hU₁.vertexSet_mono)
  · exact overlap_of_disjoint (h₀₁.mono hV₀.vertexSet_mono hV₁.vertexSet_mono)
  · exact overlap_of_disjoint (h₀K.mono_left hV₀.vertexSet_mono)
  · exact overlap_of_disjoint (hA₀.symm.mono_left hV₀.vertexSet_mono)
  · exact overlap_at ((inter_subset_inter hV₀.vertexSet_mono Subset.rfl).trans (inter_comm _ _ ▸ hB₀).subset)
      (Or.inl rfl) (Or.inr rfl)
  · exact overlap_of_disjoint (hC₀.symm.mono_left hV₀.vertexSet_mono)
  · exact overlap_at hU₁V₁.subset (Or.inr rfl) (Or.inl rfl)
  · exact overlap_of_disjoint (h₁K.mono_left hU₁.vertexSet_mono)
  · exact overlap_of_disjoint (hA₁.symm.mono_left hU₁.vertexSet_mono)
  · exact overlap_of_disjoint (hB₁.symm.mono_left hU₁.vertexSet_mono)
  · exact overlap_at ((inter_subset_inter hU₁.vertexSet_mono Subset.rfl).trans (inter_comm _ _ ▸ hC₁).subset)
      (Or.inr rfl) (Or.inr rfl)
  · exact overlap_of_disjoint (h₁K.mono_left hV₁.vertexSet_mono)
  · exact overlap_of_disjoint (hA₁.symm.mono_left hV₁.vertexSet_mono)
  · exact overlap_of_disjoint (hB₁.symm.mono_left hV₁.vertexSet_mono)
  · exact overlap_at ((inter_subset_inter hV₁.vertexSet_mono Subset.rfl).trans (inter_comm _ _ ▸ hC₁).subset)
      (Or.inl rfl) (Or.inr rfl)
  · exact overlap_of_disjoint hAK.symm
  · exact overlap_of_disjoint hBK.symm
  · exact overlap_of_disjoint hCK.symm
  · exact overlap_at hAB.subset (Or.inr rfl) (Or.inl rfl)
  · exact overlap_at hAC.subset (Or.inr rfl) (Or.inl rfl)
  · exact overlap_at hBC.subset (Or.inl rfl) (Or.inl rfl)


private theorem reverse_bump {V E : Type} {S : Society V E} {P : Graph V E} {x y : V}
    (h : IsBump S P x y) : IsBump S P y x :=
  ⟨⟨h.1.1.symm, h.1.2.1.symm, h.1.2.2.2, h.1.2.2.1⟩, pair_comm x y ▸ h.2⟩

/-- A body ending between two successive leg toes is a matching
obstruction, even if the second body meets it. -/
theorem turtle_fork_middle_attachment_obstruction {V E : Type} {S : Society V E}
    {L₀ L₁ K Q : Graph V E} {u₀ u₁ v₀ v₁ n₀ a n₁ b : V}
    (hcw : S.Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, n₀, a, n₁])
    (hb : b ∈ S.Ω.interval u₀ u₁ ∨ b ∈ S.Ω.interval u₁ v₀ ∨ b ∈ S.Ω.interval v₀ v₁)
    (hL₀ : IsBump S L₀ u₀ v₀) (hL₁ : IsBump S L₁ u₁ v₁)
    (hK : IsBump S K n₀ n₁) (hQ : IsBump S Q b a)
    (h₀₁ : Disjoint V(L₀) V(L₁)) (h₀K : Disjoint V(L₀) V(K)) (h₁K : Disjoint V(L₁) V(K))
    (h₀Q : Disjoint V(L₀) V(Q)) (h₁Q : Disjoint V(L₁) V(Q)) (hKQ : Disjoint V(K) V(Q)) :
    HasThreeCrossedPaths S ∨ HasGridlet S := by
  have grid (x y : Fin 4 → V) (P : Fin 4 → Graph V E)
      (horder : S.Ω.IsClockwiseSeq [x 0, x 1, x 2, y 1, x 3, y 0, y 3, y 2])
      (hP : ∀ i, IsBump S (P i) (x i) (y i))
      (hd : Pairwise fun i j => Disjoint V(P i) V(P j)) : HasGridlet S :=
    ⟨x, y, P, Or.inl horder, hP, fun i j hij z hz => (disjoint_left.mp (hd hij) hz.1 hz.2).elim⟩
  rcases hb with hb | hb | hb
  · have hleft : S.Ω.IsClockwiseSeq [u₀, b, u₁, v₀, v₁, n₀, a, n₁] :=
      insert_in_clockwise_gap (L := []) (R := [v₀, v₁, n₀, a, n₁]) hcw hb
    have horder : S.Ω.IsClockwiseSeq [b, u₁, v₀, v₁, n₀, a, n₁, u₀] :=
      (show S.Ω.IsClockwiseSeq ([u₀] ++ [b, u₁, v₀, v₁, n₀, a, n₁]) from hleft).append_comm
    refine Or.inr (grid ![b, u₁, v₀, n₀] ![a, v₁, u₀, n₁] ![Q, L₁, L₀, K] horder ?_ ?_)
    · intro i
      fin_cases i <;> first | exact hQ | exact hL₁ | exact reverse_bump hL₀ | exact hK
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact (h rfl).elim | exact h₀₁ | exact h₀₁.symm | exact h₀K | exact h₀K.symm
        | exact h₁K | exact h₁K.symm | exact h₀Q | exact h₀Q.symm | exact h₁Q | exact h₁Q.symm
        | exact hKQ | exact hKQ.symm
  · have hmid : S.Ω.IsClockwiseSeq [u₀, u₁, b, v₀, v₁, n₀, a, n₁] :=
      insert_in_clockwise_gap (L := [u₀]) (R := [v₁, n₀, a, n₁]) hcw hb
    have horder : S.Ω.IsClockwiseSeq [u₀, u₁, b, v₀, v₁, a] := hmid.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    refine Or.inl ⟨![u₀, u₁, b], ![v₀, v₁, a], ![L₀, L₁, Q], horder, ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact hL₀ | exact hL₁ | exact hQ
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact (h rfl).elim | exact h₀₁ | exact h₀₁.symm | exact h₀Q | exact h₀Q.symm
        | exact h₁Q | exact h₁Q.symm
  · have hright : S.Ω.IsClockwiseSeq [u₀, u₁, v₀, b, v₁, n₀, a, n₁] :=
      insert_in_clockwise_gap (L := [u₀, u₁]) (R := [n₀, a, n₁]) hcw hb
    have horder : S.Ω.IsClockwiseSeq [v₁, n₀, a, n₁, u₀, u₁, v₀, b] :=
      (show S.Ω.IsClockwiseSeq ([u₀, u₁, v₀, b] ++ [v₁, n₀, a, n₁]) from hright).append_comm
    refine Or.inr (grid ![v₁, n₀, a, u₀] ![u₁, n₁, b, v₀] ![L₁, K, Q, L₀] horder ?_ ?_)
    · intro i
      fin_cases i <;> first | exact reverse_bump hL₁ | exact hK | exact reverse_bump hQ | exact hL₀
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact (h rfl).elim | exact h₀₁ | exact h₀₁.symm | exact h₀K | exact h₀K.symm
        | exact h₁K | exact h₁K.symm | exact h₀Q | exact h₀Q.symm | exact h₁Q | exact h₁Q.symm
        | exact hKQ | exact hKQ.symm


/-- Once the neck has been reduced to a path, either a far end lies
between two leg toes, or the far ends can be ordered left and right.
On each side an end may be attached to the corresponding leg or lie
strictly in the extreme boundary gap. -/
theorem turtle_fork_far_end_placement {V E : Type} {S : Society V E}
    {u v : Fin 3 → V} {P : Fin 2 → Graph V E} {b : Fin 2 → V}
    (hcw : S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2])
    (hP : ∀ i, IsBump S (P i) (u i.castSucc) (v i.castSucc))
    (hb : ∀ i, b i ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2})
    (hbl : ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0))
    (hbr : ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2)) :
    (∃ i, (∀ j, b i ∉ V(P j)) ∧ (b i ∈ S.Ω.interval (u 0) (u 1) ∨
      b i ∈ S.Ω.interval (u 1) (v 0) ∨ b i ∈ S.Ω.interval (v 0) (v 1))) ∨
    ∃ i j : Fin 2, i ≠ j ∧
      (b i ∈ V(P 0) ∨ (∀ k, b i ∉ V(P k)) ∧ b i ∈ S.Ω.interval (v 2) (u 0)) ∧
      (b j ∈ V(P 1) ∨ (∀ k, b j ∉ V(P k)) ∧ b j ∈ S.Ω.interval (v 1) (u 2)) := by
  let Left (i : Fin 2) := b i ∈ V(P 0) ∨ (∀ k, b i ∉ V(P k)) ∧ b i ∈ S.Ω.interval (v 2) (u 0)
  let Right (i : Fin 2) := b i ∈ V(P 1) ∨ (∀ k, b i ∉ V(P k)) ∧ b i ∈ S.Ω.interval (v 1) (u 2)
  let Middle (i : Fin 2) := (∀ j, b i ∉ V(P j)) ∧ (b i ∈ S.Ω.interval (u 0) (u 1) ∨
    b i ∈ S.Ω.interval (u 1) (v 0) ∨ b i ∈ S.Ω.interval (v 0) (v 1))
  have slot (i : Fin 2) : Left i ∨ Middle i ∨ Right i := by
    by_cases h₀ : b i ∈ V(P 0)
    · exact Or.inl (Or.inl h₀)
    by_cases h₁ : b i ∈ V(P 1)
    · exact Or.inr (Or.inr (Or.inl h₁))
    have off (j : Fin 2) : b i ∉ V(P j) := by fin_cases j <;> first | exact h₀ | exact h₁
    have hfar : b i ∈ S.Ω.interval (v 2) (u 2) := by
      rcases (hb i).1 with (h | h) | ((h | h) | h)
      · exact (h₀ h).elim
      · exact (h₁ h).elim
      · exact ((hb i).2 (Or.inr h)).elim
      · exact ((hb i).2 (Or.inl h)).elim
      · exact h
    have hn (j : Fin 2) : b i ≠ u j.castSucc ∧ b i ≠ v j.castSucc :=
      ⟨fun he => off j (he.symm ▸ (hP j).1.1.left_mem), fun he => off j (he.symm ▸ (hP j).1.1.right_mem)⟩
    rcases turtle_off_leg_far_slot hcw hfar hn with h | h | h | h | h
    · exact Or.inl (Or.inr ⟨off, h⟩)
    · exact Or.inr (Or.inl ⟨off, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨off, Or.inr (Or.inl h)⟩)
    · exact Or.inr (Or.inl ⟨off, Or.inr (Or.inr h)⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨off, h⟩))
  have left {i} (h : Left i) : b i ∈ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) :=
    h.elim Or.inl (fun h' => Or.inr (Or.inr h'.2))
  have right {i} (h : Right i) : b i ∈ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) :=
    h.elim Or.inl (fun h' => Or.inr (Or.inr h'.2))
  rcases slot 0 with h₀ | h₀ | h₀
  · rcases slot 1 with h₁ | h₁ | h₁
    · exact (hbl (by
        rintro _ (rfl | rfl)
        · exact left h₀
        · exact left h₁)).elim
    · exact Or.inl ⟨1, h₁⟩
    · exact Or.inr ⟨0, 1, by decide, h₀, h₁⟩
  · exact Or.inl ⟨0, h₀⟩
  · rcases slot 1 with h₁ | h₁ | h₁
    · exact Or.inr ⟨1, 0, by decide, h₁, h₀⟩
    · exact Or.inl ⟨1, h₁⟩
    · exact (hbr (by
        rintro _ (rfl | rfl)
        · exact right h₀
        · exact right h₁)).elim

end Paper2.ExtLinkages
