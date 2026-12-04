module

public import Paper2.AdhesionChain
public import Paper2.RailDecomp
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {ι V : Type} [Fintype ι] {G : SimpleGraph V}

omit [Fintype ι] in
private theorem left_side_reachable {T : SimpleGraph ι} (hT : T.IsTree)
    {a b : ι} (hab : T.Adj a b) (s₀ : ι) :
    Thomas.OnTreePath T s₀ b a ↔ (T.deleteEdges {s(a, b)}).Reachable s₀ a := by
  classical
  constructor
  · intro hleft
    by_contra hr
    have he := Thomas.onTreePathEdge_iff_not_reachable_deleteEdges.2 ⟨hab, hr⟩
    rcases Thomas.onTreePath_adj_dichotomy hT hab s₀ with h | h
    · exact h.2 he.onTreePath_right
    · exact h.2 hleft
  · intro hr
    rcases Thomas.onTreePath_adj_dichotomy hT hab s₀ with h | h
    · exact h.1
    · obtain ⟨p, q, _, hq, hpq⟩ := (Thomas.onTreePath_iff_exists_append hT).1 h.1
      have eq : q = hab.symm.toWalk := (Thomas.eq_treePath hT q hq).trans
        (Thomas.eq_treePath hT _ hab.symm.isPath_toWalk).symm
      have he : s(a, b) ∈ (p.append q).edges := by
        simp [Walk.edges_append, eq, Sym2.eq_swap]
      have hon : Thomas.OnTreePathEdge T s₀ a a b :=
        (Thomas.onTreePathEdge_iff_mem_treePath hT).2 ⟨hab, Thomas.eq_treePath hT _ hpq ▸ he⟩
      exact (((Thomas.onTreePathEdge_iff_not_reachable_deleteEdges).1 hon).2 hr).elim

omit [Fintype ι] in
private theorem dart_snd_eq_getVert {T : SimpleGraph ι} {a b : ι} (p : T.Walk a b)
    (j : Fin p.darts.length) : p.darts[j].snd = p.getVert (j.val + 1) := by
  change (p.darts[j.val]'j.isLt).snd = _
  rw [Walk.snd_darts_getElem j.isLt,
    p.getVert_eq_support_getElem (by simpa using Nat.succ_le_of_lt j.isLt)]
  simp

omit [Fintype ι] in
private theorem edge_on_initial_path {T : SimpleGraph ι} (hT : T.IsTree)
    {a b : ι} {p : T.Walk a b} (hp : p.IsPath) {i j : Fin p.darts.length} (hij : i ≤ j) :
    Thomas.OnTreePathEdge T a p.darts[j].snd p.darts[i].fst p.darts[i].snd := by
  let initial := p.take (j.val + 1)
  have hd : p.darts[i] ∈ initial.darts := by
    rw [Walk.darts_take, List.mem_take_iff_getElem]
    exact ⟨i.val, Nat.lt_min.mpr ⟨Nat.lt_succ_of_le hij, i.isLt⟩, rfl⟩
  rw [dart_snd_eq_getVert]
  apply (Thomas.onTreePathEdge_iff_mem_treePath hT).2
  rw [← Thomas.eq_treePath hT initial (hp.take _)]
  exact ⟨p.darts[i].adj, List.mem_map_of_mem hd⟩

omit [Fintype ι] in
private theorem path_shore_subset {T : SimpleGraph ι} (hT : T.IsTree) {a b : ι}
    {p : T.Walk a b} (hp : p.IsPath) {i j : Fin p.darts.length} (hij : i ≤ j)
    {s₀ : ι} (hi : Thomas.OnTreePath T s₀ p.darts[i].snd p.darts[i].fst) :
    Thomas.OnTreePath T s₀ p.darts[j].snd p.darts[j].fst := by
  classical
  have hai := edge_on_initial_path hT hp (le_refl i)
  have haj := edge_on_initial_path hT hp (le_refl j)
  have hij' := edge_on_initial_path hT hp hij
  have reach_i := (left_side_reachable hT p.darts[i].adj _).1
    (hai.onTreePath_left)
  have reach_j := (left_side_reachable hT p.darts[j].adj _).1
    (haj.onTreePath_left)
  have reach_s := (left_side_reachable hT p.darts[i].adj _).1 hi
  have reach := reach_i.trans reach_s.symm
  have avoid_i := ((Thomas.onTreePathEdge_iff_not_reachable_deleteEdges).1 hij').2
  have reach_j' : (T.deleteEdges {p.darts[j].edge}).Reachable a s₀ := by
    obtain ⟨w, hw⟩ := reachable_deleteEdges_iff_exists_walk.1 reach
    apply reachable_deleteEdges_iff_exists_walk.2
    refine ⟨w, fun hedge => avoid_i (reachable_deleteEdges_iff_exists_walk.2 ?_)⟩
    have hsnd := w.snd_mem_support_of_mem_edges hedge
    exact ⟨w.takeUntil _ hsnd, fun e => hw (w.edges_takeUntil_subset_edges hsnd e)⟩
  exact (left_side_reachable hT p.darts[j].adj _).2 (reach_j'.symm.trans reach_j)

/-- Select any increasing list of edges along a decomposition tree path.
Their associated strict shores give nested cuts of the host graph. -/
def cutsOfTreePath (D : Thomas.TreeDecomp G univ ι) {a b : ι}
    (p : D.T.Walk a b) (hp : p.IsPath) {m : ℕ}
    (select : Fin m → Fin p.darts.length) (hselect : StrictMono select) :
    NestedVertexCuts G m where
  left i := treeShore D p.darts[select i].fst p.darts[select i].snd
  right i := treeShore D p.darts[select i].snd p.darts[select i].fst
  left_mono := by
    rintro i j hij _ ⟨s₀, hs, hx⟩
    exact ⟨s₀, path_shore_subset D.isTree hp (hselect.monotone hij) hs, hx⟩
  right_anti := by
    rintro i j hij _ ⟨s₀, hj, hx⟩
    rcases Thomas.onTreePath_adj_dichotomy D.isTree p.darts[select i].adj s₀ with hi | hi
    · have hl := path_shore_subset D.isTree hp (hselect.monotone hij) hi.1
      rcases Thomas.onTreePath_adj_dichotomy D.isTree p.darts[select j].adj s₀ with h | h
      · exact (h.2 hj).elim
      · exact (h.2 hl).elim
    · exact ⟨s₀, hi.1, hx⟩
  covers i := treeShore_union D p.darts[select i].adj
  no_cross i := fun _ _ => no_adj_between_treeShores D p.darts[select i].adj

/-- The linear decomposition along the chosen tree edges has the original
adhesions at its portals. -/
theorem cutsOfTreePath_portal (D : Thomas.TreeDecomp G univ ι) {a b : ι}
    (p : D.T.Walk a b) (hp : p.IsPath) {m : ℕ}
    (select : Fin m → Fin p.darts.length) (hselect : StrictMono select) (i : Fin m) :
    (cutsOfTreePath D p hp select hselect).decomposition.portal i =
      D.bag p.darts[select i].fst ∩ D.bag p.darts[select i].snd := by
  rw [NestedVertexCuts.decomposition_portal]
  exact treeShore_inter D p.darts[select i].adj


omit [Fintype ι] in
private theorem dart_fst_eq_getVert {T : SimpleGraph ι} {a b : ι} (p : T.Walk a b)
    (j : Fin p.darts.length) : p.darts[j].fst = p.getVert j := by
  change (p.darts[j.val]'j.isLt).fst = _
  rw [Walk.fst_darts_getElem j.isLt, p.getVert_eq_support_getElem (by simpa using j.isLt.le)]
  simp

omit [Fintype ι] in
private theorem edge_on_path_segment {T : SimpleGraph ι} (hT : T.IsTree)
    {a b : ι} {p : T.Walk a b} (hp : p.IsPath) (i : Fin p.darts.length)
    {s t : ℕ} (hs : s ≤ i.val) (ht : i.val < t) :
    Thomas.OnTreePathEdge T (p.getVert s) (p.getVert t) p.darts[i].fst p.darts[i].snd := by
  let q := (p.drop s).take (t - s)
  have hterminal : (p.drop s).getVert (t - s) = p.getVert t := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le (hs.trans ht.le)]
  have hd : p.darts[i] ∈ q.darts := by
    rw [Walk.darts_take, Walk.darts_drop, List.mem_take_iff_getElem]
    have hidx : i.val - s < (p.darts.drop s).length := by
      rw [List.length_drop]
      have := i.isLt
      omega
    refine ⟨i.val - s, Nat.lt_min.mpr ⟨by omega, hidx⟩, ?_⟩
    simp only [List.getElem_drop, Nat.add_sub_of_le hs]
    rfl
  rw [← hterminal, Thomas.onTreePathEdge_iff_mem_treePath hT,
    ← Thomas.eq_treePath hT q ((hp.drop _).take _)]
  exact ⟨p.darts[i].adj, List.mem_map_of_mem hd⟩

/-- If two adjacent decomposition bags never contain one another, each
linear section strictly contains each incident portal. -/
theorem cutsOfTreePath_strict_portals (D : Thomas.TreeDecomp G univ ι)
    (hred : ReducedDecomposition D) {a b : ι} (p : D.T.Walk a b) (hp : p.IsPath) {m : ℕ}
    (select : Fin m → Fin p.darts.length) (hs : StrictMono select) (i : Fin m) :
    let L := (cutsOfTreePath D p hp select hs).decomposition
    L.portal i ⊂ L.bag i.castSucc ∧ L.portal i ⊂ L.bag i.succ := by
  let C := cutsOfTreePath D p hp select hs
  let L := C.decomposition
  let d := p.darts[select i]
  have portal : L.portal i = D.bag d.fst ∩ D.bag d.snd :=
    cutsOfTreePath_portal D p hp select hs i
  refine ⟨lt_of_le_of_ne Set.inter_subset_left ?_, lt_of_le_of_ne Set.inter_subset_right ?_⟩
  · intro he
    obtain ⟨v, hv, hn⟩ := Set.not_subset.1 (hred d.adj)
    have hleft : v ∈ C.leftAt i.castSucc :=
      (C.leftAt_castSucc i).symm ▸ bag_subset_treeShore D d.fst d.snd hv
    have hright : v ∈ C.rightBefore i.castSucc := by
      by_cases hi : i.val = 0
      · simp [NestedVertexCuts.rightBefore, hi]
      · let j : Fin m := ⟨i.val - 1, by omega⟩
        have hj : j < i := by change i.val - 1 < i.val; omega
        have hbefore := hs hj
        have he := edge_on_path_segment D.isTree hp (select j)
          (s := (select j).val) (t := (select i).val) le_rfl hbefore
        rw [← dart_fst_eq_getVert p (select j), ← dart_fst_eq_getVert p (select i)] at he
        have hp' := Thomas.onTreePath_symm he.onTreePath_right
        simpa only [NestedVertexCuts.rightBefore, Fin.val_castSucc, hi, dite_false, C, j, cutsOfTreePath] using
          (show v ∈ treeShore D p.darts[select j].snd p.darts[select j].fst from ⟨d.fst, hp', hv⟩)
    exact hn (show v ∈ D.bag d.snd from (portal ▸ (he.symm ▸
      (show v ∈ L.bag i.castSucc from ⟨hleft, hright⟩))).2)
  · intro he
    obtain ⟨v, hv, hn⟩ := Set.not_subset.1 (hred d.adj.symm)
    have hright : v ∈ C.rightBefore i.succ :=
      (C.rightBefore_succ i).symm ▸ bag_subset_treeShore D d.snd d.fst hv
    have hleft : v ∈ C.leftAt i.succ := by
      by_cases hi : i.val + 1 < m
      · let j : Fin m := ⟨i.val + 1, hi⟩
        have hj : i < j := Nat.lt_succ_self _
        have hafter := hs hj
        have he := edge_on_path_segment D.isTree hp (select j)
          (s := (select i).val + 1) (t := (select j).val + 1)
          (Nat.succ_le_of_lt hafter) (Nat.lt_succ_self _)
        rw [← dart_snd_eq_getVert p (select i), ← dart_snd_eq_getVert p (select j)] at he
        simpa only [NestedVertexCuts.leftAt, Fin.val_succ, hi, dite_true, C, j, cutsOfTreePath] using
          (show v ∈ treeShore D p.darts[select j].fst p.darts[select j].snd from
            ⟨d.snd, he.onTreePath_left, hv⟩)
      · simp [NestedVertexCuts.leftAt, hi]
    exact hn (show v ∈ D.bag d.fst from (portal ▸ (he.symm ▸
      (show v ∈ L.bag i.succ from ⟨hleft, hright⟩))).1)

private theorem card_matching_positions {U : Type} (f : U → ℕ) (xs : List U) (k : ℕ) :
    (Finset.univ.filter (fun i : Fin xs.length => f xs[i] = k)).card =
      (xs.map f).count k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_eq_sum_ones, Finset.sum_filter] at ih ⊢
    change (∑ i : Fin (xs.length + 1), if f (x :: xs)[i] = k then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    by_cases h : f x = k <;> simp [← ih, h, Nat.add_comm]

/-- A linear decomposition with proper portals of one order, saturated
by a common ordered linkage. -/
def HasLinkedLinearSections (G : SimpleGraph V) (w m : ℕ) : Prop :=
  ∃ k, 7 ≤ k ∧ k ≤ w ∧ Nonempty (RailDecomp G k m)

/-- The linked chain at the paper's explicit order threshold induces a
linear decomposition. A single family of disjoint paths saturates all
`m` portals, each of which has the same size between `7` and `w`. -/
theorem linear_sections_of_large_order [Finite V] {w m : ℕ}
    (hwge : 7 ≤ w) (hm : 2 ≤ m) (hw : Treewidth G ≤ w)
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (horder : chainOrderBound w m < order V) :
    HasLinkedLinearSections G w m := by
  classical
  obtain ⟨ι, inst, D, _, _, hr, a, b, p, k, l, r, mid, hp, hpdr, h7, hkw, _, _, hn, _, P, hP, hsat⟩ :=
    lemma_5_1 hwge hm hw hconn hfree horder
  let J := Finset.univ.filter (fun i : Fin p.darts.length => adhesionSize D p.darts[i] = k)
  have hJ : m ≤ J.card := (card_matching_positions (adhesionSize D) p.darts k).symm ▸ hn
  obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq hJ
  let e := U.orderEmbOfFin hcard
  let L := (cutsOfTreePath D p hp e e.strictMono).decomposition
  have eq (j : Fin m) :
      L.portal j = D.bag p.darts[e j].fst ∩ D.bag p.darts[e j].snd :=
    cutsOfTreePath_portal D p hp e e.strictMono j
  have hk (j : Fin m) : adhesionSize D p.darts[e j] = k :=
    (Finset.mem_filter.1 (hU (U.orderEmbOfFin_mem hcard j))).2
  have hportal (j : Fin m) :
      (∀ i, ∃! x, x ∈ (P i).walk.support ∧ x ∈ L.portal j) ∧
      ∀ x ∈ L.portal j, ∃ i, x ∈ (P i).walk.support := by
    rw [eq j]
    exact hsat _ (List.getElem_mem (e j).isLt) (hk j)
  let c (j : Fin m) (i : Fin k) := ((hportal j).1 i).exists.choose
  have hc (j : Fin m) (i : Fin k) :
      c j i ∈ (P i).walk.support ∧ c j i ∈ L.portal j :=
    ((hportal j).1 i).exists.choose_spec
  have hunique (j : Fin m) (i : Fin k) (x : V) (hxs : x ∈ (P i).walk.support)
      (hxp : x ∈ L.portal j) : x = c j i :=
    ((hportal j).1 i).unique ⟨hxs, hxp⟩ (hc j i)
  refine ⟨k, h7, hkw, ⟨{
    cuts := cutsOfTreePath D p hp e e.strictMono
    proper := cutsOfTreePath_strict_portals D hr p hp e e.strictMono
    first := _
    last := _
    rail := P
    disjoint := hP
    contact := c
    contact_mem := hc
    contact_unique := hunique
    covers_portal := ?_
    ordered := ?_ }⟩⟩
  · intro j x hx
    obtain ⟨i, hi⟩ := (hportal j).2 x hx
    exact ⟨i, (hunique j i x hi hx).symm⟩
  · intro instEq i j t hjt
    rcases hjt.eq_or_lt with rfl | hjt
    · rfl
    have ha : l.fst = a := by
      have hl : 0 < p.darts.length := by rw [hpdr]; simp
      have h₁ := dart_fst_eq_getVert p ⟨0, hl⟩
      change (p.darts[0]'hl).fst = p.getVert 0 at h₁
      rwa [show p.darts[0]'hl = l by simp [hpdr], Walk.getVert_zero] at h₁
    have hpre := adhesion_contacts_in_order D hp (e j) (e t) (e.strictMono hjt)
      (P i).walk (ha ▸ (P i).first_mem.1) (hc t i).1 (eq t ▸ (hc t i).2)
      (eq j ▸ (hportal j).1 i) ⟨(hc j i).1, eq j ▸ (hc j i).2⟩
    have hlt := List.idxOf_lt_length_of_mem hpre
    change (P i).walk.support.idxOf (c j i) ≤ (P i).walk.support.idxOf (c t i)
    rw [← ((P i).walk.support_takeUntil_prefix_support (hc t i).1).idxOf_eq_of_mem hpre]
    rw [Walk.length_support, Walk.length_takeUntil] at hlt
    omega

/-- The number of sections in the manuscript suffices for the
nondegeneracy hypothesis of the chain lemma. -/
theorem sectionCount_ge_two (w : ℕ) : 2 ≤ sectionCount w := by
  unfold sectionCount
  have h (n m : ℕ) : 2 ≤ homogenisationBound n m := by
    unfold homogenisationBound
    calc
      2 ≤ m + 2 := by omega
      _ ≤ (m + 2) ^ (n + 1) := Nat.le_self_pow (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  apply h

/-- At the exact bound `N₀(w)`, it remains to prove the closure of a
linked linear decomposition. The width-below-seven case is vacuous by
vertex connectivity. -/
theorem boundedTreewidth_of_linked_sections
    (close : ∀ {n w : ℕ} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G →
      HasLinkedLinearSections G w (sectionCount w) → IsTwoApex G) :
    BoundedTreewidthConclusion := by
  intro w _ n G hconn hfree hw horder
  have hge : 7 ≤ w := connectivity_le_treewidth hconn hw
  have hn : chainOrderBound w (sectionCount w) < order (Fin n) := by
    simp [N₀, not_lt_of_ge hge] at horder
    change chainOrderBound w (sectionCount w) < Nat.card (Fin n)
    rw [Nat.card_fin]
    omega
  exact close G hconn hfree
    (linear_sections_of_large_order hge (sectionCount_ge_two w) hw hconn hfree hn)

end Paper2
