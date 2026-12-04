module

public import Paper2.Basic
public import GraphMinor.GM13.Section2

/-! A pairing of terminals, including trivial paths, encoded in a rooted
folio. A nontrivial path contributes one oriented matching edge. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set SimpleGraph GraphMinor GraphMinor.GM13 GraphMinor.Surface

variable {V : Type} {k : ℕ} {G : SimpleGraph V} {a b : Fin k → V}

/-- Paths indexed by their prescribed terminal pairs. -/
structure PairedLinkage {V : Type} (G : SimpleGraph V) {k : ℕ} (a b : Fin k → V) where
  walk : ∀ i, G.Walk (a i) (b i)
  isPath : ∀ i, (walk i).IsPath
  disjoint : Pairwise fun i j => Disjoint {v | v ∈ (walk i).support} {v | v ∈ (walk j).support}

namespace PairedLinkage

def support (P : PairedLinkage G a b) : Set V := {v | ∃ i, v ∈ (P.walk i).support}

def terminals (a b : Fin k → V) : Set V := range a ∪ range b

theorem terminals_subset_support (P : PairedLinkage G a b) : terminals a b ⊆ P.support := by
  rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨i, (P.walk i).start_mem_support⟩
  · exact ⟨i, (P.walk i).end_mem_support⟩

theorem terminals_ncard_le (a b : Fin k → V) : (terminals a b).ncard ≤ 2 * k := by
  have ha : (range a).ncard ≤ k := by
    rw [← image_univ]
    exact (ncard_image_le (toFinite _)).trans_eq (by simp)
  have hb : (range b).ncard ≤ k := by
    rw [← image_univ]
    exact (ncard_image_le (toFinite _)).trans_eq (by simp)
  exact (ncard_union_le _ _).trans (by omega)

private theorem different_paths {P : PairedLinkage G a b} {i j : Fin k} {x : V}
    (hi : x = a i ∨ x = b i) (hj : x = a j ∨ x = b j) : i = j := by
  have hm (t : Fin k) (h : x = a t ∨ x = b t) : x ∈ (P.walk t).support :=
    h.elim (fun e => e.symm ▸ (P.walk t).start_mem_support) (fun e => e.symm ▸ (P.walk t).end_mem_support)
  by_contra h
  exact Set.disjoint_left.mp (P.disjoint h) (hm i hi) (hm j hj)

end PairedLinkage

/-- Both orientations of every edge. A rooted matching may then be oriented
from the first terminal to the second without constraining the host paths. -/
def symmetricDigraph (G : SimpleGraph V) : Digraph V (V × V) where
  vertexSet := univ
  edgeSet := {e | G.Adj e.1 e.2}
  head := Prod.snd
  tail := Prod.fst
  head_mem _ _ := mem_univ _
  tail_mem _ _ := mem_univ _

private theorem symmetricDigraph_link_of_adj {x y : V} (h : G.Adj x y) :
    (symmetricDigraph G).toGraph.IsLink (x, y) x y := ⟨h, Or.inr ⟨rfl, rfl⟩⟩

private theorem symm_induce_vertexSet (S : Set V) :
    ((symmetricDigraph G).induce S).vertexSet = S := univ_inter _

private theorem symm_induce_connected {S : Set V} (hS : (G.induce S).Connected) :
    ((symmetricDigraph G).induce S).IsConnected := by
  have lift {u v : S} (w : (G.induce S).Walk u v) :
      Nonempty (GraphWalk ((symmetricDigraph G).induce S).toGraph u.val v.val) := by
    induction w with
    | @nil x => exact ⟨.nil ⟨mem_univ _, x.property⟩⟩
    | @cons x y z h p ih =>
      obtain ⟨w⟩ := ih
      exact ⟨.cons (e := (x.val, y.val)) ⟨⟨h, y.property, x.property⟩, Or.inr ⟨rfl, rfl⟩⟩ w⟩
  obtain ⟨⟨z, hz⟩⟩ := hS.nonempty
  refine ⟨⟨z, ⟨mem_univ _, hz⟩⟩, ?_⟩
  intro u hu v hv
  rw [symm_induce_vertexSet] at hu hv
  obtain ⟨w⟩ := hS.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact lift w

private theorem adj_of_subdigraph_link {D : Digraph V (V × V)}
    (hD : D.IsSubdigraph (symmetricDigraph G)) {e : V × V} {x y : V}
    (h : D.toGraph.IsLink e x y) : G.Adj x y := by
  rcases (hD.toGraph_le.isLink_mono h) with ⟨he, hxy | hyx⟩
  · change e.2 = x ∧ e.1 = y at hxy
    exact hxy.1 ▸ hxy.2 ▸ Adj.symm (G := G) he
  · change e.2 = y ∧ e.1 = x at hyx
    exact hyx.1 ▸ hyx.2 ▸ he

private def walkFromGraph {D : Digraph V (V × V)} (hD : D.IsSubdigraph (symmetricDigraph G))
    {x y : V} (w : GraphWalk D.toGraph x y) : G.Walk x y :=
  match w with
  | .nil _ => .nil
  | .cons h w => .cons (adj_of_subdigraph_link hD h) (walkFromGraph hD w)

private theorem walkFromGraph_support {D : Digraph V (V × V)}
    (hD : D.IsSubdigraph (symmetricDigraph G)) {x y : V} (w : GraphWalk D.toGraph x y) :
    ∀ z ∈ (walkFromGraph hD w).support, z ∈ D.vertexSet := by
  induction w with
  | @nil v hv =>
    intro z hz
    have he : z = v := by simpa [walkFromGraph] using hz
    subst z
    exact hv
  | @cons u v x e h w ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.left_mem
    · exact ih _ hz

private def matchEnd {n : ℕ} (f : Fin k → Fin n) (e : ℕ) : ℕ :=
  if he : e < k then (f ⟨e, he⟩).val else 0

private def rootedMatching {n : ℕ} (l r : Fin k → Fin n) : RootedDigraph ℕ ℕ n where
  digraph := {
    vertexSet := Iio n
    edgeSet := {e | ∃ i : Fin k, e = i.val ∧ l i ≠ r i}
    head := matchEnd r
    tail := matchEnd l
    head_mem := by
      rintro e ⟨i, rfl, _⟩
      simp [matchEnd, i.isLt]
    tail_mem := by
      rintro e ⟨i, rfl, _⟩
      simp [matchEnd, i.isLt] }
  roots := Fin.val
  roots_mem i := i.isLt

private theorem rootedMatching_finite {n : ℕ} (l r : Fin k → Fin n) :
    (rootedMatching l r).digraph.IsFinite := by
  refine ⟨finite_Iio n, (finite_Iio k).subset ?_⟩
  rintro e ⟨i, rfl, _⟩
  exact i.isLt

private theorem rootedMatching_detail {n : ℕ} (l r : Fin k → Fin n) :
    (rootedMatching l r).detail ≤ k := by
  have hV : (rootedMatching l r).digraph.vertexSet \ range (rootedMatching l r).roots = ∅ := by
    ext x
    exact ⟨fun h => (h.2 ⟨⟨x, h.1⟩, rfl⟩).elim, False.elim⟩
  have hE : (rootedMatching l r).digraph.edgeSet ⊆ Iio k := by
    rintro e ⟨i, rfl, _⟩
    exact i.isLt
  unfold RootedDigraph.detail
  rw [hV, ncard_empty]
  have heq : Iio k = range (Fin.val : Fin k → ℕ) := by
    ext e
    exact ⟨fun he => ⟨⟨e, he⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  rw [max_eq_left (Nat.zero_le _)]
  exact (ncard_le_ncard hE (finite_Iio k)).trans_eq (by
    rw [heq, ncard_range_of_injective Fin.val_injective, Nat.card_fin])

open PairedLinkage

private structure IndexedTerminals (a b : Fin k → V) (n : ℕ) where
  root : Fin n ↪ V
  left : Fin k → Fin n
  right : Fin k → Fin n
  eq_left : ∀ i, root (left i) = a i
  eq_right : ∀ i, root (right i) = b i
  exhaust : range root ⊆ terminals a b

private theorem exists_indexedTerminals [Finite V] (a b : Fin k → V) :
    ∃ n, Nonempty (IndexedTerminals a b n) := by
  classical
  let _ : Fintype ↥(terminals a b) := Fintype.ofFinite _
  let e := (Fintype.equivFin ↥(terminals a b)).symm
  refine ⟨_, ⟨⟨e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩,
    fun i => e.symm ⟨a i, Or.inl (mem_range_self i)⟩, fun i => e.symm ⟨b i, Or.inr (mem_range_self i)⟩,
    fun _ => congrArg Subtype.val (e.apply_symm_apply _),
    fun _ => congrArg Subtype.val (e.apply_symm_apply _), ?_⟩⟩⟩
  rintro _ ⟨j, rfl⟩
  exact (e j).property

private def rootedBy {D : Digraph V (V × V)} {n : ℕ} (I : IndexedTerminals a b n)
    (h : terminals a b ⊆ D.vertexSet) : RootedDigraph V (V × V) n :=
  ⟨D, I.root, fun i => h (I.exhaust (mem_range_self i))⟩

private def pathSide (P : PairedLinkage G a b) (i : Fin k) (x : V) : Set V := by
  classical
  exact if x = a i then {x} else {u | u ∈ (P.walk i).tail.support}

private theorem pathSide_subset (P : PairedLinkage G a b) {i : Fin k} {x : V}
    (hx : x = a i ∨ x = b i) : pathSide P i x ⊆ {v | v ∈ (P.walk i).support} := by
  classical
  by_cases h : x = a i
  · rw [pathSide, ite_eq_left h, h, singleton_subset_iff]
    exact (P.walk i).start_mem_support
  · have hne : a i ≠ b i := fun h' => h ((hx.resolve_left h).trans h'.symm)
    simp only [pathSide, ite_eq_right h]
    rw [(P.walk i).support_tail_of_not_nil (Walk.not_nil_of_ne hne)]
    exact List.tail_subset _

private theorem pathSide_mem (P : PairedLinkage G a b) {i : Fin k} {x : V}
    (hx : x = a i ∨ x = b i) : x ∈ pathSide P i x := by
  classical
  by_cases h : x = a i
  · simp [pathSide, h]
  · rw [pathSide, ite_eq_right h, hx.resolve_left h]
    exact (P.walk i).tail.end_mem_support

private theorem pathSide_connected (P : PairedLinkage G a b) (i : Fin k) (x : V) :
    (G.induce (pathSide P i x)).Connected := by
  classical
  by_cases h : x = a i
  · rw [pathSide, ite_eq_left h]
    have he : {v | v ∈ (Walk.nil : G.Walk x x).support} = {x} := by
      ext v
      simp
    rw [← he]
    exact (Walk.nil : G.Walk x x).connected_induce_support
  · rw [pathSide, ite_eq_right h]
    exact (P.walk i).tail.connected_induce_support

private theorem pathSide_disjoint (P : PairedLinkage G a b)
    {i j : Fin k} {x y : V} (hx : x = a i ∨ x = b i) (hy : y = a j ∨ y = b j) (h : x ≠ y) :
    Disjoint (pathSide P i x) (pathSide P j y) := by
  classical
  by_cases hij : i = j
  · subst j
    have side {x y : V} (hx' : x = a i) (hy' : y = b i) (hxy : x ≠ y) :
        Disjoint (pathSide P i x) (pathSide P i y) := by
      subst x
      subst y
      rw [pathSide, pathSide, ite_eq_left rfl, ite_eq_right hxy.symm]
      apply Set.disjoint_singleton_left.mpr
      have hp := (P.isPath i).support_nodup
      rw [← (P.walk i).cons_support_tail (Walk.not_nil_of_ne hxy), List.nodup_cons] at hp
      exact hp.1
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (h (hx.trans hy.symm)).elim
    · exact side hx hy h
    · exact (side hy hx h.symm).symm
    · exact (h (hx.trans hy.symm)).elim
  · exact (P.disjoint hij).mono (pathSide_subset P hx) (pathSide_subset P hy)

private theorem exists_pathSides (P : PairedLinkage G a b) :
    ∃ S : V → Set V, ∀ i x, x = a i ∨ x = b i → S x = pathSide P i x := by
  classical
  let S (x : V) : Set V := if h : ∃ i, x = a i ∨ x = b i then pathSide P h.choose x else ∅
  refine ⟨S, fun i x hx => ?_⟩
  have h : ∃ i, x = a i ∨ x = b i := ⟨i, hx⟩
  simp only [S, dite_eq_left h, different_paths (P := P) h.choose_spec hx]


private theorem matching_inFolio [Nonempty V] (P : PairedLinkage G a b) {n : ℕ}
    (I : IndexedTerminals a b n) :
    (rootedBy I (D := symmetricDigraph G) (subset_univ _)).InDeltaFolio k
      (rootedMatching I.left I.right) := by
  classical
  obtain ⟨S, hS⟩ := exists_pathSides P
  let D := symmetricDigraph G
  let bag (j : ℕ) := D.induce (if h : j < n then S (I.root ⟨j, h⟩) else ∅)
  have bag_eq (j : Fin n) : (bag j.val).vertexSet = S (I.root j) := by
    simp [bag, D, j.isLt, symm_induce_vertexSet]
  let edge (e : ℕ) : V × V :=
    if h : e < k then (a ⟨e, h⟩, (P.walk ⟨e, h⟩).snd)
    else (Classical.arbitrary V, Classical.arbitrary V)
  have ha (i : Fin k) : S (a i) = {a i} := by
    rw [hS i _ (Or.inl rfl)]
    simp [pathSide]
  have hb (i : Fin k) (hne : a i ≠ b i) :
      S (b i) = {v | v ∈ (P.walk i).tail.support} := by
    rw [hS i _ (Or.inr rfl)]
    simp [pathSide, hne.symm]
  have index (j : Fin n) : ∃ i, I.root j = a i ∨ I.root j = b i := by
    rcases I.exhaust (mem_range_self j) with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, Or.inl hi.symm⟩
    · exact ⟨i, Or.inr hi.symm⟩
  have hpair (i : Fin k) (hne : I.left i ≠ I.right i) : a i ≠ b i := by
    intro eq
    exact hne (I.root.injective ((I.eq_left i).trans (eq.trans (I.eq_right i).symm)))
  refine ⟨⟨rootedMatching_finite _ _, bag, edge, ?_⟩, rootedMatching_detail _ _⟩
  refine {
    sub_of_mem := fun _ _ => D.induce_isSubdigraph _
    connected_of_mem := ?_
    disjoint_of_ne := ?_
    edge_mem := ?_
    head_tail_mem := ?_
    loop_not_mem := ?_
    eMap_injOn := ?_
    root_mem := ?_ }
  · intro j hj
    change j < n at hj
    let t : Fin n := ⟨j, hj⟩
    obtain ⟨i, hi⟩ := index t
    change (D.induce (if h : j < n then S (I.root ⟨j, h⟩) else ∅)).IsConnected
    rw [dite_eq_left hj]
    change (D.induce (S (I.root t))).IsConnected
    rw [hS i _ hi]
    exact symm_induce_connected (pathSide_connected P i (I.root t))
  · intro j z hj hz hne
    let t : Fin n := ⟨j, hj⟩
    let u : Fin n := ⟨z, hz⟩
    obtain ⟨i, hi⟩ := index t
    obtain ⟨l, hl⟩ := index u
    change Disjoint (bag t.val).vertexSet (bag u.val).vertexSet
    rw [bag_eq, bag_eq, hS i _ hi, hS l _ hl]
    exact pathSide_disjoint P hi hl (I.root.injective.ne (fun h => hne (congrArg Fin.val h)))
  · rintro e ⟨i, rfl, hi⟩
    have he := (P.walk i).adj_snd (Walk.not_nil_of_ne (hpair i hi))
    simpa only [D, symmetricDigraph, rootedBy, edge, dite_eq_left i.isLt, mem_ofPred_eq] using he
  · rintro e ⟨i, rfl, hi⟩
    change (edge i.val).2 ∈ (bag (matchEnd I.right i.val)).vertexSet ∧
      (edge i.val).1 ∈ (bag (matchEnd I.left i.val)).vertexSet
    simp only [edge, matchEnd, dite_eq_left i.isLt, bag_eq, I.eq_left, I.eq_right, ha, hb i (hpair i hi)]
    exact ⟨(P.walk i).tail.start_mem_support, mem_singleton _⟩
  · rintro e ⟨i, rfl, hi⟩ he
    exact (hi (Fin.ext (by simpa [rootedMatching, matchEnd, i.isLt] using he.symm))).elim
  · rintro e ⟨i, rfl, _⟩ f ⟨j, rfl, _⟩ he
    have hh : a i = a j := by simpa [edge, i.isLt, j.isLt] using congrArg Prod.fst he
    exact congrArg Fin.val (different_paths (P := P) (Or.inl rfl) (Or.inl hh))
  · intro j
    obtain ⟨i, hi⟩ := index j
    change I.root j ∈ (bag j.val).vertexSet
    rw [bag_eq, hS i _ hi]
    exact pathSide_mem P hi

private theorem linkage_of_matching (P : PairedLinkage G a b) {n : ℕ}
    (I : IndexedTerminals a b n) {D : Digraph V (V × V)}
    (hD : D.IsSubdigraph (symmetricDigraph G)) (hZ : terminals a b ⊆ D.vertexSet)
    (hM : IsRootedDigraphMinor (rootedMatching I.left I.right) (rootedBy I hZ)) :
    ∃ Q : PairedLinkage G a b, Q.support ⊆ D.vertexSet := by
  classical
  obtain ⟨bag, edge, M⟩ := hM
  let A (i : Fin k) := (bag (I.left i).val).vertexSet ∪ (bag (I.right i).val).vertexSet
  have rootLeft (i : Fin k) : a i ∈ (bag (I.left i).val).vertexSet := by
    have h := M.root_mem (I.left i)
    change I.root (I.left i) ∈ (bag (I.left i).val).vertexSet at h
    rwa [I.eq_left] at h
  have rootRight (i : Fin k) : b i ∈ (bag (I.right i).val).vertexSet := by
    have h := M.root_mem (I.right i)
    change I.root (I.right i) ∈ (bag (I.right i).val).vertexSet at h
    rwa [I.eq_right] at h
  have findWalk (i : Fin k) :
      ∃ w : G.Walk (a i) (b i), ∀ x ∈ w.support, x ∈ A i := by
    by_cases he : a i = b i
    · refine ⟨(Walk.nil : G.Walk (a i) (a i)).copy rfl he, ?_⟩
      intro x hx
      have heq : x = a i := by simpa using hx
      exact Or.inl (heq.symm ▸ rootLeft i)
    have hi : I.left i ≠ I.right i := by
      intro eq
      exact he ((I.eq_left i).symm.trans ((congrArg I.root eq).trans (I.eq_right i)))
    have hm : i.val ∈ (rootedMatching I.left I.right).digraph.edgeSet := ⟨i, rfl, hi⟩
    have hxhy := M.head_tail_mem hm
    change D.head (edge i.val) ∈ (bag (matchEnd I.right i.val)).vertexSet ∧
      D.tail (edge i.val) ∈ (bag (matchEnd I.left i.val)).vertexSet at hxhy
    simp only [matchEnd, dite_eq_left i.isLt] at hxhy
    let x := D.tail (edge i.val)
    let y := D.head (edge i.val)
    have hl' : (I.left i).val ∈ (rootedMatching I.left I.right).digraph.vertexSet := (I.left i).isLt
    have hr' : (I.right i).val ∈ (rootedMatching I.left I.right).digraph.vertexSet := (I.right i).isLt
    obtain ⟨u⟩ := (M.connected_of_mem hl').2 (a i) (rootLeft i) x hxhy.2
    obtain ⟨v⟩ := (M.connected_of_mem hr').2 y hxhy.1 (b i) (rootRight i)
    have hc : G.Adj x y := adj_of_subdigraph_link hD (e := edge i.val)
      ⟨M.edge_mem hm, Or.inr ⟨rfl, rfl⟩⟩
    let P₁ := walkFromGraph ((M.sub_of_mem hl').trans hD) u
    let P₂ := walkFromGraph ((M.sub_of_mem hr').trans hD) v
    refine ⟨P₁.append (P₂.cons hc), ?_⟩
    intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · exact Or.inl (walkFromGraph_support _ u _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hxhy.2
      · exact Or.inr (walkFromGraph_support _ v _ h)
  choose w hw using findWalk
  let Q : PairedLinkage G a b := {
    walk := fun i => (w i).toPath
    isPath := fun i => (w i).toPath.property
    disjoint := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hm (t : Fin k) (h : x ∈ ((w t).toPath : G.Walk (a t) (b t)).support) :
          ∃ z : Fin n, (z = I.left t ∨ z = I.right t) ∧ x ∈ (bag z.val).vertexSet := by
        rcases hw t x ((w t).support_toPath_subset_support h) with h | h
        · exact ⟨_, Or.inl rfl, h⟩
        · exact ⟨_, Or.inr rfl, h⟩
      obtain ⟨s, hs, hx'⟩ := hm i hx
      obtain ⟨t, ht, hy'⟩ := hm j hy
      have hs' : I.root s = a i ∨ I.root s = b i :=
        hs.elim (fun h => Or.inl (h.symm ▸ I.eq_left i)) (fun h => Or.inr (h.symm ▸ I.eq_right i))
      have ht' : I.root t = a j ∨ I.root t = b j :=
        ht.elim (fun h => Or.inl (h.symm ▸ I.eq_left j)) (fun h => Or.inr (h.symm ▸ I.eq_right j))
      have hne : s.val ≠ t.val := fun h =>
        hij (different_paths (P := P) hs' ((Fin.ext h).symm ▸ ht'))
      exact Set.disjoint_left.mp (M.disjoint_of_ne s.isLt t.isLt hne) hx' hy' }
  refine ⟨Q, ?_⟩
  rintro x ⟨i, hx⟩
  rcases hw i x ((w i).support_toPath_subset_support hx) with h | h
  · exact (M.sub_of_mem (I.left i).isLt).vertexSet_subset h
  · exact (M.sub_of_mem (I.right i).isLt).vertexSet_subset h

/-- Folio preservation for the terminals preserves a linkage of (k) pairs:
the rooted matching has detail at most (k). -/
theorem PairedLinkage.exists_avoiding_of_irrelevant [Finite V] [Nonempty V]
    (P : PairedLinkage G a b) {v : V} {δ : ℕ} (hk : k ≤ δ)
    (h : IsIrrelevantVertex (symmetricDigraph G) δ (terminals a b) v) :
    ∃ Q : PairedLinkage G a b, v ∉ Q.support := by
  obtain ⟨n, ⟨I⟩⟩ := exists_indexedTerminals a b
  have hZ := h.2.2.1
  have hfolio : HasSameDeltaFolio (rootedBy I hZ)
      (rootedBy I (D := symmetricDigraph G) (subset_univ _)) δ :=
    h.2.2.2.2 n I.root _ _ I.root.injective I.exhaust
  have hM := matching_inFolio P I
  have hm : (rootedBy I (D := symmetricDigraph G) (subset_univ _)).InDeltaFolio δ
      (rootedMatching I.left I.right) := ⟨hM.1, hM.2.trans hk⟩
  change rootedMatching I.left I.right ∈ (rootedBy I (D := symmetricDigraph G) (subset_univ _)).deltaFolio δ at hm
  rw [← hfolio] at hm
  obtain ⟨Q, hQ⟩ := linkage_of_matching P I ((symmetricDigraph G).deleteVertex_isSubdigraph v) hZ hm.1.2
  exact ⟨Q, fun hv => (hQ hv).2.2 (mem_singleton _)⟩

end Paper2.ExtLinkages
