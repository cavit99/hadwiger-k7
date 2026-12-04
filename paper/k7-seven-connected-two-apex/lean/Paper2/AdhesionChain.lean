module

public import Paper2.AdhesionWord
public import Paper2.BranchTree
public import Paper2.TreeVolume
public import Paper2.ReduceLean

@[expose] public section

namespace Paper2

open SimpleGraph GraphMinor

private theorem split_at_first {xs : List ℕ} {k : ℕ} (h : k ∈ xs) :
    ∃ a b, xs = a ++ k :: b ∧ k ∉ a := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : k = x
    · exact ⟨[], xs, by simp [hx], by simp⟩
    · obtain ⟨a, b, he, hne⟩ := ih (List.mem_cons.1 h |>.resolve_left hx)
      exact ⟨x :: a, b, by simp [he], by simp [hx, hne]⟩

private theorem split_at_last {xs : List ℕ} {k : ℕ} (h : k ∈ xs) :
    ∃ a b, xs = a ++ [k] ++ b ∧ k ∉ b := by
  obtain ⟨b, a, eq, hn⟩ := split_at_first (List.mem_reverse.2 h)
  refine ⟨a.reverse, b.reverse, ?_, by simpa using hn⟩
  simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse eq

private theorem trim_repeated_minimum {m : ℕ} {xs : List ℕ}
    (hm : 2 ≤ m) (h : HasRepeatedMinimum m xs) :
    ∃ k a mid b, xs = a ++ ([k] ++ mid ++ [k]) ++ b ∧
      m ≤ ([k] ++ mid ++ [k]).count k ∧ ∀ x ∈ ([k] ++ mid ++ [k]), k ≤ x := by
  obtain ⟨k, a, block, b, hxs, hcount, hmin⟩ := h
  obtain ⟨l, tail, hleft, hl⟩ := split_at_first (List.count_pos_iff.1 (by omega : 0 < block.count k))
  have hct : 0 < tail.count k := by
    rw [hleft, List.count_append, List.count_cons_self, List.count_eq_zero.2 hl] at hcount
    omega
  obtain ⟨mid, r, hright, hr⟩ := split_at_last (List.count_pos_iff.1 hct)
  have hb : block = l ++ ([k] ++ mid ++ [k]) ++ r := by
    simp only [hleft, hright, List.singleton_append, List.append_assoc]
    rfl
  refine ⟨k, a ++ l, mid, r ++ b, ?_, ?_, ?_⟩
  · simp [hxs, hb, List.append_assoc]
  · rwa [hb, List.count_append, List.count_append, List.count_eq_zero.2 hl,
      List.count_eq_zero.2 hr, zero_add, add_zero] at hcount
  · intro x hx
    apply hmin x
    rw [hb]
    exact List.mem_append_left _ (List.mem_append_right _ hx)

private theorem start_of_darts {ι : Type} {T : SimpleGraph ι} {a b : ι} (p : T.Walk a b)
    {l : T.Dart} {ds : List T.Dart} (h : p.darts = l :: ds) : l.fst = a := by
  cases p with
  | nil => simp at h
  | cons e p =>
    have he := (List.cons.inj h).1
    rw [← he]

private theorem end_of_darts {ι : Type} {T : SimpleGraph ι} {a b : ι} (p : T.Walk a b)
    {r : T.Dart} {ds : List T.Dart} (h : p.darts = ds ++ [r]) : r.snd = b := by
  have hp : p.reverse.darts = r.symm :: ds.reverse.map Dart.symm := by
    simp [Walk.darts_reverse, h]
  exact start_of_darts p.reverse hp

variable {V ι : Type} [Fintype ι] {G : SimpleGraph V}

noncomputable def adhesionSize (D : Thomas.TreeDecomp G Set.univ ι) (d : D.T.Dart) : ℕ :=
  (D.bag d.fst ∩ D.bag d.snd).ncard

/-- A family of disjoint paths hitting a set of the same cardinality meets
that set in exactly one vertex per path and covers the set. -/
theorem saturate_adhesion [Finite V] {X A B : Set V} {k : ℕ}
    {P : Fin k → PathFromTo G A B}
    (hP : Pairwise fun i j => Disjoint {x | x ∈ (P i).walk.support}
      {x | x ∈ (P j).walk.support})
    (hX : X.ncard = k)
    (hhit : ∀ i, ∃ x ∈ (P i).walk.support, x ∈ X) :
    (∀ i, ∃! x, x ∈ (P i).walk.support ∧ x ∈ X) ∧
      ∀ x ∈ X, ∃ i, x ∈ (P i).walk.support := by
  classical
  choose take hwalk hmem using hhit
  let f (i : Fin k) : ↥X := ⟨take i, hmem i⟩
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have he : take i = take j := congrArg Subtype.val h
    exact Set.disjoint_left.1 (hP hij) (hwalk i) (he ▸ hwalk j)
  have hsurj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hX]⟩).2
  constructor
  · intro i
    refine ⟨take i, ⟨hwalk i, hmem i⟩, ?_⟩
    intro x hx
    obtain ⟨j, hj⟩ := hsurj ⟨x, hx.2⟩
    have he : take j = x := congrArg Subtype.val hj
    have hij : i = j := by
      by_contra h
      exact Set.disjoint_left.1 (hP h) hx.1 (he ▸ hwalk j)
    exact hij ▸ he.symm
  · intro x hx
    obtain ⟨i, hi⟩ := hsurj ⟨x, hx⟩
    have he : take i = x := congrArg Subtype.val hi
    exact ⟨i, he ▸ hwalk i⟩

/-- A tree path carrying a block of equal-order adhesions and a linkage
which saturates each of the selected adhesions. -/
def HasLeanAdhesionChain (D : Thomas.TreeDecomp G Set.univ ι) (w m : ℕ) : Prop :=
    ∃ (a b : ι) (p : D.T.Walk a b) (k : ℕ) (l r : D.T.Dart) (mid : List D.T.Dart),
      p.IsPath ∧ p.darts = [l] ++ mid ++ [r] ∧
      7 ≤ k ∧ k ≤ w ∧ adhesionSize D l = k ∧ adhesionSize D r = k ∧
      m ≤ (p.darts.map (adhesionSize D)).count k ∧
      (∀ d ∈ p.darts, k ≤ adhesionSize D d) ∧
      ∃ P : Fin k → PathFromTo G (D.bag l.fst ∩ D.bag l.snd) (D.bag r.fst ∩ D.bag r.snd),
        (Pairwise fun i j => Disjoint {x | x ∈ (P i).walk.support}
          {x | x ∈ (P j).walk.support}) ∧
        ∀ d ∈ p.darts, adhesionSize D d = k →
          (∀ i, ∃! x, x ∈ (P i).walk.support ∧ x ∈ D.bag d.fst ∩ D.bag d.snd) ∧
          ∀ x ∈ D.bag d.fst ∩ D.bag d.snd, ∃ i, x ∈ (P i).walk.support

/-- Lemma 5.1 from a reduced lean decomposition. The returned tree path
starts and ends at adhesions of order `k`, contains at least `m` adhesions
of order `k`, and has a linkage between its first and last adhesions. -/
theorem lean_chain_of_reduced [Finite V] (D : Thomas.TreeDecomp G Set.univ ι)
    {w m : ℕ} (hwge : 7 ≤ w) (hm : 2 ≤ m) (hw : D.WidthLE w) (hlean : D.IsLean)
    (hred : ReducedDecomposition D) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (horder : chainOrderBound w m < order V) :
    HasLeanAdhesionChain D w m := by
  classical
  obtain ⟨a, b, p, hp, hlen⟩ := long_path_of_order G D hw
    (reduced_tree_degree D hwge hw hred hconn hfree) horder
  let f := adhesionSize D
  have hrange : ∀ x ∈ p.darts.map f, 7 ≤ x ∧ x ≤ w := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
    exact adhesion_bounds D hconn hred hw d.adj
  obtain ⟨k, A, M, B, hsplit, hn, hmin⟩ := trim_repeated_minimum hm
    (adhesion_word hwge hrange (by simp [hlen]))
  have hsplit' : p.darts.map f = A ++ (([k] ++ M ++ [k]) ++ B) := by
    simpa only [List.append_assoc] using hsplit
  obtain ⟨P, rest, hpr, _, hrest⟩ := List.map_eq_append_iff.1 hsplit'
  obtain ⟨seg, Q, hseg, hsegmap, _⟩ := List.map_eq_append_iff.1 hrest
  have hs' : seg.map f = [k] ++ (M ++ [k]) := by
    simpa only [List.append_assoc] using hsegmap
  obtain ⟨head, tail, hst, hhead, htail⟩ := List.map_eq_append_iff.1 hs'
  obtain ⟨mid, last, htl, _, hlast⟩ := List.map_eq_append_iff.1 htail
  obtain ⟨l, rfl, hl⟩ := List.map_eq_singleton_iff.1 hhead
  obtain ⟨r, rfl, hr⟩ := List.map_eq_singleton_iff.1 hlast
  let q := (p.drop P.length).take seg.length
  have hq : q.darts = seg := by
    simp only [q, Walk.darts_take, Walk.darts_drop, hpr, List.drop_left, hseg, List.take_left]
  have hq' : q.darts = [l] ++ mid ++ [r] := by rw [hq, hst, htl, List.append_assoc]
  have hqa := start_of_darts q (by simpa [List.append_assoc] using hq')
  have hqb := end_of_darts q hq'
  have hqp : q.IsPath := (hp.drop _).take _
  have hd (d) (hd : d ∈ q.darts) : k ≤ f d := by
    apply hmin (f d)
    rw [← hsegmap, ← hq]
    exact List.mem_map_of_mem hd
  have hkr : 7 ≤ k ∧ k ≤ w := by
    apply hrange k
    rw [hsplit]
    simp
  have hpaths : HasDisjointPaths G (D.bag l.fst ∩ D.bag l.snd)
      (D.bag r.fst ∩ D.bag r.snd) k := by
    have hi : ∀ ⦃u v⦄, Thomas.OnTreePathEdge D.T l.fst r.snd u v →
        k ≤ (D.bag u ∩ D.bag v).ncard := by
      intro u v huv
      have he : s(u, v) ∈ q.edges := (hqa ▸ hqb ▸ huv).2 q hqp
      obtain ⟨d, hm, he⟩ := List.mem_map.1 (show s(u, v) ∈ q.darts.map Dart.edge from he)
      have hcard := hd d hm
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcard
      · simpa [f, adhesionSize, Set.inter_comm] using hcard
    rcases hlean l.fst r.snd _ _ k Set.inter_subset_left Set.inter_subset_right hl hr with
      h | ⟨u, v, huv, hlt⟩
    · exact h
    · exact (not_lt_of_ge (hi huv) hlt).elim
  obtain ⟨P, hP⟩ := hpaths
  refine ⟨_, _, q, k, l, r, mid, hqp, hq', hkr.1, hkr.2, hl, hr, ?_, hd, P, hP, ?_⟩
  · change m ≤ (q.darts.map f).count k
    rw [hq, hsegmap]
    exact hn
  · intro d hdm hds
    apply saturate_adhesion hP hds
    have hmem : s(d.fst, d.snd) ∈ q.edges := List.mem_map_of_mem hdm
    have he := (Thomas.onTreePathEdge_iff_mem_treePath D.isTree).2
      ⟨d.adj, by rwa [← Thomas.eq_treePath D.isTree q hqp]⟩
    intro i
    exact D.lemma_1_onTreePathEdge (hqa.symm ▸ hqb.symm ▸ he)
      (P i).first_mem.1 (P i).last_mem.2 (P i).walk (fun _ _ => trivial)


/-- The exact order threshold of Lemma 5.1 forces a saturated chain in a
reduced lean decomposition of width at most `w`. -/
theorem lemma_5_1 [Finite V] {w m : ℕ} (hwge : 7 ≤ w) (hm : 2 ≤ m)
    (hw : Treewidth G ≤ w) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (horder : chainOrderBound w m < order V) :
    ∃ (ι : Type) (_ : Fintype ι) (D : Thomas.TreeDecomp G Set.univ ι),
      D.IsLean ∧ D.WidthLE w ∧ ReducedDecomposition D ∧ HasLeanAdhesionChain D w m := by
  obtain ⟨ι, inst, D, hl, hD, hr⟩ := reduced_lean_of_treewidth hw
  exact ⟨ι, inst, D, hl, hD, hr, lean_chain_of_reduced D hwge hm hD hl hr hconn hfree horder⟩

/-- A walk meeting two selected adhesions uniquely sees them in the order
in which the corresponding darts occur in the decomposition tree. The two
contacts may coincide. -/
theorem adhesion_contacts_in_order [DecidableEq V] (D : Thomas.TreeDecomp G Set.univ ι)
    {a b : ι} {p : D.T.Walk a b} (hp : p.IsPath)
    (i j : Fin p.darts.length) (hij : i < j)
    {u v x y : V} (q : G.Walk u v) (hu : u ∈ D.bag a)
    (hy : y ∈ q.support) (hybag : y ∈ D.bag p.darts[j].fst ∩ D.bag p.darts[j].snd)
    (unique : ∃! z, z ∈ q.support ∧ z ∈ D.bag p.darts[i].fst ∩ D.bag p.darts[i].snd)
    (hx : x ∈ q.support ∧ x ∈ D.bag p.darts[i].fst ∩ D.bag p.darts[i].snd) :
    x ∈ (q.takeUntil y hy).support := by
  let initial := p.take j.val
  have hfst : p.darts[j].fst = p.getVert j := by
    change (p.darts[j.val]'j.isLt).fst = _
    rw [Walk.fst_darts_getElem j.isLt, p.getVert_eq_support_getElem (by simpa using j.isLt.le)]
    simp
  have hd : p.darts[i] ∈ initial.darts := by
    rw [Walk.darts_take, List.mem_take_iff_getElem]
    exact ⟨i.val, Nat.lt_min.mpr ⟨hij, i.isLt⟩, rfl⟩
  have he : Thomas.OnTreePathEdge D.T a (p.getVert j) p.darts[i].fst p.darts[i].snd :=
    (Thomas.onTreePathEdge_iff_mem_treePath D.isTree).2
      ⟨p.darts[i].adj, by
        rw [← Thomas.eq_treePath D.isTree initial (hp.take _)]
        exact List.mem_map_of_mem hd⟩
  obtain ⟨z, hz, hzbag⟩ := D.lemma_1_onTreePathEdge he hu (hfst ▸ hybag.1)
    (q.takeUntil y hy) (fun _ _ => trivial)
  obtain ⟨other, _, honly⟩ := unique
  have hz' := honly z ⟨q.support_takeUntil_subset_support hy hz, hzbag⟩
  have hx' := honly x hx
  exact (hz'.trans hx'.symm) ▸ hz

end Paper2
