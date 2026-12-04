module

public import Paper2.ExtKNTW18Leaps.AugmentationShortcuts
import GraphMinor.GM06.Section5Splice
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section6
import GraphMinor.GM11.Forest

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {G : Graph V E}

/-- Cut the walk after a prescribed number of edges. The suffix
starts at the corresponding position in the old vertex order. -/
theorem split_at_support_index {u v : V} (W : GraphWalk G u v)
    (k : Fin W.support.length) :
    ∃ (L : GraphWalk G u W.support[k]) (R : GraphWalk G W.support[k] v),
      W = L.append R ∧ L.support = W.support.take (k.val + 1) ∧
        R.support = W.support.drop k.val := by
  induction W with
  | @nil u h =>
    obtain ⟨j, hj⟩ := k
    have hj' : j < 1 := hj
    obtain rfl := Nat.lt_one_iff.mp hj'
    exact ⟨.nil h, .nil h, rfl, rfl, rfl⟩
  | @cons u w v e he T ih =>
    obtain ⟨j, hj⟩ := k
    cases j with
    | zero => exact ⟨.nil he.left_mem, .cons he T, rfl, rfl, rfl⟩
    | succ j =>
      have hj' : j < T.support.length := by simpa using hj
      obtain ⟨L, R, hLR, htake, hdrop⟩ := ih ⟨j, hj'⟩
      exact ⟨.cons he L, R, congrArg (GraphWalk.cons he) hLR,
        congrArg (List.cons u) htake, hdrop⟩

private theorem mem_drop_order {m : ℕ} {f : Fin m → V} {j : ℕ} {x : V} :
    x ∈ (List.ofFn f).drop j ↔ ∃ k, j ≤ k.val ∧ f k = x := by
  rw [List.mem_drop_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨⟨j + r, by omega⟩, Nat.le_add_right _ _, he⟩
  · rintro ⟨⟨r, hr⟩, h, he⟩
    refine ⟨r - j, by change j ≤ r at h; omega, ?_⟩
    have hi : j + (r - j) = r := by change j ≤ r at h; omega
    exact (congrArg f (Fin.ext hi)).trans he

private theorem mem_take_order {m : ℕ} {f : Fin m → V} {j : ℕ} {x : V} :
    x ∈ (List.ofFn f).take j ↔ ∃ k, k.val < j ∧ f k = x := by
  rw [List.mem_take_iff_getElem]
  simp only [List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨r, hr, he⟩
    refine ⟨⟨r, by omega⟩, ?_, he⟩
    change r < j
    omega
  · rintro ⟨⟨r, hr⟩, hj, he⟩
    exact ⟨r, by change r < j at hj; omega, he⟩

private theorem support_append_dropLast {a b c : V} (L : GraphWalk G a b) (R : GraphWalk G b c) :
    (L.append R).support = L.support.dropLast ++ R.support := by
  have he := List.dropLast_concat_getLast L.support_ne_nil
  rw [OrderedLinkage.last_support L] at he
  calc
    (L.append R).support = L.support ++ R.support.tail := L.support_append R
    _ = L.support.dropLast ++ ([b] ++ R.support.tail) := by rw [← List.append_assoc, he]
    _ = L.support.dropLast ++ R.support := congrArg _ R.support_eq_cons.symm

private def relabelStart {a a' b : V} (h : a = a') (W : GraphWalk G a b) : GraphWalk G a' b :=
  h ▸ W

private theorem support_relabelStart {a a' b : V} (h : a = a') (W : GraphWalk G a b) :
    (relabelStart h W).support = W.support := by cases h; rfl

/-- Cutting a simple path at two ordered positions retains exactly the
vertices indexed by the prefix, the middle interval and the suffix. -/
theorem path_sections_of_indexed_walk {P : Graph V E} {u v : V} {m : ℕ} {r : Fin m → V}
    (W : GraphWalk P u v) (hW : W.support = List.ofFn r) (hs : W.IsSimple)
    {a c : Fin m} (hac : a ≤ c) :
    ∃ X Y Z : Graph V E,
      IsGraphPathWithEnds P X u (r a) ∧
      IsGraphPathWithEnds P Y (r a) (r c) ∧
      IsGraphPathWithEnds P Z (r c) v ∧
      V(X) = {w | ∃ t ≤ a, r t = w} ∧
      V(Y) = {w | ∃ t, a ≤ t ∧ t ≤ c ∧ r t = w} ∧
      V(Z) = {w | ∃ t, c ≤ t ∧ r t = w} := by
  have hci : c.val < W.support.length := by simp [hW]
  have hc : W.support[c.val] = r c := by simp only [hW,List.getElem_ofFn]
  obtain ⟨U,Z,hUZ,hU,hZ⟩ : ∃ (U : GraphWalk P u (r c)) (Z : GraphWalk P (r c) v),
      W = U.append Z ∧ U.support = W.support.take (c.val + 1) ∧ Z.support = W.support.drop c.val := by
    rw [← hc]
    exact split_at_support_index W ⟨c.val,hci⟩
  have hai : a.val < U.support.length := by
    rw [hU,hW,List.length_take,List.length_ofFn]
    exact lt_min (Nat.lt_succ_of_le hac) a.isLt
  have ha : U.support[a.val] = r a := by simp only [hU,hW,List.getElem_take,List.getElem_ofFn]
  obtain ⟨X,Y,hXY,hX,hY⟩ : ∃ (X : GraphWalk P u (r a)) (Y : GraphWalk P (r a) (r c)),
      U = X.append Y ∧ X.support = U.support.take (a.val + 1) ∧ Y.support = U.support.drop a.val := by
    rw [← ha]
    exact split_at_support_index U ⟨a.val,hai⟩
  have hsUZ := isSimple_of_append (hUZ ▸ hs)
  have hsXY := isSimple_of_append (hXY ▸ hsUZ.1)
  refine ⟨walkSubgraph X,walkSubgraph Y,walkSubgraph Z,isGraphPathWithEnds_walkSubgraph hsXY.1,
    isGraphPathWithEnds_walkSubgraph hsXY.2,isGraphPathWithEnds_walkSubgraph hsUZ.2,?_,?_,?_⟩
  · ext w
    rw [vertexSet_walkSubgraph,mem_ofPred_eq,hX,hU,hW,List.take_take,min_eq_left (Nat.succ_le_succ hac),
      mem_take_order]
    exact ⟨fun ⟨t,ht,he⟩ => ⟨t,Nat.le_of_lt_succ ht,he⟩,
      fun ⟨t,ht,he⟩ => ⟨t,Nat.lt_succ_of_le ht,he⟩⟩
  · ext w
    rw [vertexSet_walkSubgraph,mem_ofPred_eq,hY,hU,hW,List.mem_drop_iff_getElem]
    simp only [List.length_take,List.length_ofFn,List.getElem_take,List.getElem_ofFn]
    constructor
    · rintro ⟨q,hq,he⟩
      refine ⟨⟨a.val+q,by omega⟩,?_,?_,he⟩
      · change a.val ≤ a.val+q
        omega
      · change a.val+q ≤ c.val
        omega
    · rintro ⟨t,hat,htc,he⟩
      have h₁ : a.val ≤ t.val := hat
      have h₂ : t.val ≤ c.val := htc
      refine ⟨t.val-a.val,by have := t.isLt; omega,?_⟩
      exact (congrArg r (Fin.ext (by change a.val + (t.val - a.val) = t.val; omega))).trans he
  · ext w
    rw [vertexSet_walkSubgraph,mem_ofPred_eq,hZ,hW,mem_drop_order]
    rfl

namespace OrderedLinkage

variable {A B : Set V} {n : ℕ} {R : OrderedLinkage G A B n}

/-- The vertex sets of the sections through a given spoke position
are exactly the corresponding prefix and suffix of its indexing. -/
theorem split_spoke_at {P : Graph V E} {i : Fin n}
    (W : GraphWalk P (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : W.support = List.ofFn (R.vertex i)) (hs : W.IsSimple) (q : Fin (R.length i + 1)) :
    ∃ X Y,
      IsGraphPathWithEnds P X (R.vertex i 0) (R.vertex i q) ∧
      IsGraphPathWithEnds P Y (R.vertex i q) (R.vertex i (Fin.last (R.length i))) ∧
      V(X) = {v | ∃ p ≤ q, R.vertex i p = v} ∧
      V(Y) = {v | ∃ p, q ≤ p ∧ R.vertex i p = v} := by
  have hq : q.val < W.support.length := by simpa [hW] using q.isLt
  have hget : W.support[q.val] = R.vertex i q := by simp only [hW, List.getElem_ofFn]
  obtain ⟨U, T, hUT, hU, hT⟩ : ∃ (U : GraphWalk P (R.vertex i 0) (R.vertex i q))
      (T : GraphWalk P (R.vertex i q) (R.vertex i (Fin.last (R.length i)))),
      W = U.append T ∧ U.support = W.support.take (q.val + 1) ∧ T.support = W.support.drop q.val := by
    rw [← hget]
    exact split_at_support_index W ⟨q.val, hq⟩
  have h := isSimple_of_append (hUT ▸ hs)
  refine ⟨walkSubgraph U, walkSubgraph T, isGraphPathWithEnds_walkSubgraph h.1,
    isGraphPathWithEnds_walkSubgraph h.2, ?_, ?_⟩
  · ext z
    rw [vertexSet_walkSubgraph, mem_ofPred_eq, hU, hW, mem_take_order]
    exact ⟨fun ⟨p, hp, he⟩ => ⟨p, Nat.le_of_lt_succ hp, he⟩,
      fun ⟨p, hp, he⟩ => ⟨p, Nat.lt_succ_of_le hp, he⟩⟩
  · ext z
    rw [vertexSet_walkSubgraph, mem_ofPred_eq, hT, hW, mem_drop_order]
    rfl

/-- The ordered prefix walk lies in any subpath with the prescribed
prefix ends. Its support retains the corresponding initial indices. -/
theorem walk_on_prefix {P X : Graph V E} {i : Fin n} (p : Fin (R.length i + 1))
    (W : GraphWalk P (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : W.support = List.ofFn (R.vertex i)) (hs : W.IsSimple)
    (hP : IsGraphPathWithEnds G P (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hX : IsGraphPathWithEnds P X (R.vertex i 0) (R.vertex i p)) :
    ∃ U : GraphWalk X (R.vertex i 0) (R.vertex i p),
      U.IsSimple ∧ U.support = (List.ofFn (R.vertex i)).take (p.val + 1) := by
  have hp : p.val < W.support.length := by simpa [hW] using p.isLt
  have hget : W.support[p.val] = R.vertex i p := by simp only [hW, List.getElem_ofFn]
  obtain ⟨U, T, hUT, hU, _⟩ : ∃ (U : GraphWalk P (R.vertex i 0) (R.vertex i p))
      (T : GraphWalk P (R.vertex i p) (R.vertex i (Fin.last (R.length i)))),
      W = U.append T ∧ U.support = W.support.take (p.val + 1) ∧ T.support = W.support.drop p.val := by
    rw [← hget]
    exact split_at_support_index W ⟨p.val, hp⟩
  have hsU := (isSimple_of_append (hUT ▸ hs)).1
  have hpath := isGraphPathWithEnds_walkSubgraph hsU
  have heq := eq_of_isGraphPathWithEnds_le hP (hX.mono hP.le) hX.le (hpath.mono hP.le) hpath.le
  rw [heq]
  obtain ⟨U', hU', _⟩ := exists_walk_walkSubgraph U
  refine ⟨U', ?_, hU'.trans (hU.trans (congrArg (fun l => l.take (p.val + 1)) hW))⟩
  change U'.support.Nodup
  rw [hU']
  exact hsU

theorem walk_on_prefix_at_ends {P X : Graph V E} {i : Fin n} {u v z : V}
    (p : Fin (R.length i + 1)) (hu : u = R.vertex i 0)
    (hv : v = R.vertex i (Fin.last (R.length i))) (hz : z = R.vertex i p)
    (W : GraphWalk P u v) (hW : W.support = List.ofFn (R.vertex i)) (hs : W.IsSimple)
    (hP : IsGraphPathWithEnds G P u v) (hX : IsGraphPathWithEnds P X u z) :
    ∃ U : GraphWalk X u z, U.IsSimple ∧ U.support = (List.ofFn (R.vertex i)).take (p.val + 1) := by
  subst u v z
  exact walk_on_prefix p W hW hs hP hX

/-- Replace the initial segment of one spoke by a bridge from an unused
source. The new traversal order retains the entire old suffix, including
the bridge's arrival vertex. -/
theorem reroute_from_unused_source
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    {a : V} (ha : a ∈ A) (haB : a ∉ B) (hfree : ∀ i j, R.vertex i j ≠ a)
    {k : Fin n} {q : Fin (R.length k + 1)} (hq : 0 < q)
    {Q : Graph V E} (hQ : IsGraphPathWithEnds G Q a (R.vertex k q))
    (hclean : ∀ v ∈ V(Q), v ≠ a → v ≠ R.vertex k q → v ∉ R.frame) :
    ∃ (R' : OrderedLinkage G A B n) (lead : List V),
      R'.vertex k 0 = a ∧ R'.vertex k (Fin.last (R'.length k)) = R.vertex k (Fin.last (R.length k)) ∧
      (∀ z ∈ lead, z ∈ V(Q)) ∧
      List.ofFn (R'.vertex k) = lead ++ (List.ofFn (R.vertex k)).drop q.val ∧
      (∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i)) ∧
      (∀ i, ∃ T : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (R'.vertex i)) := by
  classical
  let b := R.vertex k q
  let last (i : Fin n) := R.vertex i (Fin.last (R.length i))
  have mem_frame {i : Fin n} {j : Fin (R.length i + 1)} : R.vertex i j ∈ R.frame :=
    Or.inr (mem_iUnion.mpr ⟨i, mem_range_self j⟩)
  have hs (i : Fin n) : (W i).IsSimple := by
    change (W i).support.Nodup
    rw [hW]
    exact List.nodup_ofFn.mpr fun p q h => by
      have he : (⟨i, p⟩ : (i : Fin n) × Fin (R.length i + 1)) = ⟨i, q⟩ := hinj h
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hq' : q.val < (W k).support.length := by simpa [hW] using q.isLt
  have hget : (W k).support[q.val] = b := by simp only [hW, List.getElem_ofFn, b]
  obtain ⟨Z, hZsimple, hZ⟩ :
      ∃ Z : GraphWalk G b (last k), Z.IsSimple ∧
        Z.support = (List.ofFn (R.vertex k)).drop q.val := by
    rw [← hget]
    obtain ⟨L, Z, he, _, hd⟩ := split_at_support_index (W k) ⟨q.val, hq'⟩
    exact ⟨Z, (isSimple_of_append (he ▸ hs k)).2, hd.trans (congrArg (List.drop q.val) (hW k))⟩
  obtain ⟨hQle, L, hLs, hLV, _⟩ := hQ
  obtain ⟨J, hJ, _⟩ := L.exists_transfer (fun _ _ _ _ hl => hl.mono hQle)
    (fun v hv => hQle.vertexSet_mono (hLV.symm ▸ hv))
  have hJs : J.IsSimple := by
    change J.support.Nodup
    rw [hJ]
    exact hLs
  have hQJ : ∀ v ∈ J.support, v ∈ V(Q) := fun v hv => hLV.symm ▸ hJ ▸ hv
  have hmemQ {v : V} (hv : v ∈ J.support) (hm : v ∈ R.frame) : v = a ∨ v = b := by
    by_contra! hn
    exact hclean _ (hQJ _ hv) hn.1 hn.2 hm
  have hbA : b ∉ A := fun hu => hq.ne' ((R.mem_source k q).mp hu)
  have hsame {i j : Fin n} {p : Fin (R.length i + 1)} {r : Fin (R.length j + 1)}
      (he : R.vertex i p = R.vertex j r) : i = j :=
    congrArg Sigma.fst (hinj (a₁ := ⟨i, p⟩) (a₂ := ⟨j, r⟩) he)
  have hjoin : (J.append Z).IsSimple :=
    GraphMinor.GM06.isSimple_append_at_only_common_vertex J Z hJs hZsimple fun v hv hz => by
      obtain ⟨p, _, hp⟩ := mem_drop_order.mp (hZ ▸ hz)
      exact (hmemQ hv (hp ▸ mem_frame)).resolve_left (hp ▸ hfree k p)
  let start (i : Fin n) := if i = k then a else R.vertex i 0
  let F : GraphWalk G (start k) (last k) :=
    relabelStart (show a = start k by simp [start]) (J.append Z)
  let T (i : Fin n) : GraphWalk G (start i) (last i) :=
    if he : i = k then Eq.rec (motive := fun j _ => GraphWalk G (start j) (last j)) F he.symm
    else relabelStart (show R.vertex i 0 = start i by simp [start, he]) (W i)
  have hTk : (T k).support = (J.append Z).support := by simp [T, F, support_relabelStart]
  have hTi {i : Fin n} (he : i ≠ k) : (T i).support = (W i).support := by
    simp [T, he, support_relabelStart]
  have hTs (i : Fin n) : (T i).IsSimple := by
    change (T i).support.Nodup
    by_cases he : i = k
    · subst i
      exact hTk.symm ▸ hjoin
    · exact (hTi he).symm ▸ hs i
  have hAoff {i : Fin n} {z : V} (hz : z ∈ (W i).support) (hzA : z ∈ A) :
      z = R.vertex i 0 := by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp (hW i ▸ hz)
    exact congrArg (R.vertex i) ((R.mem_source i p).mp hzA)
  have hBoff {i : Fin n} {z : V} (hz : z ∈ (W i).support) (hzB : z ∈ B) :
      z = last i := by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp (hW i ▸ hz)
    exact congrArg (R.vertex i) ((R.mem_target i p).mp hzB)
  have hTA {i : Fin n} {z : V} (hz : z ∈ (T i).support) (hzA : z ∈ A) : z = start i := by
    by_cases he : i = k
    · subst i
      change z = if k = k then a else R.vertex k 0
      rw [ite_eq_left rfl]
      rcases (GraphWalk.mem_support_append J Z).mp (hTk ▸ hz) with hzJ | hzZ
      · exact (hmemQ hzJ (Or.inl (Or.inl hzA))).resolve_right (fun h => hbA (h ▸ hzA))
      · obtain ⟨p, hp, rfl⟩ := mem_drop_order.mp (hZ ▸ hzZ)
        have hzero := (R.mem_source k p).mp hzA
        exact (not_le_of_gt hq (hzero ▸ hp)).elim
    · simpa [start, he] using hAoff (hTi he ▸ hz) hzA
  have hTB {i : Fin n} {z : V} (hz : z ∈ (T i).support) (hzB : z ∈ B) : z = last i := by
    by_cases he : i = k
    · subst i
      rcases (GraphWalk.mem_support_append J Z).mp (hTk ▸ hz) with hzJ | hzZ
      · have hzb := (hmemQ hzJ (Or.inl (Or.inr hzB))).resolve_left (fun h => haB (h ▸ hzB))
        have hbB : R.vertex k q ∈ B := show b ∈ B from hzb ▸ hzB
        exact hzb.trans (congrArg (R.vertex k) ((R.mem_target k q).mp hbB))
      · obtain ⟨p, _, rfl⟩ := mem_drop_order.mp (hZ ▸ hzZ)
        exact congrArg (R.vertex k) ((R.mem_target k p).mp hzB)
    · exact hBoff (hTi he ▸ hz) hzB
  have start_mem (i : Fin n) : start i ∈ A := by
    by_cases he : i = k
    · simpa [start, he] using ha
    · simpa [start, he] using (R.mem_source i 0).mpr rfl
  let P (i : Fin n) := walkSubgraph (T i)
  have hP (i : Fin n) : IsFromToPathWithEnds G (P i) A B (start i) (last i) := by
    refine ⟨isGraphPathWithEnds_walkSubgraph (hTs i), ?_, ?_⟩
    · rw [vertexSet_walkSubgraph]
      exact subset_antisymm (fun _ hz => hTA hz.1 hz.2)
        (singleton_subset_iff.mpr ⟨(T i).start_mem_support, start_mem i⟩)
    · rw [vertexSet_walkSubgraph]
      exact subset_antisymm (fun _ hz => hTB hz.1 hz.2)
        (singleton_subset_iff.mpr ⟨(T i).end_mem_support, (R.mem_target _ _).mpr rfl⟩)
  have hdis (i j : Fin n) (hij : i ≠ j) (hj : j ≠ k) :
      Disjoint V(P i) V(P j) := by
    rw [vertexSet_walkSubgraph, vertexSet_walkSubgraph, Set.disjoint_left]
    intro v hv hw
    obtain ⟨r, hr⟩ := List.mem_ofFn.mp (hW j ▸ hTi hj ▸ hw)
    have hvFrame : v ∈ R.frame := hr ▸ mem_frame
    by_cases hi : i = k
    · subst i
      rcases (GraphWalk.mem_support_append J Z).mp (hTk ▸ hv) with hvJ | hvZ
      · rcases hmemQ hvJ hvFrame with h | h
        · exact hfree j r (hr.trans h)
        · exact hij (hsame (h.symm.trans hr.symm))
      · obtain ⟨p, _, hp⟩ := mem_drop_order.mp (hZ ▸ hvZ)
        exact hij (hsame (hp.trans hr.symm))
    · obtain ⟨p, hp⟩ := List.mem_ofFn.mp (hW i ▸ hTi hi ▸ hv)
      exact hij (hsame (hp.trans hr.symm))
  have hpair : Pairwise fun i j => Disjoint V(P i) V(P j) := by
    intro i j hij
    by_cases hj : j = k
    · subst j
      exact (hdis k i hij.symm hij).symm
    · exact hdis i j hij hj
  obtain ⟨R', hrange, hR', _⟩ :=
    of_disjoint_walks T hP hTs (fun i => vertexSet_walkSubgraph (T i)) hpair
  have hfirst (i : Fin n) : R'.vertex i 0 = start i := by
    have hz : R'.vertex i 0 ∈ V(P i) := hrange i ▸ mem_range_self _
    rw [vertexSet_walkSubgraph] at hz
    exact hTA hz ((R'.mem_source i _).mpr rfl)
  have hlast (i : Fin n) : R'.vertex i (Fin.last (R'.length i)) = last i := by
    have hz : R'.vertex i (Fin.last (R'.length i)) ∈ V(P i) := hrange i ▸ mem_range_self _
    rw [vertexSet_walkSubgraph] at hz
    exact hTB hz ((R'.mem_target i _).mpr rfl)
  refine ⟨R', J.support.dropLast, by simpa [start] using hfirst k, hlast k,
    fun v hv => hQJ v (List.mem_of_mem_dropLast hv), ?_,
    fun i he => (hR' i).trans ((hTi he).trans (hW i)), ?_⟩
  · rw [hR', hTk, support_append_dropLast, hZ]
  · intro i
    rw [hfirst, hlast]
    exact ⟨T i, hTs i, (hR' i).symm⟩

/-- When the first backward step returns to a source end, slide that
spoke's source along the first bridge. In a shortest chain all subsequent
backward steps using the changed spoke are on the retained suffix, and the
rest of the chain augments the new linkage from the vacated source. -/
theorem shorten_first_backward_to_source
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    {a y c : V} (ha : a ∈ A) (haB : a ∉ B) (hy : y ∈ B)
    (hfa : ∀ i j, R.vertex i j ≠ a) (hfy : ∀ i j, R.vertex i j ≠ y)
    {k : Fin n} {q : Fin (R.length k + 1)} (hq : 0 < q) {tail : List (V × V)}
    (hchain : R.BridgeChain a y ((a, R.vertex k q) :: (R.vertex k 0, c) :: tail))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, R.vertex k q) :: (R.vertex k 0, c) :: tail =
      l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ R.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ R.Back u.2 v.1)) :
    ∃ R' : OrderedLinkage G A B n,
      R'.BridgeChain (R.vertex k 0) y ((R.vertex k 0, c) :: tail) ∧
      R'.vertex k 0 = a ∧ R'.vertex k (Fin.last (R'.length k)) = R.vertex k (Fin.last (R.length k)) ∧
      (∀ i j, R'.vertex i j ≠ R.vertex k 0) ∧ (∀ i j, R'.vertex i j ≠ y) ∧
      (∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i)) ∧
      (∀ i, ∃ T : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (R'.vertex i)) := by
  let b := R.vertex k q
  let l := (R.vertex k 0, c) :: tail
  have hl : R.BridgeChain a y ((a, b) :: l) := hchain
  obtain ⟨Q, hQ, hQc⟩ := hl.paths (a, b) List.mem_cons_self
  obtain ⟨R', lead, leftEnd, rightEnd, hlead, hnew, hother, hwalk⟩ :=
    reroute_from_unused_source W hW hinj ha haB hfa hq hQ hQc
  have old_frame {i : Fin n} {p : Fin (R.length i + 1)} : R.vertex i p ∈ R.frame :=
    Or.inr (mem_iUnion.mpr ⟨i, mem_range_self p⟩)
  have hsource : R.vertex k 0 ∈ R.frame := old_frame
  have htarget : y ∈ R.frame := Or.inl (Or.inr hy)
  have used_exact {z : V} {i : Fin n} {p : Fin (R'.length i + 1)}
      (hz : R'.vertex i p = z) : z ∈ lead ∨ ∃ j, (i = k → q.val ≤ j.val) ∧ R.vertex i j = z := by
    by_cases he : i = k
    · subst i
      have h := List.mem_ofFn.mpr ⟨p, hz⟩
      rw [hnew, List.mem_append] at h
      exact h.imp_right fun hs => by
        obtain ⟨j, hj, he⟩ := mem_drop_order.mp hs
        exact ⟨j, fun _ => hj, he⟩
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hother i he ▸ List.mem_ofFn.mpr ⟨p, hz⟩)
      exact Or.inr ⟨j, fun h => (he h).elim, hj⟩
  have hFrame : R'.frame ⊆ R.frame ∪ V(Q) := by
    rintro z (hab | h)
    · exact Or.inl (Or.inl hab)
    obtain ⟨i, p, hp⟩ := mem_iUnion.mp h
    rcases used_exact hp with hz | ⟨j, _, rfl⟩
    · exact Or.inr (hlead _ hz)
    · exact Or.inl old_frame
  have hya : y ≠ a := fun h => haB (h ▸ hy)
  have hzero_ne : R.vertex k 0 ≠ b := by
    intro he
    have eq : (⟨k, (0 : Fin (R.length k + 1))⟩ : (i : Fin n) × Fin (R.length i + 1)) =
        ⟨k, q⟩ := hinj he
    exact hq.ne (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
  have hR'free_source (i j) : R'.vertex i j ≠ R.vertex k 0 := by
    intro he
    rcases used_exact he with h | ⟨p, hp, he'⟩
    · exact hQc _ (hlead _ h) (hfa _ _) hzero_ne hsource
    · have eq : (⟨i, p⟩ : (i : Fin n) × Fin (R.length i + 1)) = ⟨k, 0⟩ := hinj he'
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp eq
      exact (not_le_of_gt hq) (hp rfl)
  have hR'free_target (i j) : R'.vertex i j ≠ y := by
    intro he
    rcases used_exact he with h | ⟨p, _, hp⟩
    · exact hQc _ (hlead _ h) hya (hfy k q).symm htarget
    · exact hfy i p hp
  have hn : R'.BridgeChain (R.vertex k 0) y l := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · cases tail with
      | nil => exact hl.last
      | cons d rest => exact hl.last
    · intro z hz
      obtain ⟨l₁, l₂, he⟩ := List.append_of_mem hz
      have hfull : (a, b) :: l = [] ++ ((a, b) :: l₁) ++ (z :: l₂) := by simp [he]
      have hno := (hskip [] l₁ l₂ (a, b) z hfull).1
      obtain ⟨P, hP, hPc⟩ := hl.paths z (List.mem_cons_of_mem _ hz)
      have hdis := disjoint_off_frame_of_no_shortcut (hfull ▸ hl) hno hQ hP hQc hPc
      refine ⟨P, hP, fun v hv hv₁ hv₂ hv' => ?_⟩
      have hvn := hPc v hv hv₁ hv₂
      exact Set.disjoint_left.mp hdis ⟨(hFrame hv').resolve_left hvn, hvn⟩ ⟨hv, hvn⟩
    · apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
      intro u v l₁ l₂ he
      have hb := List.isChain_iff_forall_rel_of_append_cons_cons.mp hl.backwards.tail he
      have hfull : (a, b) :: l = [] ++ ((a, b) :: (l₁ ++ [u])) ++ (v :: l₂) := by
        simp [he, List.append_assoc]
      have hno := (hskip [] (l₁ ++ [u]) l₂ (a, b) v hfull).2 (by simp)
      obtain ⟨i, p, r, hpr, hr, hp⟩ := hb
      by_cases hik : i = k
      · subst i
        have hqp : q ≤ p := by
          by_contra! hn
          exact hno ⟨k, p, q, hn, rfl, hp⟩
        have hlen : R'.length k + 1 = lead.length + (R.length k + 1 - q.val) := by
          simpa using congrArg List.length hnew
        have move (t : Fin (R.length k + 1)) (ht : q ≤ t) :
            ∃ t' : Fin (R'.length k + 1), t'.val = lead.length + (t.val - q.val) ∧
              R'.vertex k t' = R.vertex k t := by
          let t' : Fin (R'.length k + 1) := ⟨lead.length + (t.val - q.val), by
            have ht' := t.isLt
            omega⟩
          have hg := List.getElem_of_eq hnew (i := t'.val) (by simpa using t'.isLt)
          rw [List.getElem_ofFn, List.getElem_append_right (by simp [t']),
            List.getElem_drop, List.getElem_ofFn] at hg
          refine ⟨t', rfl, hg.trans ?_⟩
          apply congrArg (R.vertex k)
          apply Fin.ext
          change q.val + (lead.length + (t.val - q.val) - lead.length) = t.val
          omega
        obtain ⟨p', hp', hpe⟩ := move p hqp
        obtain ⟨r', hr', hre⟩ := move r (hqp.trans hpr.le)
        exact ⟨k, p', r', by change p'.val < r'.val; omega,
          hr.trans hre.symm, hp.trans hpe.symm⟩
      · have hlen : R.length i + 1 = R'.length i + 1 := by
          simpa using congrArg List.length (hother i hik).symm
        have move (t : Fin (R.length i + 1)) :
            R'.vertex i (Fin.cast hlen t) = R.vertex i t := by
          have hg := List.getElem_of_eq (hother i hik) (i := t.val) (by
            rw [List.length_ofFn, ← hlen]; exact t.isLt)
          change R'.vertex i ⟨t.val, (Fin.cast hlen t).isLt⟩ = R.vertex i ⟨t.val, t.isLt⟩
          simpa only [List.getElem_ofFn] using hg
        exact ⟨i, Fin.cast hlen p, Fin.cast hlen r, hpr,
          hr.trans (move r).symm, hp.trans (move p).symm⟩
  exact ⟨R', hn, leftEnd, rightEnd, hR'free_source, hR'free_target, hother, hwalk⟩

/-- Replace a segment of one spoke by a bridge between its two ends.
The indexing records the retained prefix and suffix, and the interior of
the old segment leaves the frame. -/
theorem reroute_between
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    {k : Fin n} {p q : Fin (R.length k + 1)} (hpq : p < q)
    {Q : Graph V E} (hQ : IsGraphPathWithEnds G Q (R.vertex k p) (R.vertex k q))
    (hclean : ∀ v ∈ V(Q), v ≠ R.vertex k p → v ≠ R.vertex k q → v ∉ R.frame) :
    ∃ (R' : OrderedLinkage G A B n) (mid : List V),
      List.ofFn (R'.vertex k) =
        (List.ofFn (R.vertex k)).take p.val ++ mid ++ (List.ofFn (R.vertex k)).drop q.val ∧
      (∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i)) ∧
      (∀ v ∈ mid, v ∈ V(Q)) ∧
      R'.frame ⊆ R.frame ∪ V(Q) ∧
      (∀ r, p < r → r < q → R.vertex k r ∉ R'.frame) ∧
      (∀ i, R'.vertex i 0 = R.vertex i 0 ∧
        R'.vertex i (Fin.last (R'.length i)) = R.vertex i (Fin.last (R.length i))) ∧
      (∀ i, ∃ T : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (R'.vertex i)) ∧
      Function.Injective (fun r : (i : Fin n) × Fin (R'.length i + 1) => R'.vertex r.1 r.2) ∧
      (List.ofFn (R.vertex k)).take (p.val + 1) <+: List.ofFn (R'.vertex k) := by
  classical
  let start (i : Fin n) := R.vertex i 0
  let finish (i : Fin n) := R.vertex i (Fin.last (R.length i))
  have frame_mem {i : Fin n} {j : Fin (R.length i + 1)} : R.vertex i j ∈ R.frame :=
    Or.inr (mem_iUnion.mpr ⟨i, mem_range_self j⟩)
  have same_spoke {i j : Fin n} {s : Fin (R.length i + 1)} {t : Fin (R.length j + 1)}
      (h : R.vertex i s = R.vertex j t) : i = j :=
    congrArg Sigma.fst (hinj (a₁ := ⟨i, s⟩) (a₂ := ⟨j, t⟩) h)
  have pos_inj (i : Fin n) : Function.Injective (R.vertex i) := fun s t h =>
    eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨i, s⟩) (a₂ := ⟨i, t⟩) h)).2
  have simple (i : Fin n) : (W i).IsSimple := by
    change (W i).support.Nodup
    rw [hW]
    exact List.nodup_ofFn.mpr (pos_inj i)
  have split (j : Fin (R.length k + 1)) :
      ∃ (I : GraphWalk G (start k) (R.vertex k j)) (J : GraphWalk G (R.vertex k j) (finish k)),
        I.IsSimple ∧ J.IsSimple ∧ I.support = (List.ofFn (R.vertex k)).take (j.val + 1) ∧
        J.support = (List.ofFn (R.vertex k)).drop j.val := by
    have hj : j.val < (W k).support.length := by simpa [hW] using j.isLt
    have he : (W k).support[j.val] = R.vertex k j := by simp only [hW, List.getElem_ofFn]
    rw [← he]
    obtain ⟨I, J, hIJ, hI, hJ⟩ := split_at_support_index (W k) ⟨j.val, hj⟩
    have hs := isSimple_of_append (hIJ ▸ simple k)
    exact ⟨I, J, hs.1, hs.2, hI.trans (congrArg (List.take _) (hW k)),
      hJ.trans (congrArg (List.drop _) (hW k))⟩
  obtain ⟨I, _, hIs, _, hI, _⟩ := split p
  obtain ⟨_, T, _, hTs, _, hT⟩ := split q
  obtain ⟨hQle, K, hKs, hKV, _⟩ := hQ
  obtain ⟨J, hJ, _⟩ := K.exists_transfer (fun _ _ _ _ hl => hl.mono hQle)
    (fun v hv => hQle.vertexSet_mono (hKV.symm ▸ hv))
  have hJs : J.IsSimple := by change J.support.Nodup; rw [hJ]; exact hKs
  have hJQ {z : V} (hz : z ∈ J.support) : z ∈ V(Q) := hKV.symm ▸ hJ ▸ hz
  have on_I {z : V} (hz : z ∈ I.support) : ∃ r, r ≤ p ∧ R.vertex k r = z := by
    obtain ⟨r, hr, e⟩ := mem_take_order.mp (hI ▸ hz)
    exact ⟨r, Nat.le_of_lt_succ hr, e⟩
  have on_T {z : V} (hz : z ∈ T.support) : ∃ r, q ≤ r ∧ R.vertex k r = z :=
    mem_drop_order.mp (hT ▸ hz)
  have on_J {z : V} (hz : z ∈ J.support) (hf : z ∈ R.frame) :
      z = R.vertex k p ∨ z = R.vertex k q := by
    by_contra! h
    exact hclean _ (hJQ hz) h.1 h.2 hf
  have hJTs : (J.append T).IsSimple :=
    GraphMinor.GM06.isSimple_append_at_only_common_vertex J T hJs hTs fun z hz hzt => by
      obtain ⟨r, hr, rfl⟩ := on_T hzt
      exact (on_J hz frame_mem).resolve_left fun e =>
        (not_le_of_gt hpq) ((pos_inj k e) ▸ hr)
  have hnew : (I.append (J.append T)).IsSimple :=
    GraphMinor.GM06.isSimple_append_at_only_common_vertex I _ hIs hJTs fun z hzi hzjt => by
      obtain ⟨r, hr, rfl⟩ := on_I hzi
      rcases (GraphWalk.mem_support_append J T).mp hzjt with hzj | hzt
      · exact (on_J hzj frame_mem).resolve_right fun e =>
          (not_le_of_gt hpq) ((pos_inj k e) ▸ hr)
      · obtain ⟨s, hs, he⟩ := on_T hzt
        exact (not_le_of_gt hpq) (hs.trans ((pos_inj k he) ▸ hr)) |>.elim
  let U (i : Fin n) : GraphWalk G (start i) (finish i) :=
    if h : i = k then h.symm ▸ I.append (J.append T) else W i
  have hUk : (U k).support = (I.append (J.append T)).support := by simp [U]
  have hUother {i : Fin n} (hi : i ≠ k) : (U i).support = (W i).support := by simp [U, hi]
  have hUs (i : Fin n) : (U i).IsSimple := by
    by_cases hi : i = k
    · subst i
      change (U k).support.Nodup
      rw [hUk]
      exact hnew
    · change (U i).support.Nodup
      rw [hUother hi]
      exact simple i
  have info {i : Fin n} {z : V} (hz : z ∈ (U i).support) :
      z ∈ range (R.vertex i) ∨ (z ∈ V(Q) ∧ z ∉ R.frame) := by
    by_cases hi : i = k
    · subst i
      rw [hUk, GraphWalk.mem_support_append, GraphWalk.mem_support_append] at hz
      rcases hz with hi | hj | ht
      · obtain ⟨r, _, hr⟩ := on_I hi
        exact Or.inl ⟨r, hr⟩
      · by_cases hf : z ∈ R.frame
        · rcases on_J hj hf with e | e
          · exact Or.inl ⟨p, e.symm⟩
          · exact Or.inl ⟨q, e.symm⟩
        · exact Or.inr ⟨hJQ hj, hf⟩
      · obtain ⟨r, _, hr⟩ := on_T ht
        exact Or.inl ⟨r, hr⟩
    · exact Or.inl (List.mem_ofFn.mp (hW i ▸ hUother hi ▸ hz))
  have only_source {i : Fin n} {z : V} (hz : z ∈ (U i).support) (ha : z ∈ A) : z = start i := by
    rcases (info hz).resolve_right (fun h => h.2 (Or.inl (Or.inl ha))) with ⟨r, rfl⟩
    exact congrArg (R.vertex i) ((R.mem_source i r).mp ha)
  have only_target {i : Fin n} {z : V} (hz : z ∈ (U i).support) (hb : z ∈ B) : z = finish i := by
    rcases (info hz).resolve_right (fun h => h.2 (Or.inl (Or.inr hb))) with ⟨r, rfl⟩
    exact congrArg (R.vertex i) ((R.mem_target i r).mp hb)
  let P (i : Fin n) := walkSubgraph (U i)
  have hP (i : Fin n) : IsFromToPathWithEnds G (P i) A B (start i) (finish i) := by
    refine ⟨isGraphPathWithEnds_walkSubgraph (hUs i), ?_, ?_⟩
    · rw [vertexSet_walkSubgraph]
      exact subset_antisymm (fun _ hz => only_source hz.1 hz.2)
        (singleton_subset_iff.mpr ⟨(U i).start_mem_support, (R.mem_source i 0).mpr rfl⟩)
    · rw [vertexSet_walkSubgraph]
      exact subset_antisymm (fun _ hz => only_target hz.1 hz.2)
        (singleton_subset_iff.mpr ⟨(U i).end_mem_support, (R.mem_target i _).mpr rfl⟩)
  have disjoint_other {i j : Fin n} (hij : i ≠ j) (hj : j ≠ k) : Disjoint V(P i) V(P j) := by
    rw [vertexSet_walkSubgraph, vertexSet_walkSubgraph, Set.disjoint_left]
    intro z hz hw
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp (hW j ▸ hUother hj ▸ hw)
    obtain ⟨s, hs⟩ := (info hz).resolve_right (fun h => h.2 (ht ▸ frame_mem))
    exact hij (same_spoke (hs.trans ht.symm))
  have hpair : Pairwise fun i j => Disjoint V(P i) V(P j) := by
    intro i j h
    by_cases hj : j = k
    · subst j
      exact (disjoint_other h.symm h).symm
    · exact disjoint_other h hj
  obtain ⟨R', _, hR', hinj'⟩ :=
    of_disjoint_walks U hP hUs (fun i => vertexSet_walkSubgraph (U i)) hpair
  have hends (i : Fin n) : R'.vertex i 0 = start i ∧
      R'.vertex i (Fin.last (R'.length i)) = finish i := by
    have hmem (j : Fin (R'.length i + 1)) : R'.vertex i j ∈ (U i).support :=
      hR' i ▸ List.mem_ofFn.mpr ⟨j, rfl⟩
    exact ⟨only_source (hmem 0) ((R'.mem_source i _).mpr rfl),
      only_target (hmem _) ((R'.mem_target i _).mpr rfl)⟩
  have hother (i : Fin n) (hi : i ≠ k) : List.ofFn (R'.vertex i) = List.ofFn (R.vertex i) :=
    (hR' i).trans ((hUother hi).trans (hW i))
  have hF : R'.frame ⊆ R.frame ∪ V(Q) := by
    rintro z (hz | hz)
    · exact Or.inl (Or.inl hz)
    obtain ⟨i, j, rfl⟩ := mem_iUnion.mp hz
    rcases info (hR' i ▸ List.mem_ofFn.mpr ⟨j, rfl⟩) with ⟨r, e⟩ | h
    · exact Or.inl (e ▸ frame_mem)
    · exact Or.inr h.1
  have hremoved (r : Fin (R.length k + 1)) (hp : p < r) (hq : r < q) :
      R.vertex k r ∉ R'.frame := by
    rintro ((hr | hr) | hr)
    · exact (Fin.zero_le p).trans_lt hp |>.ne' ((R.mem_source k r).mp hr)
    · exact (hq.trans_le (Fin.le_last q)).ne ((R.mem_target k r).mp hr)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hr
    obtain ⟨j, hj⟩ := hi
    have hw : R.vertex k r ∈ (U i).support := hR' i ▸ List.mem_ofFn.mpr ⟨j, hj⟩
    by_cases he : i = k
    · subst i
      rw [hUk, GraphWalk.mem_support_append, GraphWalk.mem_support_append] at hw
      rcases hw with hi | hj | ht
      · obtain ⟨s, hs, e⟩ := on_I hi
        exact (not_le_of_gt hp) ((pos_inj k e) ▸ hs)
      · exact (on_J hj frame_mem).elim (fun e => hp.ne' (pos_inj k e))
          (fun e => hq.ne (pos_inj k e))
      · obtain ⟨s, hs, e⟩ := on_T ht
        exact (not_le_of_gt hq) ((pos_inj k e) ▸ hs)
    · obtain ⟨s, hs⟩ := List.mem_ofFn.mp (hW i ▸ hUother he ▸ hw)
      exact he (same_spoke hs)
  refine ⟨R', J.support.dropLast, ?_, hother, fun z hz => hJQ (List.mem_of_mem_dropLast hz),
    hF, hremoved, hends, ?_, hinj', ?_⟩
  · rw [hR', hUk, support_append_dropLast, support_append_dropLast, hT, ← List.append_assoc]
    have hp : p.val + 1 ≤ (List.ofFn (R.vertex k)).length := by simpa using p.isLt
    rw [hI, List.dropLast_eq_take, List.length_take, min_eq_left hp, Nat.add_sub_cancel,
      List.take_take, min_eq_left (Nat.le_succ _)]
  · intro i
    rw [(hends i).1, (hends i).2]
    exact ⟨U i, hUs i, (hR' i).symm⟩
  · rw [hR', hUk, GraphWalk.support_append, ← hI]
    exact List.prefix_append _ _

private theorem path_on_spoke_interval {k : Fin n} {r s : Fin (R.length k + 1)} (hrs : r ≤ s)
    (W : GraphWalk G (R.vertex k 0) (R.vertex k (Fin.last (R.length k))))
    (hW : W.support = List.ofFn (R.vertex k)) (hsimple : W.IsSimple) :
    ∃ P, IsGraphPathWithEnds G P (R.vertex k r) (R.vertex k s) ∧
      ∀ v ∈ V(P), ∃ j, r ≤ j ∧ j ≤ s ∧ R.vertex k j = v := by
  have hr : r.val < W.support.length := by simpa [hW] using r.isLt
  have hrget : W.support[r.val] = R.vertex k r := by simp only [hW, List.getElem_ofFn]
  rw [← hrget]
  obtain ⟨I, J, hIJ, _, hJ⟩ := split_at_support_index W ⟨r.val, hr⟩
  change J.support = W.support.drop r.val at hJ
  have hdrop := hJ.trans (congrArg (List.drop r.val) hW)
  have hs : s.val - r.val < J.support.length := by
    rw [hdrop, List.length_drop, List.length_ofFn]
    exact Nat.sub_lt_sub_right (show r.val ≤ s.val from hrs) s.isLt
  have hsget : J.support[s.val - r.val] = R.vertex k s := by
    have h := List.getElem_of_eq hdrop (i := s.val - r.val) (by simpa only [hdrop] using hs)
    rw [List.getElem_drop, List.getElem_ofFn] at h
    exact h.trans (congrArg (R.vertex k) (Fin.ext (by change r.val + (s.val - r.val) = s.val; omega)))
  rw [← hsget]
  obtain ⟨K, T, hKT, hK, _⟩ := split_at_support_index J ⟨s.val - r.val, hs⟩
  change K.support = J.support.take (s.val - r.val + 1) at hK
  have hsJ := (isSimple_of_append (hIJ ▸ hsimple)).2
  have hsK := (isSimple_of_append (hKT ▸ hsJ)).1
  refine ⟨walkSubgraph K, isGraphPathWithEnds_walkSubgraph hsK, fun v hv => ?_⟩
  rw [vertexSet_walkSubgraph, hK, hdrop, mem_ofPred_eq, List.mem_take_iff_getElem] at hv
  obtain ⟨d, hd, h⟩ := hv
  rw [List.getElem_drop, List.getElem_ofFn] at h
  refine ⟨⟨r.val + d, by
    rw [List.length_drop, List.length_ofFn] at hd
    omega⟩, Nat.le_add_right _ _, ?_, h⟩
  change r.val + d ≤ s.val
  have hd' := (lt_min_iff.mp hd).1
  omega

private theorem back_after_segment_replacement {R' : OrderedLinkage G A B n}
    {k : Fin n} {p q : Fin (R.length k + 1)} {mid : List V}
    (hnew : List.ofFn (R'.vertex k) =
      (List.ofFn (R.vertex k)).take p.val ++ mid ++ (List.ofFn (R.vertex k)).drop q.val)
    (hprefix : (List.ofFn (R.vertex k)).take (p.val + 1) <+: List.ofFn (R'.vertex k))
    (hother : ∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i))
    (i : Fin n) {j l : Fin (R.length i + 1)} (hjl : j < l)
    (hside : i = k → l.val ≤ p.val ∨ q.val ≤ j.val) :
    R'.Back (R.vertex i l) (R.vertex i j) := by
  by_cases hi : i = k
  · subst i
    rcases hside rfl with hbefore | hafter
    · have move (z : Fin (R.length k + 1)) (hz : z.val ≤ p.val) :
          ∃ t : Fin (R'.length k + 1), t.val = z.val ∧ R'.vertex k t = R.vertex k z := by
        have ht : z.val < ((List.ofFn (R.vertex k)).take (p.val + 1)).length := by
          simp only [List.length_take, List.length_ofFn, Nat.lt_min]
          exact ⟨Nat.lt_succ_of_le hz, z.isLt⟩
        have hlen : z.val < R'.length k + 1 := by
          simpa only [List.length_ofFn] using ht.trans_le hprefix.length_le
        exact ⟨⟨z.val, hlen⟩, rfl, by
          simpa only [List.getElem_take, List.getElem_ofFn] using (hprefix.getElem ht).symm⟩
      obtain ⟨j', hj', hje⟩ := move j (hjl.le.trans hbefore)
      obtain ⟨l', hl', hle⟩ := move l hbefore
      exact ⟨k, j', l', by change j'.val < l'.val; rwa [hj', hl'], hle.symm, hje.symm⟩
    · have htake : ((List.ofFn (R.vertex k)).take p.val).length = p.val := by
        simp only [List.length_take, List.length_ofFn, min_eq_left p.isLt.le]
      have hlen : R'.length k + 1 = p.val + mid.length + (R.length k + 1 - q.val) := by
        simpa only [List.length_ofFn, List.length_append, htake, List.length_drop] using
          congrArg List.length hnew
      have move (z : Fin (R.length k + 1)) (hz : q.val ≤ z.val) :
          ∃ t : Fin (R'.length k + 1), t.val = p.val + mid.length + (z.val - q.val) ∧
            R'.vertex k t = R.vertex k z := by
        let t : Fin (R'.length k + 1) := ⟨p.val + mid.length + (z.val - q.val), by
          have := z.isLt
          omega⟩
        have h := List.getElem_of_eq hnew (i := t.val) (by simpa only [List.length_ofFn] using t.isLt)
        rw [List.getElem_ofFn, List.getElem_append_right (by
          simp only [List.length_append, htake, t]; omega)] at h
        simp only [List.length_append, htake, List.getElem_drop, List.getElem_ofFn] at h
        refine ⟨t, rfl, h.trans (congrArg (R.vertex k) (Fin.ext ?_))⟩
        change q.val + (p.val + mid.length + (z.val - q.val) - (p.val + mid.length)) = z.val
        omega
      obtain ⟨j', hj', hje⟩ := move j hafter
      obtain ⟨l', hl', hle⟩ := move l (hafter.trans hjl.le)
      exact ⟨k, j', l', by change j'.val < l'.val; omega, hle.symm, hje.symm⟩
  · have hlen : R.length i + 1 = R'.length i + 1 := by
      simpa only [List.length_ofFn] using congrArg List.length (hother i hi).symm
    have move (z : Fin (R.length i + 1)) : R'.vertex i (Fin.cast hlen z) = R.vertex i z := by
      have h := List.getElem_of_eq (hother i hi) (i := z.val)
        (by simpa only [List.length_ofFn, ← hlen] using z.isLt)
      change R'.vertex i ⟨z.val, (Fin.cast hlen z).isLt⟩ = R.vertex i ⟨z.val, z.isLt⟩
      simpa only [List.getElem_ofFn] using h
    exact ⟨i, Fin.cast hlen j, Fin.cast hlen l, hjl, (move l).symm, (move j).symm⟩

/-- An internal bridge between two points of a spoke can replace that
spoke's segment. The preceding and following bridges then join along
the released segment, reducing the number of bridges by two. -/
theorem shorten_internal_bridge
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun t : (i : Fin n) × Fin (R.length i + 1) => R.vertex t.1 t.2)
    {k : Fin n} {p r s q : Fin (R.length k + 1)} (hpr : p < r) (hrs : r ≤ s) (hsq : s < q)
    {x y a b : V} {pre post : List (V × V)}
    (hchain : R.BridgeChain x y (pre ++ (a, R.vertex k r) :: (R.vertex k p, R.vertex k q) ::
      (R.vertex k s, b) :: post))
    (hskip : ∀ l₁ l₂ l₃ u v, pre ++ (a, R.vertex k r) :: (R.vertex k p, R.vertex k q) ::
      (R.vertex k s, b) :: post = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ R.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ R.Back u.2 v.1)) :
    ∃ R' : OrderedLinkage G A B n, R'.BridgeChain x y (pre ++ (a, b) :: post) ∧
      (∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i)) ∧
      (∀ i, R'.vertex i 0 = R.vertex i 0 ∧
        R'.vertex i (Fin.last (R'.length i)) = R.vertex i (Fin.last (R.length i))) ∧
      (∀ i, ∃ T : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (R'.vertex i)) ∧
      Function.Injective (fun t : (i : Fin n) × Fin (R'.length i + 1) => R'.vertex t.1 t.2) := by
  let first := (a, R.vertex k r)
  let bridge := (R.vertex k p, R.vertex k q)
  let last := (R.vertex k s, b)
  let whole := pre ++ first :: bridge :: last :: post
  have hw : R.BridgeChain x y whole := hchain
  obtain ⟨M, hM, hMc⟩ := hw.paths bridge (by simp [whole])
  obtain ⟨R', mid, hnew, hother, _, hFrame, hremoved, hends, hwalk, hinj', hprefix⟩ :=
    reroute_between W hW hinj (hpr.trans (hrs.trans_lt hsq)) hM hMc
  have lift_bridge {u v : V} {P : Graph V E} (h : IsGraphPathWithEnds G P u v)
      (hc : ∀ z ∈ V(P), z ≠ u → z ≠ v → z ∉ R.frame)
      (hd : Disjoint (V(P) \ R.frame) (V(M) \ R.frame)) : R'.Bridge u v := by
    refine ⟨P, h, fun z hz hzu hzv hzF => ?_⟩
    have hn := hc z hz hzu hzv
    exact Set.disjoint_left.mp hd ⟨hz, hn⟩ ⟨(hFrame hzF).resolve_left hn, hn⟩
  have earlier (u : V × V) (hu : u ∈ pre ++ [first]) : R'.Bridge u.1 u.2 := by
    obtain ⟨l, m, he⟩ := List.append_of_mem hu
    have hf : whole = l ++ (u :: m) ++ (bridge :: last :: post) := by
      have hw' : whole = (pre ++ [first]) ++ (bridge :: last :: post) := by simp [whole, List.append_assoc]
      rw [hw']
      rw [he]
    obtain ⟨P, hP, hPc⟩ := hw.paths u (hf.symm ▸ (by simp : u ∈ l ++ (u :: m) ++ (bridge :: last :: post)))
    exact lift_bridge hP hPc (disjoint_off_frame_of_no_shortcut (hf ▸ hw)
      (hskip l m (last :: post) u bridge hf).1 hP hM hPc hMc)
  have later (u : V × V) (hu : u ∈ last :: post) : R'.Bridge u.1 u.2 := by
    obtain ⟨l, m, he⟩ := List.append_of_mem hu
    have hf : whole = (pre ++ [first]) ++ (bridge :: l) ++ (u :: m) := by
      have hw' : whole = (pre ++ [first]) ++ (bridge :: last :: post) := by simp [whole, List.append_assoc]
      simp only [hw', he, List.append_assoc, List.cons_append, List.nil_append]
    obtain ⟨P, hP, hPc⟩ := hw.paths u (hf.symm ▸ (by simp :
      u ∈ (pre ++ [first]) ++ (bridge :: l) ++ (u :: m)))
    exact lift_bridge hP hPc (disjoint_off_frame_of_no_shortcut (hf ▸ hw)
      (hskip (pre ++ [first]) l m bridge u hf).1 hM hP hMc hPc).symm
  have hsimp : (W k).IsSimple := by
    change (W k).support.Nodup
    rw [hW]
    refine List.nodup_ofFn.mpr fun j l h => ?_
    exact eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨k, j⟩) (a₂ := ⟨k, l⟩) h)).2
  obtain ⟨C, hC, hCsub⟩ := path_on_spoke_interval hrs (W k) (hW k) hsimp
  have hCoff : Disjoint V(C) R'.frame := Set.disjoint_left.mpr fun z hz hzf => by
    obtain ⟨j, hj, hj', rfl⟩ := hCsub z hz
    exact hremoved j (hpr.trans_le hj) (hj'.trans_lt hsq) hzf
  obtain ⟨P, hP, hPc⟩ := earlier first (by simp)
  obtain ⟨Q, hQ, hQc⟩ := later last (by simp)
  obtain ⟨T, hT, hTsub⟩ := Society.exists_path_subset_union_of_paths hP hC
  obtain ⟨U, hU, hUsub⟩ := Society.exists_path_subset_union_of_paths hT hQ
  have merged : R'.Bridge a b := by
    refine ⟨U, hU, fun z hz hza hzb hzf => ?_⟩
    have hoff_r := Set.disjoint_left.mp hCoff hC.left_mem
    have hoff_s := Set.disjoint_left.mp hCoff hC.right_mem
    rcases hUsub hz with h | h
    · rcases hTsub h with hzP | hzC
      · exact hPc z hzP hza (fun e => hoff_r ((show z = R.vertex k r from e) ▸ hzf)) hzf
      · exact Set.disjoint_left.mp hCoff hzC hzf
    · exact hQc z h (fun e => hoff_s ((show z = R.vertex k s from e) ▸ hzf)) hzb hzf
  have left_order : (pre ++ [first]).IsChain (fun u v => R'.Back u.2 v.1) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v l m he
    have hf : whole = l ++ (u :: v :: m) ++ (bridge :: last :: post) := by
      have hw' : whole = (pre ++ [first]) ++ (bridge :: last :: post) := by simp [whole, List.append_assoc]
      rw [hw']
      rw [he]
    have old : R.Back u.2 v.1 := List.isChain_iff_forall_rel_of_append_cons_cons.mp hw.backwards
      (l₁ := l) (l₂ := m ++ bridge :: last :: post) (by
        simpa only [List.append_assoc, List.cons_append] using hf)
    obtain ⟨i, j, t, hjt, et, ej⟩ := old
    rw [et, ej]
    apply back_after_segment_replacement hnew hprefix hother i hjt
    intro hi
    subst i
    left
    by_contra! ht
    exact (hskip l (v :: m) (last :: post) u bridge hf).2 (by simp)
      ⟨k, p, t, ht, et, rfl⟩
  have right_order : (last :: post).IsChain (fun u v => R'.Back u.2 v.1) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v l m he
    have hf : whole = (pre ++ [first]) ++ (bridge :: (l ++ [u])) ++ (v :: m) := by
      have hw' : whole = (pre ++ [first]) ++ (bridge :: last :: post) := by simp [whole, List.append_assoc]
      rw [hw']
      rw [he]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have old : R.Back u.2 v.1 := List.isChain_iff_forall_rel_of_append_cons_cons.mp hw.backwards
      (l₁ := pre ++ first :: bridge :: l) (l₂ := m) (by
        simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using hf)
    obtain ⟨i, j, t, hjt, et, ej⟩ := old
    rw [et, ej]
    apply back_after_segment_replacement hnew hprefix hother i hjt
    intro hi
    subst i
    right
    by_contra! hj
    exact (hskip (pre ++ [first]) (l ++ [u]) m bridge v hf).2
      (by simp) ⟨k, j, q, hj, rfl, ej⟩
  refine ⟨R', ⟨?_, ?_, ?_, ?_⟩, hother, hends, hwalk, hinj'⟩
  · cases pre <;> simpa [whole, first] using hw.first
  · cases post <;> simpa [whole, last, List.getLast?_append_of_ne_nil] using hw.last
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact earlier u (List.mem_append_left _ h)
    rcases List.mem_cons.mp h with rfl | h
    · exact merged
    · exact later u (List.mem_cons_of_mem _ h)
  · obtain ⟨hp, _, hlink⟩ := List.isChain_append.mp left_order
    have htail := List.isChain_cons.mp right_order
    exact hp.append (List.isChain_cons.mpr ⟨htail.1, htail.2⟩)
      fun u hu v hv => by
        have e : (a, b) = v := by simpa using hv
        subst v
        exact hlink u hu first (by simp)

/-- A shortest chain, when minimised over the admissible replacement
linkages, cannot use a bridge with both ends on the same spoke.
This gives the shorter chain and its replacement linkage. -/
theorem shorter_chain_of_same_spoke_bridge
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun t : (i : Fin n) × Fin (R.length i + 1) => R.vertex t.1 t.2)
    {x y : V} (hx : ∀ i j, R.vertex i j ≠ x) (hy : ∀ i j, R.vertex i j ≠ y)
    {l : List (V × V)} (hchain : R.BridgeChain x y l)
    (hskip : ∀ l₁ l₂ l₃ u v, l = l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ R.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ R.Back u.2 v.1))
    {k : Fin n} {p q : Fin (R.length k + 1)}
    (hmem : (R.vertex k p, R.vertex k q) ∈ l) :
    ∃ (R' : OrderedLinkage G A B n) (m : List (V × V)), R'.BridgeChain x y m ∧
      m.length + 2 = l.length ∧
      (∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i)) ∧
      (∀ i, R'.vertex i 0 = R.vertex i 0 ∧
        R'.vertex i (Fin.last (R'.length i)) = R.vertex i (Fin.last (R.length i))) ∧
      (∀ i, ∃ T : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (R'.vertex i)) ∧
      Function.Injective (fun t : (i : Fin n) × Fin (R'.length i + 1) => R'.vertex t.1 t.2) := by
  obtain ⟨pre, post, he⟩ := List.append_of_mem hmem
  rcases pre.eq_nil_or_concat' with rfl | ⟨pre, ⟨a, u⟩, rfl⟩
  · exact (hx k p (by simpa [he] using hchain.first)).elim
  rcases post with _ | ⟨⟨v, b⟩, post⟩
  · exact (hy k q (by simpa [he, List.getLast?_append_of_ne_nil] using hchain.last)).elim
  simp only [List.append_assoc, List.singleton_append] at he
  have h := List.isChain_append_cons_cons.mp (he ▸ hchain.backwards)
  have hleft : R.Back u (R.vertex k p) := h.2.1
  have hright : R.Back (R.vertex k q) v := (List.isChain_cons_cons.mp h.2.2).1
  obtain ⟨i, j, r, hpr, rfl, ep⟩ := hleft
  have hi := hinj (a₁ := ⟨k, p⟩) (a₂ := ⟨i, j⟩) ep
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hi
  obtain ⟨i, s, t, hsq, eq, rfl⟩ := hright
  have hi := hinj (a₁ := ⟨k, q⟩) (a₂ := ⟨i, t⟩) eq
  obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hi
  have hrs : r ≤ s := by
    by_contra! hs
    exact (hskip pre [(R.vertex k p, R.vertex k q)] post (a, R.vertex k r) (R.vertex k s, b)
      (by simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
        using he)).2
      (by simp) ⟨k, s, r, hs, rfl, rfl⟩
  obtain ⟨R', hR', hother, hends, hwalk, hinj'⟩ :=
    shorten_internal_bridge W hW hinj hpr hrs hsq (he ▸ hchain)
      (fun l₁ l₂ l₃ u' v' h' => hskip l₁ l₂ l₃ u' v' (he.trans h'))
  refine ⟨R', pre ++ (a, b) :: post, hR', ?_, hother, hends, hwalk, hinj'⟩
  simp only [he, List.length_append, List.length_cons]
  omega

end OrderedLinkage

end Paper2.ExtKNTW18Leaps
