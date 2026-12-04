module

public import Paper2.ExtKNTW18Leaps.AugmentationShortcuts
import GraphMinor.GM06.Section5Splice
import GraphMinor.GM11.Forest

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {G : Graph V E}

/-- Cut the walk after a prescribed number of edges. The suffix
starts at the corresponding position in the old vertex order. -/
private theorem split_at_support_index {u v : V} (W : GraphWalk G u v)
    (k : Fin W.support.length) :
    ∃ (L : GraphWalk G u W.support[k]) (R : GraphWalk G W.support[k] v),
      W = L.append R ∧ R.support = W.support.drop k.val := by
  induction W with
  | @nil u h =>
    obtain ⟨j, hj⟩ := k
    have hj' : j < 1 := hj
    obtain rfl := Nat.lt_one_iff.mp hj'
    exact ⟨.nil h, .nil h, rfl, rfl⟩
  | @cons u w v e he T ih =>
    obtain ⟨j, hj⟩ := k
    cases j with
    | zero => exact ⟨.nil he.left_mem, .cons he T, rfl, rfl⟩
    | succ j =>
      have hj' : j < T.support.length := by simpa using hj
      obtain ⟨L, R, hLR, hdrop⟩ := ih ⟨j, hj'⟩
      exact ⟨.cons he L, R, congrArg (GraphWalk.cons he) hLR, hdrop⟩

private theorem mem_drop_order {m : ℕ} {f : Fin (m + 1) → V} {j : ℕ} {x : V} :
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

namespace OrderedLinkage

variable {A B : Set V} {n : ℕ} {R : OrderedLinkage G A B n}

/-- Replace the initial segment of one spoke by a bridge from an unused
source. The new traversal order retains the entire old suffix, including
the bridge's arrival vertex. -/
theorem reroute_from_unused_source
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    (hAB : Disjoint A B) {a : V} (ha : a ∈ A) (hfree : ∀ i j, R.vertex i j ≠ a)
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
    obtain ⟨L, Z, he, hd⟩ := split_at_support_index (W k) ⟨q.val, hq'⟩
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
  have haB : a ∉ B := fun hu => Set.disjoint_left.mp hAB ha hu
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
    (hAB : Disjoint A B) {a y c : V} (ha : a ∈ A) (hy : y ∈ B)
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
    reroute_from_unused_source W hW hinj hAB ha hfa hq hQ hQc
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
  have hya : y ≠ a := fun h => Set.disjoint_left.mp hAB ha (h ▸ hy)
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

end OrderedLinkage

end Paper2.ExtKNTW18Leaps
