module

public import Paper2.ExtKNTW18Leaps.DiverseLinkage
public import Paper2.ExtKNTW18Leaps.SourceSlide
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section6

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

open Set Graph GraphMinor.GM09

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k} {F : L.CircuitFrame}
variable (R : F.RayPair)
variable {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}

/-- The side sections and the middle section cover the outside bump. -/
theorem section_cover :
    V(L.path 1) = V(R.leftSection) ∪ V(R.middleSection) ∪ V(R.rightSection) := by
  let G := L.path 1
  let U := subgraphUnion G R.leftSection R.middleSection
  have hleft : V(R.leftSection) ∩ V(R.middleSection) = {R.leftEnd} :=
    subset_antisymm (fun _ h => R.left_inter ⟨h.2, h.1⟩)
      (singleton_subset_iff.mpr ⟨R.left_path.right_mem, R.middle_path.left_mem⟩)
  have hU := R.left_path.subgraphUnion R.middle_path hleft
  have hright : V(U) ∩ V(R.rightSection) = {R.rightEnd} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr
      ⟨hU.right_mem, R.right_path.right_mem⟩)
    rintro z ⟨hleft | hmid, h⟩
    · exact (Set.disjoint_left.mp R.sections_disjoint hleft h).elim
    · exact R.right_inter ⟨hmid, h⟩
  have hP := (L.bump 1).1.1
  have ht := hU.subgraphUnion R.right_path.symm hright
  exact congrArg Graph.vertexSet (eq_of_isGraphPathWithEnds_le hP hP le_rfl
    (ht.mono hP.le) ht.le)

private theorem bump_subset_ordinaryFrame {j : Fin (k + 1)} (hj : j ≠ 0) :
    V(L.path j) ⊆ L.ordinaryFrame := fun _ hz =>
  Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, hz⟩)

private theorem bump_subset_augmentationSources {j : Fin (k + 1)} (hj : 1 < j) :
    V(L.path j) ⊆ L.augmentationSources := fun _ hz =>
  Or.inl ⟨bump_subset_ordinaryFrame (fun e => by simp [e] at hj) hz,
    Set.disjoint_left.mp (L.disjoint hj.ne.symm) hz⟩

variable (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
include hΛ

/-- The ordered-linkage frame contains the whole ordinary frame of the
leap, the circuit and each of its three spokes. -/
theorem covers_circuit_frame :
    L.ordinaryFrame ∪ V(F.cycle) ∪ (⋃ i, V(F.spoke i)) ⊆ Λ.frame := by
  have used {i : Fin 5} {z : V} (h : z ∈ V(R.paths i)) : z ∈ Λ.frame :=
    Or.inr (mem_iUnion.mpr ⟨i, (hΛ i).symm ▸ h⟩)
  rintro z ((hz | hc) | hs)
  · by_cases h₁ : z ∈ V(L.path 1)
    · rw [R.section_cover] at h₁
      rcases h₁ with (h | h) | h
      · exact used (i := 3) h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact used (i := 4) h
    · exact Or.inl (Or.inl (Or.inl ⟨hz, h₁⟩))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl hc))))
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    fin_cases i
    · exact used (i := 0) hi
    · exact used (i := 1) hi
    · exact used (i := 2) hi

private theorem unused_target_avoids_bump {j : Fin (k + 1)} (hj : 1 < j) {y : V}
    (hy : y ∈ R.targets) (hfree : ∀ i p, Λ.vertex i p ≠ y) :
    y ∉ V(L.path j) := by
  intro h
  have hOrd := bump_subset_ordinaryFrame (L := L) (fun e => by simp [e] at hj) h
  have hout := Set.disjoint_left.mp (L.disjoint hj.ne.symm) h
  have used {i : Fin 5} (hi : y ∈ V(R.paths i)) : False := by
    obtain ⟨p, hp⟩ := mem_range.mp ((hΛ i).symm ▸ hi)
    exact hfree i p hp
  rcases hy with ((hy | hy) | hy) | hy
  · obtain ⟨i, rfl⟩ := F.cycle_contact ⟨hy, hOrd⟩
    fin_cases i
    · exact used (i := 0) (F.path 0).1.right_mem
    · exact used (i := 1) (F.path 1).1.right_mem
    · exact used (i := 2) (F.path 2).1.right_mem
  · exact hout ((R.left_ray.path.eq_right_of_mem_Y hy hOrd) ▸ R.left_ray.outside)
  · exact hout ((R.right_ray.path.eq_right_of_mem_Y hy hOrd) ▸ R.right_ray.outside)
  · exact hout (R.middle_path.le.vertexSet_mono hy)

/-- The first forward path can meet a nonouter ordinary bump only at
its source. The backward step may include a spoke tip or root. -/
theorem first_bridge_inter_nonouter_bump {j : Fin (k + 1)} (hj : 1 < j)
    {x b y : V} {l : List (V × V)} {Q : Graph V E}
    (hchain : Λ.BridgeChain x y ((x, b) :: l))
    (hy : y ∈ R.targets) (hfree : ∀ i p, Λ.vertex i p ≠ y)
    (hQi : ∀ z ∈ V(Q), z ≠ x → z ≠ b → z ∉ Λ.frame) :
    V(Q) ∩ V(L.path j) ⊆ {x} := by
  have hb : b ∉ V(L.path j) := by
    cases l with
    | nil =>
      have hby : b = y := by simpa using hchain.last
      exact hby.symm ▸ R.unused_target_avoids_bump hΛ hj hy hfree
    | cons p l =>
      obtain ⟨i, s, t, hst, rfl, _⟩ := (List.isChain_cons_cons.mp hchain.backwards).1
      exact fun h => (Fin.zero_le s).not_gt
        (((Λ.mem_source i t).mp (bump_subset_augmentationSources hj h)) ▸ hst)
  intro z hz
  by_contra hn
  exact hQi z hz.1 hn (fun e => hb (e ▸ hz.2))
    (Or.inl (Or.inl (bump_subset_augmentationSources hj hz.2)))

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

namespace Paper2.ExtKNTW18Leaps.OrderedLinkage

open Set Graph GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {G : Graph V E} {A B : Set V} {n : ℕ}
variable {R : OrderedLinkage G A B n}

private theorem source_to_index {k : Fin n} (p : Fin (R.length k + 1))
    (W : GraphWalk G (R.vertex k 0) (R.vertex k (Fin.last (R.length k))))
    (hW : W.support = List.ofFn (R.vertex k)) (hinj : Function.Injective (R.vertex k)) :
    ∃ D, IsGraphPathWithEnds G D (R.vertex k 0) (R.vertex k p) ∧
      ∀ z ∈ V(D), ∃ r : Fin (R.length k + 1), r ≤ p ∧ R.vertex k r = z := by
  have hp : R.vertex k p ∈ W.support := hW.symm ▸ List.mem_ofFn.mpr ⟨p, rfl⟩
  obtain ⟨U, X, he⟩ := W.exists_append_of_mem hp
  have hU : W.support = U.support ++ X.support.tail := he ▸ GraphWalk.support_append U X
  have hn : (U.support ++ X.support.tail).Nodup := by
    rw [← hU, hW]
    exact List.nodup_ofFn.mpr hinj
  have hpre : U.support.length ≤ R.length k + 1 := by
    have hlen := congrArg List.length (hU.symm.trans hW)
    simp only [List.length_append, List.length_ofFn] at hlen
    omega
  have get {i : ℕ} (hi : i < U.support.length) :
      U.support[i] = R.vertex k ⟨i, hi.trans_le hpre⟩ := by
    have h := List.getElem_of_eq (hU.symm.trans hW) (i := i)
      (by simp only [List.length_append]; omega)
    simpa only [List.getElem_append_left hi, List.getElem_ofFn] using h
  have hpval : U.support.length - 1 = p.val := by
    have h := last_support U
    rw [List.getLast_eq_getElem, get] at h
    exact congrArg Fin.val (hinj h)
  refine ⟨walkSubgraph U, isGraphPathWithEnds_walkSubgraph (List.nodup_append.mp hn).1, ?_⟩
  intro z hz
  rw [vertexSet_walkSubgraph, mem_ofPred_eq] at hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  exact ⟨⟨i, hi.trans_le hpre⟩, by change i ≤ p.val; omega, (get hi).symm⟩

/-- Slide a spoke's source to the start of the first bridge. The second
bridge extends along the released prefix, starting at the vacated source.
The traversal order records exactly which part of the old spoke is kept. -/
theorem shorten_first_bridge_by_source_slide
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun z : (i : Fin n) × Fin (R.length i + 1) => R.vertex z.1 z.2)
    {a c y : V} (ha : a ∈ A) (haB : a ∉ B) (hy : y ∈ B)
    (hfa : ∀ i j, R.vertex i j ≠ a) (hfy : ∀ i j, R.vertex i j ≠ y)
    {k : Fin n} {p q : Fin (R.length k + 1)} (hpq : p < q)
    {Q : Graph V E}
    (hQ : IsGraphPathWithEnds G Q a (R.vertex k q))
    (hQi : ∀ z ∈ V(Q), z ≠ a → z ≠ R.vertex k q → z ∉ R.frame)
    {l : List (V × V)}
    (hchain : R.BridgeChain a y ((a, R.vertex k q) :: (R.vertex k p, c) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, R.vertex k q) :: (R.vertex k p, c) :: l =
      l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ R.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ R.Back u.2 v.1)) :
    ∃ (R' : OrderedLinkage G A B n) (lead : List V),
      R'.BridgeChain (R.vertex k 0) y ((R.vertex k 0, c) :: l) ∧
      R'.vertex k 0 = a ∧ R'.vertex k (Fin.last (R'.length k)) = R.vertex k (Fin.last (R.length k)) ∧
      (∀ i j, R'.vertex i j ≠ R.vertex k 0) ∧ (∀ i j, R'.vertex i j ≠ y) ∧
      (∀ z ∈ lead, z ∈ V(Q)) ∧
      List.ofFn (R'.vertex k) = lead ++ (List.ofFn (R.vertex k)).drop q.val ∧
      (∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i)) ∧
      (∀ i, ∃ T : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (R'.vertex i)) := by
  let b := R.vertex k q
  let s := R.vertex k 0
  let tail := (R.vertex k p, c) :: l
  have hq : 0 < q := (Fin.zero_le p).trans_lt hpq
  have hk_inj : Function.Injective (R.vertex k) := fun r t h =>
    eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨k, r⟩) (a₂ := ⟨k, t⟩) h)).2
  obtain ⟨D, hD, hDpos⟩ := source_to_index p (W k) (hW k) hk_inj
  obtain ⟨R', lead, hstart, htip, hlead, hnew, hother, hwalk⟩ :=
    reroute_from_unused_source W hW hinj ha haB hfa hq hQ hQi
  let trim (i : Fin n) := if i = k then q.val else 0
  let leadAt (i : Fin n) := if i = k then lead else []
  have horder (i : Fin n) : List.ofFn (R'.vertex i) =
      leadAt i ++ (List.ofFn (R.vertex i)).drop (trim i) := by
    by_cases e : i = k
    · subst i
      simpa [leadAt, trim] using hnew
    · simpa [leadAt, trim, e] using hother i e
  have old_mem {i : Fin n} {r : Fin (R.length i + 1)} : R.vertex i r ∈ R.frame :=
    Or.inr (mem_iUnion.mpr ⟨i, mem_range_self r⟩)
  have used {i : Fin n} {j : Fin (R'.length i + 1)} {z : V} (he : R'.vertex i j = z) :
      z ∈ leadAt i ∨ ∃ r : Fin (R.length i + 1), trim i ≤ r.val ∧ R.vertex i r = z := by
    have hz : z ∈ List.ofFn (R'.vertex i) := List.mem_ofFn.mpr ⟨j, he⟩
    rw [horder, List.mem_append] at hz
    refine hz.imp_right fun hz => ?_
    obtain ⟨r, hr, he⟩ := List.mem_drop_iff_getElem.mp hz
    rw [List.getElem_ofFn] at he
    simp only [List.length_ofFn] at hr
    exact ⟨⟨trim i + r, by omega⟩, Nat.le_add_right _ _, he⟩
  have lead_mem {i : Fin n} {z : V} (h : z ∈ leadAt i) : z ∈ V(Q) := by
    by_cases e : i = k
    · exact hlead _ (by simpa [leadAt, e] using h)
    · simp [leadAt, e] at h
  have new_frame : R'.frame ⊆ R.frame ∪ V(Q) := by
    rintro z (hz | hz)
    · exact Or.inl (Or.inl hz)
    · obtain ⟨i, j, he⟩ := mem_iUnion.mp hz
      rcases used he with h | ⟨r, _, rfl⟩
      · exact Or.inr (lead_mem h)
      · exact Or.inl old_mem
  have vacant (r : Fin (R.length k + 1)) (hr : r < q) (i j) :
      R'.vertex i j ≠ R.vertex k r := by
    intro e
    rcases used e with h | ⟨j₀, hj₀, he⟩
    · have hne : R.vertex k r ≠ b := fun e => hr.ne (eq_of_heq
        (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨k, r⟩) (a₂ := ⟨k, q⟩) e)).2)
      exact hQi _ (lead_mem h) (hfa k r) hne old_mem
    · obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp (hinj he)
      exact (not_le_of_gt hr) (by simpa [trim] using hj₀)
  have removed {r : Fin (R.length k + 1)} (hr : r < q) (hs : R.vertex k r ≠ s) :
      R.vertex k r ∉ R'.frame := by
    rintro ((ha₀ | hb₀) | hz)
    · exact hs (congrArg (R.vertex k) ((R.mem_source k r).mp ha₀))
    · exact (ne_of_lt (hr.trans_le (Fin.le_last q))) ((R.mem_target k r).mp hb₀)
    · obtain ⟨i, j, hz⟩ := mem_iUnion.mp hz
      exact vacant r hr i j hz
  have hyfree (i j) : R'.vertex i j ≠ y := by
    intro e
    rcases used e with h | ⟨r, _, he⟩
    · exact hQi _ (lead_mem h) (fun he => haB (he ▸ hy)) (hfy k q).symm (Or.inl (Or.inr hy))
    · exact hfy i r he
  have bridge {u : V × V} (hu : u ∈ tail) : R'.Bridge u.1 u.2 := by
    obtain ⟨left, right, he⟩ := List.append_of_mem hu
    have hs : (a, b) :: tail = [] ++ ((a, b) :: left) ++ (u :: right) := by simp [he]
    have hno := (hskip [] left right (a, b) u hs).1
    obtain ⟨P, hP, hPi⟩ := hchain.paths u (List.mem_cons_of_mem _ hu)
    have hd := disjoint_off_frame_of_no_shortcut (hs ▸ hchain) hno hQ hP hQi hPi
    refine ⟨P, hP, fun v hv hv₁ hv₂ hv' => ?_⟩
    have hn := hPi v hv hv₁ hv₂
    exact Set.disjoint_left.mp hd ⟨(new_frame hv').resolve_left hn, hn⟩ ⟨hv, hn⟩
  obtain ⟨P, hP, hPi⟩ := bridge (u := (R.vertex k p, c)) List.mem_cons_self
  obtain ⟨T, hT, hTsub⟩ := Society.exists_path_subset_union_of_paths hD hP
  have newFirst : R'.Bridge s c := by
    refine ⟨T, hT, fun z hz hzs hzc hzF => ?_⟩
    rcases hTsub hz with hd | hp
    · obtain ⟨r, hr, rfl⟩ := hDpos z hd
      exact removed (hr.trans_lt hpq) hzs hzF
    · refine hPi z hp (fun e => ?_) hzc hzF
      change z = R.vertex k p at e
      subst z
      exact removed hpq hzs hzF
  have move {i : Fin n} (t : Fin (R.length i + 1)) (ht : trim i ≤ t.val) :
      ∃ t' : Fin (R'.length i + 1), t'.val = (leadAt i).length + (t.val - trim i) ∧
        R'.vertex i t' = R.vertex i t := by
    have hlen : R'.length i + 1 = (leadAt i).length + (R.length i + 1 - trim i) := by
      simpa using congrArg List.length (horder i)
    let t' : Fin (R'.length i + 1) := ⟨(leadAt i).length + (t.val - trim i), by
      have := t.isLt
      omega⟩
    have he := List.getElem_of_eq (horder i) (i := t'.val) (by simpa using t'.isLt)
    rw [List.getElem_ofFn, List.getElem_append_right (by simp [t']),
      List.getElem_drop, List.getElem_ofFn] at he
    refine ⟨t', rfl, he.trans (congrArg (R.vertex i) (Fin.ext ?_))⟩
    change trim i + ((leadAt i).length + (t.val - trim i) - (leadAt i).length) = t.val
    omega
  have hback : tail.IsChain (fun u v => R'.Back u.2 v.1) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v left right he
    obtain ⟨i, r, t, hrt, ht, hr⟩ := List.isChain_iff_forall_rel_of_append_cons_cons.mp
      hchain.backwards.tail he
    have htr : trim i ≤ r.val := by
      by_cases e : i = k
      · subst i
        change (if k = k then q.val else 0) ≤ r.val
        rw [ite_eq_left rfl]
        by_contra! hn
        have hf : (a, b) :: tail = [] ++ ((a, b) :: (left ++ [u])) ++ (v :: right) := by
          simp [he, List.append_assoc]
        exact (hskip [] (left ++ [u]) right (a, b) v hf).2 (by simp) ⟨k, r, q, hn, rfl, hr⟩
      · simp [trim, e]
    obtain ⟨r', hr', er⟩ := move r htr
    obtain ⟨t', ht', et⟩ := move t (htr.trans hrt.le)
    refine ⟨i, r', t', ?_, ht.trans et.symm, hr.trans er.symm⟩
    change r'.val < t'.val
    change r.val < t.val at hrt
    omega
  refine ⟨R', lead, ⟨rfl, ?_, ?_, ?_⟩, hstart, htip, vacant 0 hq, hyfree,
    hlead, hnew, hother, hwalk⟩
  · cases l <;> simpa [s] using hchain.last
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact newFirst
    · exact bridge (List.mem_cons_of_mem _ hu)
  · simpa only [tail, List.isChain_cons] using hback

end Paper2.ExtKNTW18Leaps.OrderedLinkage

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair

open Set Graph GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k} {F : L.CircuitFrame}
variable (R : F.RayPair)
variable {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}

/-- A forward bridge from the middle region can replace the prefix of
the third spoke without changing the circuit or the extreme rays. The
shortened augmentation starts at the vacated middle root. -/
theorem shorten_by_sliding_middle_root
    (hk : 3 ≤ k) (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    (W : ∀ i, GraphWalk S.G (Λ.vertex i 0) (Λ.vertex i (Fin.last (Λ.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (Λ.vertex i))
    (hOldWalk : ∀ i, ∃ W : GraphWalk (R.paths i) (R.roots i) (R.tips i),
      W.IsSimple ∧ W.support = List.ofFn (Λ.vertex i))
    (hinj : Function.Injective fun z : (i : Fin 5) × Fin (Λ.length i + 1) => Λ.vertex z.1 z.2)
    {a c y : V} (ha : a ∈ L.augmentationSources) (haB : a ∉ R.targets) (hy : y ∈ R.targets)
    (hm : L.MiddleContact 1 (Fin.last k) a)
    (hfa : ∀ i j, Λ.vertex i j ≠ a) (hfy : ∀ i j, Λ.vertex i j ≠ y)
    {p q : Fin (Λ.length 2 + 1)} (hpq : p < q) {l : List (V × V)}
    (hchain : Λ.BridgeChain a y ((a, Λ.vertex 2 q) :: (Λ.vertex 2 p, c) :: l))
    (hskip : ∀ l₁ l₂ l₃ u v, (a, Λ.vertex 2 q) :: (Λ.vertex 2 p, c) :: l =
      l₁ ++ (u :: l₂) ++ (v :: l₃) →
      (¬ Λ.Bridge u.1 v.2) ∧ (l₂ ≠ [] → ¬ Λ.Back u.2 v.1)) :
    ∃ (F' : L.CircuitFrame) (R' : F'.RayPair)
      (Λ' : OrderedLinkage S.G L.augmentationSources R'.targets 5),
      F'.cycle = F.cycle ∧ F'.tip = F.tip ∧ F'.root 2 = a ∧
      R'.leftRay = R.leftRay ∧ R'.rightRay = R.rightRay ∧
      R'.leftEnd = R.leftEnd ∧ R'.rightEnd = R.rightEnd ∧
      R'.targets = R.targets ∧
      (∀ i, range (Λ'.vertex i) = V(R'.paths i)) ∧
      Λ'.BridgeChain (F.root 2) y ((F.root 2, c) :: l) ∧
      (∀ i j, Λ'.vertex i j ≠ F.root 2) ∧ (∀ i j, Λ'.vertex i j ≠ y) ∧
      (∀ i, ∃ W : GraphWalk (R'.paths i) (R'.roots i) (R'.tips i),
        W.IsSimple ∧ W.support = List.ofFn (Λ'.vertex i)) := by
  have source₂ : Λ.vertex 2 0 = F.root 2 := by
    apply (R.fromTo hk 2).eq_left_of_mem_X
    · exact (hΛ 2) ▸ mem_range_self 0
    · exact (Λ.mem_source 2 0).mpr rfl
  have tip₂ : Λ.vertex 2 (Fin.last (Λ.length 2)) = F.tip 2 := by
    apply (R.fromTo hk 2).eq_right_of_mem_Y
    · exact (hΛ 2) ▸ mem_range_self _
    · exact (Λ.mem_target 2 _).mpr rfl
  obtain ⟨Q, hQ, hQi⟩ := hchain.paths (a, Λ.vertex 2 q) List.mem_cons_self
  change ∀ z ∈ V(Q), z ≠ a → z ≠ Λ.vertex 2 q → z ∉ Λ.frame at hQi
  obtain ⟨Λ', lead, hc, hstart, hfinish, hfree₁, hfree₂, hlead, hnew, hother, hwalk⟩ :=
    Λ.shorten_first_bridge_by_source_slide W hW hinj ha haB hy hfa hfy hpq hQ hQi hchain hskip
  obtain ⟨P, hP, hPorder⟩ := hwalk 2
  let T := walkSubgraph P
  have hT : IsGraphPathWithEnds S.G T a (F.tip 2) :=
    hstart ▸ hfinish.trans tip₂ ▸ isGraphPathWithEnds_walkSubgraph hP
  have hTV : V(T) = range (Λ'.vertex 2) := by
    rw [vertexSet_walkSubgraph, hPorder]
    exact Set.ext fun _ => List.mem_ofFn
  have hq : 0 < q := (Fin.zero_le p).trans_lt hpq
  have hsplit {z : V} (hz : z ∈ V(T)) :
      z ∈ V(Q) ∨ ∃ j : Fin (Λ.length 2 + 1), q ≤ j ∧ Λ.vertex 2 j = z := by
    rw [hTV] at hz
    have hm : z ∈ List.ofFn (Λ'.vertex 2) := List.mem_ofFn.mpr hz
    rw [hnew, List.mem_append] at hm
    rcases hm with h | h
    · exact Or.inl (hlead _ h)
    obtain ⟨j, hj, he⟩ := List.mem_drop_iff_getElem.mp h
    rw [List.getElem_ofFn] at he
    simp only [List.length_ofFn] at hj
    exact Or.inr ⟨⟨q.val + j, by omega⟩, Nat.le_add_right _ _, he⟩
  have old_on_spoke {j : Fin (Λ.length 2 + 1)} :
      Λ.vertex 2 j ∈ V(F.spoke 2) := (hΛ 2) ▸ mem_range_self j
  have after_root {j : Fin (Λ.length 2 + 1)} (hj : q ≤ j) :
      Λ.vertex 2 j ∉ L.ordinaryFrame := by
    intro h
    have he := ((F.path 2).eq_left_of_mem_X old_on_spoke h).trans source₂.symm
    have e := eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨2, j⟩) (a₂ := ⟨2, 0⟩) he)).2
    exact ((hq.trans_le hj).ne' e)
  have haOrd : a ∈ L.ordinaryFrame := by
    rcases ha with h | e | e
    · exact h.1
    · exact Or.inl (e.symm ▸ (L.bump 1).1.2.2.1)
    · exact Or.inl (e.symm ▸ (L.bump 1).1.2.2.2)
  have hTpath : IsFromToPathWithEnds S.G T L.ordinaryFrame V(F.cycle) a (F.tip 2) := by
    refine ⟨hT, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.left_mem, haOrd⟩),
      subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT.right_mem, (F.path 2).right_mem_Y⟩)⟩
    · rintro z ⟨hz, ho⟩
      rcases hsplit hz with h | ⟨j, hj, rfl⟩
      · by_contra hn
        exact hQi z h hn (fun e => after_root (j := q) le_rfl (e ▸ ho))
          (R.covers_circuit_frame hΛ (Or.inl (Or.inl ho)))
      · exact (after_root hj ho).elim
    · rintro z ⟨hz, hv⟩
      rcases hsplit hz with h | ⟨j, _, rfl⟩
      · have hza : z ≠ a := fun he => haB (Or.inl (Or.inl (Or.inl (he ▸ hv))))
        by_cases e : z = Λ.vertex 2 q
        · exact (F.path 2).eq_right_of_mem_Y (e.symm ▸ old_on_spoke) hv
        · exact (hQi z h hza e (R.covers_circuit_frame hΛ (Or.inl (Or.inr hv)))).elim
      · exact (F.path 2).eq_right_of_mem_Y old_on_spoke hv
  have hTdis {i : Fin 3} (h : i ≠ 2) : Disjoint V(T) V(F.spoke i) := by
    refine Set.disjoint_left.mpr fun z hz hi => ?_
    rcases hsplit hz with he | ⟨j, _, rfl⟩
    · have hza : z ≠ a := by
        intro e
        subst z
        fin_cases i
        · obtain ⟨j, hj⟩ := (hΛ 0).symm ▸ hi
          exact hfa 0 j hj
        · obtain ⟨j, hj⟩ := (hΛ 1).symm ▸ hi
          exact hfa 1 j hj
        · exact h rfl
      exact hQi z he hza
        (fun e => Set.disjoint_left.mp (F.disjoint h) hi (e.symm ▸ old_on_spoke))
        (R.covers_circuit_frame hΛ (Or.inr (mem_iUnion.mpr ⟨i, hi⟩)))
    · exact Set.disjoint_left.mp (F.disjoint h) hi old_on_spoke
  let F' : L.CircuitFrame :=
    { cycle := F.cycle
      spoke := Function.update F.spoke 2 T
      root := Function.update F.root 2 a
      tip := F.tip
      circuit := F.circuit
      path := by
        intro i
        by_cases h : i = 2
        · subst i
          simpa only [Function.update_self] using hTpath
        · simpa only [Function.update_of_ne h] using F.path i
      disjoint := by
        intro i j hij
        by_cases hi : i = 2
        · subst i
          simpa only [Function.update_self, Function.update_of_ne hij.symm] using hTdis hij.symm
        by_cases hj : j = 2
        · subst j
          simpa only [Function.update_self, Function.update_of_ne hi] using (hTdis hi).symm
        simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using F.disjoint hij
      root_zero := by simpa only [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)] using F.root_zero
      root_one := by simpa only [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] using F.root_one
      root_two := by simpa only [Function.update_self] using hm
      cycle_contact := F.cycle_contact }
  have ray_disjoint {D : Graph V E} {z x : V} (h : F.Ray D z x) (hB : V(D) ⊆ R.targets) :
      F'.Ray D z x := by
    refine ⟨h.path, fun i => ?_, h.outside⟩
    by_cases e : i = 2
    · subst i
      change Disjoint V(D) V(Function.update F.spoke 2 T 2)
      rw [Function.update_self]
      refine Set.disjoint_left.mpr fun v hv ht => ?_
      rcases hsplit ht with he | ⟨j, _, rfl⟩
      · exact hQi v he (fun e => haB (e ▸ hB hv))
          (fun e => Set.disjoint_left.mp (h.disjoint 2) hv (e.symm ▸ old_on_spoke))
          (Or.inl (Or.inr (hB hv)))
      · exact Set.disjoint_left.mp (h.disjoint 2) hv old_on_spoke
    · change Disjoint V(D) V(Function.update F.spoke 2 T i)
      rw [Function.update_of_ne e]
      exact h.disjoint i
  let R' : F'.RayPair :=
    { leftRay := R.leftRay
      rightRay := R.rightRay
      leftContact := R.leftContact
      rightContact := R.rightContact
      leftEnd := R.leftEnd
      rightEnd := R.rightEnd
      left_ray := ray_disjoint R.left_ray (fun _ h => Or.inl (Or.inl (Or.inr h)))
      right_ray := ray_disjoint R.right_ray (fun _ h => Or.inl (Or.inr h))
      distinct_ends := R.distinct_ends
      leftSection := R.leftSection
      rightSection := R.rightSection
      middleSection := R.middleSection
      left_path := R.left_path
      right_path := R.right_path
      middle_path := R.middle_path
      sections_disjoint := R.sections_disjoint
      left_inter := R.left_inter
      right_inter := R.right_inter }
  have hΛ' (i : Fin 5) : range (Λ'.vertex i) = V(R'.paths i) := by
    by_cases e : i = 2
    · subst i
      change range (Λ'.vertex 2) = V(Function.update F.spoke 2 T 2)
      rw [Function.update_self]
      exact hTV.symm
    have hr : range (Λ'.vertex i) = range (Λ.vertex i) := by
      ext z
      change (∃ j, Λ'.vertex i j = z) ↔ (∃ j, Λ.vertex i j = z)
      rw [← List.mem_ofFn, ← List.mem_ofFn, hother i e]
    rw [hr, hΛ]
    fin_cases i
    · change V(F.spoke 0) = V(Function.update F.spoke 2 T 0)
      rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    · change V(F.spoke 1) = V(Function.update F.spoke 2 T 1)
      rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    · exact (e rfl).elim
    · rfl
    · rfl
  refine ⟨F', R', Λ', rfl, rfl, Function.update_self 2 a F.root, rfl, rfl, rfl, rfl, rfl, hΛ',
    source₂ ▸ hc, fun i j => source₂ ▸ hfree₁ i j, hfree₂, ?_⟩
  intro i
  by_cases e : i = 2
  · subst i
    obtain ⟨U, hU, _⟩ := exists_walk_walkSubgraph P
    have hs : U.IsSimple := by
      change U.support.Nodup
      rw [hU]
      exact hP
    have he : R'.paths 2 = T := by
      change Function.update F.spoke 2 T 2 = T
      exact Function.update_self 2 T F.spoke
    have hr : R'.roots 2 = a := by
      change Function.update F.root 2 a 2 = a
      exact Function.update_self 2 a F.root
    have htip : R'.tips 2 = F.tip 2 := rfl
    rw [he, hr, htip, ← hstart, ← hfinish.trans tip₂]
    exact ⟨U, hs, hU.trans hPorder⟩
  · have hp : R'.paths i = R.paths i := by
      fin_cases i
      · change Function.update F.spoke 2 T 0 = F.spoke 0
        exact Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2) _ _
      · change Function.update F.spoke 2 T 1 = F.spoke 1
        exact Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2) _ _
      · exact (e rfl).elim
      · rfl
      · rfl
    have hr : R'.roots i = R.roots i := by
      fin_cases i
      · change Function.update F.root 2 a 0 = F.root 0
        exact Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2) _ _
      · change Function.update F.root 2 a 1 = F.root 1
        exact Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2) _ _
      · exact (e rfl).elim
      · rfl
      · rfl
    have ht : R'.tips i = R.tips i := by fin_cases i <;> rfl
    rw [hp, hr, ht, hother i e]
    exact hOldWalk i

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame.RayPair
