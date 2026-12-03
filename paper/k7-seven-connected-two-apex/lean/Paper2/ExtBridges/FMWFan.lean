module

public import Paper2.Returns
import Paper2.ExtBridges.FMWCycle
import GraphMinor.GM10.DiracForest

public section

namespace Paper2.ExtBridges

open GraphMinor Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A permutation of the root labels induces the corresponding relabelling of the bags. -/
theorem rooted_minor_reindex {x : Fin 4 ↪ V} (e : Equiv.Perm (Fin 4))
    (h : ∃ M : MinorModel (clique 4) G, ∀ i, x (e i) ∈ M.bag i) :
    ∃ M : MinorModel (clique 4) G, ∀ i, x i ∈ M.bag i := by
  obtain ⟨M, hM⟩ := h
  refine ⟨{ bag := fun i => M.bag (e.symm i)
            connected := fun i => M.connected (e.symm i)
            disjoint := fun _ _ hne => M.disjoint (fun he => hne (e.symm.injective he))
            contact := by
              intro i j hne
              exact M.contact (show e.symm i ≠ e.symm j from
                fun he => hne (e.symm.injective he)) }, ?_⟩
  intro i
  simpa using hM (e.symm i)

private structure ThreeFan (G : SimpleGraph V) (S : Set V) (d : V) where
  tip : Fin 3 ↪ V
  arm : ∀ i, G.Walk d (tip i)
  path : ∀ i, (arm i).IsPath
  tip_mem : ∀ i, tip i ∈ S
  contact : ∀ i ⦃z⦄, z ∈ (arm i).support → z ∈ S → z = tip i
  intersect : Pairwise (fun i j => ∀ ⦃z⦄, z ∈ (arm i).support → z ∈ (arm j).support → z = d)

private theorem exists_three_fan [Finite V] (conn : IsKConnected 3 G) {S : Set V}
    (hS : 3 ≤ S.ncard) {d : V} (hd : d ∉ S) :
    Nonempty (ThreeFan G S d) := by
  classical
  let W := ({d} : Set V)ᶜ
  let K := G.induce W
  let A : Set W := {v | G.Adj d v.val}
  let B : Set W := {v | v.val ∈ S}
  have hlink : HasDisjointPaths K A B 3 := by
    apply Menger.exists_disjointPaths K A B inferInstance 3
    intro U hU
    by_contra! hcard
    let Z : Set V := Subtype.val '' U
    have hZcard : Z.ncard = U.ncard := Set.ncard_image_of_injective U Subtype.val_injective
    have hdZ : d ∉ Z := by
      rintro ⟨v, _, hv⟩
      exact v.property (Set.mem_singleton_iff.mpr hv)
    obtain ⟨b, hbS, hbZ⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      ((hZcard.trans_lt hcard).trans_le hS)
    have hbd : b ≠ d := fun he => hd (he ▸ hbS)
    obtain ⟨r⟩ := conn.reachable_after_deletion (hZcard.trans_lt hcard)
      ⟨d, hdZ⟩ ⟨b, hbZ⟩
    change (G.induce Zᶜ).Walk _ _ at r
    let r' := r.map (SimpleGraph.Embedding.induce Zᶜ).toHom
    have hr' : ∀ z ∈ r'.support, z ∉ Z := by
      intro z hz
      change z ∈ (r.map (SimpleGraph.Embedding.induce Zᶜ).toHom).support at hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨v, _, rfl⟩ := hz
      exact v.property
    let q := r'.bypass
    have hq : q.IsPath := r'.bypass_isPath
    have hqZ : ∀ z ∈ q.support, z ∉ Z := fun z hz =>
      hr' z (r'.support_bypass_subset_support hz)
    cases he : q with
    | nil => exact (hbd rfl).elim
    | cons hdt t =>
      rw [he] at hq hqZ
      have htW : ∀ z ∈ t.support, z ∈ W := by
        intro z hz
        have hn := (List.nodup_cons.mp hq.support_nodup).1
        exact fun heq => hn ((Set.mem_singleton_iff.mp heq) ▸ hz)
      let w := t.induce W htW
      have hwmap : w.map (SimpleGraph.Embedding.induce W).toHom = t := Walk.map_induce t htW
      have hw : w.IsPath := by
        apply Walk.IsPath.of_map (f := (SimpleGraph.Embedding.induce W).toHom)
        rw [hwmap]
        exact hq.of_cons
      obtain ⟨z, hz, hzU⟩ := hU ⟨_, _, w, hw, hdt, hbS⟩
      have hzw : z.val ∈ t.support :=
        (List.mem_attachWith htW z).mp (Walk.support_induce t htW ▸ hz)
      exact hqZ z.val (List.mem_cons_of_mem _ hzw) ⟨z, hzU, rfl⟩
  obtain ⟨T, hT⟩ := hlink
  let incl : K →g G := ⟨Subtype.val, @fun _ _ h => h⟩
  let full (i : Fin 3) : G.Walk d (T i).last.val :=
    .cons (T i).first_mem ((T i).walk.map incl)
  have hPath (i : Fin 3) : (full i).IsPath := by
    refine ((T i).isPath.map (f := incl) Subtype.val_injective).cons ?_
    rw [Walk.support_map, List.mem_map]
    rintro ⟨v, _, hv⟩
    exact v.property (Set.mem_singleton_iff.mpr hv)
  have hinter : Pairwise (fun i j => ∀ ⦃z⦄, z ∈ (full i).support →
      z ∈ (full j).support → z = d) := by
    intro i j hij z hzi hzj
    by_contra hn
    change z ∈ d :: ((T i).walk.map incl).support at hzi
    change z ∈ d :: ((T j).walk.map incl).support at hzj
    have hi := (List.mem_cons.mp hzi).resolve_left hn
    have hj := (List.mem_cons.mp hzj).resolve_left hn
    rw [Walk.support_map, List.mem_map] at hi hj
    obtain ⟨u, hui, huz⟩ := hi
    obtain ⟨v, hvj, hvz⟩ := hj
    have huv : u = v := Subtype.ext (huz.trans hvz.symm)
    exact Set.disjoint_left.mp (hT hij) hui (huv.symm ▸ hvj)
  have hfirst (i : Fin 3) : ∃ e ∈ S, ∃ he : e ∈ (full i).support,
      ∀ z ∈ S, z ∈ ((full i).takeUntil e he).support → z = e := by
    let : Fintype S := Fintype.ofFinite S
    have hlast : (T i).last.val ∈ S := (T i).last_mem
    obtain ⟨e, heS, he, hfirst⟩ :=
      (full i).exists_mem_support_forall_mem_support_imp_eq S.toFinset
        ⟨(T i).last.val, Finset.mem_filter.mpr
          ⟨Set.mem_toFinset.mpr hlast, (full i).end_mem_support⟩⟩
    exact ⟨e, Set.mem_toFinset.mp heS, he, fun z hz => hfirst z (Set.mem_toFinset.mpr hz)⟩
  choose e heS he hfirst using hfirst
  let P (i : Fin 3) := (full i).takeUntil (e i) (he i)
  have heinj : Function.Injective e := by
    intro i j heq
    by_contra hij
    exact hd ((hinter hij (he i) (heq.symm ▸ he j)) ▸ heS i)
  exact ⟨⟨⟨e, heinj⟩, P, fun i => (hPath i).takeUntil (he i), heS,
    fun i => by intro z hz hzS; exact hfirst i z hzS hz,
    fun _ _ hij _ hz hz' => hinter hij
      (Walk.support_takeUntil_subset_support _ _ hz)
      (Walk.support_takeUntil_subset_support _ _ hz')⟩⟩

private theorem neighbor_count [Finite V] (conn : IsKConnected 3 G) (v : V) :
    2 ≤ (G.neighborSet v).ncard := by
  let A : Set V := {v}
  let B := (A ∪ G.neighborSet v)ᶜ
  by_cases hB : B.Nonempty
  · have hAB : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => hb (Or.inl ha)
    have hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
      rintro a ha b hb hab
      have hav : a = v := ha
      exact hb (Or.inr (hav ▸ hab))
    have hsub : (A ∪ B)ᶜ ⊆ G.neighborSet v := by
      intro z hz
      by_contra hn
      exact hz (Or.inr fun h => h.elim (fun h' => hz (Or.inl h')) hn)
    have h := (conn.2 A B ⟨v, rfl⟩ hB hAB hsep).trans (Set.ncard_le_ncard hsub)
    omega
  · have hAB : A ∪ G.neighborSet v = univ := Set.eq_univ_iff_forall.mpr fun z =>
      Classical.byContradiction fun hz => hB ⟨z, hz⟩
    have h := Set.ncard_union_le A (G.neighborSet v)
    rw [hAB, Set.ncard_univ, show A.ncard = 1 from Set.ncard_singleton _] at h
    have hv := conn.1
    change 3 < Nat.card V at hv
    omega

private theorem cycle_vertex_count [Finite V] {a : V} {C : G.Walk a a} (hC : C.IsCycle) :
    3 ≤ (walkVertices C).ncard := by
  have hinj : Function.Injective (fun i : Fin C.length =>
      (⟨C.getVert i, C.getVert_mem_support i⟩ : walkVertices C)) := by
    intro i j he
    apply Fin.ext
    apply hC.getVert_injOn'
    · have := i.isLt
      simp only [Set.mem_ofPred_eq]
      omega
    · have := j.isLt
      simp only [Set.mem_ofPred_eq]
      omega
    · exact congrArg Subtype.val he
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin, Nat.card_coe_set_eq] at h
  exact hC.three_le_length.trans h

private theorem cycle_position {a z : V} {C : G.Walk a a} (hC : C.IsCycle) (hz : z ∈ C.support) :
    ∃ i : Fin C.length, C.getVert i = z := by
  obtain ⟨i, he, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases hn : i < C.length
  · exact ⟨⟨i, hn⟩, he⟩
  have hlen : 0 < C.length := by have := hC.three_le_length; omega
  have hEq : i = C.length := by omega
  exact ⟨⟨0, hlen⟩, by simpa [hEq] using he⟩

private theorem cycle_pos_injective {a : V} {C : G.Walk a a} (hC : C.IsCycle)
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length)
    (he : C.getVert i = C.getVert j) : i = j :=
  hC.getVert_injOn' (by change i ≤ C.length - 1; omega)
    (by change j ≤ C.length - 1; omega) he

private theorem start_not_mem_tail {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    a ∉ p.support.tail := by
  cases p
  · simp
  · exact (List.nodup_cons.mp hp.support_nodup).1

private theorem path_append_of_intersect {a b c : V} {p : G.Walk a b} {q : G.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ ⦃z⦄, z ∈ p.support → z ∈ q.support → z = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro z hzp hzq
  have he := h hzp (List.mem_of_mem_tail hzq)
  exact start_not_mem_tail hq (he ▸ hzq)

private theorem cycle_append_of_intersect {a b : V} {p : G.Walk a b} {q : G.Walk b a}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : 3 ≤ p.length + q.length)
    (h : ∀ ⦃z⦄, z ∈ p.support → z ∈ q.support → z = a ∨ z = b) : (p.append q).IsCycle := by
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simpa using hlen⟩
  have hnil : ¬ (p.append q).Nil := Walk.not_nil_iff_lt_length.mpr
    (by rw [Walk.length_append]; omega)
  rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hnil, Walk.tail_support_append,
    List.nodup_append']
  refine ⟨hp.support_nodup.tail, hq.support_nodup.tail, ?_⟩
  intro z hz hzq
  rcases h (List.mem_of_mem_tail hz) (List.mem_of_mem_tail hzq) with he | he
  · exact start_not_mem_tail hp (he ▸ hz)
  · exact start_not_mem_tail hq (he ▸ hzq)

/-- Join two arms to the complementary arc of the cycle. Every old cycle
vertex outside the open interval between the two tips survives. -/
private theorem splice_fan {a d : V} {C : G.Walk a a} (hC : C.IsCycle)
    (F : ThreeFan G (walkVertices C) d) (hd : d ∉ C.support)
    {i j : Fin 3} (hij : i ≠ j) {s t : ℕ} (hst : s < t) (ht : t < C.length)
    (hsTip : C.getVert s = F.tip i) (htTip : C.getVert t = F.tip j) :
    ∃ w : G.Walk d d, w.IsCycle ∧
      ∀ k < C.length, k ≤ s ∨ t ≤ k → C.getVert k ∈ w.support := by
  classical
  let l := (walkInterval C t C.length ht.le).copy htTip C.getVert_length
  let r := (walkInterval C 0 s (Nat.zero_le s)).copy C.getVert_zero hsTip
  have hlt : ∀ z, z ∈ l.support ↔
      ∃ k, t ≤ k ∧ k ≤ C.length ∧ C.getVert k = z := by
    intro z
    simp only [l, Walk.support_copy, mem_walkInterval C ht.le le_rfl]
  have hrt : ∀ z, z ∈ r.support ↔ ∃ k, 0 ≤ k ∧ k ≤ s ∧ C.getVert k = z := by
    intro z
    simp only [r, Walk.support_copy, mem_walkInterval C (Nat.zero_le s) (by omega)]
  let p := (F.arm i).reverse.append (F.arm j)
  have hp : p.IsPath := by
    apply path_append_of_intersect (F.path i).reverse (F.path j)
    intro z hz hz'
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact F.intersect hij hz hz'
  let q := l.append r
  have hq : q.IsPath := by
    apply path_append_of_intersect
    · simp only [l, Walk.isPath_copy]
      exact walkInterval_isPath_of_isCycle hC ht.le (Or.inl (by omega))
    · simp only [r, Walk.isPath_copy]
      exact walkInterval_isPath_of_isCycle hC (Nat.zero_le s) (Or.inr (by omega))
    · intro z hz hz'
      obtain ⟨k, htk, hk, e⟩ := (hlt z).mp hz
      obtain ⟨m, _, hms, e'⟩ := (hrt z).mp hz'
      by_cases hkl : k = C.length
      · rw [hkl, Walk.getVert_length] at e
        exact e.symm
      · have he := cycle_pos_injective hC (by omega : k < C.length)
          (by omega : m < C.length) (e.trans e'.symm)
        omega
  have hqsub : ∀ z ∈ q.support, z ∈ C.support := by
    intro z hz
    rcases (Walk.mem_support_append_iff l r).mp hz with hz | hz
    · obtain ⟨k, _, _, he⟩ := (hlt z).mp hz
      exact he ▸ C.getVert_mem_support k
    · obtain ⟨k, _, _, he⟩ := (hrt z).mp hz
      exact he ▸ C.getVert_mem_support k
  have hlen : 3 ≤ p.length + q.length := by
    have hi : 0 < (F.arm i).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (fun h => hd (h.symm ▸ F.tip_mem i)))
    have hj : 0 < (F.arm j).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (fun h => hd (h.symm ▸ F.tip_mem j)))
    have hq0 : 0 < q.length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (F.tip.injective.ne hij.symm))
    rw [show p.length = (F.arm i).length + (F.arm j).length by
      simp only [p, Walk.length_append, Walk.length_reverse]]
    omega
  have hcyc : (p.append q).IsCycle := by
    apply cycle_append_of_intersect hp hq hlen
    intro z hz hzq
    have hzC := hqsub z hzq
    rcases (Walk.mem_support_append_iff (F.arm i).reverse (F.arm j)).mp hz with hz | hz
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      exact Or.inl (F.contact i hz hzC)
    · exact Or.inr (F.contact j hz hzC)
  have hdC : d ∈ (p.append q).support :=
    Walk.support_subset_support_append_left _ _
      (Walk.support_subset_support_append_right _ _ (F.arm j).start_mem_support)
  refine ⟨(p.append q).rotate d hdC, hcyc.rotate hdC, ?_⟩
  intro k hk hks
  apply (Walk.mem_support_rotate_iff _ _ _).mpr
  apply Walk.support_subset_support_append_right
  rcases hks with hks | hks
  · exact Walk.support_subset_support_append_right l r
      ((hrt _).mpr ⟨k, Nat.zero_le k, hks, rfl⟩)
  · exact Walk.support_subset_support_append_left l r
      ((hlt _).mpr ⟨k, hks, hk.le, rfl⟩)


private theorem fan_positions {a d : V} {C : G.Walk a a} (hC : C.IsCycle)
    (F : ThreeFan G (walkVertices C) d) :
    ∃ t : Fin 3 ↪ Fin C.length, ∀ i, C.getVert (t i) = F.tip i := by
  have h (i : Fin 3) := cycle_position hC (F.tip_mem i)
  choose t ht using h
  refine ⟨⟨t, ?_⟩, ht⟩
  intro i j e
  exact F.tip.injective ((ht i).symm.trans ((congrArg (fun k : Fin C.length =>
    C.getVert k) e).trans (ht j)))

private theorem same_block_ordered {L : ℕ} {ι : Type} (t : Fin 3 ↪ Fin L)
    (label : Fin 3 → ι) (h : ¬ Function.Injective label) :
    ∃ i j, (t i).val < (t j).val ∧ label i = label j := by
  classical
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, he, hn⟩ := h
  have hne : (t i).val ≠ (t j).val := fun h => hn (t.injective (Fin.ext h))
  exact (lt_or_gt_of_ne hne).elim (fun h => ⟨i, j, h, he⟩) (fun h => ⟨j, i, h, he.symm⟩)

private theorem extend_cycle_two_marks [Finite V] (conn : IsKConnected 3 G)
    {a d : V} {C : G.Walk a a} (hC : C.IsCycle) {m : ℕ} (hm : m < C.length) (hd : d ∉ C.support) :
    ∃ w : G.Walk a a, w.IsCycle ∧ d ∈ w.support ∧ C.getVert m ∈ w.support := by
  classical
  obtain ⟨F⟩ := exists_three_fan conn (cycle_vertex_count hC) hd
  obtain ⟨t, ht⟩ := fan_positions hC F
  let label (i : Fin 3) : Fin 2 := if (t i).val < m then 0 else 1
  have hn : ¬ Function.Injective label := by
    intro h
    have hc := Nat.card_le_card_of_injective label h
    simp at hc
  obtain ⟨i, j, hij, hlabel⟩ := same_block_ordered t label hn
  have hmRetained : m ≤ (t i).val ∨ (t j).val ≤ m := by
    by_cases hi : (t i).val < m
    · right
      by_contra! hj
      simp [label, hi, show ¬ (t j).val < m by omega] at hlabel
    · exact Or.inl (by omega)
  obtain ⟨w, hw, retain⟩ := splice_fan hC F hd (fun h => by simp [h] at hij) hij (t j).isLt
    (ht i) (ht j)
  have ha : a ∈ w.support := by
    have h := retain 0 (by have := hC.three_le_length; omega) (Or.inl (Nat.zero_le _))
    simpa only [Walk.getVert_zero] using h
  refine ⟨w.rotate a ha, hw.rotate ha, ?_, ?_⟩
  · exact (Walk.mem_support_rotate_iff _ _ _).mpr w.start_mem_support
  · exact (Walk.mem_support_rotate_iff _ _ _).mpr (retain m hm hmRetained)

private theorem three_roots_cycle [Finite V] (conn : IsKConnected 3 G)
    (x : Fin 4 ↪ V) :
    ∃ C : G.Walk (x 0) (x 0), C.IsCycle ∧ x 1 ∈ C.support ∧ x 2 ∈ C.support := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Nonempty V := ⟨x 0⟩
  obtain ⟨a, C, hC⟩ := GM10.exists_cycle_of_two_le_neighbors G (neighbor_count conn)
  obtain ⟨C, hC⟩ : ∃ C : G.Walk (x 0) (x 0), C.IsCycle := by
    by_cases hx : x 0 ∈ C.support
    · exact ⟨C.rotate _ hx, hC.rotate hx⟩
    obtain ⟨w, hw, hx, _⟩ := extend_cycle_two_marks conn hC
      (m := 0) (by have := hC.three_le_length; omega) hx
    exact ⟨w.rotate _ hx, hw.rotate hx⟩
  obtain ⟨C, hC, h₁⟩ : ∃ C : G.Walk (x 0) (x 0), C.IsCycle ∧ x 1 ∈ C.support := by
    by_cases hx : x 1 ∈ C.support
    · exact ⟨C, hC, hx⟩
    obtain ⟨w, hw, hx, _⟩ := extend_cycle_two_marks conn hC
      (m := 0) (by have := hC.three_le_length; omega) hx
    exact ⟨w, hw, hx⟩
  by_cases h₂ : x 2 ∈ C.support
  · exact ⟨C, hC, h₁, h₂⟩
  obtain ⟨m, hm⟩ := cycle_position hC h₁
  obtain ⟨w, hw, hx, hm'⟩ := extend_cycle_two_marks conn hC m.isLt h₂
  exact ⟨w, hw, hm ▸ hm', hx⟩


private def blockStart (m n : ℕ) : Fin 3 → ℕ := ![0, m, n]
private def blockEnd (m n L : ℕ) : Fin 3 → ℕ := ![m, n, L]

private def cycleBlock (m n j : ℕ) : Fin 3 :=
  if j < m then 0 else if j < n then 1 else 2

private theorem cycleBlock_bounds {m n L j : ℕ} (hj : j < L) :
    blockStart m n (cycleBlock m n j) ≤ j ∧ j < blockEnd m n L (cycleBlock m n j) := by
  unfold cycleBlock
  split_ifs <;> simp [blockStart, blockEnd] <;> omega

private theorem same_block_keeps_cuts {m n s t : ℕ} (hmn : m ≤ n)
    (h : cycleBlock m n s = cycleBlock m n t) :
    (m ≤ s ∨ t ≤ m) ∧ (n ≤ s ∨ t ≤ n) := by
  unfold cycleBlock at h
  split_ifs at h <;> simp_all <;> omega

/-- When all three half-open cycle blocks receive a tip, the blocks and the
union of the fan arms short of their tips are a four-clique model. -/
private theorem rooted_of_distinct_tip_blocks {a d : V} {C : G.Walk a a} (hC : C.IsCycle)
    {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n < C.length)
    (F : ThreeFan G (walkVertices C) d) (hd : d ∉ C.support)
    (tips : ∀ i : Fin 3, ∃ j k, blockStart m n i ≤ k ∧ k < blockEnd m n C.length i ∧
      C.getVert k = F.tip j) :
    ∃ M : MinorModel (clique 4) G,
      a ∈ M.bag 0 ∧ C.getVert m ∈ M.bag 1 ∧ C.getVert n ∈ M.bag 2 ∧ d ∈ M.bag 3 := by
  let first := blockStart m n
  let last := blockEnd m n C.length
  have hstep (i : Fin 3) : first i ≤ last i - 1 := by
    fin_cases i <;> simp [first, last, blockStart, blockEnd] <;> omega
  have hlast (i : Fin 3) : last i ≤ C.length := by
    fin_cases i <;> simp [last, blockEnd] <;> omega
  have hpos (i : Fin 3) : 0 < last i := by
    fin_cases i <;> simp [last, blockEnd] <;> omega
  let p (i : Fin 3) := walkInterval C (first i) (last i - 1) (hstep i)
  let A (i : Fin 3) := walkVertices (p i)
  have hA (i : Fin 3) (z : V) : z ∈ A i ↔
      ∃ k, first i ≤ k ∧ k < last i ∧ C.getVert k = z := by
    change z ∈ (walkInterval C (first i) (last i - 1) (hstep i)).support ↔ _
    rw [mem_walkInterval C (hstep i) (by have := hlast i; omega)]
    simp only [Nat.le_sub_one_iff_lt (hpos i)]
  have hAC (i : Fin 3) : A i ⊆ walkVertices C := by
    intro z hz
    obtain ⟨k, _, _, he⟩ := (hA i z).mp hz
    exact he ▸ C.getVert_mem_support k
  have hAdis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨k, hik, hki, he⟩ := (hA i z).mp hz
    obtain ⟨l, hjl, hlj, he'⟩ := (hA j z).mp hz'
    have eq := cycle_pos_injective hC (hki.trans_le (hlast i))
      (hlj.trans_le (hlast j)) (he.trans he'.symm)
    subst l
    fin_cases i <;> fin_cases j <;>
      simp [first, last, blockStart, blockEnd] at * <;> omega
  let D := ⋃ j, walkVertices (F.arm j).dropLast
  have hD : d ∈ D := Set.mem_iUnion.mpr ⟨(0 : Fin 3), Walk.start_mem_support _⟩
  have hDconn : (G.induce D).Connected := by
    apply G.induce_connected_of_patches _ hD
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    exact ⟨_, Set.subset_iUnion (fun j => walkVertices (F.arm j).dropLast) j,
      Walk.start_mem_support _, hj, (F.arm j).dropLast.connected_induce_support.preconnected _ _⟩
  have harm (j : Fin 3) : ¬ (F.arm j).Nil :=
    Walk.not_nil_of_ne (fun h => hd (h.symm ▸ F.tip_mem j))
  have hDdis : Disjoint (walkVertices C) D := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz'
    change z ∈ (F.arm j).dropLast.support at hj
    have hconc := (F.arm j).support_dropLast_concat (harm j)
    have hin : z ∈ (F.arm j).support := hconc ▸ List.mem_append_left _ hj
    have he := F.contact j hin hz
    have hnd := (List.nodup_append'.mp (hconc ▸ (F.path j).support_nodup)).2.2
    exact hnd (he ▸ hj) (by simp)
  have hDedge (i : Fin 3) : ∃ u ∈ A i, ∃ v ∈ D, G.Adj u v := by
    obtain ⟨j, k, hle, hlt, he⟩ := tips i
    exact ⟨F.tip j, (hA i _).mpr ⟨k, hle, hlt, he⟩, (F.arm j).penultimate,
      Set.mem_iUnion.mpr ⟨j, Walk.end_mem_support _⟩,
      ((F.arm j).adj_penultimate (harm j)).symm⟩
  have hv₀ : a ∈ A 0 := (hA 0 _).mpr ⟨0, Nat.zero_le _, hm, C.getVert_zero⟩
  have hv₁ : C.getVert m ∈ A 1 := (hA 1 _).mpr ⟨m, le_rfl, hmn, rfl⟩
  have hv₂ : C.getVert n ∈ A 2 := (hA 2 _).mpr ⟨n, le_rfl, hn, rfl⟩
  have e01 : G.Adj (C.getVert (m - 1)) (C.getVert m) := by
    simpa only [show m - 1 + 1 = m by omega] using C.adj_getVert_succ (i := m - 1) (by omega)
  have e12 : G.Adj (C.getVert (n - 1)) (C.getVert n) := by
    simpa only [show n - 1 + 1 = n by omega] using C.adj_getVert_succ (i := n - 1) (by omega)
  have e02 : G.Adj a (C.getVert (C.length - 1)) := (C.adj_penultimate hC.not_nil).symm
  let bag : Fin 4 → Set V := ![A 0, A 1, A 2, D]
  have hordered {i j : Fin 4} (hij : i < j) :
      Disjoint (bag i) (bag j) ∧ ∃ u ∈ bag i, ∃ v ∈ bag j, G.Adj u v := by
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨hAdis (by decide), _, (hA 0 _).mpr ⟨m - 1, Nat.zero_le _,
        by change m - 1 < m; omega, rfl⟩, _, hv₁, e01⟩
    · exact ⟨hAdis (by decide), _, hv₀, _,
        (hA 2 _).mpr ⟨C.length - 1, by change n ≤ C.length - 1; omega,
          by change C.length - 1 < C.length; omega, rfl⟩, e02⟩
    · exact ⟨hDdis.mono_left (hAC 0), hDedge 0⟩
    · exact ⟨hAdis (by decide), _,
        (hA 1 _).mpr ⟨n - 1, by change m ≤ n - 1; omega,
          by change n - 1 < n; omega, rfl⟩, _, hv₂, e12⟩
    · exact ⟨hDdis.mono_left (hAC 1), hDedge 1⟩
    · exact ⟨hDdis.mono_left (hAC 2), hDedge 2⟩
  refine ⟨⟨bag, ?_, ?_, ?_⟩, hv₀, hv₁, hv₂, hD⟩
  · intro i
    fin_cases i
    · exact (p 0).connected_induce_support
    · exact (p 1).connected_induce_support
    · exact (p 2).connected_induce_support
    · exact hDconn
  · intro i j hij
    exact (lt_or_gt_of_ne hij).elim (fun h => (hordered h).1) (fun h => (hordered h).1.symm)
  · intro i j e
    rcases lt_or_gt_of_ne ((top_adj i j).mp e) with h | h
    · exact (hordered h).2
    · obtain ⟨u, hu, v, hv, hadj⟩ := (hordered h).2
      exact ⟨v, hv, u, hu, hadj.symm⟩

/-- Three-connectivity supplies a cycle through the four roots or a
four-clique model rooted at them (the fan step of FMW Theorem 8). -/
theorem rooted_minor_or_cycle [Finite V] (conn : IsKConnected 3 G) (x : Fin 4 ↪ V) :
    (∃ M : MinorModel (clique 4) G, ∀ i, x i ∈ M.bag i) ∨
      ∃ w : G.Walk (x 0) (x 0), w.IsCycle ∧ ∀ i, x i ∈ w.support := by
  classical
  obtain ⟨C, hC, h₁, h₂⟩ := three_roots_cycle conn x
  by_cases h₃ : x 3 ∈ C.support
  · right
    exact ⟨C, hC, fun i => by
      fin_cases i
      · exact C.start_mem_support
      · exact h₁
      · exact h₂
      · exact h₃⟩
  obtain ⟨u, hu⟩ := cycle_position hC h₁
  obtain ⟨v, hv⟩ := cycle_position hC h₂
  have hu0 : 0 < (u : ℕ) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Walk.getVert_zero] at hu
    exact (by decide : (0 : Fin 4) ≠ 1) (x.injective hu)
  have hv0 : 0 < (v : ℕ) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Walk.getVert_zero] at hv
    exact (by decide : (0 : Fin 4) ≠ 2) (x.injective hv)
  have hne : (u : ℕ) ≠ (v : ℕ) := by
    intro he
    have e : x 1 = x 2 := hu.symm.trans ((congrArg C.getVert he).trans hv)
    exact (by decide : (1 : Fin 4) ≠ 2) (x.injective e)
  let m := min (u : ℕ) (v : ℕ)
  let n := max (u : ℕ) (v : ℕ)
  have hm : 0 < m := by dsimp [m]; omega
  have hmn : m < n := by dsimp [m, n]; omega
  have hn : n < C.length := by dsimp [n]; exact max_lt u.isLt v.isLt
  obtain ⟨F⟩ := exists_three_fan conn (cycle_vertex_count hC) h₃
  obtain ⟨t, ht⟩ := fan_positions hC F
  let label (i : Fin 3) := cycleBlock m n (t i)
  by_cases hinj : Function.Injective label
  · left
    have hsurj := Finite.surjective_of_injective hinj
    obtain ⟨M, hM₀, hM₁, hM₂, hM₃⟩ :=
      rooted_of_distinct_tip_blocks hC hm hmn hn F h₃ (fun i => by
        obtain ⟨j, hj⟩ := hsurj i
        have h := cycleBlock_bounds (m := m) (n := n) (t j).isLt
        change cycleBlock m n (t j) = i at hj
        rw [hj] at h
        exact ⟨j, t j, h.1, h.2, ht j⟩)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hM₁' : x 1 ∈ M.bag 1 := by simpa [m, min_eq_left hlt.le, hu] using hM₁
      have hM₂' : x 2 ∈ M.bag 2 := by simpa [n, max_eq_right hlt.le, hv] using hM₂
      exact ⟨M, fun i => by
        fin_cases i
        · exact hM₀
        · exact hM₁'
        · exact hM₂'
        · exact hM₃⟩
    · have hM₁' : x 2 ∈ M.bag 1 := by simpa [m, min_eq_right hlt.le, hv] using hM₁
      have hM₂' : x 1 ∈ M.bag 2 := by simpa [n, max_eq_left hlt.le, hu] using hM₂
      apply rooted_minor_reindex (Equiv.swap (1 : Fin 4) 2)
      exact ⟨M, fun i => by
        fin_cases i
        · exact hM₀
        · exact hM₁'
        · exact hM₂'
        · exact hM₃⟩
  · right
    obtain ⟨i, j, hij, hlabel⟩ := same_block_ordered t label hinj
    have hretain := same_block_keeps_cuts hmn.le
      (show cycleBlock m n (t i) = cycleBlock m n (t j) from hlabel)
    obtain ⟨w, hw, hret⟩ := splice_fan hC F h₃ (fun h => by simp [h] at hij) hij (t j).isLt
      (ht i) (ht j)
    have hbase : x 0 ∈ w.support := by
      have h := hret 0 (by have := hC.three_le_length; omega) (Or.inl (Nat.zero_le _))
      simpa only [Walk.getVert_zero] using h
    have huv : ((u : ℕ) = m ∧ (v : ℕ) = n) ∨ ((u : ℕ) = n ∧ (v : ℕ) = m) := by
      dsimp [m, n]
      omega
    have hak : x 1 ∈ w.support := hu ▸ hret u u.isLt (huv.elim
      (fun h => h.1.symm ▸ hretain.1) (fun h => h.1.symm ▸ hretain.2))
    have hbk : x 2 ∈ w.support := hv ▸ hret v v.isLt (huv.elim
      (fun h => h.2.symm ▸ hretain.2) (fun h => h.2.symm ▸ hretain.1))
    refine ⟨w.rotate (x 0) hbase, hw.rotate hbase, fun k => (Walk.mem_support_rotate_iff _ _ _).mpr ?_⟩
    fin_cases k
    · exact hbase
    · exact hak
    · exact hbk
    · exact w.start_mem_support

end Paper2.ExtBridges
