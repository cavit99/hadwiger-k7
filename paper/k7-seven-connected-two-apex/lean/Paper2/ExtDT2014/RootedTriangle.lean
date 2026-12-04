module

public import Paper2.Basic
import GraphMinor.GM10.TangleLemmas
import GraphMinor.HP25.Lemma33

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor Set SimpleGraph

variable {V E : Type} {H : Hypergraph V E}

private theorem support_subset_vertices {a b : V} (w : H.skeleton.Walk a b)
    (ha : a ∈ H.vertexSet) : {x | x ∈ w.support} ⊆ H.vertexSet := by
  induction w with
  | nil => simpa only [Walk.support_nil, List.mem_singleton, ofPred_eq_eq_singleton, singleton_subset_iff]
  | @cons a b c hab q ih =>
    intro x hx
    change x ∈ (q.cons hab).support at hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · obtain ⟨_, e, _, hb⟩ := hab
      exact ih (H.vertex_mem_of_inc hb) hx

private structure TriangleArms (H : Hypergraph V E) (r : Fin 3 → V) (m : V) where
  bag : Fin 3 → Set V
  inside : ∀ i, bag i ⊆ H.vertexSet \ {m}
  preconnected : ∀ i, (H.skeleton.induce (bag i)).Preconnected
  root : ∀ i, (r i = m ∧ bag i = ∅) ∨ r i ∈ bag i
  disjoint : Pairwise (fun i j => Disjoint (bag i) (bag j))
  contact : ∀ i, (bag i).Nonempty → ∃ x ∈ bag i, H.skeleton.Adj m x

private noncomputable def pathArm {m a : V} (p : H.skeleton.Walk m a) : Set V := by
  classical
  exact if m = a then ∅ else {x | x ∈ p.support.tail}

private theorem pathArm_subset_support {m a : V} (p : H.skeleton.Walk m a) :
    pathArm p ⊆ {x | x ∈ p.support} := by
  classical
  unfold pathArm
  split
  · exact empty_subset _
  · exact fun _ h => List.mem_of_mem_tail h

private theorem pathArm_properties {m a : V} (p : H.skeleton.Walk m a)
    (hp : p.IsPath) (hm : m ∈ H.vertexSet) :
    pathArm p ⊆ H.vertexSet \ {m} ∧ (H.skeleton.induce (pathArm p)).Preconnected ∧
      (a = m ∧ pathArm p = ∅ ∨ a ∈ pathArm p) ∧
      ((pathArm p).Nonempty → ∃ x ∈ pathArm p, H.skeleton.Adj m x) := by
  classical
  by_cases hma : m = a
  · have he : pathArm p = ∅ := by simp [pathArm, hma]
    rw [he]
    exact ⟨empty_subset _, fun x => (notMem_empty x.val x.2).elim,
      Or.inl ⟨hma.symm, rfl⟩, fun ⟨x, hx⟩ => (notMem_empty x hx).elim⟩
  · have hn : ¬ p.Nil := fun h => hma h.eq
    have he : pathArm p = {x | x ∈ p.support.tail} := by simp [pathArm, hma]
    rw [he]
    refine ⟨?_, ?_, Or.inr (p.end_mem_tail_support_of_ne hma), ?_⟩
    · intro x hx
      refine ⟨support_subset_vertices p hm (List.mem_of_mem_tail hx), ?_⟩
      rintro rfl
      have hnd := hp.support_nodup
      rw [← p.cons_tail_support] at hnd
      exact hnd.notMem hx
    · rw [← p.support_tail_of_not_nil hn]
      exact p.tail.connected_induce_support.preconnected
    · exact fun _ => ⟨p.snd, p.snd_mem_tail_support hn, p.adj_snd hn⟩

private theorem exists_triangleArms (r : Fin 3 → V) (hr : ∀ i, r i ∈ H.vertexSet)
    (h01 : H.skeleton.Reachable (r 0) (r 1))
    (h20 : H.skeleton.Reachable (r 2) (r 0)) :
    ∃ m ∈ H.vertexSet, Nonempty (TriangleArms H r m) := by
  classical
  obtain ⟨p, hp⟩ := h01.exists_isPath
  obtain ⟨q⟩ := h20
  obtain ⟨m, hm, t, _, ht, _⟩ := HP25.exists_first_hit {x | x ∈ p.support} q p.start_mem_support
  have hmH := support_subset_vertices p (hr 0) hm
  let a := (p.takeUntil m hm).reverse
  let b := p.dropUntil m hm
  let c := t.bypass.reverse
  let P : (i : Fin 3) → H.skeleton.Walk m (r i) := fun i =>
    Fin.cases a (Fin.cases b (Fin.cases c (fun j => Fin.elim0 j))) i
  have hP (i : Fin 3) : (P i).IsPath := by
    fin_cases i
    · exact (hp.takeUntil hm).reverse
    · exact hp.dropUntil hm
    · exact t.bypass_isPath.reverse
  have hsplit : ((p.takeUntil m hm).append (p.dropUntil m hm)).IsPath := by
    rwa [p.take_spec hm]
  have ha {x : V} (hx : x ∈ a.support) : x ∈ (p.takeUntil m hm).support := by
    simpa [a, Walk.support_reverse] using hx
  have hb {x : V} (hx : x ∈ b.support) : x ∈ p.support :=
    p.support_dropUntil_subset_support hm hx
  have hc {x : V} (hx : x ∈ c.support) (hne : x ≠ m) : x ∉ p.support := by
    have hx' : x ∈ t.bypass.support := by simpa [c, Walk.support_reverse] using hx
    exact ht x (t.support_bypass_subset_support hx') hne
  have hab : Disjoint (pathArm a) (pathArm b) := by
    refine Set.disjoint_left.mpr fun x hxa hxb => ?_
    have hx := HP25.eq_of_mem_append_path hsplit (ha (pathArm_subset_support a hxa))
      (pathArm_subset_support b hxb)
    exact (pathArm_properties a (hP 0) hmH).1 hxa |>.2 hx
  have hac : Disjoint (pathArm a) (pathArm c) := by
    refine Set.disjoint_left.mpr fun x hxa hxc => ?_
    exact hc (pathArm_subset_support c hxc) ((pathArm_properties c (hP 2) hmH).1 hxc).2
      (p.support_takeUntil_subset_support hm (ha (pathArm_subset_support a hxa)))
  have hbc : Disjoint (pathArm b) (pathArm c) := by
    refine Set.disjoint_left.mpr fun x hxb hxc => ?_
    exact hc (pathArm_subset_support c hxc) ((pathArm_properties c (hP 2) hmH).1 hxc).2
      (hb (pathArm_subset_support b hxb))
  refine ⟨m, hmH, ⟨⟨fun i => pathArm (P i), ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact fun i => (pathArm_properties _ (hP i) hmH).1
  · exact fun i => (pathArm_properties _ (hP i) hmH).2.1
  · exact fun i => (pathArm_properties _ (hP i) hmH).2.2.1
  · intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | exact hab | exact hab.symm | exact hac |
        exact hac.symm | exact hbc | exact hbc.symm
  · exact fun i => (pathArm_properties _ (hP i) hmH).2.2.2

private theorem singleton_connected (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let a : ↥({v} : Set V) := ⟨v, rfl⟩
  refine ⟨a, fun b => ?_⟩
  have he : b = a := Subtype.ext b.2
  rw [he]

private theorem insert_connected {G : SimpleGraph V} {B : Set V} {u v : V}
    (hB : (G.induce B).Preconnected) (hv : v ∈ B) (hadj : G.Adj u v) :
    (G.induce (insert u B)).Connected := by
  rw [← singleton_union]
  exact connected_induce_union (singleton_connected G u).preconnected hB rfl hv hadj

private theorem triangle_of_arm_contact {r : Fin 3 → V} {m : V} (C : TriangleArms H r m)
    (hm : m ∈ H.vertexSet) {i j : Fin 3} (hij : i ≠ j)
    {x y : V} (hx : x ∈ C.bag i) (hy : y ∈ C.bag j) (hxy : H.skeleton.Adj x y) :
    ∃ M : MinorModel (⊤ : SimpleGraph (Fin 3)) H.skeleton,
      (∀ l, M.bag l ⊆ H.vertexSet) ∧ ∀ l, r l ∈ M.bag l := by
  classical
  let k : Fin 3 := ⟨3 - i.val - j.val, by
    have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega⟩
  have hk₁ : k ≠ i := by
    intro h
    have hval := congrArg Fin.val h
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    change 3 - i.val - j.val = i.val at hval
    omega
  have hk₂ : k ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    change 3 - i.val - j.val = j.val at hval
    omega
  have hcases (l : Fin 3) (hl : l ≠ k) : l = i ∨ l = j := by
    by_contra! h
    have hval₁ : l.val ≠ i.val := fun he => h.1 (Fin.ext he)
    have hval₂ : l.val ≠ j.val := fun he => h.2 (Fin.ext he)
    have hval₃ : l.val ≠ k.val := fun he => hl (Fin.ext he)
    have hne₁ : k.val ≠ i.val := fun he => hk₁ (Fin.ext he)
    have hne₂ : k.val ≠ j.val := fun he => hk₂ (Fin.ext he)
    have hne₃ : i.val ≠ j.val := fun he => hij (Fin.ext he)
    omega
  let B (l : Fin 3) := if l = k then insert m (C.bag l) else C.bag l
  have hsub (l : Fin 3) : C.bag l ⊆ B l := by
    intro z hz
    change z ∈ if l = k then insert m (C.bag l) else C.bag l
    split
    · exact mem_insert_of_mem m hz
    · exact hz
  have hmB : m ∈ B k := by simp [B]
  have hnonempty (l : Fin 3) (hl : l ≠ k) : (C.bag l).Nonempty := by
    rcases hcases l hl with rfl | rfl
    · exact ⟨x, hx⟩
    · exact ⟨y, hy⟩
  refine ⟨⟨B, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro l
    change (H.skeleton.induce (if l = k then insert m (C.bag l) else C.bag l)).Connected
    by_cases hl : l = k
    · rw [ite_eq_left hl]
      by_cases he : C.bag l = ∅
      · rw [he, insert_empty_eq]
        exact singleton_connected H.skeleton m
      · obtain ⟨v, hv, hmv⟩ := C.contact l (nonempty_iff_ne_empty.mpr he)
        exact insert_connected (C.preconnected l) hv hmv
    · rw [ite_eq_right hl]
      obtain ⟨v, hv⟩ := hnonempty l hl
      exact (H.skeleton.induce (C.bag l)).connected_iff_exists_forall_reachable.mpr
        ⟨⟨v, hv⟩, C.preconnected l ⟨v, hv⟩⟩
  · intro l s hls
    apply Set.disjoint_left.mpr
    intro z hz hzs
    by_cases hl : l = k
    · have hs : s ≠ k := fun hs => hls (hl.trans hs.symm)
      have hzs' : z ∈ C.bag s := by simpa [B, hs] using hzs
      have hz' : z ∈ C.bag l := by
        have hzNe : z ≠ m := (C.inside s hzs').2
        simpa [B, hl, hzNe] using hz
      exact Set.disjoint_left.mp (C.disjoint hls) hz' hzs'
    · have hz' : z ∈ C.bag l := by simpa [B, hl] using hz
      have hzs' : z ∈ C.bag s := by
        have hzNe : z ≠ m := (C.inside l hz').2
        by_cases hs : s = k <;> simpa [B, hs, hzNe] using hzs
      exact Set.disjoint_left.mp (C.disjoint hls) hz' hzs'
  · intro l s hls
    have hls : l ≠ s := hls
    by_cases hl : l = k
    · subst l
      obtain ⟨z, hz, hmz⟩ := C.contact s (hnonempty s hls.symm)
      exact ⟨m, hmB, z, hsub s hz, hmz⟩
    · by_cases hs : s = k
      · subst s
        obtain ⟨z, hz, hmz⟩ := C.contact l (hnonempty l hl)
        exact ⟨z, hsub l hz, m, hmB, hmz.symm⟩
      · rcases hcases l hl with hli | hlj <;> rcases hcases s hs with hsi | hsj
        · exact (hls (hli.trans hsi.symm)).elim
        · exact ⟨x, hli.symm ▸ hsub i hx, y, hsj.symm ▸ hsub j hy, hxy⟩
        · exact ⟨y, hlj.symm ▸ hsub j hy, x, hsi.symm ▸ hsub i hx, hxy.symm⟩
        · exact (hls (hlj.trans hsj.symm)).elim
  · intro l z hz
    by_cases hl : l = k
    · rcases (show z ∈ insert m (C.bag l) by simpa [B, hl] using hz) with rfl | hz'
      · exact hm
      · exact (C.inside l hz').1
    · exact (C.inside l (by simpa [B, hl] using hz)).1
  · intro l
    rcases C.root l with ⟨he, hempty⟩ | hroot
    · have hl : l = k := by
        by_contra h
        exact (hnonempty l h).ne_empty hempty
      rw [he, hl]
      exact hmB
    · exact hsub l hroot

private noncomputable def TriangleArms.extend {r : Fin 3 → V} {m x y : V}
    (C : TriangleArms H r m) (i : Fin 3)
    (hx : x ∈ C.bag i) (hy : y ∈ H.vertexSet \ {m}) (hout : y ∉ ⋃ j, C.bag j)
    (hxy : H.skeleton.Adj x y) : TriangleArms H r m := by
  classical
  have hnin (j : Fin 3) : y ∉ C.bag j := fun h => hout (mem_iUnion.mpr ⟨j, h⟩)
  let B := Function.update C.bag i (insert y (C.bag i))
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simpa [B] using insert_subset hy (C.inside i)
    · simpa [B, Function.update_of_ne h] using C.inside j
  · intro j
    by_cases h : j = i
    · subst j
      rw [show B i = insert y (C.bag i) from Function.update_self ..]
      exact (insert_connected (C.preconnected i) hx hxy.symm).preconnected
    · rw [show B j = C.bag j from Function.update_of_ne h ..]
      exact C.preconnected j
  · intro j
    by_cases h : j = i
    · subst j
      rcases C.root i with ⟨_, hempty⟩ | hr
      · exact ((Set.Nonempty.ne_empty ⟨x, hx⟩) hempty).elim
      · exact Or.inr (by simp [B, hr])
    · simpa [B, Function.update_of_ne h] using C.root j
  · intro j l hjl
    apply Set.disjoint_left.mpr
    intro z hz hzl
    by_cases hj : j = i
    · subst j
      have hzl' : z ∈ C.bag l := by simpa [B, Function.update_of_ne hjl.symm] using hzl
      have hz' : z ∈ C.bag i := by have hn : z ≠ y := fun h => hnin l (h ▸ hzl'); simpa [B, hn] using hz
      exact Set.disjoint_left.mp (C.disjoint hjl) hz' hzl'
    · have hz' : z ∈ C.bag j := by simpa [B, Function.update_of_ne hj] using hz
      have hzl' : z ∈ C.bag l := by
        have hn : z ≠ y := fun h => hnin j (h ▸ hz')
        by_cases hl : l = i
        · subst l
          simpa [B, hn] using hzl
        · simpa [B, Function.update_of_ne hl] using hzl
      exact Set.disjoint_left.mp (C.disjoint hjl) hz' hzl'
  · intro j hj
    by_cases h : j = i
    · subst j
      obtain ⟨z, hz, hadj⟩ := C.contact i ⟨x, hx⟩
      exact ⟨z, by simp [B, hz], hadj⟩
    · simpa [B, Function.update_of_ne h] using C.contact j (by simpa [B, Function.update_of_ne h] using hj)

private theorem exists_closed_arm_labels {r : Fin 3 → V} {m : V}
    (C : TriangleArms H r m) (hm : m ∈ H.vertexSet)
    (hno : ¬ ∃ M : MinorModel (⊤ : SimpleGraph (Fin 3)) H.skeleton,
      (∀ i, M.bag i ⊆ H.vertexSet) ∧ ∀ i, r i ∈ M.bag i) :
    ∃ label : V → Fin 3, (∀ i, r i = m ∨ label (r i) = i) ∧
      ∀ x y, x ≠ m → y ≠ m → H.skeleton.Adj x y → label x = label y := by
  classical
  let cover (A : TriangleArms H r m) := ⋃ i, A.bag i
  have hf : (cover '' (univ : Set (TriangleArms H r m))).Finite :=
    H.vertexSet_finite.powerset.subset (by
      rintro _ ⟨A, _, rfl⟩
      exact iUnion_subset fun i _ hx => (A.inside i hx).1)
  obtain ⟨A, _, hmax⟩ := Set.Finite.exists_maximalFor' cover univ hf ⟨C, trivial⟩
  have hclosed (i : Fin 3) {x y : V} (hx : x ∈ A.bag i) (hym : y ≠ m)
      (hxy : H.skeleton.Adj x y) : y ∈ A.bag i := by
    by_cases hy : y ∈ cover A
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      by_cases hij : i = j
      · exact hij.symm ▸ hj
      · exact (hno (triangle_of_arm_contact A hm hij hx hj hxy)).elim
    · have hyH : y ∈ H.vertexSet := by
        obtain ⟨_, e, _, h⟩ := hxy
        exact H.vertex_mem_of_inc h
      let D := A.extend i hx ⟨hyH, hym⟩ hy hxy
      have hle : cover A ⊆ cover D := by
        intro z hz
        obtain ⟨j, hj⟩ := mem_iUnion.mp hz
        apply mem_iUnion.mpr
        refine ⟨j, ?_⟩
        by_cases he : j = i
        · subst j
          simpa [D, TriangleArms.extend] using (mem_insert_of_mem y hj)
        · simpa [D, TriangleArms.extend, Function.update_of_ne he] using hj
      have hyD : y ∈ cover D := mem_iUnion.mpr ⟨i, by simp [D, TriangleArms.extend]⟩
      exact (hy (hmax (mem_univ D) hle hyD)).elim
  let label (x : V) : Fin 3 := if h : ∃ i, x ∈ A.bag i then h.choose else 0
  have hlabel (i : Fin 3) {x : V} (hx : x ∈ A.bag i) : label x = i := by
    have h : ∃ j, x ∈ A.bag j := ⟨i, hx⟩
    simp only [label, dite_eq_left h]
    by_contra hne
    exact Set.disjoint_left.mp (A.disjoint hne) h.choose_spec hx
  refine ⟨label, fun i => (A.root i).imp And.left (hlabel i), ?_⟩
  intro x y hxm hym hxy
  by_cases hx : ∃ i, x ∈ A.bag i
  · obtain ⟨i, hi⟩ := hx
    exact (hlabel i hi).trans (hlabel i (hclosed i hi hym hxy)).symm
  · have hy : ¬ ∃ j, y ∈ A.bag j :=
      fun ⟨j, hj⟩ => hx ⟨j, hclosed j hj hxm hxy.symm⟩
    simp [label, hx, hy]

private theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem tripartition_of_labels {r : Fin 3 → V} {m : V} (hm : m ∈ H.vertexSet)
    (hr : ∀ i, r i ∈ H.vertexSet) (label : V → Fin 3)
    (hroot : ∀ i, r i = m ∨ label (r i) = i)
    (hadj : ∀ x y, x ≠ m → y ≠ m → H.skeleton.Adj x y → label x = label y) :
    ∃ P : Fin 3 → Hypergraph V E, (∀ i, P i ≤ H ∧ r i ∈ (P i).vertexSet) ∧
      P 0 ∪ P 1 ∪ P 2 = H ∧
      ∀ i j, i ≠ j → (P i ∩ P j).vertexSet = {m} ∧ (P i ∩ P j).edgeSet = ∅ := by
  classical
  let part (e : E) : Fin 3 :=
    if h : ∃ x, H.Inc e x ∧ x ≠ m then label h.choose else 0
  have hp {e : E} {x : V} (hx : H.Inc e x) : x = m ∨ label x = part e := by
    by_cases hxm : x = m
    · exact Or.inl hxm
    · have h : ∃ y, H.Inc e y ∧ y ≠ m := ⟨x, hx, hxm⟩
      refine Or.inr ?_
      simp only [part, dite_eq_left h]
      by_cases he : x = h.choose
      · rw [he]
      · exact hadj x h.choose hxm h.choose_spec.2 ⟨he, e, hx, h.choose_spec.1⟩
  let P (i : Fin 3) : Hypergraph V E :=
    { vertexSet := {x ∈ H.vertexSet | x = m ∨ label x = i}
      edgeSet := {e ∈ H.edgeSet | part e = i}
      Inc := fun e x => H.Inc e x ∧ part e = i
      vertex_mem_of_inc := fun _ _ h => ⟨H.vertex_mem_of_inc h.1, (hp h.1).imp_right (·.trans h.2)⟩
      edge_mem_of_inc := fun _ _ h => ⟨H.edge_mem_of_inc h.1, h.2⟩
      vertexSet_finite := H.vertexSet_finite.subset (sep_subset _ _)
      edgeSet_finite := H.edgeSet_finite.subset (sep_subset _ _) }
  have hle (i : Fin 3) : P i ≤ H := by
    refine ⟨sep_subset _ _, sep_subset _ _, fun e he => ?_⟩
    ext x
    exact ⟨fun hx => ⟨hx, he.2⟩, And.left⟩
  refine ⟨P, fun i => ⟨hle i, hr i, hroot i⟩, ?_, ?_⟩
  · refine GM10.eq_of_le_of_vertexSet_eq_of_edgeSet_eq
      (GM10.union_le (GM10.union_le (hle 0) (hle 1)) (hle 2)) le_rfl ?_ ?_
    · ext x
      refine ⟨fun hx => ((GM10.union_le (GM10.union_le (hle 0) (hle 1)) (hle 2)).vertexSet_subset hx), fun hx => ?_⟩
      have h : x ∈ (P (label x)).vertexSet := ⟨hx, Or.inr rfl⟩
      rcases fin_three_cases (label x) with hl | hl | hl
      · exact Or.inl (Or.inl (hl ▸ h))
      · exact Or.inl (Or.inr (hl ▸ h))
      · exact Or.inr (hl ▸ h)
    · ext e
      refine ⟨fun he => ((GM10.union_le (GM10.union_le (hle 0) (hle 1)) (hle 2)).edgeSet_subset he), fun he => ?_⟩
      have h : e ∈ (P (part e)).edgeSet := ⟨he, rfl⟩
      rcases fin_three_cases (part e) with hl | hl | hl
      · exact Or.inl (Or.inl (hl ▸ h))
      · exact Or.inl (Or.inr (hl ▸ h))
      · exact Or.inr (hl ▸ h)
  · intro i j hij
    constructor
    · ext x
      constructor
      · rintro ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
        exact hx.elim id (fun h => hy.elim id (fun g => (hij (h.symm.trans g)).elim))
      · rintro rfl
        exact ⟨⟨hm, Or.inl rfl⟩, ⟨hm, Or.inl rfl⟩⟩
    · exact eq_empty_of_forall_notMem fun _ ⟨⟨_, h⟩, ⟨_, g⟩⟩ => hij (h.symm.trans g)

/-- Three connected roots have either a rooted triangle model or a partition
of the entire hypergraph into three pieces meeting at one common vertex. -/
theorem rootedTriangle_or_tripartition (r : Fin 3 → V) (hr : ∀ i, r i ∈ H.vertexSet)
    (h01 : H.skeleton.Reachable (r 0) (r 1)) (h20 : H.skeleton.Reachable (r 2) (r 0)) :
    (∃ M : MinorModel (⊤ : SimpleGraph (Fin 3)) H.skeleton,
      (∀ i, M.bag i ⊆ H.vertexSet) ∧ ∀ i, r i ∈ M.bag i) ∨
    ∃ m ∈ H.vertexSet, ∃ P : Fin 3 → Hypergraph V E,
      (∀ i, P i ≤ H ∧ r i ∈ (P i).vertexSet) ∧ P 0 ∪ P 1 ∪ P 2 = H ∧
        ∀ i j, i ≠ j → (P i ∩ P j).vertexSet = {m} ∧ (P i ∩ P j).edgeSet = ∅ := by
  classical
  by_cases h : ∃ M : MinorModel (⊤ : SimpleGraph (Fin 3)) H.skeleton,
      (∀ i, M.bag i ⊆ H.vertexSet) ∧ ∀ i, r i ∈ M.bag i
  · exact Or.inl h
  · obtain ⟨m, hm, ⟨C⟩⟩ := exists_triangleArms r hr h01 h20
    obtain ⟨label, hroot, hadj⟩ := exists_closed_arm_labels C hm h
    exact Or.inr ⟨m, hm, tripartition_of_labels hm hr label hroot hadj⟩

/-- A path connecting two specified vertices gives a rooted edge model. -/
theorem rootedEdge_of_reachable (r : Fin 2 → V) (hr : r 1 ∈ H.vertexSet)
    (hne : r 0 ≠ r 1) (hpath : H.skeleton.Reachable (r 0) (r 1)) :
    ∃ M : MinorModel (⊤ : SimpleGraph (Fin 2)) H.skeleton,
      (∀ i, M.bag i ⊆ H.vertexSet) ∧ ∀ i, r i ∈ M.bag i := by
  obtain ⟨p, hp⟩ := hpath.exists_isPath
  obtain ⟨hin, hcon, hroot, hcontact⟩ := pathArm_properties p.reverse hp.reverse hr
  have hroot := hroot.resolve_left (hne ∘ And.left)
  obtain ⟨x, hx, hadj⟩ := hcontact ⟨r 0, hroot⟩
  let B : Fin 2 → Set V := ![pathArm p.reverse, {r 1}]
  have hdis : Disjoint (B 0) (B 1) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    exact (hin hz).2 hz'
  refine ⟨⟨B, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (H.skeleton.induce (B 0)).connected_iff_exists_forall_reachable.mpr
        ⟨⟨r 0, hroot⟩, hcon ⟨r 0, hroot⟩⟩
    · exact singleton_connected H.skeleton (r 1)
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hdis | exact hdis.symm
  · intro i j hij
    have hn : i ≠ j := hij
    fin_cases i <;> fin_cases j
    · exact (hn rfl).elim
    · exact ⟨x, hx, r 1, rfl, hadj.symm⟩
    · exact ⟨r 1, rfl, x, hx, hadj⟩
    · exact (hn rfl).elim
  · intro i
    fin_cases i
    · exact hin.trans sdiff_subset
    · exact singleton_subset_iff.mpr hr
  · intro i
    fin_cases i
    · exact hroot
    · rfl

end Paper2.ExtDT2014
