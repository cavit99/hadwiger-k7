module

public import Paper2.HighTangle.Ladder

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

/-- Two paths meeting only at their common endpoint concatenate to a path. -/
theorem append_isPath {V : Type} {G : SimpleGraph V} {x y z : V}
    {P : G.Walk x y} {Q : G.Walk y z} (hP : P.IsPath) (hQ : Q.IsPath)
    (h : ∀ v ∈ P.support, v ∈ Q.support → v = y) :
    (P.append Q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hP.support_nodup, hQ.support_nodup.tail, ?_⟩
  intro v hv hvt
  have hvs := List.mem_of_mem_tail hvt
  have he := h v hv hvs
  subst v
  have hn := hQ.support_nodup
  rw [← Walk.cons_tail_support Q, List.nodup_cons] at hn
  exact hn.1 hvt

/-- Prepending an edge from a fresh vertex preserves a path. -/
theorem cons_isPath {V : Type} {G : SimpleGraph V} {x y z : V}
    {h : G.Adj x y} {Q : G.Walk y z} (hQ : Q.IsPath) (hx : x ∉ Q.support) :
    (Walk.cons h Q).IsPath :=
  (Walk.isPath_def _).2 (List.nodup_cons.2 ⟨hx, hQ.support_nodup⟩)

/-- In a connected graph, three possibly repeated attachments can be joined
to one vertex by paths with pairwise intersection exactly that vertex. -/
theorem paths_from_three_attachments {V : Type} {G : SimpleGraph V}
    (hG : G.Preconnected) (a : Fin 3 → V) :
    ∃ (x : V) (P : ∀ i, G.Walk x (a i)), (∀ i, (P i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ v ∈ (P i).support, v ∈ (P j).support → v = x := by
  classical
  let p := ((hG (a 0) (a 1)).some).toPath
  let q := ((hG (a 2) (a 0)).some).toPath
  obtain ⟨x, hx, hxq, hfirst⟩ := q.val.exists_mem_support_forall_mem_support_imp_eq
    p.val.support.toFinset (by
      exact ⟨a 0, Finset.mem_filter.2
        ⟨List.mem_toFinset.2 p.val.start_mem_support, q.val.end_mem_support⟩⟩)
  have hxp := List.mem_toFinset.1 hx
  let P₀ := (p.val.takeUntil x hxp).reverse
  let P₁ := p.val.dropUntil x hxp
  let P₂ := (q.val.takeUntil x hxq).reverse
  let P (i : Fin 3) : G.Walk x (a i) :=
    Fin.cases P₀ (Fin.cases P₁ (Fin.cases P₂ (fun j => j.elim0))) i
  have h₀₁ : ∀ v ∈ P₀.support, v ∈ P₁.support → v = x := by
    intro v hv₀ hv₁
    have hnd := p.property.support_nodup
    rw [← p.val.take_spec hxp, Walk.support_append] at hnd
    have hv₀' : v ∈ (p.val.takeUntil x hxp).support := by simpa [P₀] using hv₀
    rw [show P₁ = p.val.dropUntil x hxp from rfl, ← Walk.cons_tail_support
      (p.val.dropUntil x hxp), List.mem_cons] at hv₁
    exact hv₁.elim id (fun ht => (List.disjoint_of_nodup_append hnd hv₀' ht).elim)
  have h₂ (v : V) (hv : v ∈ p.val.support) (h : v ∈ P₂.support) : v = x :=
    hfirst v (List.mem_toFinset.2 hv) (by simpa [P₂] using h)
  have h₀₂ : ∀ v ∈ P₀.support, v ∈ P₂.support → v = x := fun v h => h₂ v
    (p.val.support_takeUntil_subset_support hxp (by simpa [P₀] using h))
  have h₁₂ : ∀ v ∈ P₁.support, v ∈ P₂.support → v = x := fun v h =>
    h₂ v (p.val.support_dropUntil_subset_support hxp h)
  refine ⟨x, P, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (p.property.takeUntil hxp).reverse
    · exact p.property.dropUntil hxp
    · exact (q.property.takeUntil hxq).reverse
  · intro i j hij v hi hj
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h₀₁ v hi hj
    · exact h₀₂ v hi hj
    · exact h₀₁ v hj hi
    · exact (hij rfl).elim
    · exact h₁₂ v hi hj
    · exact h₀₂ v hj hi
    · exact h₁₂ v hj hi
    · exact (hij rfl).elim

open OrdinaryPinwheel

/-- Branch sets for the ladder with each rung split at its prescribed centre.
The two connected end bags absorb the parts of that rung on either side
of its centre. -/
structure MarkedLadderModel {V : Type} (G : SimpleGraph V) where
  bag : LadderVertex → Set V
  connected : ∀ a, (G.induce (bag a)).Connected
  disjoint : Pairwise fun a b => Disjoint (bag a) (bag b)
  center : Fin 104 ↪ V
  center_outside : ∀ i a, center i ∉ bag a
  rim : ∀ s i, ∃ x ∈ bag (s, i), ∃ y ∈ bag (s, i + 1), G.Adj x y
  spoke : ∀ s i, ∃ x ∈ bag (s, i), G.Adj x (center i)

private def portEdge (a : LadderVertex) (k : Fin 3) : LadderEdge :=
  Fin.cases (.rim a.1 a.2) (Fin.cases (.rim a.1 (a.2 - 1))
    (fun _ => .rung a.2)) k

private theorem prev_next (i : Fin 104) : i + 1 - 1 = i := by omega

private theorem next_prev (i : Fin 104) : i - 1 + 1 = i := by omega

private theorem portEdge_end (a : LadderVertex) (k : Fin 3) :
    a = (portEdge a k).start ∨ a = (portEdge a k).finish := by
  obtain ⟨s, i⟩ := a
  fin_cases k
  · exact Or.inl rfl
  · right
    change (s, i) = (s, i - 1 + 1)
    rw [next_prev]
  · fin_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Uncontract the ladder, keeping each prescribed vertex inside its own rung.
The lifted paths stay inside the bags and prescribed centres. -/
theorem MarkedLadderModel.lift {V : Type} {G : SimpleGraph V} (M : MarkedLadderModel G) :
    ∃ S : LadderSubdivision G,
      (∀ i, M.center i ∈ S.interior (.rung i)) ∧
      S.carrier.verts ⊆ (⋃ a, M.bag a) ∪ range M.center := by
  classical
  choose out hout into hinto hrim using M.rim
  choose spoke hspoke hjoin using M.spoke
  let arrival (s : Fin 2) (i : Fin 104) : M.bag (s, i) :=
    ⟨into s (i - 1), by simpa only [next_prev] using hinto s (i - 1)⟩
  let atPort (a : LadderVertex) : Fin 3 → M.bag a :=
    Fin.cases ⟨out a.1 a.2, hout a.1 a.2⟩
      (Fin.cases (arrival a.1 a.2) (fun _ => ⟨spoke a.1 a.2, hspoke a.1 a.2⟩))
  choose v arm harm hmeet using fun a => paths_from_three_attachments
    (M.connected a).preconnected (atPort a)
  let P (a : LadderVertex) (k : Fin 3) : G.Walk (v a).val (atPort a k).val :=
    (arm a k).map ⟨Subtype.val, fun h => h⟩
  have hP (a : LadderVertex) (k : Fin 3) : (P a k).IsPath := (harm a k).map Subtype.val_injective
  have hbag {a k x} (h : x ∈ (P a k).support) : x ∈ M.bag a := by
    rw [show (P a k).support = (arm a k).support.map Subtype.val from Walk.support_map ..] at h
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 h
    exact y.property
  have hcommon {a k l x} (hkl : k ≠ l)
      (hk : x ∈ (P a k).support) (hl : x ∈ (P a l).support) : x = (v a).val := by
    have supportMap (j : Fin 3) : (P a j).support = (arm a j).support.map Subtype.val :=
      Walk.support_map ..
    rw [supportMap, List.mem_map] at hk hl
    obtain ⟨xk, hxk, rfl⟩ := hk
    obtain ⟨xl, hxl, he⟩ := hl
    exact congrArg Subtype.val (hmeet a k l hkl xk hxk (Subtype.ext he ▸ hxl))
  let c : LadderVertex ↪ V := ⟨fun a => (v a).val, by
    intro a b he
    change (v a).val = (v b).val at he
    by_contra hn
    exact Set.disjoint_left.1 (M.disjoint hn) (v a).property (he.symm ▸ (v b).property)⟩
  have rimAdj (s : Fin 2) (i : Fin 104) : G.Adj (atPort (s, i) 0).val (atPort (s, i + 1) 1).val := by
    change G.Adj (out s i) (into s (i + 1 - 1))
    rw [prev_next]
    exact hrim s i
  let R (s : Fin 2) (i : Fin 104) :=
    (P (s, i) 0).append (.cons (rimAdj s i) (P (s, i + 1) 1).reverse)
  let B (s : Fin 2) (i : Fin 104) : G.Walk (c (s, i)) (M.center i) :=
    (P (s, i) 2).append (.cons (hjoin s i) .nil)
  have hB (s i) (x : V) : x ∈ (B s i).support ↔ x ∈ (P (s, i) 2).support ∨ x = M.center i := by
    change x ∈ ((P (s, i) 2).append (Walk.cons (hjoin s i) Walk.nil)).support ↔ _
    rw [Walk.mem_support_append_iff]
    change (x ∈ (P (s, i) 2).support ∨ x ∈ [spoke s i, M.center i]) ↔ _
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim Or.inl (fun ht => ht.elim
      (fun he => Or.inl (he.symm ▸ (P (s, i) 2).end_mem_support)) Or.inr),
      fun h => h.imp_right Or.inr⟩
  let Q (e : LadderEdge) : G.Walk (c e.start) (c e.finish) :=
    match e with
    | .rim s i => R s i
    | .rung i => (B 0 i).append (B 1 i).reverse
  have hR (s i) (x : V) : x ∈ (R s i).support ↔
      x ∈ (P (s, i) 0).support ∨ x ∈ (P (s, i + 1) 1).support := by
    simp only [R, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse]
    exact ⟨fun h => h.elim Or.inl (fun ht => ht.elim
      (fun he => Or.inl (he.symm ▸ (P (s, i) 0).end_mem_support)) Or.inr),
      fun h => h.imp_right Or.inr⟩
  have isPathB (s i) : (B s i).IsPath := by
    apply append_isPath (hP (s, i) 2) (cons_isPath Walk.IsPath.nil (by
      simp only [Walk.support_nil, List.mem_singleton]
      exact fun h => M.center_outside i (s, i) (h ▸ (atPort (s, i) 2).property)))
    intro x hx hy
    exact (List.mem_cons.1 hy).resolve_right (fun he =>
      M.center_outside i (s, i) ((List.mem_singleton.1 he) ▸ hbag hx))
  have hpQ (e : LadderEdge) : (Q e).IsPath := by
    cases e with
    | rim s i =>
      have hne : (s, i) ≠ (s, i + 1) := fun h => by
        have he := congrArg Prod.snd h
        change i = i + 1 at he
        omega
      have hno {x} (h : x ∈ (P (s, i) 0).support) (h' : x ∈ (P (s, i + 1) 1).support) :
          False := Set.disjoint_left.1 (M.disjoint hne) (hbag h) (hbag h')
      have hcons : (Walk.cons (rimAdj s i) (P (s, i + 1) 1).reverse).IsPath :=
        cons_isPath (hP (s, i + 1) 1).reverse fun h =>
          hno (P (s, i) 0).end_mem_support (by simpa only [Walk.support_reverse, List.mem_reverse] using h)
      apply append_isPath (hP (s, i) 0) hcons
      intro x hx hy
      exact (List.mem_cons.1 hy).resolve_right (fun h =>
        hno hx (by simpa only [Walk.support_reverse, List.mem_reverse] using h))
    | rung i =>
      apply append_isPath (isPathB 0 i) (isPathB 1 i).reverse
      intro x hx hy
      have hy' : x ∈ (B 1 i).support := by simpa only [Walk.support_reverse, List.mem_reverse] using hy
      rcases (hB 0 i x).1 hx with hx | hx
      · exact ((hB 1 i x).1 hy').elim (fun h =>
          (Set.disjoint_left.1 (M.disjoint (fun h => zero_ne_one (congrArg Prod.fst h)))
            (hbag hx) (hbag h)).elim) id
      · exact hx
  have locate {e x} (hx : x ∈ (Q e).support) :
      (∃ a k, e = portEdge a k ∧ x ∈ (P a k).support) ∨
        ∃ i, e = .rung i ∧ x = M.center i := by
    cases e with
    | rim s i =>
      rcases (hR s i x).1 hx with hl | hr
      · exact Or.inl ⟨(s, i), 0, rfl, hl⟩
      · exact Or.inl ⟨(s, i + 1), 1, by
          change LadderEdge.rim s i = .rim s (i + 1 - 1)
          rw [prev_next], hr⟩
    | rung i =>
      rcases (Walk.mem_support_append_iff _ _).1 hx with hl | hr
      · exact ((hB 0 i x).1 hl).imp (fun h => ⟨(0, i), 2, rfl, h⟩) (fun h => ⟨i, rfl, h⟩)
      · change x ∈ (B 1 i).reverse.support at hr
        have hr' : x ∈ (B 1 i).support := by simpa only [Walk.support_reverse, List.mem_reverse] using hr
        exact ((hB 1 i x).1 hr').imp (fun h => ⟨(1, i), 2, rfl, h⟩) (fun h => ⟨i, rfl, h⟩)
  have center_eq {a b x} (ha : x ∈ M.bag a) (hb : x ∈ M.bag b) : a = b := by
    by_contra hn
    exact Set.disjoint_left.1 (M.disjoint hn) ha hb
  have avoids (e x) (hx : x ∈ (Q e).support)
      (hs : x ≠ c e.start) (hf : x ≠ c e.finish) : x ∉ range c := by
    rintro ⟨b, rfl⟩
    rcases locate hx with ⟨a, k, rfl, h⟩ | ⟨i, _, he⟩
    · have hab := center_eq (hbag h) (v b).property
      subst b
      exact (portEdge_end a k).elim (fun he => hs (congrArg c he)) (fun he => hf (congrArg c he))
    · exact M.center_outside i b (he ▸ (v b).property)
  have interior_disjoint (e f) (hne : e ≠ f) (x : V)
      (he : x ∈ (Q e).support) (hs : x ≠ c e.start) (ht : x ≠ c e.finish)
      (hf : x ∈ (Q f).support) : False := by
    rcases locate he with ⟨a, k, rfl, hx⟩ | ⟨i, rfl, hx⟩ <;>
      rcases locate hf with ⟨b, l, rfl, hy⟩ | ⟨j, rfl, hy⟩
    · have hab := center_eq (hbag hx) (hbag hy)
      subst b
      have hkl : k ≠ l := fun h => hne (congrArg (portEdge a) h)
      exact avoids _ _ he hs ht ⟨a, (hcommon hkl hx hy).symm⟩
    · exact M.center_outside j a (hy ▸ hbag hx)
    · exact M.center_outside i b (hx ▸ hbag hy)
    · exact hne (congrArg LadderEdge.rung (M.center.injective (hx.symm.trans hy)))
  let S : LadderSubdivision G := ⟨c, Q, hpQ, avoids, fun e f h x he hs ht hf _ _ =>
    interior_disjoint e f h x he hs ht hf⟩
  refine ⟨S, ?_, ?_⟩
  · intro i
    refine ⟨Walk.support_subset_support_append_left _ _ (B 0 i).end_mem_support, ?_, ?_⟩
    · exact fun he => M.center_outside i (0, i) (he ▸ (v (0, i)).property)
    · exact fun he => M.center_outside i (1, i) (he ▸ (v (1, i)).property)
  · intro x hx
    rw [LadderSubdivision.carrier, Subgraph.verts_iSup, mem_iUnion] at hx
    obtain ⟨e, he⟩ := hx
    rcases locate ((Q e).mem_verts_toSubgraph.1 he) with ⟨a, _, _, h⟩ | ⟨i, _, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨a, hbag h⟩)
    · exact Or.inr (mem_range_self i)

/-- The final lift and pinwheel step of Lemma 4.8 after the two rims and the
marked rungs have been assembled into a minor model. -/
theorem planar_of_marked_ladder_model {V : Type} [Finite V] {G : SimpleGraph V}
    (nt : NT2016_10_2) (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (M : MarkedLadderModel G) (hubs : Fin 2 ↪ V)
    (outside : Disjoint (range hubs) ((⋃ a, M.bag a) ∪ range M.center))
    (ha : ∀ i j, G.Adj (hubs j) (M.center i)) : IsPlanar (delete G (range hubs)) := by
  obtain ⟨S, hon, hsub⟩ := M.lift
  exact planar_of_ladder_centres nt hc hfree S hubs (outside.mono_right hsub) M.center hon ha

end Paper2.HighTangle
