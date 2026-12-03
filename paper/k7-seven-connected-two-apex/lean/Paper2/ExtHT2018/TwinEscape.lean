module

public import Paper2.ExtHT2018.CubicTwin
public import Paper2.ExtHT2018.OneSplitJump
public import Paper2.ExtHT2018.SplitTriad

/-! Contracting the unused twin to recover deleted rim edges. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

/-- Exchange the original vertex and its twin while fixing every
other vertex of the modified graph. -/
theorem exists_cubicTwin_swap (v : U) :
    ∃ f : cubicTwin F v ≃g cubicTwin F v, f none = some v ∧ f (some v) = none ∧
      ∀ a, a ≠ v → f (some a) = some a := by
  classical
  let t := Equiv.swap (none : Option U) (some v)
  have tn : t none = some v := Equiv.swap_apply_left _ _
  have tv : t (some v) = none := Equiv.swap_apply_right _ _
  have stay {a : U} (ha : a ≠ v) : t (some a) = some a :=
    Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none a) (fun h => ha (Option.some.inj h))
  have two (a : U) :
      (cubicTwin F v).Adj (some v) (some a) ↔ (cubicTwin F v).Adj none (some a) := by
    rw [cubicTwin_adj_some_some,cubicTwin_adj_none_some]
    simp
  let f : cubicTwin F v →g cubicTwin F v := ⟨t,fun {a b} h => by
    cases a with
    | none =>
      cases b with
      | none => exact (h.ne rfl).elim
      | some b =>
        have hb : b ≠ v := fun e => F.irrefl (e ▸ (cubicTwin_adj_none_some v b).mp h)
        change (cubicTwin F v).Adj (t none) (t (some b))
        rw [tn,stay hb]
        exact (two b).mpr h
    | some a =>
      cases b with
      | none =>
        have ha : a ≠ v := fun e => F.irrefl (e ▸ (cubicTwin_adj_none_some v a).mp h.symm)
        change (cubicTwin F v).Adj (t (some a)) (t none)
        rw [stay ha,tn]
        exact ((two a).mpr h.symm).symm
      | some b =>
        by_cases ha : a = v
        · subst a
          have hb : b ≠ v := fun e => h.ne (congrArg some e.symm)
          rw [tv,stay hb]
          exact (two b).mp h
        by_cases hb : b = v
        · subst b
          rw [stay ha,tv]
          exact ((two a).mp h.symm).symm
        rw [stay ha,stay hb]
        exact h⟩
  refine ⟨⟨t,fun {a b} => ?_⟩,tn,tv,fun _ => stay⟩
  refine ⟨fun h => ?_,fun h => f.map_adj h⟩
  have ih := f.map_adj h
  change (cubicTwin F v).Adj (t (t a)) (t (t b)) at ih
  rwa [Equiv.swap_apply_self,Equiv.swap_apply_self] at ih

private theorem cubicTwin_escape_symmetry {v r : U} (hr : r ≠ v) :
    IsMinor (addEdge (cubicTwin F v) (some v) (some r))
      (addEdge (cubicTwin F v) none (some r)) := by
  obtain ⟨f,_,hv,hr'⟩ := exists_cubicTwin_swap (F := F) v
  have hm := addEdge_minor_ofHom f.toHom f.injective (some v) (some r)
  change IsMinor _ (addEdge (cubicTwin F v) (f (some v)) (f (some r))) at hm
  rwa [hv,hr' r hr] at hm

/-- After the twin acquires a contact outside the separator, contracting
the other twin to a chosen neighbour restores all deleted edges incident
there and preserves a second contact as a new edge. -/
theorem cubicTwin_escape_minor {v r a b : U} (hr : r ≠ v) (ha : F.Adj v a) (hb : F.Adj v b)
    (hrestore : ∀ {x y}, F.Adj x y → F.Adj v x → F.Adj v y → x = a ∨ y = a)
    {p : Option U} (hp : p ∈ ({some v,none} : Set (Option U))) :
    IsMinor (addEdge (addEdge F v r) a b) (addEdge (cubicTwin F v) p (some r)) := by
  classical
  suffices h : IsMinor (addEdge (addEdge F v r) a b)
      (addEdge (cubicTwin F v) (some v) (some r)) by
    rcases hp with rfl | rfl
    · exact h
    · exact h.trans (cubicTwin_escape_symmetry hr)
  let H := addEdge (cubicTwin F v) (some v) (some r)
  let bag (x : U) : Set (Option U) := if x = a then {some a,none} else {some x}
  have hs (x : U) : some x ∈ bag x := by
    by_cases h : x = a <;> simp [bag,h]
  have ht : none ∈ bag a := by simp [bag]
  have hc (x : U) (h : F.Adj v x) : H.Adj none (some x) :=
    Or.inl ((cubicTwin_adj_none_some v x).mpr h)
  have old {x y : U} (h : F.Adj x y) : ∃ s ∈ bag x, ∃ t ∈ bag y, H.Adj s t := by
    by_cases hh : F.Adj v x ∧ F.Adj v y
    · rcases hrestore h hh.1 hh.2 with rfl | rfl
      · exact ⟨none,ht,some y,hs y,hc y hh.2⟩
      · exact ⟨some x,hs x,none,ht,(hc x hh.1).symm⟩
    · exact ⟨some x,hs x,some y,hs y,Or.inl ((cubicTwin_adj_some_some _ _ _).mpr ⟨h,hh⟩)⟩
  have extra : H.Adj (some v) (some r) :=
    Or.inr ⟨fun e => hr (Option.some.inj e.symm),Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨{bag := bag, connected := ?_, disjoint := ?_, contact := ?_}⟩
  · intro x
    by_cases h : x = a
    · subst x
      rw [show bag a = ({some a,none} : Set (Option U)) by simp [bag]]
      exact induce_pair_connected_of_adj (hc a ha).symm
    · rw [show bag x = ({some x} : Set (Option U)) by simp [bag,h]]
      simp
  · intro x y hxy
    rw [Set.disjoint_left]
    intro t htx hty
    by_cases hx : x = a
    · subst x
      have hy : y ≠ a := hxy.symm
      simp only [bag,ite_false,hy,mem_singleton_iff] at hty
      subst t
      simp [bag,hxy.symm] at htx
    · by_cases hy : y = a
      · subst y
        simp only [bag,hx,ite_false,mem_singleton_iff] at htx
        subst t
        simp [bag,hxy] at hty
      · have hx' : t = some x := by simpa [bag,hx] using htx
        have hy' : t = some y := by simpa [bag,hy] using hty
        exact hxy (Option.some.inj (hx'.symm.trans hy'))
  · intro x y h
    rcases h with (h | ⟨_,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩) |
      ⟨_,⟨h₁,h₂⟩ | ⟨h₁,h₂⟩⟩
    · exact old h
    · subst x y
      exact ⟨some v,hs v,some r,hs r,extra⟩
    · subst x y
      exact ⟨some r,hs r,some v,hs v,extra.symm⟩
    · subst x y
      exact ⟨none,ht,some b,hs b,hc b hb⟩
    · subst x y
      exact ⟨some b,hs b,none,ht,(hc b hb).symm⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

private theorem cyclicFour_of_corner {C : F.Subgraph} (hC : IsCircuit C)
    {v a r b : U} (ha : C.Adj v a) (hb : C.Adj v b) (hab : a ≠ b)
    (hr : r ∈ C.verts) (hrv : r ≠ v) (hra : r ≠ a) (hrb : r ≠ b) :
    CyclicFour C v a r b := by
  classical
  obtain ⟨_,p,hp,rfl⟩ := hC
  have hv := (Walk.mem_verts_toSubgraph p).mp ha.fst_mem
  let t := p.rotate v hv
  have ht := hp.rotate hv
  have hT : t.toSubgraph = p.toSubgraph := p.toSubgraph_rotate hv
  have hadj : a ∈ t.toSubgraph.neighborSet v := hT.symm ▸ ha
  rw [ht.neighborSet_toSubgraph_endpoint] at hadj
  have ho : ∃ q : F.Walk v v, q.IsCycle ∧ q.toSubgraph = p.toSubgraph ∧ q.snd = a := by
    rcases hadj with (h : a = t.snd) | (h : a = t.penultimate)
    · exact ⟨t,ht,hT,h.symm⟩
    · refine ⟨t.reverse,ht.reverse,(t.toSubgraph_reverse).trans hT,?_⟩
      change t.reverse.getVert 1 = a
      rw [Walk.getVert_reverse]
      exact h.symm
  obtain ⟨q,hq,hQ,hqa⟩ := ho
  have hqb : q.penultimate = b := by
    have h : b ∈ q.toSubgraph.neighborSet v := hQ.symm ▸ hb
    rw [hq.neighborSet_toSubgraph_endpoint] at h
    rcases h with (h : b = q.snd) | (h : b = q.penultimate)
    · exact (hab ((h.trans hqa).symm)).elim
    · exact h.symm
  obtain ⟨j,hjr,hj⟩ := Walk.mem_support_iff_exists_getVert.mp
    ((Walk.mem_verts_toSubgraph q).mp (hQ.symm ▸ hr))
  have hj₀ : j ≠ 0 := by rintro rfl; exact hrv (hjr.symm.trans q.getVert_zero)
  have hj₁ : j ≠ 1 := by rintro rfl; exact hra (hjr.symm.trans hqa)
  have hjₙ : j ≠ q.length := by rintro rfl; exact hrv (hjr.symm.trans q.getVert_length)
  have hjₑ : j ≠ q.length - 1 := by rintro h; rw [h] at hjr; exact hrb (hjr.symm.trans hqb)
  have hlen := hq.three_le_length
  exact ⟨q,hq,hQ,⟨1,by omega⟩,⟨j,by omega⟩,⟨q.length - 1,by omega⟩,
    by change 0 < 1; decide,by change 1 < j; omega,by change j < q.length - 1; omega,hqa,hjr,hqb⟩

variable [Finite U]

/-- A circuit containing the three edges of a triangle consists of
that triangle. -/
theorem mem_of_circuit_triangle {C : F.Subgraph} (hC : IsCircuit C)
    {v a b : U} (hva : C.Adj v a) (hvb : C.Adj v b) (hab : C.Adj a b) {r : U}
    (hr : r ∈ C.verts) : r ∈ ({v,a,b} : Set U) := by
  let K : Set U := {v,a,b}
  have hclosed {x y : C.verts} (hx : x.val ∈ K) (hxy : C.coe.Adj x y) : y.val ∈ K := by
    change C.Adj x.val y.val at hxy
    have hv := hC.adj_iff_of_two_incident hva hvb (C.adj_sub hab).ne y.val
    have ha := hC.adj_iff_of_two_incident hva.symm hab (C.adj_sub hvb).ne y.val
    have hb := hC.adj_iff_of_two_incident hvb.symm hab.symm (C.adj_sub hva).ne y.val
    rcases hx with (hx : x.val = v) | (hx : x.val = a) | (hx : x.val = b)
    · exact Or.inr (hv.mp (hx ▸ hxy))
    · exact (ha.mp (hx ▸ hxy)).imp id Or.inr
    · rcases hb.mp (hx ▸ hxy) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have conn : C.coe.Connected := by
    obtain ⟨a,p,_,rfl⟩ := hC
    exact Subgraph.connected_iff'.mp p.toSubgraph_connected
  have walk {x y : C.verts} (p : C.coe.Walk x y) (hx : x.val ∈ K) : y.val ∈ K := by
    induction p with
    | nil => exact hx
    | cons h _ ih => exact ih (hclosed hx h)
  obtain ⟨p⟩ := conn.preconnected ⟨v,hva.fst_mem⟩ ⟨r,hr⟩
  exact walk p (Or.inl rfl)

variable {D : Disks F}

/-- An escaped twin supplies an ordinary branch jump or a branch cross
on the expansion. The at-most-one edge among its three neighbours
chooses where to contract the unused twin. -/
theorem cubicTwin_escape_jump_or_cross (hc : ∀ C ∈ D, IsCircuit C)
    {v r : U} (hv : (F.neighborSet v).ncard = 3) (hr : r ≠ v) (hrv : ¬ F.Adj v r)
    (hunique : ∀ {a b c d}, F.Adj a b → F.Adj c d →
      F.Adj v a → F.Adj v b → F.Adj v c → F.Adj v d → s(a,b) = s(c,d))
    {p : Option U} (hp : p ∈ ({some v,none} : Set (Option U))) :
    let X := addEdge (cubicTwin F v) p (some r)
    (¬ Confluent D v r ∧ IsMinor (addEdge F v r) X) ∨
      ∃ C ∈ D, ∃ a b, CyclicFour C v a r b ∧ IsMinor (addEdge (addEdge F v r) a b) X := by
  classical
  have share {a b c d : U} (ha : F.Adj v a) (hb : F.Adj v b) (hc : F.Adj v c) (hd : F.Adj v d)
      (hab : a ≠ b) (hcd : c ≠ d) : a = c ∨ a = d ∨ b = c ∨ b = d := by
    by_contra! h
    have hsub : ({a,b,c,d} : Set U) ⊆ F.neighborSet v := by
      rintro _ (rfl | rfl | rfl | rfl) <;> assumption
    have hcard := Set.ncard_le_ncard hsub
    rw [Set.ncard_insert_of_notMem (by simp [hab,h.1,h.2.1]),
      Set.ncard_insert_of_notMem (by simp [h.2.2.1,h.2.2.2]),Set.ncard_pair hcd,hv] at hcard
    omega
  have from_cut {a b : U} (ha : F.Adj v a) (hb : F.Adj v b)
      (hall : ∀ {x y}, F.Adj x y → F.Adj v x → F.Adj v y → x = a ∨ y = a) :=
    cubicTwin_escape_minor hr ha hb hall hp
  have cut_jump {a : U} (ha : F.Adj v a)
      (hall : ∀ {x y}, F.Adj x y → F.Adj v x → F.Adj v y → x = a ∨ y = a) :
      IsMinor (addEdge F v r) (addEdge (cubicTwin F v) p (some r)) := by
    obtain ⟨E⟩ := from_cut ha ha hall
    exact ⟨⟨E.bag,E.connected,E.disjoint,fun {_ _} h => E.contact (Or.inl h)⟩⟩
  let X := addEdge (cubicTwin F v) p (some r)
  change (¬ Confluent D v r ∧ IsMinor (addEdge F v r) X) ∨
    ∃ C ∈ D, ∃ a b, CyclicFour C v a r b ∧ IsMinor (addEdge (addEdge F v r) a b) X
  by_cases hQ : ∃ a b, F.Adj a b ∧ F.Adj v a ∧ F.Adj v b
  · obtain ⟨x,y,hxy,hvx,hvy⟩ := hQ
    have restore_x {a b : U} (hab : F.Adj a b) (ha : F.Adj v a) (hb : F.Adj v b) :
        a = x ∨ b = x :=
      (Sym2.eq_iff.mp (hunique hab hxy ha hb hvx hvy)).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have restore_y {a b : U} (hab : F.Adj a b) (ha : F.Adj v a) (hb : F.Adj v b) :
        a = y ∨ b = y :=
      (Sym2.eq_iff.mp (hunique hab hxy ha hb hvx hvy)).elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    by_cases hh : Confluent D v r
    · obtain ⟨C,hC,hvC,hrC⟩ := hh
      obtain ⟨a,b,hab,hedge⟩ := exists_two_disk_neighbours (hc C hC) v hvC
      have ha := (hedge a).mpr (Or.inl rfl)
      have hb := (hedge b).mpr (Or.inr rfl)
      have cross {c d : U} (hc' : C.Adj v c) (hd' : C.Adj v d) (hne : c ≠ d)
          (hres : ∀ {s t}, F.Adj s t → F.Adj v s → F.Adj v t → s = c ∨ t = c) :
          ∃ C ∈ D, ∃ a b, CyclicFour C v a r b ∧ IsMinor (addEdge (addEdge F v r) a b) X :=
        ⟨C,hC,c,d,cyclicFour_of_corner (hc C hC) hc' hd' hne hrC hr
          (fun e => hrv (e.symm ▸ C.adj_sub hc')) (fun e => hrv (e.symm ▸ C.adj_sub hd')),
          from_cut (C.adj_sub hc') (C.adj_sub hd') hres⟩
      apply Or.inr
      rcases share (C.adj_sub ha) (C.adj_sub hb) hvx hvy hab hxy.ne with h | h | h | h
      · subst a
        exact cross ha hb hab restore_x
      · subst a
        exact cross ha hb hab restore_y
      · subst b
        exact cross hb ha hab.symm restore_x
      · subst b
        exact cross hb ha hab.symm restore_y
    · exact Or.inl ⟨hh,cut_jump hvx restore_x⟩
  · have restore {c a b : U} (hab : F.Adj a b) (ha : F.Adj v a) (hb : F.Adj v b) :
        a = c ∨ b = c := (hQ ⟨a,b,hab,ha,hb⟩).elim
    by_cases hh : Confluent D v r
    · obtain ⟨C,hC,hvC,hrC⟩ := hh
      obtain ⟨a,b,hab,hedge⟩ := exists_two_disk_neighbours (hc C hC) v hvC
      have ha := (hedge a).mpr (Or.inl rfl)
      have hb := (hedge b).mpr (Or.inr rfl)
      exact Or.inr ⟨C,hC,a,b,cyclicFour_of_corner (hc C hC) ha hb hab hrC hr
        (fun e => hrv (e.symm ▸ C.adj_sub ha)) (fun e => hrv (e.symm ▸ C.adj_sub hb)),
        from_cut (C.adj_sub ha) (C.adj_sub hb) restore⟩
    · obtain ⟨a,ha⟩ := Set.nonempty_of_ncard_ne_zero
        (s := F.neighborSet v) (by rw [hv]; decide)
      exact Or.inl ⟨hh,cut_jump ha restore⟩

end Paper2.Surfaces.HegdeThomas
