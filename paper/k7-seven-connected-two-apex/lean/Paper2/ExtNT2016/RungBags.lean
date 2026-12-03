module

public import Paper2.OrdinaryPinwheel

/-! The branch sets for the subdividing vertices in Norin–Thomas (9.1),
arXiv:1402.1999v3. The two links at a rung may share exterior vertices. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

theorem LadderEdge.ends_ne (e : LadderEdge) : e.start ≠ e.finish := by
  cases e with
  | rung i => simp [OrdinaryPinwheel.LadderEdge.start, OrdinaryPinwheel.LadderEdge.finish]
  | rim s i =>
    intro h
    have hi := congrArg Prod.snd h
    change i = i + 1 at hi
    have hv := congrArg Fin.val hi
    simp only [Fin.val_add, Fin.val_one] at hv
    have := i.isLt
    omega

theorem segment_not_nil (S : LadderSubdivision G) (e : LadderEdge) : ¬ (S.path e).Nil :=
  fun h => LadderEdge.ends_ne e (S.vertex.injective h.eq)

theorem segment_subset (S : LadderSubdivision G) (e : LadderEdge) :
    {x | x ∈ (S.path e).support} ⊆ S.carrier.verts := by
  intro x hx
  rw [LadderSubdivision.carrier, Subgraph.verts_iSup]
  exact Set.mem_iUnion.2 ⟨e, (S.path e).mem_verts_toSubgraph.2 hx⟩

theorem branch_mem_carrier (S : LadderSubdivision G) (v : LadderVertex) :
    S.vertex v ∈ S.carrier.verts :=
  segment_subset S (.rim v.1 v.2) (S.path (.rim v.1 v.2)).start_mem_support

theorem prefix_support (S : LadderSubdivision G) (e : LadderEdge) :
    {x | x ∈ (S.path e).dropLast.support} =
      {x | x ∈ (S.path e).support} \ {S.vertex e.finish} := by
  ext x
  change x ∈ (S.path e).dropLast.support ↔ x ∈ (S.path e).support ∧ x ≠ S.vertex e.finish
  have h := (S.path e).support_dropLast_concat (segment_not_nil S e)
  have hd := (S.isPath e).support_nodup
  rw [← h] at hd
  have hlast : S.vertex e.finish ∉ (S.path e).dropLast.support :=
    fun hm => List.disjoint_of_nodup_append hd hm (by simp)
  rw [← h, List.mem_append, List.mem_singleton]
  exact ⟨fun hx => ⟨Or.inl hx, fun he => hlast (he ▸ hx)⟩, fun hx => hx.1.resolve_right hx.2⟩

private theorem interior_connected (S : LadderSubdivision G) (e : LadderEdge)
    (hI : (S.interior e).Nonempty) : (G.induce (S.interior e)).Connected := by
  let p := S.path e
  have hp : ¬ p.dropLast.Nil := by
    obtain ⟨x, hx, hu, hv⟩ := hI
    have hx' : x ∈ p.dropLast.support := by
      have : x ∈ {y | y ∈ (S.path e).support} \ {S.vertex e.finish} := ⟨hx, hv⟩
      rwa [← prefix_support S e] at this
    exact fun hn => hu (by simpa [Walk.nil_iff_support_eq.mp hn] using hx')
  have hEq : S.interior e = {x | x ∈ p.dropLast.tail.support} := by
    ext x
    have hs : x ∈ p.dropLast.support ↔
        x ∈ p.support ∧ x ≠ S.vertex e.finish :=
      Set.ext_iff.mp (prefix_support S e) x
    have ht := p.dropLast.cons_support_tail hp
    have hnd := (S.isPath e).dropLast.support_nodup
    rw [← ht, List.nodup_cons] at hnd
    rw [← ht, List.mem_cons] at hs
    exact ⟨fun ⟨hx, hstart, hfinish⟩ => (hs.mpr ⟨hx, hfinish⟩).resolve_left hstart,
      fun hx => ⟨(hs.mp (Or.inr hx)).1, fun he => hnd.1 (he ▸ hx), (hs.mp (Or.inr hx)).2⟩⟩
  rw [hEq]
  exact p.dropLast.tail.connected_induce_support

private theorem interior_touches (S : LadderSubdivision G) (e : LadderEdge)
    (hI : (S.interior e).Nonempty) :
    (∃ x ∈ S.interior e, G.Adj (S.vertex e.start) x) ∧
      (∃ x ∈ S.interior e, G.Adj (S.vertex e.finish) x) := by
  let p := S.path e
  obtain ⟨x, hx, hu, hv⟩ := hI
  obtain ⟨j, hj, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  change j ≤ p.length at hle
  have h0 : j ≠ 0 := fun he => hu (hj.symm.trans (he ▸ p.getVert_zero))
  have hL : j ≠ p.length := fun he => hv (hj.symm.trans (he ▸ p.getVert_length))
  have hLen : 1 < p.length := by omega
  have mem (k : ℕ) (hk : 0 < k) (hk' : k < p.length) : p.getVert k ∈ S.interior e :=
    ⟨p.getVert_mem_support _,
      fun he => hk.ne' (((S.isPath e).getVert_eq_start_iff hk'.le).mp he),
      fun he => hk'.ne (((S.isPath e).getVert_eq_end_iff hk'.le).mp he)⟩
  constructor
  · refine ⟨p.getVert 1, mem 1 (by omega) hLen, ?_⟩
    simpa only [Walk.getVert_zero, Nat.zero_add] using p.adj_getVert_succ (i := 0) (by omega)
  · refine ⟨p.getVert (p.length - 1), mem _ (by omega) (by omega), ?_⟩
    have h := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
    rwa [Nat.sub_add_cancel (by omega), Walk.getVert_length] at h

/-- A link with an exterior core supplies an edge from each boundary
attachment into that same core. -/
private theorem core_touches {T : Set V} {B K : G.Subgraph} (hd : Disjoint K.verts T)
    (h : ∀ u ∈ B.verts, u ∈ K.verts ∨ ∃ v ∈ K.verts, B.Adj u v)
    {x : V} (hx : x ∈ B.verts) (hT : x ∈ T) :
    ∃ y ∈ K.verts, G.Adj x y := by
  obtain hx' | ⟨y, hy, hxy⟩ := h x hx
  · exact (Set.disjoint_left.1 hd hx' hT).elim
  · exact ⟨y, hy, B.adj_sub hxy⟩

private theorem exterior_mem_core {T : Set V} {B K : G.Subgraph}
    (hA : ∀ u v, B.Adj u v → K.Adj u v ∨ (u ∈ K.verts ∧ v ∈ T) ∨ (v ∈ K.verts ∧ u ∈ T))
    (hV : ∀ u ∈ B.verts, u ∈ K.verts ∨ ∃ v ∈ K.verts, B.Adj u v) :
    B.verts \ T ⊆ K.verts := by
  rintro x ⟨hx, hxT⟩
  rcases hV x hx with hx | ⟨y, _, hxy⟩
  · exact hx
  · rcases hA x y hxy with ha | ⟨hx, _⟩ | ⟨_, hx⟩
    · exact K.edge_vert ha
    · exact hx
    · exact (hxT hx).elim

private theorem direct_link_end {u v x y : V} (h : G.Adj u v)
    (hx : x ∈ (G.subgraphOfAdj h).verts) (hy : y ∈ (G.subgraphOfAdj h).verts)
    (hne : x ≠ y) : G.Adj x y := by
  simp only [subgraphOfAdj_verts, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · exact h
  · exact h.symm
  · exact (hne rfl).elim

variable {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

def vaneExterior (M : FeasibleMould S hubs) (i : Fin 52) : Set V :=
  {x | x ∉ S.carrier.verts ∪ range hubs ∧ ∃ a, x ∈ (M.link i a).verts}

/-- The vertices available to a vane are the interior of its own rung
and exterior vertices from its own links. -/
def vaneRegion (M : FeasibleMould S hubs) (i : Fin 52) : Set V :=
  S.interior (markedRung i) ∪ vaneExterior M i

structure VaneBag (M : FeasibleMould S hubs) (i : Fin 52) where
  verts : Set V
  connected : (G.induce verts).Connected
  located : verts ⊆ vaneRegion M i
  exterior : vaneExterior M i ⊆ verts
  start : ∃ x ∈ verts, G.Adj (S.vertex (markedRung i).start) x
  finish : ∃ x ∈ verts, G.Adj (S.vertex (markedRung i).finish) x
  hub : ∀ a, ∃ x ∈ verts, G.Adj (hubs a) x

private theorem extend_at_interior (M : FeasibleMould S hubs) (i : Fin 52) (a : Fin 2)
    {x : V} (hx : x ∈ S.interior (markedRung i)) (hB : x ∈ (M.link i a).verts) :
    ∃ B : Set V, (G.induce B).Connected ∧ S.interior (markedRung i) ⊆ B ∧
      B ⊆ vaneRegion M i ∧ (M.link i a).verts \ (S.carrier.verts ∪ range hubs) ⊆ B ∧
      ∃ y ∈ B, G.Adj (hubs a) y := by
  let I := S.interior (markedRung i)
  have hI := interior_connected S (markedRung i) ⟨x, hx⟩
  have hHub : hubs a ∈ range hubs := ⟨a, rfl⟩
  have hxS := S.interior_subset _ hx
  rcases M.isLink i a with hd | ⟨K, hK, hd, hle, hA, ht⟩
  · obtain ⟨u, v, huv, hu, hv, _, hEq⟩ := hd
    have hne : hubs a ≠ x := fun he => Set.disjoint_left.1 M.outside hHub (he ▸ hxS)
    refine ⟨I, hI, Subset.rfl, subset_union_left, ?_,
      x, hx, direct_link_end huv (hEq ▸ M.hub_mem i a) (hEq ▸ hB) hne⟩
    rintro y ⟨hy, hyT⟩
    rw [hEq, subgraphOfAdj_verts, mem_insert_iff, mem_singleton_iff] at hy
    exact (hyT (hy.elim (fun e => e ▸ hu) (fun e => e ▸ hv))).elim
  · obtain ⟨u, hu, hxu⟩ := core_touches hd ht hB (Or.inl hxS)
    obtain ⟨v, hv, hav⟩ := core_touches hd ht (M.hub_mem i a) (Or.inr hHub)
    refine ⟨I ∪ K.verts, connected_induce_union hI.preconnected
      hK.induce_verts.preconnected hx hu hxu, subset_union_left, ?_, ?_, v, Or.inr hv, hav⟩
    · rintro y (hy | hy)
      · exact Or.inl hy
      · exact Or.inr ⟨fun h => Set.disjoint_left.1 hd hy h, a, hle.1 hy⟩
    · intro y hy
      exact Or.inr (exterior_mem_core hA ht hy)

/-- The two feasibility alternatives give a vane branch set, carrying
both hub contacts as well as both rung contacts. -/
theorem exists_vaneBag (M : FeasibleMould S hubs) (i : Fin 52) :
    Nonempty (VaneBag M i) := by
  classical
  let T := S.carrier.verts ∪ range hubs
  by_cases hi : ∀ a, ∃ x ∈ S.interior (markedRung i), x ∈ (M.link i a).verts
  · have build (a : Fin 2) : ∃ B : Set V, (G.induce B).Connected ∧
        S.interior (markedRung i) ⊆ B ∧ B ⊆ vaneRegion M i ∧
        (M.link i a).verts \ T ⊆ B ∧
        ∃ y ∈ B, G.Adj (hubs a) y := by
      obtain ⟨x, hx, hB⟩ := hi a
      exact extend_at_interior M i a hx hB
    obtain ⟨B₀, h₀, hI₀, hR₀, hE₀, hA₀⟩ := build 0
    obtain ⟨B₁, h₁, hI₁, hR₁, hE₁, hA₁⟩ := build 1
    obtain ⟨x, hx, _⟩ := hi 0
    obtain ⟨hs, ht⟩ := interior_touches S (markedRung i) ⟨x, hx⟩
    refine ⟨⟨B₀ ∪ B₁, induce_union_connected h₀.preconnected h₁.preconnected
      ⟨x, hI₀ hx, hI₁ hx⟩, union_subset hR₀ hR₁, ?_, ?_, ?_, ?_⟩⟩
    · rintro y ⟨hy, a, ha⟩
      fin_cases a
      · exact Or.inl (hE₀ ⟨ha, hy⟩)
      · exact Or.inr (hE₁ ⟨ha, hy⟩)
    · exact hs.imp fun _ h => ⟨Or.inl (hI₀ h.1), h.2⟩
    · exact ht.imp fun _ h => ⟨Or.inl (hI₀ h.1), h.2⟩
    · intro a
      fin_cases a
      · exact hA₀.imp fun _ h => ⟨Or.inl h.1, h.2⟩
      · exact hA₁.imp fun _ h => ⟨Or.inr h.1, h.2⟩
  · push Not at hi
    obtain ⟨a, ha⟩ := hi
    rcases M.attachment i a with ⟨x, hx, hxB⟩ | ⟨hs, ht, heq⟩
    · exact (ha x hx hxB).elim
    have hHub (b : Fin 2) : hubs b ∈ (M.link i a).verts := heq b ▸ M.hub_mem i b
    rcases M.isLink i a with hd | ⟨K, hK, hd, hle, hA, h⟩
    · obtain ⟨u, v, huv, _, _, _, he⟩ := hd
      let e := markedRung i
      have ha' : hubs a ≠ S.vertex e.start := fun hh =>
        Set.disjoint_left.1 M.outside ⟨a, rfl⟩ (hh ▸ branch_mem_carrier S e.start)
      have hb' : hubs a ≠ S.vertex e.finish := fun hh =>
        Set.disjoint_left.1 M.outside ⟨a, rfl⟩ (hh ▸ branch_mem_carrier S e.finish)
      have hne := fun hh => LadderEdge.ends_ne e (S.vertex.injective hh)
      have hpair : ∀ {x y z : V}, x ∈ (G.subgraphOfAdj huv).verts →
          y ∈ (G.subgraphOfAdj huv).verts → z ∈ (G.subgraphOfAdj huv).verts →
          x ≠ y → x ≠ z → y ≠ z → False := by
        intro x y z hx hy hz hxy hxz hyz
        simp only [subgraphOfAdj_verts, mem_insert_iff, mem_singleton_iff] at hx hy hz
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
        all_goals first | exact hxy rfl | exact hxz rfl | exact hyz rfl
      exact (hpair (he ▸ hHub a) (he ▸ hs) (he ▸ ht) ha' hb' hne).elim
    · refine ⟨⟨K.verts, hK.induce_verts, ?_, ?_, ?_, ?_, ?_⟩⟩
      · exact fun _ hx => Or.inr ⟨fun hz => Set.disjoint_left.1 hd hx hz, a, hle.1 hx⟩
      · rintro y ⟨hy, b, hb⟩
        exact exterior_mem_core hA h ⟨(heq b).symm ▸ hb, hy⟩
      · exact core_touches hd h hs (Or.inl (branch_mem_carrier S _))
      · exact core_touches hd h ht (Or.inl (branch_mem_carrier S _))
      · exact fun b => core_touches hd h (hHub b) (Or.inr ⟨b, rfl⟩)

theorem markedRung_injective : Function.Injective markedRung := by
  intro i j h
  obtain h' := OrdinaryPinwheel.LadderEdge.rung.inj h
  have hv := congrArg Fin.val h'
  apply Fin.ext
  change 2 * i.val + 1 = 2 * j.val + 1 at hv
  omega

theorem vaneRegions_disjoint (M : FeasibleMould S hubs) :
    Pairwise (fun i j => Disjoint (vaneRegion M i) (vaneRegion M j)) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro x hx hy
  rcases hx with hx | ⟨hx, a, ha⟩ <;> rcases hy with hy | ⟨hy, b, hb⟩
  · exact S.privateInteriors (fun h => hij (markedRung_injective h)) x
      hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2
  · exact hy (Or.inl (S.interior_subset _ hx))
  · exact hx (Or.inl (S.interior_subset _ hy))
  · exact hx (M.separated hij a b ⟨ha, hb⟩)

end Paper2.ExtNT2016
