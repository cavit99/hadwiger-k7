module

public import Paper2.ExtHT2018.ExpandedCircuits

/-! Subdivision images of facial circuits are circuits of the host. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

theorem image_connected (M : Subdivision F H) {C : F.Subgraph} (hc : C.coe.Connected) :
    (M.image C).coe.Connected := by
  let branch (a : C.verts) : (M.image C).verts := ⟨M.branch a.val,Or.inl ⟨a.val,a.property,rfl⟩⟩
  have seg {a b : U} (h : C.Adj a b) : (M.path (C.adj_sub h)).toSubgraph ≤ M.image C := by
    constructor
    · intro x hx
      exact Or.inr ⟨a,b,h,(Walk.mem_verts_toSubgraph _).mp hx⟩
    · exact fun _ _ he => ⟨a,b,h,he⟩
  let along {a b : C.verts} (h : C.coe.Adj a b) :
      (M.image C).coe.Reachable (branch a) (branch b) :=
    (M.path (C.adj_sub h)).mapToSubgraph.reachable.map (Subgraph.inclusion (seg h))
  have join {a b : C.verts} (p : C.coe.Walk a b) :
      (M.image C).coe.Reachable (branch a) (branch b) := by
    induction p with
    | nil => exact Reachable.rfl
    | cons ha _ ih => exact (along ha).trans ih
  have at_branch (x : (M.image C).verts) :
      ∃ a : C.verts, (M.image C).coe.Reachable x (branch a) := by
    obtain ⟨x,hx⟩ := x
    rcases hx with ⟨a,ha,rfl⟩ | ⟨a,b,h,hx⟩
    · exact ⟨⟨a,ha⟩,Reachable.rfl⟩
    · let p := M.path (C.adj_sub h)
      let T := p.toSubgraph
      let f := Subgraph.inclusion (seg h)
      have hx' : x ∈ T.verts := (Walk.mem_verts_toSubgraph p).mpr hx
      have hh := Subgraph.connected_iff'.mp p.toSubgraph_connected
      exact ⟨⟨a,h.fst_mem⟩,(hh.preconnected ⟨x,hx'⟩ ⟨M.branch a,p.start_mem_verts_toSubgraph⟩).map f⟩
  rw [connected_iff]
  refine ⟨?_,hc.nonempty.map branch⟩
  intro x y
  obtain ⟨a,ha⟩ := at_branch x
  obtain ⟨b,hb⟩ := at_branch y
  obtain ⟨p⟩ := hc.preconnected a b
  exact ha.trans ((join p).trans hb.symm)

theorem branch_mem_image_iff (M : Subdivision F H) (C : F.Subgraph) (x : U) :
    M.branch x ∈ (M.image C).verts ↔ x ∈ C.verts := by
  constructor
  · rintro (⟨y,hy,he⟩ | ⟨a,b,h,ha⟩)
    · exact M.branch.injective he ▸ hy
    · rcases M.no_inner_branch (C.adj_sub h) x ha with rfl | rfl
      · exact h.fst_mem
      · exact h.snd_mem
  · intro hx
    exact Or.inl ⟨x,hx,rfl⟩

private theorem image_adj_at_branch (M : Subdivision F H) {C : F.Subgraph} {a : U} {t : V} :
    (M.image C).Adj (M.branch a) t ↔ ∃ (b : U) (h : C.Adj a b), t = (M.path (C.adj_sub h)).snd := by
  constructor
  · rintro ⟨u,v,h,he⟩
    have hmem := (Walk.mem_verts_toSubgraph _).mp he.fst_mem
    rcases M.no_inner_branch (C.adj_sub h) a hmem with rfl | rfl
    · exact ⟨v,h,((M.isPath (C.adj_sub h)).snd_of_toSubgraph_adj he).symm⟩
    · have he' : (M.path (C.adj_sub h.symm)).toSubgraph.Adj (M.branch a) t := by
        rwa [M.reverse (C.adj_sub h),Walk.toSubgraph_reverse]
      exact ⟨u,h.symm,((M.isPath (C.adj_sub h.symm)).snd_of_toSubgraph_adj he').symm⟩
  · rintro ⟨b,h,rfl⟩
    have hne := M.branch.injective.ne (C.adj_sub h).ne
    exact ⟨a,b,h,(M.path (C.adj_sub h)).toSubgraph_adj_snd (Walk.not_nil_of_ne hne)⟩

private theorem image_two_neighbours_at_branch (M : Subdivision F H) {C : F.Subgraph}
    {a b c : U} (hab : C.Adj a b) (hac : C.Adj a c) (hne : b ≠ c)
    (h : ∀ t, C.Adj a t ↔ t = b ∨ t = c) :
    ∃ x y, x ≠ y ∧ ∀ t, (M.image C).Adj (M.branch a) t ↔ t = x ∨ t = y := by
  let p := M.path (C.adj_sub hab)
  let q := M.path (C.adj_sub hac)
  have hp : ¬ p.Nil := Walk.not_nil_of_ne (M.branch.injective.ne (C.adj_sub hab).ne)
  have hq : ¬ q.Nil := Walk.not_nil_of_ne (M.branch.injective.ne (C.adj_sub hac).ne)
  have hneE : s(a,b) ≠ s(a,c) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨_,he⟩ | ⟨he,_⟩
    · exact hne he
    · exact (C.adj_sub hac).ne he
  refine ⟨p.snd,q.snd,?_,?_⟩
  · intro he
    obtain ⟨w,hw,hwb,hwc⟩ := M.disjoint_paths (C.adj_sub hab) (C.adj_sub hac) hneE p.snd
      (List.mem_of_mem_tail (p.snd_mem_tail_support hp)) (he.symm ▸ List.mem_of_mem_tail (q.snd_mem_tail_support hq))
    have he' : w = a := by
      rcases hwb with h | rfl
      · exact h
      · exact hwc.resolve_right hne
    exact (p.adj_snd hp).ne (hw.trans (congrArg M.branch he')).symm
  · intro t
    rw [M.image_adj_at_branch]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rcases (h u).mp hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨b,hab,rfl⟩
      · exact ⟨c,hac,rfl⟩

private theorem image_neighbours_on_segment (M : Subdivision F H) {C : F.Subgraph}
    {a b : U} (h : C.Adj a b) {x : V} (hx : x ∈ (M.path (C.adj_sub h)).support)
    (hxa : x ≠ M.branch a) (hxb : x ≠ M.branch b) :
    (M.image C).neighborSet x = (M.path (C.adj_sub h)).toSubgraph.neighborSet x := by
  ext t
  constructor
  · rintro ⟨u,v,he,hAdj⟩
    have hmem := (Walk.mem_verts_toSubgraph _).mp hAdj.fst_mem
    have heq : s(a,b) = s(u,v) := by
      by_contra hn
      obtain ⟨w,hw,h',_⟩ := M.disjoint_paths (C.adj_sub h) (C.adj_sub he) hn x hx hmem
      exact h'.elim (fun e => hxa (hw.trans (congrArg M.branch e))) (fun e => hxb (hw.trans (congrArg M.branch e)))
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hAdj
    · rw [M.reverse (C.adj_sub h), Walk.toSubgraph_reverse] at hAdj
      exact hAdj
  · intro ht
    exact ⟨a,b,h,ht⟩

/-- Replacing the edges of a circuit by a subdivision's paths retains
a circuit on the expanded boundary. -/
theorem image_isCircuit [Finite U] [Finite V] (M : Subdivision F H) {C : F.Subgraph}
    (hc : IsCircuit C) : IsCircuit (M.image C) := by
  have hconn : C.coe.Connected := by
    obtain ⟨_,p,_,rfl⟩ := hc
    exact Subgraph.connected_iff'.mp p.toSubgraph_connected
  apply isCircuit_of_two_neighbours (M.image_connected hconn)
  rintro x (⟨a,ha,rfl⟩ | ⟨a,b,h,hx⟩)
  · obtain ⟨b,c,hne,h⟩ := exists_two_disk_neighbours hc a ha
    exact M.image_two_neighbours_at_branch ((h b).mpr (Or.inl rfl)) ((h c).mpr (Or.inr rfl)) hne h
  · by_cases ha : x = M.branch a
    · subst x
      obtain ⟨b,c,hne,h'⟩ := exists_two_disk_neighbours hc a h.fst_mem
      exact M.image_two_neighbours_at_branch ((h' b).mpr (Or.inl rfl)) ((h' c).mpr (Or.inr rfl)) hne h'
    · by_cases hb : x = M.branch b
      · subst x
        obtain ⟨a,c,hne,h'⟩ := exists_two_disk_neighbours hc b h.snd_mem
        exact M.image_two_neighbours_at_branch ((h' a).mpr (Or.inl rfl)) ((h' c).mpr (Or.inr rfl)) hne h'
      · let p := M.path (C.adj_sub h)
        obtain ⟨i,hi,hbound⟩ := Walk.mem_support_iff_exists_getVert.mp hx
        have hi₀ : i ≠ 0 := fun h => ha (hi.symm.trans (h ▸ p.getVert_zero))
        have hi₁ : i < p.length := by
          by_contra! hn
          exact hb (hi.symm.trans (p.getVert_of_length_le hn))
        have hd := M.image_neighbours_on_segment h hx ha hb
        have h₂ := (M.isPath (C.adj_sub h)).ncard_neighborSet_toSubgraph_internal_eq_two hi₀ hi₁
        obtain ⟨u,v,hne,hUV⟩ := Set.ncard_eq_two.mp (show ((M.image C).neighborSet x).ncard = 2 from
          hd.symm ▸ hi ▸ h₂)
        exact ⟨u,v,hne,fun t => show t ∈ (M.image C).neighborSet x ↔ t ∈ ({u,v} : Set V) by rw [hUV]⟩

end Paper2.Surfaces.HegdeThomas.Subdivision
