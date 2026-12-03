module

public import Paper2.ExtHT2018.RigidBridges
public import Paper2.ExtHT2018.PatchSociety
public import GraphMinor.HP25.CycleEdges

/-! Lift the two legs of a patch crossing to clean paths in the host,
each carried by a single bridge of the subdivision. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set GraphMinor

variable {V : Type} {G : SimpleGraph V}

private theorem mem_rim_edge_of_indices {T : List V} (hT : T.Nodup)
    {a b : V} {i j : ℕ} (hi : T[i]? = some a) (hj : T[j]? = some b)
    (hab : ∃ e ∈ T.zip (T.rotate 1), s(e.1,e.2) = s(a,b)) :
    j = (i + 1) % T.length ∨ i = (j + 1) % T.length := by
  obtain ⟨e,he,h⟩ := hab
  obtain ⟨k,hk,hke⟩ := List.mem_iff_getElem.mp he
  have hkl : k < T.length := by simpa using hk
  have hkr : k < (T.rotate 1).length := by simpa using hk
  have hpair : (T.zip (T.rotate 1))[k]'hk = (T[k]'hkl,(T.rotate 1)[k]'hkr) :=
    List.getElem_zip
  rw [hpair] at hke
  have hrot : (T.rotate 1)[k]'hkr = T[(k + 1) % T.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getElem_rotate]
  have pos {m n : ℕ} {z : V} (hm : T[m]? = some z) (hn : T[n]? = some z) : m = n :=
    (hT.getElem?_inj (List.getElem?_eq_some_iff.mp hm).1).mp (hm.trans hn.symm)
  have hget : T[k]? = some e.1 := List.getElem?_eq_some_iff.mpr ⟨hkl,congrArg Prod.fst hke⟩
  have hnext : T[(k+1) % T.length]? = some e.2 := List.getElem?_eq_some_iff.mpr
    ⟨Nat.mod_lt _ (by omega),hrot.symm.trans (congrArg Prod.snd hke)⟩
  rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Or.inl ((pos hj (hb ▸ hnext)).trans (congrArg (fun t => (t+1) % T.length) (pos hi (ha ▸ hget)).symm))
  · exact Or.inr ((pos hi (hb ▸ hnext)).trans (congrArg (fun t => (t+1) % T.length) (pos hj (ha ▸ hget)).symm))

private theorem leg_has_bridge {S C : G.Subgraph}
    (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph) (hCS : C ≤ S)
    (hAssign : ∀ B, B.val.verts ∩ S.verts ⊆ (assign B).verts)
    {T : List V} (hT : {x | x ∈ T} = C.verts)
    {a b : V} (hab : a ≠ b) (hNo : ¬ C.Adj a b)
    (p : (bridgePatch assign C).spanningCoe.Walk a b)
    (hp : HP25.IsTPath (bridgePatch assign C).spanningCoe T p) :
    ∃ B : {B : G.Subgraph // IsBridge S B}, assign B = C ∧
      (p.mapLe (fun _ _ he => (bridgePatch assign C).adj_sub he)).toSubgraph ≤ B.val ∧
      ∀ x ∈ p.support, x ∈ S.verts → x = a ∨ x = b := by
  let K := bridgePatch assign C
  have support (x : V) (hx : x ∈ p.support) : x ∈ K.verts := by
    have ha : a ∈ K.verts := (le_sup_left : C ≤ K).1 (hT ▸ hp.2.1)
    clear hp hab hNo hT hAssign hCS
    induction p with
    | nil => exact (List.mem_singleton.mp hx).symm ▸ ha
    | cons h p ih =>
      rcases List.mem_cons.mp hx with he | ht
      · exact he.symm ▸ ha
      · exact ih ht h.snd_mem
  have clean (x : V) (hx : x ∈ p.support) (hxS : x ∈ S.verts) : x = a ∨ x = b := by
    by_contra! h
    have hxC : x ∈ C.verts := by
      by_contra hn
      exact outside_bridgePatch assign hAssign ⟨hxS,hn⟩ (support x hx)
    exact (hp.2.2.2 x hx h.1 h.2).1 (hT.symm ▸ hxC)
  let q := p.mapLe (fun _ _ he => K.adj_sub he)
  have hnil := Walk.not_nil_of_ne (p := p) hab
  have hadj := p.adj_snd hnil
  have ht : p.snd ∈ p.support := List.mem_of_mem_tail (p.snd_mem_tail_support hnil)
  have hne : ¬ C.Adj a p.snd := by
    intro h
    exact (clean _ ht (hCS.1 h.snd_mem)).elim hadj.ne.symm (fun he => hNo (he ▸ h))
  have hIn : K.Adj a p.snd := hadj
  simp only [K,bridgePatch,Subgraph.sup_adj,Subgraph.iSup_adj,exists_prop] at hIn
  obtain ⟨B,hBC,hadjB⟩ := hIn.resolve_left hne
  refine ⟨B,hBC,?_,clean⟩
  have hax : a ∈ S.verts := hCS.1 (hT ▸ hp.2.1)
  have hbx : b ∈ S.verts := hCS.1 (hT ▸ hp.2.2.1)
  by_cases he : p.snd = b
  · have habQ : s(a,b) ∈ q.edges := by
      have he' := p.mk_start_snd_mem_edges hnil
      have hmap : q.edges = p.edges := by
        simp [q,Walk.mapLe,Walk.edges_map]
      rw [hmap]
      rw [congrArg (fun t => s(a,t)) he] at he'
      exact he'
    have hq := (hp.1.mapLe _).eq_adj_toWalk_of_mem_edges habQ
    rw [hq,Adj.toSubgraph_toWalk]
    have hB' : B.val.Adj a b := he ▸ hadjB
    refine ⟨?_,?_⟩
    · intro z hz
      exact hz.elim (fun e => e.symm ▸ hB'.fst_mem) (fun e => e.symm ▸ hB'.snd_mem)
    · intro x y h
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hB'
      · exact hB'.symm
  · have hout : p.snd ∉ S.verts := fun h => (clean _ ht h).elim hadj.ne.symm he
    have hqclean : ∀ x ∈ q.support, x ∈ S.verts → x = a ∨ x = b := by simpa [q] using clean
    exact B.property.path_subset_of_internal q (by rw [show q.support = p.support from HP25.support_mapLe _ _]; exact ht)
      hadjB.snd_mem hout
      hqclean (hp.1.mapLe _) hax hbx

/-- The bridge labels of a crossed patch are retained when its crossing
is read as two disjoint clean walks in the host. -/
theorem crossed_patch_has_clean_legs {S C : G.Subgraph} (hCS : C ≤ S)
    (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph)
    (hAssign : ∀ B, B.val.verts ∩ S.verts ⊆ (assign B).verts)
    {T : List V} (hT : T.Nodup) (hTV : {x | x ∈ T} = C.verts)
    (hEdges : ∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1,e.2) = s(u,v))
    (hcross : HP25.IsCrossed (bridgePatch assign C).spanningCoe T) :
    ∃ (a b c d : V) (p : G.Walk a b) (q : G.Walk c d),
      HP25.IsCrossing G T p q ∧
      (∀ x ∈ p.support, x ∈ S.verts → x = a ∨ x = b) ∧
      (∀ x ∈ q.support, x ∈ S.verts → x = c ∨ x = d) ∧
      ∃ B D : {B : G.Subgraph // IsBridge S B},
        assign B = C ∧ assign D = C ∧ p.toSubgraph ≤ B.val ∧ q.toSubgraph ≤ D.val := by
  obtain ⟨a,b,c,d,p,q,⟨i,r,j,s,hir,hrj,hjs,hi,hr,hj,hs⟩,hp,hq,hdis⟩ := hcross
  have hs' := (List.getElem?_eq_some_iff.mp hs).1
  have hab : a ≠ b := by
    intro he
    exact (by omega : i ≠ j) ((hT.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1).mp
      (hi.trans (he.symm ▸ hj.symm)))
  have hcd : c ≠ d := by
    intro he
    exact (by omega : r ≠ s) ((hT.getElem?_inj (List.getElem?_eq_some_iff.mp hr).1).mp
      (hr.trans (he.symm ▸ hs.symm)))
  have noab : ¬ C.Adj a b := by
    intro h
    rcases mem_rim_edge_of_indices hT hi hj ((hEdges a b).mp h) with ht | ht
    · rw [Nat.mod_eq_of_lt (by omega)] at ht
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at ht
      omega
  have nocd : ¬ C.Adj c d := by
    intro h
    rcases mem_rim_edge_of_indices hT hr hs ((hEdges c d).mp h) with ht | ht
    · rw [Nat.mod_eq_of_lt (by omega)] at ht
      omega
    · by_cases h : s + 1 < T.length
      · rw [Nat.mod_eq_of_lt h] at ht
        omega
      · rw [show s + 1 = T.length by omega,Nat.mod_self] at ht
        omega
  obtain ⟨B,hB,hpB,hclean⟩ := leg_has_bridge assign hCS hAssign hTV hab noab p hp
  obtain ⟨D,hD,hqD,hclean'⟩ := leg_has_bridge assign hCS hAssign hTV hcd nocd q hq
  let k : (bridgePatch assign C).spanningCoe ≤ G := fun _ _ h => (bridgePatch assign C).adj_sub h
  exact ⟨a,b,c,d,p.mapLe k,q.mapLe k,
    ⟨⟨i,r,j,s,hir,hrj,hjs,hi,hr,hj,hs⟩,hp.mapLe k,hq.mapLe k,by simpa using hdis⟩,
    by simpa using hclean,by simpa using hclean',B,D,hB,hD,hpB,hqD⟩

end Paper2.Surfaces.HegdeThomas
