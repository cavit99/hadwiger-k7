module

public import Paper2.ExtHT2018.CubicTwin

/-! A split at an endpoint of the deleted neighbour edge of a cubic
twin recovers a nonconforming split of the expansion. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} [Finite U]

/-- Keep the twin on the first side of the split as `v`, and contract
the other twin to the second side. The contraction restores the edge
`qw` at that second side. -/
theorem cubicTwin_split_at_linked_neighbour
    {v q w : U} (hvq : F.Adj v q) (hvw : F.Adj v w) (hqw : F.Adj q w)
    (honly : ∀ {a b}, F.Adj a b → F.Adj v a → F.Adj v b → s(a,b) = s(q,w))
    (S : Split (cubicTwin F v) (some q)) {p z : Option U}
    (htwins : (p = some v ∧ z = none) ∨ (p = none ∧ z = some v))
    (hp : p ∈ S.first) (hz : z ∉ S.first) :
    ∃ T : Split F q, v ∈ T.first ∧ w ∉ T.first ∧
      (∀ a, a ≠ v → (a ∈ T.first ↔ some a ∈ S.first)) ∧ IsMinor T.graph S.graph := by
  classical
  let E := cubicTwin F v
  let e (a : U) : Option U := if a = v then p else some a
  have ev : e v = p := by simp [e]
  have eo {a : U} (ha : a ≠ v) : e a = some a := by simp [e,ha]
  have pne {a : U} (ha : a ≠ v) : some a ≠ p := by
    rcases htwins with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact fun h => ha (Option.some.inj h)
    · exact Option.some_ne_none a
  have hinj : Function.Injective e := by
    intro a b h
    by_cases ha : a = v
    · subst a
      by_contra hb
      exact pne (Ne.symm hb) ((ev.symm.trans h).trans (eo (Ne.symm hb))).symm
    by_cases hb : b = v
    · subst b
      exact (pne ha ((eo ha).symm.trans (h.trans ev))).elim
    exact Option.some.inj ((eo ha).symm.trans (h.trans (eo hb)))
  have heq : e q = some q := eo hvq.ne.symm
  have hew : e w = some w := eo hvw.ne.symm
  have hexclude (a : U) : e a ≠ z := by
    by_cases ha : a = v
    · subst a
      rw [ev]
      rcases htwins with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Option.some_ne_none v
      · exact (Option.some_ne_none v).symm
    · rw [eo ha]
      rcases htwins with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact Option.some_ne_none a
      · exact fun h => ha (Option.some.inj h)
  have hit (t : Option U) (ht : t ≠ z) : ∃ a, e a = t := by
    rcases htwins with ⟨hp',rfl⟩ | ⟨hp',rfl⟩
    · cases t with
      | none => exact (ht rfl).elim
      | some t =>
        refine ⟨t,?_⟩
        by_cases h : t = v
        · exact h.symm ▸ (ev.trans hp')
        · exact eo h
    · cases t with
      | none => exact ⟨v,ev.trans hp'⟩
      | some t => exact ⟨t,eo (fun h => ht (congrArg some h))⟩
  have twin_link (a : U) : E.Adj p (some a) ↔ F.Adj v a := by
    rcases htwins with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rw [cubicTwin_adj_some_some]
      simp
    · exact cubicTwin_adj_none_some v a
  have other_link (a : U) : E.Adj z (some a) ↔ F.Adj v a := by
    rcases htwins with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact cubicTwin_adj_none_some v a
    · rw [cubicTwin_adj_some_some]
      simp
  have only_q {a : U} (ha : F.Adj q a) (hv : F.Adj v a) : a = w := by
    rcases Sym2.eq_iff.mp (honly ha hvq hv) with h | h
    · exact h.2
    · exact (hqw.ne h.1).elim
  have hneigh (a : U) : E.Adj (some q) (e a) ↔ F.Adj q a ∧ a ≠ w := by
    by_cases ha : a = v
    · subst a
      rw [ev,adj_comm,twin_link]
      exact ⟨fun _ => ⟨hvq.symm,hvw.ne⟩,fun _ => hvq⟩
    · rw [eo ha,cubicTwin_adj_some_some]
      exact ⟨fun h => ⟨h.1,fun e => h.2 ⟨hvq,e.symm ▸ hvw⟩⟩,
        fun h => ⟨h.1,fun hh => h.2 (only_q h.1 hh.2)⟩⟩
  let L : Set U := {a | e a ∈ S.first}
  have hL : L ⊆ F.neighborSet q := fun a ha => ((hneigh a).mp (S.subset ha)).1
  have hwL : w ∉ L := fun h => ((hneigh w).mp (S.subset h)).2 rfl
  have hfirst : e '' L = S.first := by
    ext t
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro ht
      obtain ⟨a,rfl⟩ := hit t (fun h => hz (h ▸ ht))
      exact ⟨a,ht,rfl⟩
  let R := F.neighborSet q \ L
  have hW : w ∈ R := ⟨hqw,hwL⟩
  have hRw : R = (R \ {w}) ∪ {w} := by
    ext a
    constructor
    · intro ha
      by_cases h : a = w
      · exact Or.inr h
      · exact Or.inl ⟨ha,h⟩
    · rintro (h | (rfl : a = w))
      · exact h.1
      · exact hW
  have hsecond : E.neighborSet (some q) \ S.first = (e '' (R \ {w})) ∪ {z} := by
    ext t
    constructor
    · rintro ⟨ht,hn⟩
      by_cases h : t = z
      · exact Or.inr h
      · obtain ⟨a,rfl⟩ := hit t h
        obtain ⟨ha,haw⟩ := (hneigh a).mp ht
        exact Or.inl ⟨a,⟨⟨ha,hn⟩,haw⟩,rfl⟩
    · rintro (⟨a,ha,rfl⟩ | (rfl : t = z))
      · exact ⟨(hneigh a).mpr ⟨ha.1.1,ha.2⟩,ha.1.2⟩
      · exact ⟨((other_link q).mpr hvq).symm,hz⟩
  have hcard : (E.neighborSet (some q) \ S.first).ncard = R.ncard := by
    have hdis : Disjoint (e '' (R \ {w})) ({z} : Set (Option U)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a,_,rfl⟩ h
      exact hexclude a h
    have hdis' : Disjoint (R \ {w}) ({w} : Set U) := by
      rw [Set.disjoint_left]
      exact fun _ h => h.2
    calc
      _ = (R \ {w}).ncard + 1 := by
        rw [hsecond,Set.ncard_union_eq hdis,Set.ncard_image_of_injective _ hinj,Set.ncard_singleton]
      _ = ((R \ {w}) ∪ {w}).ncard := by rw [Set.ncard_union_eq hdis',Set.ncard_singleton]
      _ = R.ncard := congrArg Set.ncard hRw.symm
  have hcard' : S.first.ncard = L.ncard := hfirst ▸ Set.ncard_image_of_injective _ hinj
  let T : Split F q := ⟨L,hL,hcard' ▸ S.first_size,hcard ▸ S.second_size⟩
  have hvT : v ∈ T.first := by change e v ∈ S.first; rwa [ev]
  have hrel {a b : U} (hab : F.Adj a b) (hn : s(a,b) ≠ s(q,w)) : E.Adj (e a) (e b) := by
    by_cases ha : a = v
    · subst a
      rw [ev,eo hab.ne.symm,twin_link]
      exact hab
    by_cases hb : b = v
    · subst b
      rw [eo hab.ne,ev,adj_comm,twin_link]
      exact hab.symm
    · rw [eo ha,eo hb,cubicTwin_adj_some_some]
      exact ⟨hab,fun h => hn (honly hab h.1 h.2)⟩
  have endpoint {a b : U} (hab : F.Adj a b) :
      S.endpoint (e a) (e b) = (T.endpoint a b).map e := by
    by_cases ha : a = q
    · subst a
      rw [heq]
      by_cases h : e b ∈ S.first
      · rw [S.endpoint_of_first h,T.endpoint_of_first (show b ∈ T.first from h)]
        change some (some q) = some (e q)
        rw [heq]
      · have h' : b ∉ T.first := h
        rw [show S.endpoint (some q) (e b) = none from ite_eq_left ⟨rfl,h⟩,
          show T.endpoint q b = none from ite_eq_left ⟨rfl,h'⟩]
        rfl
    · rw [S.endpoint_of_ne (fun h => ha (hinj (h.trans heq.symm))),T.endpoint_of_ne ha]
      rfl
  let bag (a : Option U) : Set (Option (Option U)) :=
    a.elim {none,some z} (fun a => {some (e a)})
  have hmap (a : Option U) : a.map e ∈ bag a := by
    cases a with
    | none => exact Or.inl rfl
    | some a => exact rfl
  have hsurplus : some z ∈ bag none := Or.inr rfl
  have hqw' : T.endpoint q w = none := ite_eq_left ⟨rfl,hwL⟩
  have hezw : S.graph.Adj (some z) (some (e w)) := by
    have hzq : z ≠ some q := heq ▸ (hexclude q).symm
    have hwq : e w ≠ some q := fun h => hqw.ne.symm (hinj (h.trans heq.symm))
    have h := S.adj_endpoint ((other_link w).mpr hvw)
    rw [S.endpoint_of_ne hzq,S.endpoint_of_ne (hew ▸ hwq)] at h
    exact hew.symm ▸ h
  have old {a b : U} (hab : F.Adj a b) :
      ∃ x ∈ bag (T.endpoint a b), ∃ y ∈ bag (T.endpoint b a), S.graph.Adj x y := by
    by_cases h : s(a,b) = s(q,w)
    · have step : ∃ x ∈ bag (T.endpoint q w), ∃ y ∈ bag (T.endpoint w q), S.graph.Adj x y := by
        rw [hqw',T.endpoint_of_ne hqw.ne.symm]
        exact ⟨some z,hsurplus,some (e w),rfl,hezw⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact step
      · obtain ⟨x,hx,y,hy,he⟩ := step
        exact ⟨y,hy,x,hx,he.symm⟩
    · have he := S.adj_endpoint (hrel hab h)
      rw [endpoint hab,endpoint hab.symm] at he
      exact ⟨_,hmap _,_,hmap _,he⟩
  have hnew : S.graph.Adj (some (e q)) none := heq.symm ▸ S.first_mate_adj
  have hzc : S.graph.Adj none (some z) := S.second_edge ((other_link q).mpr hvq).symm hz
  refine ⟨T,hvT,hwL,fun a ha => by change e a ∈ S.first ↔ _; rw [eo ha],
    ⟨{bag := bag, connected := ?_, disjoint := ?_, contact := ?_}⟩⟩
  · intro a
    cases a with
    | none => exact induce_pair_connected_of_adj hzc
    | some a => change (S.graph.induce ({some (e a)} : Set _)).Connected; simp
  · rintro (_ | a) (_ | b) hab
    · exact (hab rfl).elim
    · rw [Set.disjoint_left]
      rintro _ (rfl | rfl) h
      · exact Option.some_ne_none _ h.symm
      · exact hexclude b (Option.some.inj h).symm
    · rw [Set.disjoint_left]
      rintro _ (rfl : _ = some (e a)) (h | h)
      · exact Option.some_ne_none _ h
      · exact hexclude a (Option.some.inj h)
    · exact Set.disjoint_singleton.mpr (fun h => hab (congrArg some (hinj (Option.some.inj h))))
  · intro a b h
    rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) |
      ⟨_,⟨a,b,h,rfl,rfl⟩ | ⟨a,b,h,rfl,rfl⟩⟩
    · exact h.elim
    · exact ⟨some (e q),rfl,none,Or.inl rfl,hnew⟩
    · exact ⟨none,Or.inl rfl,some (e q),rfl,hnew.symm⟩
    · exact old h
    · obtain ⟨x,hx,y,hy,he⟩ := old h
      exact ⟨y,hy,x,hx,he.symm⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} [Finite U] {F : SimpleGraph U} {D : Disks F}

/-- Split the neighbour at an endpoint of the deleted edge. The
restored edge is common to the two disks crossed at this endpoint,
forcing the split of the original graph to be nonconforming. -/
theorem cubicTwin_linked_split_nonconforming
    (hD : DiskIntersections D) (hc : ∀ C ∈ D, IsCircuit C)
    (hd : ∀ e ∈ F.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    {v q w : U} (hv : (F.neighborSet v).ncard = 3)
    (hvq : F.Adj v q) (hvw : F.Adj v w) (hqw : F.Adj q w)
    (honly : ∀ {a b}, F.Adj a b → F.Adj v a → F.Adj v b → s(a,b) = s(q,w))
    (S : Split (cubicTwin F v) (some q)) (hp : some v ∈ S.first) (hz : none ∉ S.first) :
    ∃ T : Split F q, ¬ T.Conforming D ∧ IsMinor T.graph S.graph := by
  classical
  obtain ⟨A,hA,hAvq,hAvw⟩ := exists_disk_of_degree_three hc hD hd hvq hvw hqw.ne hv
  obtain ⟨P,Q,hPQ,hPQs⟩ := Set.ncard_eq_two.mp (hd s(q,w) hqw)
  have hP : P ∈ {C ∈ D | s(q,w) ∈ C.edgeSet} := hPQs.symm ▸ Or.inl rfl
  have hQ : Q ∈ {C ∈ D | s(q,w) ∈ C.edgeSet} := hPQs.symm ▸ Or.inr rfl
  have hAqw : A.Adj q w := by
    by_cases h : A = P
    · exact h.symm ▸ hP.2
    · exact (hD hA hP.1 h hqw.ne ⟨hAvq.snd_mem,hP.2.fst_mem⟩
        ⟨hAvw.snd_mem,hP.2.snd_mem⟩).1
  have exists_C : ∃ C ∈ D, A ≠ C ∧ C.Adj q w := by
    by_cases h : A = P
    · exact ⟨Q,hQ.1,fun e => hPQ (h.symm.trans e),hQ.2⟩
    · exact ⟨P,hP.1,h,hP.2⟩
  obtain ⟨C,hC,hAC,hCqw⟩ := exists_C
  have hvC : v ∉ C.verts := by
    intro h
    rcases (hD hA hC hAC hqw.ne ⟨hAqw.fst_mem,hCqw.fst_mem⟩
      ⟨hAqw.snd_mem,hCqw.snd_mem⟩).2.2 v ⟨hAvq.fst_mem,h⟩ with h | h
    · exact hvq.ne h
    · exact hvw.ne h
  have exists_next : ∃ n, n ≠ w ∧ C.Adj q n := by
    obtain ⟨x,y,hxy,h⟩ := exists_two_disk_neighbours (hc C hC) q hCqw.fst_mem
    rcases (h w).mp hCqw with rfl | rfl
    · exact ⟨y,hxy.symm,(h y).mpr (Or.inr rfl)⟩
    · exact ⟨x,hxy,(h x).mpr (Or.inl rfl)⟩
  obtain ⟨n,hnw,hCqn⟩ := exists_next
  have hnv : n ≠ v := fun h => hvC (h ▸ hCqn.snd_mem)
  have hE : (cubicTwin F v).Adj (some q) (some n) := by
    rw [cubicTwin_adj_some_some]
    refine ⟨C.adj_sub hCqn,fun h => ?_⟩
    rcases Sym2.eq_iff.mp (honly (C.adj_sub hCqn) h.1 h.2) with h | h
    · exact hnw h.2
    · exact hqw.ne h.1
  have realise (S' : Split (cubicTwin F v) (some q)) {p z : Option U}
      (ht : (p = some v ∧ z = none) ∨ (p = none ∧ z = some v))
      (hp' : p ∈ S'.first) (hz' : z ∉ S'.first) (hn' : some n ∈ S'.first) :
      ∃ T : Split F q, ¬ T.Conforming D ∧ IsMinor T.graph S'.graph := by
    obtain ⟨T,hvT,hwT,hfirst,hm⟩ :=
      cubicTwin_split_at_linked_neighbour hvq hvw hqw honly S' ht hp' hz'
    have hnT := (hfirst n hnv).mpr hn'
    have hAcross : T.Crosses A := ⟨v,hvT,w,hwT,hAvq.symm,hAqw⟩
    have hCcross : T.Crosses C := ⟨n,hnT,w,hwT,hCqn,hCqw⟩
    have hne (h : T.Conforming D) : False := by
      have hh := h.crossing_intersection hA hC hAcross hCcross hAC
      have hw : w ∈ ({q} : Set U) := hh ▸ ⟨hAqw.snd_mem,hCqw.snd_mem⟩
      exact hqw.ne.symm hw
    exact ⟨T,hne,hm⟩
  by_cases hnS : some n ∈ S.first
  · exact realise S (Or.inl ⟨rfl,rfl⟩) hp hz hnS
  · have hp' : none ∈ S.flip.first := ⟨((cubicTwin_adj_none_some v q).mpr hvq).symm,hz⟩
    have hz' : some v ∉ S.flip.first := fun h => h.2 hp
    obtain ⟨T,hT,hm⟩ := realise S.flip (Or.inr ⟨rfl,rfl⟩) hp' hz' ⟨hE,hnS⟩
    exact ⟨T,hT,hm.trans S.flip_isMinor⟩

end Paper2.Surfaces.HegdeThomas
