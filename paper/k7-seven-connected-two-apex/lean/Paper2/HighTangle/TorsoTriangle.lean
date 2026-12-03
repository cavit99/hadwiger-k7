module

public import Paper2.HighTangle.Fans
public import Paper2.HighTangle.MarkedCycle
public import Paper2.HighTangle.LowContact
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- A three-fan and a path joining two of its feet off the hub give a triangle
rooted at the feet. The lifted bags use only vertices of the fan and the path. -/
theorem rooted_triangle_of_fan_and_return [Finite V] {x : V} {Y : Set V}
    (P : Fan G x Y 3) {i j : Fin 3} (hij : i ≠ j)
    (Q : G.Walk (P.last i) (P.last j)) (hQ : Q.IsPath) (hxQ : x ∉ Q.support) :
    ∃ M : MinorModel (clique 3) G, (∀ k, P.last k ∈ M.bag k) ∧
      ∀ k, M.bag k ⊆ P.vertices ∪ walkVertices Q := by
  classical
  let tail (k : Fin 3) := walkVertices (P.walk k)
  let other := ⋃ k : {k : Fin 3 // k ≠ i}, tail k.val
  have hend : P.last j ∈ other := mem_iUnion.2 ⟨⟨j, hij.symm⟩, (P.walk j).end_mem_support⟩
  obtain ⟨a, ha, b, hb, L, hL, hLQ, hLint⟩ :=
    trim_between_vertex_sets Q hQ (U := tail i) (W := other) (P.walk i).end_mem_support hend
  obtain ⟨⟨l, hli⟩, hbl⟩ := mem_iUnion.1 hb
  have hab : a ≠ b := fun he => Set.disjoint_left.1 (P.disjoint hli.symm) (he ▸ ha) hbl
  have hnil : ¬ L.Nil := fun h => hab h.eq
  let connector := walkVertices L.dropLast
  have hconL : connector ⊆ walkVertices L := by
    intro v hv
    change v ∈ L.dropLast.support at hv
    rw [Walk.support_dropLast hnil] at hv
    exact List.mem_of_mem_dropLast hv
  have hbcon : b ∉ connector := by
    intro h
    have hn := hL.support_nodup
    rw [← L.support_dropLast_concat hnil] at hn
    exact (List.disjoint_of_nodup_append hn) h (by simp)
  have hdcon (k : Fin 3) (hki : k ≠ i) : Disjoint connector (tail k) := by
    refine Set.disjoint_left.2 ?_
    intro z hz hzk
    have hza : z ≠ a := fun h => Set.disjoint_left.1 (P.disjoint hki.symm) ha (h ▸ hzk)
    have hzb : z ≠ b := fun h => hbcon (h ▸ hz)
    exact Set.disjoint_left.1 hLint ⟨hconL hz, fun h => h.elim hza hzb⟩
      (Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hzk⟩))
  have hxcon : x ∉ connector := fun h => hxQ (hLQ (hconL h))
  let extra (k : Fin 3) : Set V :=
    if k = i then connector else if k = l then ∅ else {x}
  have extra_i : extra i = connector := ite_eq_left rfl
  have extra_l : extra l = ∅ := by unfold extra; rw [ite_eq_right hli, ite_eq_left rfl]
  have extra_hub (k : Fin 3) (hki : k ≠ i) (hkl : k ≠ l) : extra k = {x} := by
    unfold extra
    rw [ite_eq_right hki, ite_eq_right hkl]
  have eq_hub {k : Fin 3} {z : V} (hki : k ≠ i) (hkl : k ≠ l) (hz : z ∈ extra k) : z = x :=
    show z ∈ ({x} : Set V) from extra_hub k hki hkl ▸ hz
  let bag (k : Fin 3) := tail k ∪ extra k
  have htail (k : Fin 3) : tail k ⊆ bag k := subset_union_left
  have hcon : connector ⊆ bag i := by
    change connector ⊆ tail i ∪ extra i
    rw [extra_i]
    exact subset_union_right
  have hhub (k : Fin 3) (hki : k ≠ i) (hkl : k ≠ l) : x ∈ bag k := by
    exact Or.inr ((extra_hub k hki hkl).symm ▸ mem_singleton _)
  let M : MinorModel (clique 3) G :=
    { bag := bag
      connected := by
        intro k
        by_cases hk : k = i
        · subst k
          change (G.induce (tail i ∪ extra i)).Connected
          rw [extra_i]
          exact G.induce_union_connected
            (P.walk i).connected_induce_support.preconnected
            L.dropLast.connected_induce_support.preconnected
            (show (tail i ∩ connector).Nonempty from ⟨a, ha, L.dropLast.start_mem_support⟩)
        · by_cases hkl : k = l
          · subst k
            change (G.induce (tail l ∪ extra l)).Connected
            rw [extra_l, union_empty]
            exact (P.walk l).connected_induce_support
          · have hset : walkVertices (Walk.cons (P.edge k) (P.walk k)) = tail k ∪ {x} := by
              ext w
              simp [walkVertices, tail]
            change (G.induce (tail k ∪ extra k)).Connected
            rw [extra_hub k hk hkl, ← hset]
            exact (Walk.cons (P.edge k) (P.walk k)).connected_induce_support
      disjoint := by
        intro k m hkm
        apply Set.disjoint_left.2
        rintro z (hk | hk) (hm | hm)
        · exact Set.disjoint_left.1 (P.disjoint hkm) hk hm
        · by_cases hmi : m = i
          · subst m
            exact Set.disjoint_left.1 (hdcon k hkm) (extra_i ▸ hm) hk
          · by_cases hml : m = l
            · subst m
              exact (extra_l ▸ hm).elim
            · have hz := eq_hub hmi hml hm
              exact P.center_avoided k (hz ▸ hk)
        · by_cases hki : k = i
          · subst k
            exact Set.disjoint_left.1 (hdcon m hkm.symm) (extra_i ▸ hk) hm
          · by_cases hkl : k = l
            · subst k
              exact (extra_l ▸ hk).elim
            · have hz := eq_hub hki hkl hk
              exact P.center_avoided m (hz ▸ hm)
        · by_cases hki : k = i
          · subst k
            by_cases hml : m = l
            · subst m
              exact (extra_l ▸ hm).elim
            · have hz := eq_hub hkm.symm hml hm
              have hh : z ∈ connector := extra_i ▸ hk
              exact hxcon (hz ▸ hh)
          · by_cases hmi : m = i
            · subst m
              by_cases hkl : k = l
              · subst k
                exact (extra_l ▸ hk).elim
              · have hz := eq_hub hkm hkl hk
                have hh : z ∈ connector := extra_i ▸ hm
                exact hxcon (hz ▸ hh)
            · by_cases hkl : k = l
              · subst k
                exact (extra_l ▸ hk).elim
              · by_cases hml : m = l
                · subst m
                  exact (extra_l ▸ hm).elim
                · simp only [Fin.ext_iff] at hki hkl hmi hml hli hkm
                  omega
      contact := by
        intro k m hkm
        change k ≠ m at hkm
        have hp : L.penultimate ∈ connector := by
          change L.penultimate ∈ L.dropLast.support
          rw [Walk.support_dropLast hnil]
          exact L.penultimate_mem_dropLast_support hnil
        have conn : ∃ z ∈ bag i, ∃ w ∈ bag l, G.Adj z w :=
          ⟨L.penultimate, hcon hp, b, htail l hbl, L.adj_penultimate hnil⟩
        by_cases hki : k = i
        · subst k
          by_cases hml : m = l
          · rwa [hml]
          · exact ⟨P.first i, htail i (P.walk i).start_mem_support, x,
              hhub m hkm.symm hml, (P.edge i).symm⟩
        · by_cases hkl : k = l
          · subst k
            by_cases hmi : m = i
            · subst m
              obtain ⟨a, ha, b, hb, h⟩ := conn
              exact ⟨b, hb, a, ha, h.symm⟩
            · exact ⟨P.first l, htail l (P.walk l).start_mem_support, x,
                hhub m hmi hkm.symm, (P.edge l).symm⟩
          · exact ⟨x, hhub k hki hkl, P.first m,
              htail m (P.walk m).start_mem_support, P.edge m⟩ }
  refine ⟨M, fun k => htail k (P.walk k).end_mem_support, ?_⟩
  rintro k z (hz | hz)
  · exact Or.inl (Or.inr (mem_iUnion.2 ⟨k, hz⟩))
  · by_cases hki : k = i
    · subst k
      exact Or.inr (hLQ (hconL (extra_i ▸ hz)))
    · by_cases hkl : k = l
      · subst k
        exact (extra_l ▸ hz).elim
      · exact Or.inl (Or.inl (eq_hub hki hkl hz))

/-- A nonempty set disjoint from at least (k) vertices has at least (k)
neighbours in a (k)-connected graph. -/
theorem boundary_large_of_disjoint [Finite V] {k : ℕ} (hc : IsKConnected k G)
    {D S : Set V} (hD : D.Nonempty) (hDS : Disjoint D S) (hS : k ≤ S.ncard) :
    k ≤ (boundary G D).ncard := by
  by_contra! hbound
  obtain ⟨s, hs, hsb⟩ := exists_mem_notMem_of_ncard_lt_ncard (hbound.trans_le hS)
  let X := (D ∪ boundary G D)ᶜ
  have hX : X.Nonempty := ⟨s, fun h => h.elim (fun hd => Set.disjoint_left.1 hDS hd hs) hsb⟩
  have hDdis : Disjoint D X := Set.disjoint_left.2 fun _ hd hx => hx (Or.inl hd)
  have hcut : (D ∪ X)ᶜ ⊆ boundary G D := by
    intro v hv
    by_contra h
    exact hv (Or.inr (fun h' => h'.elim (fun hd => hv (Or.inl hd)) h))
  have h := hc.2 D X hD hX hDdis (fun _ hu _ hv h => hv
    (Or.inr ⟨fun hd => hv (Or.inl hd), _, hu, h.symm⟩))
  exact (not_le_of_gt hbound) (h.trans (ncard_le_ncard hcut))

private theorem three_fan_in_shore [Finite V] (hc : IsKConnected 3 G)
    {D S : Set V} (hDS : Disjoint D S) (hS : 3 ≤ S.ncard)
    (hboundary : boundary G D ⊆ S) {x : V} (hx : x ∈ D) :
    ∃ P : Fan G x S 3, P.vertices ⊆ D ∪ S := by
  classical
  let W := (D ∪ S) \ {x}
  let H := G.induce W
  let X : Set W := Subtype.val ⁻¹' G.neighborSet x
  let Y : Set W := Subtype.val ⁻¹' S
  have link : GraphMinor.HasDisjointPaths H X Y 3 := by
    apply GraphMinor.Menger.exists_disjointPaths H X Y inferInstance 3
    intro Z hZ
    by_contra! hsmall
    let U : Set W := {v | ∃ a ∈ X, ∃ p : H.Walk a v, ∀ w ∈ p.support, w ∉ Z}
    let R := insert x (Subtype.val '' U)
    have hUY : Disjoint U Y := by
      refine Set.disjoint_left.2 ?_
      rintro v ⟨a, ha, p, hp⟩ hv
      obtain ⟨w, hw, hwZ⟩ := hZ ⟨a, v, p.toPath.val, p.toPath.property, ha, hv⟩
      exact hp w (p.support_toPath_subset_support hw) hwZ
    have hRD : R ⊆ D := by
      rintro _ (rfl | ⟨v, hv, rfl⟩)
      · exact hx
      · exact v.2.1.elim id (fun hs => (Set.disjoint_left.1 hUY hv hs).elim)
    have hRb : boundary G R ⊆ Subtype.val '' Z := by
      rintro v ⟨hv, w, hw, e⟩
      have hvD : v ∈ D ∪ S := by
        by_cases hvD : v ∈ D
        · exact Or.inl hvD
        · exact Or.inr (hboundary ⟨hvD, w, hRD hw, e⟩)
      let v' : W := ⟨v, hvD, fun he => hv (Or.inl he)⟩
      refine ⟨v', ?_, rfl⟩
      by_contra hz
      have hnot : v' ∉ U := fun h => hv (Or.inr ⟨v', h, rfl⟩)
      apply hnot
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · refine ⟨v', e.symm, .nil, ?_⟩
        intro y hy
        have he : y = v' := by simpa using hy
        exact he.symm ▸ hz
      · obtain ⟨a, ha, p, hp⟩ := hw'
        have he : H.Adj w' v' := e.symm
        refine ⟨a, ha, p.append he.toWalk, ?_⟩
        intro y hy
        rw [Walk.mem_support_append_iff] at hy
        rcases hy with hy | hy
        · exact hp y hy
        · have he' : y = w' ∨ y = v' := by simpa [Adj.toWalk] using hy
          rcases he' with rfl | rfl
          · exact hp _ p.end_mem_support
          · exact hz
    have hlarge := boundary_large_of_disjoint hc (show R.Nonempty from ⟨x, mem_insert _ _⟩)
      (hDS.mono_left hRD) hS
    have hle := ncard_le_ncard hRb
    rw [ncard_image_of_injective _ Subtype.val_injective] at hle
    omega
  obtain ⟨P, hP⟩ := link
  let incl : H →g G := ⟨Subtype.val, fun h => h⟩
  let fan : Fan G x S 3 :=
    { first := fun i => (P i).first.val
      last := fun i => (P i).last.val
      edge := fun i => (P i).first_mem
      walk := fun i => (P i).walk.map incl
      isPath := fun i => (P i).isPath.map Subtype.val_injective
      last_mem := fun i => (P i).last_mem
      center_avoided := by
        intro i h
        rw [Walk.support_map] at h
        obtain ⟨w, _, he⟩ := List.mem_map.1 h
        exact w.2.2 he
      disjoint := by
        intro i j hij
        refine Set.disjoint_left.2 ?_
        intro w hw hw'
        have hmem₁ : w ∈ ((P i).walk.support.map incl) := by
          simpa only [Walk.support_map, Set.mem_ofPred_eq] using hw
        have hmem₂ : w ∈ ((P j).walk.support.map incl) := by
          simpa only [Walk.support_map, Set.mem_ofPred_eq] using hw'
        obtain ⟨v, hv, he⟩ := List.mem_map.1 hmem₁
        obtain ⟨v', hv', he'⟩ := List.mem_map.1 hmem₂
        have eq : v = v' := Subtype.ext (he.trans he'.symm)
        exact Set.disjoint_left.1 (hP hij) hv (eq ▸ hv') }
  refine ⟨fan, ?_⟩
  rintro z (rfl | hm)
  · exact Or.inl hx
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    change z ∈ ((P i).walk.map incl).support at hi
    rw [Walk.support_map] at hi
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hi
    exact w.2.1

/-- A discarded shore of a three-cut with a nontrivial component gives a
simultaneous rooted triangle lift within that shore and the separator. -/
theorem rooted_triangle_of_three_cut_shore [Finite V] (hc : IsKConnected 3 G)
    {D S : Set V} (hDS : Disjoint D S) (hS : S.ncard = 3)
    (hboundary : boundary G D ⊆ S) (hD : 2 ≤ D.ncard) :
    ∃ (r : Fin 3 ↪ V) (M : MinorModel (clique 3) G), range r = S ∧
      (∀ i, r i ∈ M.bag i) ∧ ∀ i, M.bag i ⊆ D ∪ S := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := (one_lt_ncard (Set.toFinite D)).1 (by omega : 1 < D.ncard)
  obtain ⟨P, hP⟩ := three_fan_in_shore hc hDS hS.ge hboundary hx
  let r : Fin 3 ↪ V := ⟨P.last, by
    intro i j h
    by_contra hij
    exact Set.disjoint_left.1 (P.disjoint hij) (P.walk i).end_mem_support (h.symm ▸ (P.walk j).end_mem_support)⟩
  have hr : range r = S := by
    refine eq_of_subset_of_ncard_le (fun z ⟨i, hi⟩ => hi ▸ P.last_mem i) ?_
    rw [ncard_range_of_injective r.injective, Nat.card_fin, hS]
  let removed := Dᶜ ∪ {x}
  let y' : ↥(removedᶜ) := ⟨y, fun h => h.elim (fun hd => hd hy) hxy.symm⟩
  let C := (delete G removed).connectedComponentMk y'
  let U := componentVertices C
  have hUsub : U ⊆ D \ {x} := by
    rintro _ ⟨v, _, rfl⟩
    exact ⟨by_contra fun hn => v.2 (Or.inl hn), fun h => v.2 (Or.inr h)⟩
  have hUnon : U.Nonempty := ⟨y, y', rfl, rfl⟩
  have hUdis : Disjoint U S := hDS.mono_left (hUsub.trans sdiff_subset)
  have hUb : boundary G U ⊆ (boundary G U ∩ S) ∪ {x} := by
    rintro v hv
    have hb : v ∈ removed := componentVertices_boundary_subset C hv
    refine hb.elim (fun hd => Or.inl ⟨hv, ?_⟩) Or.inr
    obtain ⟨_, w, hw, he⟩ := hv
    exact hboundary ⟨hd, w, (hUsub hw).1, he⟩
  have hlarge := boundary_large_of_disjoint hc hUnon hUdis hS.ge
  have hbound := (ncard_le_ncard hUb).trans (ncard_union_le _ _)
  rw [ncard_singleton] at hbound
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard (Set.toFinite (boundary G U ∩ S))).1 (by omega)
  obtain ⟨i, hi⟩ : a ∈ range r := hr.symm ▸ ha.2
  obtain ⟨j, hj⟩ : b ∈ range r := hr.symm ▸ hb.2
  have hij : i ≠ j := fun h => hab (hi.symm.trans (h ▸ hj))
  obtain ⟨_, u, hu, hau⟩ := ha.1
  obtain ⟨_, v, hv, hbv⟩ := hb.1
  obtain ⟨q⟩ := (componentVertices_connected C).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  let incl : G.induce U →g G := ⟨Subtype.val, fun h => h⟩
  let walk := (Walk.cons hau (q.map incl)).append hbv.symm.toWalk
  have hw : ∀ z ∈ walk.support, z ∈ D ∪ S ∧ z ≠ x := by
    intro z hz
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
    rcases hz with (rfl | hz) | hz
    · exact ⟨Or.inr ha.2, fun h => Set.disjoint_left.1 hDS hx (h ▸ ha.2)⟩
    · rw [Walk.support_map] at hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hz
      exact ⟨Or.inl (hUsub w.2).1, (hUsub w.2).2⟩
    · change z ∈ (hbv.symm.toWalk : G.Walk v b).support at hz
      have he : z = v ∨ z = b := by simpa [Adj.toWalk] using hz
      rcases he with rfl | rfl
      · exact ⟨Or.inl (hUsub hv).1, (hUsub hv).2⟩
      · exact ⟨Or.inr hb.2, fun h => Set.disjoint_left.1 hDS hx (h ▸ hb.2)⟩
  have e₁ : P.last i = a := hi
  have e₂ : P.last j = b := hj
  let Q : G.Walk (P.last i) (P.last j) := walk.toPath.val.copy e₁.symm e₂.symm
  have hQ : Q.IsPath := (walk.toPath.val.isPath_copy e₁.symm e₂.symm).2 walk.toPath.property
  have hQw : walkVertices Q ⊆ walkVertices walk := by
    intro z hz
    simp only [walkVertices, mem_ofPred_eq, Q, Walk.support_copy] at hz ⊢
    exact walk.support_toPath_subset_support hz
  obtain ⟨M, hm, hm'⟩ := rooted_triangle_of_fan_and_return P hij Q hQ
    (fun h => (hw x (hQw h)).2 rfl)
  exact ⟨r, M, hr, hm, fun i => (hm' i).trans (union_subset hP (fun z hz => (hw z (hQw hz)).1))⟩

end Paper2.HighTangle
