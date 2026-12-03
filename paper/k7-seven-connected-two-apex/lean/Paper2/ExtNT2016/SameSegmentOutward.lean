module

public import Paper2.ExtNT2016.SameSegmentShelter

/-! Move an extreme foot of a same-segment tripod past the sheltered
interval when an escape meets one of the exterior paths before the leg. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

private theorem append_path_at_contact {a b c : V} {P : G.Walk a b} {Q : G.Walk b c}
    (hP : P.IsPath) (hQ : Q.IsPath)
    (h : ∀ x ∈ P.support, x ∈ Q.support → x = b) : (P.append Q).IsPath := by
  apply (Walk.isPath_append P Q).mpr
  refine ⟨hP, hQ.tail, fun x hx hq => ?_⟩
  have he := h x hx (List.mem_of_mem_tail hq)
  have hn := hQ.support_nodup
  rw [← Q.cons_tail_support, List.nodup_cons] at hn
  exact hn.1 (he ▸ hq)

theorem core_path {D : Set V} {u v : V} (hD : (G.induce D).Connected)
    (hu : u ∉ D) (hv : v ∉ D) (hne : u ≠ v)
    (ha : ∃ x ∈ D, G.Adj u x) (hb : ∃ x ∈ D, G.Adj v x) :
    ∃ W : G.Walk u v, W.IsPath ∧ 1 < W.length ∧ walkInterior W ⊆ D := by
  classical
  obtain ⟨a, ha, hua⟩ := ha
  obtain ⟨b, hb, hvb⟩ := hb
  obtain ⟨P⟩ := hD.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let f : G.induce D →g G := (Embedding.induce D).toHom
  let Q : G.Walk a b := P.toPath.val.map f
  have hQ : Q.IsPath := P.toPath.property.map Subtype.val_injective
  have hQd {x : V} (hx : x ∈ Q.support) : x ∈ D := by
    rw [show Q.support = P.toPath.val.support.map Subtype.val from Walk.support_map _ _] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  let W := (Q.cons hua).concat hvb.symm
  have hv' : v ∉ (Q.cons hua).support := by
    simp only [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hne.symm, fun h => hv (hQd h)⟩
  refine ⟨W, (hQ.cons (fun hx => hu (hQd hx))).concat hv' _, ?_, ?_⟩
  · dsimp only [W]
    rw [Walk.length_concat, Walk.length_cons]
    omega
  · rintro x ⟨hx, hxu, hxv⟩
    change x ∈ ((Q.cons hua).concat hvb.symm).support at hx
    rw [Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_singleton, List.mem_cons] at hx
    exact hQd ((hx.resolve_right hxv).resolve_left hxu)

private theorem core_path_to_root {D A : Set V} {r : V} (hD : (G.induce D).Connected)
    (hA : A.Nonempty) (hAD : A ⊆ D) (hr : r ∉ D) (hatt : ∃ z ∈ D, G.Adj r z) :
    ∃ x ∈ A, ∃ W : G.Walk x r, W.IsPath ∧ ¬ W.Nil ∧
      (∀ z ∈ W.support, z ≠ r → z ∈ D) ∧
      ∀ z ∈ W.support, z ∈ A → z = x := by
  obtain ⟨a, ha, hra⟩ := hatt
  obtain ⟨x, hx, z, hz, U, hU, hUD, hUa, _⟩ := core_connector hD hA (singleton_nonempty a)
    hAD (singleton_subset_iff.mpr ha)
  have he : z = a := hz
  subst z
  let W := U.concat hra.symm
  refine ⟨x, hx, W, hU.concat (fun h => hr (hUD r h)) _, fun hn => hr (hn.eq ▸ hAD hx), ?_, ?_⟩
  · intro y hy hne
    change y ∈ (U.concat hra.symm).support at hy
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
    exact hUD y (hy.resolve_right hne)
  · intro y hy hyA
    change y ∈ (U.concat hra.symm).support at hy
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
    rcases hy with h | rfl
    · exact not_ne_iff.mp (fun hn => hUa y h hn hyA)
    · exact (hr (hAD hyA)).elim

private theorem offLadder_path_from_core {D : Set V} {u v : V}
    (hD : (G.induce D).Connected) (hOff : D ⊆ S.carrier.vertsᶜ)
    (hu : u ∈ S.carrier.verts) (hv : v ∈ S.carrier.verts) (hne : u ≠ v)
    (ha : ∃ x ∈ D, G.Adj u x) (hb : ∃ x ∈ D, G.Adj v x) :
    ∃ P : OffLadderPath S u v, walkInterior P.walk ⊆ D ∧ (walkInterior P.walk).Nonempty := by
  obtain ⟨W, hW, hLen, hWD⟩ := core_path hD (fun h => hOff h hu) (fun h => hOff h hv) hne ha hb
  have hn : ¬ W.Nil := fun h => hne h.eq
  have hWI : W.getVert 1 ∈ walkInterior W :=
    ⟨W.getVert_mem_support _, fun h => by
      have he := (hW.getVert_eq_start_iff (show 1 ≤ W.length by omega)).mp h
      omega, fun h => by
      have he := (hW.getVert_eq_end_iff (show 1 ≤ W.length by omega)).mp h
      omega⟩
  exact ⟨⟨W, hW, hu, hv, hn, fun x hx hxu hxv => hOff (hWD ⟨hx, hxu, hxv⟩),
    fun h => (hLen.ne' h).elim⟩, hWD, W.getVert 1, hWI⟩

private theorem outer_path_and_link {D : Set V} {a b c d r : V} (Q : OffLadderPath S b d)
    (hrQ : r ∈ walkInterior Q.walk ∨ r = d)
    (hD : (G.induce D).Connected) (hOff : D ⊆ S.carrier.vertsᶜ)
    (hDQ : Disjoint D {x | x ∈ Q.walk.support})
    (ha : a ∈ S.carrier.verts) (hc : c ∈ S.carrier.verts) (hne : a ≠ c)
    (haQ : a ∉ Q.walk.support) (hcQ : c ∉ Q.walk.support)
    (haD : ∃ x ∈ D, G.Adj a x) (hcD : ∃ x ∈ D, G.Adj c x) (hrD : ∃ x ∈ D, G.Adj r x) :
    ∃ (P : OffLadderPath S a c) (L : SameSegmentTripodLink P Q), L.finish = r ∧
      Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support} := by
  obtain ⟨P, hPD, hPI⟩ := offLadder_path_from_core hD hOff ha hc hne haD hcD
  have hrMem : r ∈ Q.walk.support := hrQ.elim And.left (fun h => h.symm ▸ Q.walk.end_mem_support)
  obtain ⟨x, hx, W, hW, hn, hWD, hm⟩ := core_path_to_root hD hPI hPD
    (fun h => Set.disjoint_left.mp hDQ h hrMem) hrD
  refine ⟨P, ⟨x, r, hx, hrQ, W, hW, hn, fun z hz hzr => hOff (hWD z hz hzr), ?_, ?_⟩,
    rfl, ?_⟩
  · intro z hz hzP
    have hza : z ≠ a := fun he => by
      subst z
      exact hOff (hWD _ hz (fun h => haQ (h.symm ▸ hrMem))) ha
    have hzc : z ≠ c := fun he => by
      subst z
      exact hOff (hWD _ hz (fun h => hcQ (h.symm ▸ hrMem))) hc
    exact hm z hz ⟨hzP, hza, hzc⟩
  · intro z hz hzQ
    by_contra hzr
    exact Set.disjoint_left.mp hDQ (hWD z hz hzr) hzQ
  · refine Set.disjoint_left.mpr ?_
    intro z hzP hzQ
    by_cases hza : z = a
    · exact haQ (hza ▸ hzQ)
    by_cases hzc : z = c
    · exact hcQ (hzc ▸ hzQ)
    exact Set.disjoint_left.mp hDQ (hPD ⟨hzP, hza, hzc⟩) hzQ

private theorem prefix_mem {a b : V} (W : G.Walk a b) (hW : W.IsPath) (hN : ¬ W.Nil)
    {x : V} (hx : x ∈ W.dropLast.support) : x ∈ W.support ∧ x ≠ b := by
  have h := W.support_dropLast_concat hN
  have hn := h.symm ▸ hW.support_nodup
  exact ⟨h ▸ List.mem_append_left _ hx, fun he =>
    List.disjoint_of_nodup_append hn hx (List.mem_singleton.mpr he)⟩

private theorem first_foot_adj_interior {a b : V} (W : G.Walk a b) (hW : W.IsPath)
    (hI : (walkInterior W).Nonempty) : ∃ x ∈ walkInterior W, G.Adj a x := by
  obtain ⟨x, hx, hxa, hxb⟩ := hI
  obtain ⟨j, hj, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have h₀ : j ≠ 0 := fun he => hxa (hj.symm.trans (he ▸ W.getVert_zero))
  have h₁ : j ≠ W.length := fun he => hxb (hj.symm.trans (he ▸ W.getVert_length))
  have hL : 1 < W.length := by omega
  refine ⟨W.snd, ⟨W.getVert_mem_support 1, ?_, ?_⟩,
    W.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))⟩
  · exact fun h => (by decide : (1 : ℕ) ≠ 0) ((hW.getVert_eq_start_iff hL.le).mp h)
  · exact fun h => hL.ne ((hW.getVert_eq_end_iff hL.le).mp h)

namespace SameSegmentTripod

variable {e : LadderEdge} {rev : Bool} {d : V}

private theorem second_support (T : SameSegmentTripod S e rev d) {x : V} :
    x ∈ T.second.walk.support ↔ x ∈ T.secondPrefix.support ∨ x ∈ T.leg.support := by
  classical
  rw [← T.second.walk.take_spec T.link_finish_mem_second, Walk.mem_support_append_iff]
  rfl

private theorem segment_point (k : ℕ) : (directedPath S (e, rev)).getVert k ∈ segmentVerts S e := by
  cases rev
  · exact (S.path e).getVert_mem_support k
  · change (S.path e).reverse.getVert k ∈ (S.path e).support
    rw [Walk.getVert_reverse]
    exact (S.path e).getVert_mem_support _

private theorem dropUntil_support_transport {a b x y : V} (Q : G.Walk a b) [DecidableEq V]
    (he : x = y) (hx : x ∈ Q.support) (hy : y ∈ Q.support) :
    (Q.dropUntil x hx).support = (Q.dropUntil y hy).support := by
  subst y
  rfl

private theorem rank_ne {j k : ℕ} (hj : j ≤ (directedPath S (e, rev)).length)
    (hk : k ≤ (directedPath S (e, rev)).length) (h : j ≠ k) :
    (directedPath S (e, rev)).getVert j ≠ (directedPath S (e, rev)).getVert k := by
  have hp : (directedPath S (e, rev)).IsPath := by
    cases rev
    · exact S.isPath e
    · exact (S.isPath e).reverse
  exact fun h' => h (hp.getVert_injOn hj hk h')

/-- A rightward escape from the outer path or its joining path moves the
right foot while preserving the directed leg and the other feet. -/
theorem reattach_right_of_outer_contact (T : SameSegmentTripod S e rev d)
    {x : V} {k : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.right < k)
    (hx : x ∈ walkInterior T.first.walk ∨ x ∈ T.link.walk.dropLast.support)
    (R : G.Walk x ((directedPath S (e, rev)).getVert k.val))
    (hRO : ∀ z ∈ R.dropLast.support, z ∉ S.carrier.verts)
    (hRQ : Disjoint {z | z ∈ R.dropLast.support} {z | z ∈ T.second.walk.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.support = T.leg.support ∧
      U.left = T.left ∧ U.middle = T.middle ∧ U.right = k := by
  classical
  let p := directedPath S (e, rev)
  let a := p.getVert T.left.val
  let y := p.getVert k.val
  let D₀ := walkInterior T.first.walk ∪ {z | z ∈ T.link.walk.dropLast.support}
  let D := D₀ ∪ {z | z ∈ R.dropLast.support}
  have hD₀ : (G.induce D₀).Connected :=
    induce_union_connected (walk_interior_connected _ T.first.isPath T.first.nontrivial
      ⟨T.link.start, T.link.on_first⟩).preconnected T.link.walk.dropLast.connected_induce_support.preconnected
      ⟨T.link.start, T.link.on_first, T.link.walk.dropLast.start_mem_support⟩
  have hD : (G.induce D).Connected :=
    induce_union_connected hD₀.preconnected R.dropLast.connected_induce_support.preconnected
      ⟨x, hx, R.dropLast.start_mem_support⟩
  have hOff : D ⊆ S.carrier.vertsᶜ := by
    rintro z ((⟨h, ha, hc⟩ | h) | h)
    · exact T.first.internal_off z h ha hc
    · obtain ⟨hm, hn⟩ := prefix_mem T.link.walk T.link.isPath T.link.nontrivial h
      exact T.link.avoids_carrier z hm hn
    · exact hRO z h
  have hDQ : Disjoint D {z | z ∈ T.second.walk.support} := by
    apply Set.disjoint_left.mpr
    rintro z ((h | h) | h) hQ
    · exact Set.disjoint_left.mp T.disjoint h.1 hQ
    · obtain ⟨hm, hn⟩ := prefix_mem T.link.walk T.link.isPath T.link.nontrivial h
      exact hn (T.link.second_contact z hm hQ)
    · exact Set.disjoint_left.mp hRQ h hQ
  have hy : y ∈ S.carrier.verts := segment_subset S e (segment_point k.val)
  have hne : a ≠ y := rank_ne
    (Nat.le_of_lt_succ T.left.isLt) (Nat.le_of_lt_succ k.isLt)
    (fun h => ((T.left_lt.trans T.right_lt).trans hk).ne (Fin.ext h))
  have hyQ : y ∉ T.second.walk.support := by
    intro hyQ
    refine T.second.internal_off y hyQ ?_ (fun he => T.outside_foot (he ▸ segment_point k.val)) hy
    exact rank_ne (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ T.middle.isLt)
      (fun h => (T.right_lt.trans hk).ne' (Fin.ext h))
  have haD : ∃ z ∈ D, G.Adj a z := by
    obtain ⟨z, hz, ha⟩ := first_foot_adj_interior T.first.walk T.first.isPath ⟨_, T.link.on_first⟩
    exact ⟨z, Or.inl (Or.inl hz), ha⟩
  have hRn : ¬R.Nil := fun hn => hRO x R.dropLast.start_mem_support (hn.eq.symm ▸ hy)
  have hyD : ∃ z ∈ D, G.Adj y z :=
    ⟨R.penultimate, Or.inr R.dropLast.end_mem_support, (R.adj_penultimate hRn).symm⟩
  have hrD : ∃ z ∈ D, G.Adj T.link.finish z :=
    ⟨T.link.walk.penultimate, Or.inl (Or.inr T.link.walk.dropLast.end_mem_support),
      (T.link.walk.adj_penultimate T.link.nontrivial).symm⟩
  obtain ⟨P, L, hL, hDis⟩ := outer_path_and_link T.second T.link.on_second hD hOff hDQ
    T.first.start_mem hy hne (fun h => Set.disjoint_left.mp T.disjoint T.first.walk.start_mem_support h)
    hyQ haD hyD hrD
  let U : SameSegmentTripod S e rev d :=
    ⟨T.left, T.middle, k, T.left_lt, T.right_lt.trans hk, P, T.second, T.outside_foot, hDis, L⟩
  refine ⟨U, ?_, rfl, rfl, rfl⟩
  change (T.second.walk.dropUntil L.finish _).support =
    (T.second.walk.dropUntil T.link.finish _).support
  exact dropUntil_support_transport T.second.walk hL _ _

private theorem dropUntil_append_at_contact {u v w : V} (A : G.Walk u v) (B : G.Walk v w)
    [DecidableEq V] (hA : A.IsPath) (hv : v ∈ (A.append B).support) :
    (A.append B).dropUntil v hv = B := by
  have ht : (A.append B).takeUntil v hv = A := by
    rw [Walk.takeUntil_append_of_mem_left A B A.end_mem_support]
    have he := A.take_spec A.end_mem_support
    have hn := ((hA.dropUntil A.end_mem_support).nil_iff_eq.mpr rfl).eq_nil
    rwa [hn, Walk.append_nil] at he
  have he := (A.append B).take_spec hv
  rw [ht] at he
  have hs := congrArg Walk.support he
  rw [Walk.support_append_eq_support_dropLast_append, Walk.support_append_eq_support_dropLast_append] at hs
  exact Walk.support_injective (List.append_cancel_left hs)

/-- A rightward escape from the inner path can use its old foot as the
new left foot. The old right foot then reaches the fixed leg through
the original outer path and the joining path. -/
theorem reattach_right_of_inner_contact (T : SameSegmentTripod S e rev d)
    {x : V} {k : Fin ((directedPath S (e, rev)).length + 1)} (hk : T.right < k)
    (hx : x ∈ walkInterior T.secondPrefix)
    (R : G.Walk x ((directedPath S (e, rev)).getVert k.val))
    (hRO : ∀ z ∈ R.dropLast.support, z ∉ S.carrier.verts)
    (hRaway : ∀ z ∈ R.dropLast.support, z ≠ x → z ∉ T.shelterCore ∪ {a | a ∈ T.leg.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.support = T.leg.support ∧
      U.left = T.middle ∧ U.middle = T.right ∧ U.right = k := by
  classical
  let p := directedPath S (e, rev)
  let b := p.getVert T.middle.val
  let c := p.getVert T.right.val
  let y := p.getVert k.val
  let r := T.link.finish
  let L := T.leg
  let I := walkInterior T.secondPrefix
  let J := walkInterior T.first.walk ∪ {z | z ∈ T.link.walk.dropLast.support}
  let D := I ∪ {z | z ∈ R.dropLast.support}
  have hIu (z : V) (hz : z ∈ I) : z ∈ T.second.walk.support :=
    T.second_support.mpr (Or.inl hz.1)
  have hIL (z : V) (hz : z ∈ I) : z ∉ L.support := by
    intro h
    exact hz.2.2 (T.shelterCore_meets_leg (Or.inr (Or.inl hz.1)) h)
  have hdL : d ∈ L.support := L.end_mem_support
  have hIO : I ⊆ S.carrier.vertsᶜ :=
    fun z hz => T.second.internal_off z (hIu z hz) hz.2.1 (fun h => hIL z hz (h.symm ▸ hdL))
  have hPrefix : T.secondPrefix.IsPath := T.second.isPath.takeUntil T.link_finish_mem_second
  have hPn : ¬ T.secondPrefix.Nil := fun h => hx.2.1 (by
    simpa only [Walk.nil_iff_support_eq.mp h, List.mem_singleton] using hx.1)
  have hD : (G.induce D).Connected :=
    induce_union_connected (walk_interior_connected _ hPrefix hPn ⟨x, hx⟩).preconnected
      R.dropLast.connected_induce_support.preconnected ⟨x, hx, R.dropLast.start_mem_support⟩
  have hDO : D ⊆ S.carrier.vertsᶜ := fun z hz => hz.elim (fun h => hIO h) (hRO z)
  have hJ : (G.induce J).Connected :=
    induce_union_connected (walk_interior_connected _ T.first.isPath T.first.nontrivial
      ⟨T.link.start, T.link.on_first⟩).preconnected T.link.walk.dropLast.connected_induce_support.preconnected
      ⟨T.link.start, T.link.on_first, T.link.walk.dropLast.start_mem_support⟩
  have hJQ : Disjoint J {z | z ∈ T.second.walk.support} := by
    refine Set.disjoint_left.mpr ?_
    rintro z (hi | hj) h
    · exact Set.disjoint_left.mp T.disjoint hi.1 h
    · obtain ⟨hm, hn⟩ := prefix_mem T.link.walk T.link.isPath T.link.nontrivial hj
      exact hn (T.link.second_contact z hm h)
  have hJO : J ⊆ S.carrier.vertsᶜ := by
    rintro z (⟨h, ha, hc⟩ | h)
    · exact T.first.internal_off z h ha hc
    · obtain ⟨hm, hn⟩ := prefix_mem T.link.walk T.link.isPath T.link.nontrivial h
      exact T.link.avoids_carrier z hm hn
  have hJcore : J ⊆ T.shelterCore := by
    rintro z (hz | hz)
    · exact Or.inl hz.1
    · exact Or.inr (Or.inr (prefix_mem T.link.walk T.link.isPath T.link.nontrivial hz).1)
  have hDJ : Disjoint D J := by
    refine Set.disjoint_left.mpr ?_
    rintro z (hz | hz) hj
    · exact Set.disjoint_left.mp hJQ hj (hIu z hz)
    · by_cases h : z = x
      · exact Set.disjoint_left.mp hJQ hj (h.symm ▸ hIu x hx)
      · exact hRaway z hz h (Or.inl (hJcore hj))
  have hDL : Disjoint D {z | z ∈ L.support} := by
    refine Set.disjoint_left.mpr ?_
    rintro z (hz | hz) hL
    · exact hIL z hz hL
    · by_cases h : z = x
      · exact hIL x hx (h ▸ hL)
      · exact hRaway z hz h (Or.inr hL)
  have hcJ : ∃ z ∈ J, G.Adj c z := by
    have hIe : (walkInterior T.first.walk.reverse).Nonempty := by
      obtain ⟨x, hx, ha, hc⟩ := show (walkInterior T.first.walk).Nonempty from ⟨_, T.link.on_first⟩
      exact ⟨x, by simpa only [Walk.support_reverse, List.mem_reverse] using hx, hc, ha⟩
    obtain ⟨z, hz, h⟩ := first_foot_adj_interior _ T.first.isPath.reverse hIe
    exact ⟨z, Or.inl ⟨by simpa only [Walk.support_reverse, List.mem_reverse] using hz.1, hz.2.2, hz.2.1⟩, h⟩
  have hrJ : ∃ z ∈ J, G.Adj r z :=
    ⟨T.link.walk.penultimate, Or.inr T.link.walk.dropLast.end_mem_support,
      (T.link.walk.adj_penultimate T.link.nontrivial).symm⟩
  have hcr : c ≠ r := by
    intro h
    have hQ : c ∈ T.second.walk.support := h.symm ▸ T.link_finish_mem_second
    exact Set.disjoint_left.mp T.disjoint T.first.walk.end_mem_support hQ
  obtain ⟨C, hC, hCL, hCJ⟩ := core_path hJ (fun h => hJO h T.first.end_mem)
    (fun h => Set.disjoint_left.mp hJQ h T.link_finish_mem_second) hcr hcJ hrJ
  have hLQ {z : V} (hz : z ∈ L.support) : z ∈ T.second.walk.support := T.second_support.mpr (Or.inr hz)
  have hbL : b ∉ L.support := by
    intro h
    have hrb := T.shelterCore_meets_leg (Or.inr (Or.inl T.secondPrefix.start_mem_support)) h
    exact hPn (hPrefix.nil_iff_eq.mpr hrb)
  have hCmeet (z : V) (hz : z ∈ C.support) (hzL : z ∈ L.support) : z = r := by
    by_contra hzr
    have hzc : z ≠ c := by
      intro h
      have hQ : c ∈ T.second.walk.support := h ▸ hLQ hzL
      exact Set.disjoint_left.mp T.disjoint T.first.walk.end_mem_support hQ
    exact Set.disjoint_left.mp hJQ (hCJ ⟨hz, hzc, hzr⟩) (hLQ hzL)
  let Q := C.append L
  have hQPath : Q.IsPath := append_path_at_contact hC
    (T.second.isPath.dropUntil T.link_finish_mem_second) hCmeet
  have hQc (z : V) (hz : z ∈ Q.support) : z = c ∨ z ∈ J ∨ z ∈ L.support := by
    rcases (Walk.mem_support_append_iff C L).mp hz with hz | hz
    · by_cases hc : z = c
      · exact Or.inl hc
      · by_cases hr : z = r
        · exact Or.inr (Or.inr (hr.symm ▸ L.start_mem_support))
        · exact Or.inr (Or.inl (hCJ ⟨hz, hc, hr⟩))
    · exact Or.inr (Or.inr hz)
  have hQlen : 1 < Q.length := by
    dsimp only [Q]
    rw [Walk.length_append]
    omega
  have hcd : c ≠ d := fun he => T.outside_foot (he ▸ segment_point T.right.val)
  let Q' : OffLadderPath S c d :=
    ⟨Q, hQPath, T.first.end_mem, T.second.end_mem, fun hn => hcd hn.eq, by
      intro z hz hzc hzd hzS
      rcases (hQc z hz).resolve_left hzc with hz | hz
      · exact hJO hz hzS
      · exact T.second.internal_off z (hLQ (z := z) hz) (fun he =>
          hbL ((show z = b from he) ▸ hz)) hzd hzS,
      fun h => (hQlen.ne' h).elim⟩
  have hrQ' : r ∈ walkInterior Q'.walk ∨ r = d := by
    by_cases h : r = d
    · exact Or.inr h
    · exact Or.inl ⟨Walk.support_subset_support_append_left C L C.end_mem_support, hcr.symm, h⟩
  have hDQ : Disjoint D {z | z ∈ Q'.walk.support} := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hzQ
    rcases hQc z hzQ with rfl | h | h
    · exact hDO hz T.first.end_mem
    · exact Set.disjoint_left.mp hDJ hz h
    · exact Set.disjoint_left.mp hDL hz h
  have hby : b ≠ y := rank_ne (Nat.le_of_lt_succ T.middle.isLt) (Nat.le_of_lt_succ k.isLt)
    (fun h => (T.right_lt.trans hk).ne (Fin.ext h))
  have hbc : b ≠ c := rank_ne (Nat.le_of_lt_succ T.middle.isLt) (Nat.le_of_lt_succ T.right.isLt)
    (fun h => T.right_lt.ne (Fin.ext h))
  have hyc : y ≠ c := rank_ne (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ T.right.isLt)
    (fun h => hk.ne' (Fin.ext h))
  have hy : y ∈ S.carrier.verts := segment_subset S e (segment_point k.val)
  have hyL : y ∉ L.support := by
    intro h
    exact T.second.internal_off y (hLQ h) hby.symm
      (fun he => T.outside_foot (he ▸ segment_point k.val)) hy
  have hbQ : b ∉ Q'.walk.support := fun h =>
    ((hQc b h).resolve_left hbc).elim (fun h => hJO h T.second.start_mem) hbL
  have hyQ : y ∉ Q'.walk.support := fun h =>
    ((hQc y h).resolve_left hyc).elim (fun h => hJO h hy) hyL
  have hbD : ∃ z ∈ D, G.Adj b z := by
    obtain ⟨z, hz, h⟩ := first_foot_adj_interior T.secondPrefix hPrefix ⟨x, hx⟩
    exact ⟨z, Or.inl hz, h⟩
  have hrD : ∃ z ∈ D, G.Adj r z := by
    have hn : 1 < T.secondPrefix.length := by
      obtain ⟨j, hj, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx.1
      have h₀ : j ≠ 0 := fun he => hx.2.1 (hj.symm.trans (he ▸ T.secondPrefix.getVert_zero))
      have hl : j ≠ T.secondPrefix.length :=
        fun he => hx.2.2 (hj.symm.trans (he ▸ T.secondPrefix.getVert_length))
      omega
    let j := T.secondPrefix.length - 1
    have hj : j < T.secondPrefix.length := by dsimp [j]; omega
    refine ⟨T.secondPrefix.penultimate, Or.inl ⟨T.secondPrefix.getVert_mem_support j, ?_, ?_⟩,
      (T.secondPrefix.adj_penultimate hPn).symm⟩
    · exact fun h => by
        have he := (hPrefix.getVert_eq_start_iff hj.le).mp h
        dsimp [j] at he
        omega
    · exact fun h => hj.ne ((hPrefix.getVert_eq_end_iff hj.le).mp h)
  have hRn : ¬ R.Nil := fun hn => hRO x R.dropLast.start_mem_support (hn.eq.symm ▸ hy)
  have hyD : ∃ z ∈ D, G.Adj y z :=
    ⟨R.penultimate, Or.inr R.dropLast.end_mem_support, (R.adj_penultimate hRn).symm⟩
  obtain ⟨P, link, hlink, hDis⟩ := outer_path_and_link Q' hrQ' hD hDO hDQ T.second.start_mem
    hy hby hbQ hyQ hbD hyD hrD
  let U : SameSegmentTripod S e rev d :=
    ⟨T.middle, T.right, k, T.right_lt, hk, P, Q', T.outside_foot, hDis, link⟩
  refine ⟨U, ?_, rfl, rfl, rfl⟩
  change (Q.dropUntil link.finish _).support = L.support
  have hrMem : r ∈ Q.support := Walk.support_subset_support_append_right C L L.start_mem_support
  exact (dropUntil_support_transport Q hlink _ hrMem).trans
    (congrArg Walk.support (dropUntil_append_at_contact C L hC hrMem))

private theorem shorter_leg_at {T : SameSegmentTripod S e rev d} {y : V}
    (hy : y ∈ T.leg.support) (hne : y ≠ T.link.finish) :
    let : DecidableEq V := Classical.decEq V
    ∃ hyQ : y ∈ T.second.walk.support,
      (T.second.walk.dropUntil y hyQ).length < T.leg.length := by
  classical
  dsimp only
  let A := T.secondPrefix
  let L := T.leg
  let C := L.takeUntil y hy
  let B := L.dropUntil y hy
  have he₁ : A.append L = T.second.walk := T.second.walk.take_spec T.link_finish_mem_second
  have he₂ : C.append B = L := L.take_spec hy
  have he : (A.append C).append B = T.second.walk := by
    rw [← Walk.append_assoc, he₂]
    exact he₁
  have hAC : (A.append C).IsPath :=
    (show ((A.append C).append B).IsPath from he.symm ▸ T.second.isPath).of_append_left
  have hyMem := Walk.support_subset_support_append_left (A.append C) B (A.append C).end_mem_support
  let hyQ : y ∈ T.second.walk.support := he ▸ hyMem
  have hh (P : G.Walk ((directedPath S (e, rev)).getVert T.middle.val) d)
      (hP : y ∈ P.support) (he : (A.append C).append B = P) : P.dropUntil y hP = B := by
    subst P
    exact dropUntil_append_at_contact (A.append C) B hAC _
  exact ⟨hyQ, (hh _ hyQ he).symm ▸ (Walk.length_dropUntil_lt_length (p := L) hy hne)⟩

/-- An escape from the outer path or joining path to a later vertex of
the fixed leg makes the leg shorter. -/
theorem shorten_leg_of_outer_contact (T : SameSegmentTripod S e rev d) {x y : V}
    (hx : x ∈ walkInterior T.first.walk ∨ x ∈ T.link.walk.dropLast.support)
    (hy : y ∈ T.leg.support) (hyRoot : y ≠ T.link.finish)
    (R : G.Walk x y)
    (hRO : ∀ z ∈ R.dropLast.support, z ∉ S.carrier.verts)
    (hRQ : Disjoint {z | z ∈ R.dropLast.support} {z | z ∈ T.second.walk.support}) :
    ∃ U : SameSegmentTripod S e rev d, U.leg.length < T.leg.length := by
  classical
  let D₀ := walkInterior T.first.walk ∪ {z | z ∈ T.link.walk.dropLast.support}
  let D := D₀ ∪ {z | z ∈ R.dropLast.support}
  have hD₀ : (G.induce D₀).Connected :=
    induce_union_connected (walk_interior_connected _ T.first.isPath T.first.nontrivial
      ⟨T.link.start, T.link.on_first⟩).preconnected T.link.walk.dropLast.connected_induce_support.preconnected
      ⟨T.link.start, T.link.on_first, T.link.walk.dropLast.start_mem_support⟩
  have hD : (G.induce D).Connected :=
    induce_union_connected hD₀.preconnected R.dropLast.connected_induce_support.preconnected
      ⟨x, hx, R.dropLast.start_mem_support⟩
  have hOff : D ⊆ S.carrier.vertsᶜ := by
    rintro z ((⟨h, ha, hc⟩ | h) | h)
    · exact T.first.internal_off z h ha hc
    · obtain ⟨hm, hn⟩ := prefix_mem T.link.walk T.link.isPath T.link.nontrivial h
      exact T.link.avoids_carrier z hm hn
    · exact hRO z h
  have hDQ : Disjoint D {z | z ∈ T.second.walk.support} := by
    apply Set.disjoint_left.mpr
    rintro z ((h | h) | h) hQ
    · exact Set.disjoint_left.mp T.disjoint h.1 hQ
    · obtain ⟨hm, hn⟩ := prefix_mem T.link.walk T.link.isPath T.link.nontrivial h
      exact hn (T.link.second_contact z hm hQ)
    · exact Set.disjoint_left.mp hRQ h hQ
  obtain ⟨hyQ, hylt⟩ := shorter_leg_at hy hyRoot
  have hRn : ¬ R.Nil := fun hn => Set.disjoint_left.mp hRQ R.dropLast.start_mem_support (hn.eq.symm ▸ hyQ)
  have hyD : y ∉ D := fun h => Set.disjoint_left.mp hDQ h hyQ
  have hyAdj : ∃ z ∈ D, G.Adj y z :=
    ⟨R.penultimate, Or.inr R.dropLast.end_mem_support, (R.adj_penultimate hRn).symm⟩
  obtain ⟨z, hz, W, hW, hWn, hWD, hMeet⟩ := core_path_to_root hD
    ⟨T.link.start, T.link.on_first⟩ (fun _ h => Or.inl (Or.inl h)) hyD hyAdj
  have hyStart : y ≠ (directedPath S (e, rev)).getVert T.middle.val := by
    intro he
    exact hyRoot (T.shelterCore_meets_leg (Or.inr (Or.inl (he.symm ▸ T.secondPrefix.start_mem_support))) hy)
  let link : SameSegmentTripodLink T.first T.second := {
    start := z
    finish := y
    on_first := hz
    on_second := by
      by_cases h : y = d
      · exact Or.inr h
      · exact Or.inl ⟨hyQ, hyStart, h⟩
    walk := W
    isPath := hW
    nontrivial := hWn
    avoids_carrier := fun w hw hwy => hOff (hWD w hw hwy)
    first_contact := by
      intro w hw hP
      have hwy : w ≠ y := fun he => Set.disjoint_left.mp T.disjoint (he ▸ hP) hyQ
      have hwOff := hOff (hWD w hw hwy)
      exact hMeet w hw ⟨hP, fun h => hwOff (h.symm ▸ T.first.start_mem),
        fun h => hwOff (h.symm ▸ T.first.end_mem)⟩
    second_contact := by
      intro w hw hQ
      by_contra he
      exact Set.disjoint_left.mp hDQ (hWD w hw he) hQ
  }
  let U : SameSegmentTripod S e rev d := { T with link := link }
  refine ⟨U, ?_⟩
  change (T.second.walk.dropUntil y _).length < T.leg.length
  exact hylt

end SameSegmentTripod

end Paper2.ExtNT2016
