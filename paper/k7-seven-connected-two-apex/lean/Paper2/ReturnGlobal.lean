module

public import Paper2.ReturnSplitting

/-! Assemble the Return Lemma by pushing a single separator vertex back
across the collar projections. Paths in the host are split at the original
boundary contacts, and each elementary piece is replaced in the retained
subgraph. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Walk reachability using only vertices of the given set. -/
def WalkIn (G : SimpleGraph V) (U : Set V) (a b : V) : Prop :=
  ∃ p : G.Walk a b, walkVertices p ⊆ U

theorem WalkIn.refl {U : Set V} {a : V} (ha : a ∈ U) : WalkIn G U a a :=
  ⟨.nil, by simpa [walkVertices] using ha⟩

theorem WalkIn.symm {U : Set V} {a b : V} (h : WalkIn G U a b) : WalkIn G U b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa [walkVertices, Walk.support_reverse] using hp⟩

theorem WalkIn.trans {U : Set V} {a b c : V}
    (h : WalkIn G U a b) (h' : WalkIn G U b c) : WalkIn G U a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨r, hr⟩ := h'
  refine ⟨p.append r, fun x hx => ?_⟩
  exact ((Walk.mem_support_append_iff p r).mp hx).elim (fun h => hp h) (fun h => hr h)

theorem WalkIn.adj {U : Set V} {a b : V}
    (h : G.Adj a b) (ha : a ∈ U) (hb : b ∈ U) : WalkIn G U a b := by
  refine ⟨h.toWalk, fun x hx => ?_⟩
  change x ∈ [a, b] at hx
  simp at hx
  exact hx.elim (· ▸ ha) (· ▸ hb)

theorem WalkIn.mono {U U' : Set V} {a b : V} (h : WalkIn G U a b) (hU : U ⊆ U') :
    WalkIn G U' a b :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.trans hU⟩

theorem WalkIn.of_reachable {U : Set V} {a b : U}
    (h : (G.induce U).Reachable a b) : WalkIn G U a.val b.val := by
  obtain ⟨p⟩ := h
  let incl : G.induce U →g G := ⟨Subtype.val, @fun _ _ h => h⟩
  refine ⟨p.map incl, fun x hx => ?_⟩
  change x ∈ (p.map incl).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.property

/-- The spanning graph obtained by keeping edges of the induced graph on
a retained vertex set. Isolated vertices outside the set let Menger's
theorem use the same host type and the same terminal sets. -/
def returnGraph (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ U ∧ b ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

theorem returnGraph_le (G : SimpleGraph V) (U : Set V) : returnGraph G U ≤ G :=
  fun _ _ h => h.1

theorem WalkIn.reachable_returnGraph {U U' : Set V} {a b : V} (h : WalkIn G U a b)
    (hU : U ⊆ U') :
    ∃ p : (returnGraph G U').Walk a b, walkVertices p ⊆ U := by
  obtain ⟨p, hp⟩ := h
  let incl : G.induce U →g returnGraph G U' :=
    ⟨Subtype.val, fun {u v} h => ⟨h, hU u.property, hU v.property⟩⟩
  let sub := p.induce U (fun _ h => hp h)
  refine ⟨sub.map incl, fun x hx => ?_⟩
  change x ∈ (sub.map incl).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.property

namespace ReturnSplit

/-- Stitch together arbitrary transitive connections made between
successive marked contacts of a walk. -/
theorem connect_of_intervals {u v : V} {p : G.Walk u v} (S : Set V) {R : V → V → Prop}
    (hRefl : R u u) (hTrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (hPiece : ∀ I : Interval p S, R (p.getVert I.first) (p.getVert I.last)) : R u v := by
  have join (i : ℕ) (hi : Marked p S i) : R u (p.getVert i) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hz : i = 0
      · simpa [hz] using hRefl
      obtain ⟨I, hL, hR⟩ := interval_covers (p := p) S (k := i - 1)
        (by have := hi.1; omega)
      have hLast : I.last = i := by
        have : i ≤ I.last := by omega
        exact (this.eq_of_not_lt (fun h => I.no_middle (by omega) h hi)).symm
      exact hTrans (ih I.first (by omega) I.marked_first) (hLast ▸ hPiece I)
  simpa using join p.length ⟨le_rfl, Or.inr (Or.inl rfl)⟩

/-- If regions can overlap only at marked vertices, every elementary
piece stays in one region. Even a one-edge piece, for which neither
endpoint determines a region, has a region supplied by that edge. -/
theorem Interval.in_region {u v : V} {p : G.Walk u v} {S : Set V}
    (I : Interval p S) (hp : p.IsPath) {ι : Type} (region : ι → Set V)
    (hOverlap : ∀ ⦃i j x⦄, i ≠ j → x ∈ region i → x ∈ region j → x ∈ S)
    (hEdge : ∀ ⦃a b⦄, a ∈ I.walk.support → b ∈ I.walk.support → G.Adj a b →
      ∃ i, a ∈ region i ∧ b ∈ region i) :
    ∃ i, walkVertices I.walk ⊆ region i := by
  let w := I.walk
  have wPath := I.walk_isPath hp
  have hpos : 0 < w.length := by
    by_contra! hn
    have hnil := Walk.length_eq_zero_iff.mp (Nat.le_zero.mp hn)
    exact I.nonempty.ne (hp.getVert_injOn I.marked_first.1 I.marked_last.1 hnil.eq)
  obtain ⟨i, h0, h1⟩ := hEdge (w.getVert_mem_support 0) (w.getVert_mem_support 1)
    (w.adj_getVert_succ hpos)
  have inRegion (k : ℕ) (hk : k ≤ w.length) : w.getVert k ∈ region i := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      by_cases h : k = 0
      · simpa [h] using h1
      have hk' : k < w.length := Nat.lt_of_succ_le hk
      obtain ⟨j, hJk, hJs⟩ := hEdge (w.getVert_mem_support k) (w.getVert_mem_support (k + 1))
        (w.adj_getVert_succ hk')
      have he : i = j := by
        by_contra hne
        apply I.interior_unmarked (w.getVert_mem_support k)
        · exact fun e => h ((wPath.getVert_eq_start_iff hk'.le).mp e)
        · exact fun e => hk'.ne ((wPath.getVert_eq_end_iff hk'.le).mp e)
        exact hOverlap hne (ih hk'.le) hJk
      exact he.symm ▸ hJs
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  exact inRegion k hk

end ReturnSplit

/-- An endpoint-allowing single-vertex separator in the return graph can
be ruled out by pulling it back to at most one host vertex, besides the
discarded stationary and protected interface vertices. The interval
hypothesis asks only for replacement walks and thus needs no pairing or
disjointness assumptions on the replacements. -/
theorem return_linkage_of_interval_replacement [Finite V] (hG : IsSevenConnected G)
    {H : SimpleGraph V} {D M A B : Set V}
    (hD : D.ncard ≤ 5) (hA : 2 ≤ A.ncard) (hB : 2 ≤ B.ncard)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hReplace : ∀ Z : Set V, Z.ncard < 2 → ∃ Z' : Set V, Z'.ncard ≤ 1 ∧
      (A ∪ B) \ Z' ⊆ Zᶜ ∧
      ∀ ⦃a b⦄, a ∈ A → b ∈ B → ∀ p : G.Walk a b, p.IsPath →
      walkVertices p ⊆ (D ∪ Z')ᶜ →
      ∀ I : ReturnSplit.Interval p M, WalkIn H Zᶜ (p.getVert I.first) (p.getVert I.last)) :
    HasDisjointPaths H A B 2 := by
  classical
  apply Menger.exists_disjointPaths H A B inferInstance 2
  intro Z hSep
  by_contra! hZ
  obtain ⟨Z', hZ', he, hReplace⟩ := hReplace Z hZ
  have hZA : Z'.ncard < A.ncard := lt_of_le_of_lt hZ' (by omega)
  have hZB : Z'.ncard < B.ncard := lt_of_le_of_lt hZ' (by omega)
  obtain ⟨a, ha, haZ⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hZA
  obtain ⟨b, hb, hbZ⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hZB
  have haU : a ∈ Zᶜ := he ⟨Or.inl ha, haZ⟩
  have hc : (D ∪ Z').ncard < 7 := by
    have := Set.ncard_union_le D Z'
    omega
  have haD : a ∉ D ∪ Z' := fun h => h.elim (Set.disjoint_left.mp hAD ha) haZ
  have hbD : b ∉ D ∪ Z' := fun h => h.elim (Set.disjoint_left.mp hBD hb) hbZ
  obtain ⟨p, hp⟩ := WalkIn.of_reachable
    (hG.reachable_after_deletion hc ⟨a, haD⟩ ⟨b, hbD⟩)
  let r := p.toPath.val
  have hr : walkVertices r ⊆ (D ∪ Z')ᶜ := fun _ hx => hp (p.support_toPath_subset_support hx)
  obtain ⟨w, hw⟩ := ReturnSplit.connect_of_intervals M (WalkIn.refl (G := H) haU)
    (fun {_ _ _} h h' => WalkIn.trans h h') (hReplace ha hb r p.toPath.property hr)
  obtain ⟨x, hx, hxZ⟩ := hSep ⟨a, b, w.toPath.val, w.toPath.property, ha, hb⟩
  exact (hw (w.support_toPath_subset_support hx)) hxZ


/-- Each collar arm starts at its original boundary vertex. For a central
portal contact, the arm first follows the restored rail segment to the inner
collar portal. The same arm for a stationary vertex serves every moving
component that it attaches to. -/
structure ReturnCollar (H : SimpleGraph V) (T : Set V) (q : ℕ) (κ : Type) where
  even : Fin q → Set V
  disjoint_even : Pairwise fun i j => Disjoint (even i) (even j)
  core : Fin q → κ → Set V
  core_in_even : ∀ i c, core i c ⊆ even i
  connected_core : ∀ i c, (H.induce (core i c)).Connected
  tip : Fin q → T → V
  arm : ∀ i t, H.Walk t.val (tip i t)
  attaches : T → κ → Prop
  tip_access : ∀ i t c, attaches t c →
    ∃ w ∈ core i c, WalkIn H (even i ∪ {tip i t}) (tip i t) w
  pure : T → T → Prop
  pure_walk : ∀ s t, pure s t → ∀ i, WalkIn H (even i ∪ {s.val, t.val}) s.val t.val

namespace ReturnCollar

variable {H : SimpleGraph V} {T : Set V} {q : ℕ} {κ : Type}
variable (C : ReturnCollar H T q κ)

/-- One separator vertex can hit at most one even section. -/
theorem clean [Finite V] (hq : 2 ≤ q) {Z : Set V} (hZ : Z.ncard < 2) :
    ∃ i, Disjoint (C.even i) Z := by
  classical
  let i : Fin q := ⟨0, by omega⟩
  let j : Fin q := ⟨1, by omega⟩
  by_contra! h
  obtain ⟨a, ha, haZ⟩ : ∃ a ∈ C.even i, a ∈ Z := by
    simpa [Set.disjoint_left] using h i
  obtain ⟨b, hb, hbZ⟩ : ∃ b ∈ C.even j, b ∈ Z := by
    simpa [Set.disjoint_left] using h j
  have one : Z.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
  have he : a = b := one haZ hbZ
  have hij : i ≠ j := by intro h; cases congrArg Fin.val h
  exact Set.disjoint_left.mp (C.disjoint_even hij) ha (he.symm ▸ hb)

private theorem walk_to_core {Z : Set V} {i : Fin q} {s : T} {c : κ}
    (hi : Disjoint (C.even i) Z) (hArm : Disjoint (walkVertices (C.arm i s)) Z)
    (hs : C.attaches s c) : ∃ x ∈ C.core i c, WalkIn H Zᶜ s.val x := by
  have htip : WalkIn H Zᶜ s.val (C.tip i s) := ⟨_, Set.disjoint_left.mp hArm⟩
  obtain ⟨x, hx, h⟩ := C.tip_access i s c hs
  refine ⟨x, hx, htip.trans (h.mono ?_)⟩
  rintro y (hy | hy)
  · exact Set.disjoint_left.mp hi hy
  · have he : y = C.tip i s := hy
    exact Set.disjoint_left.mp hArm (he.symm ▸ (C.arm i s).end_mem_support)

/-- The same clean even section works for every moving component and all
pure stationary pairs in one collar. -/
theorem route {Z : Set V} {i : Fin q} {s t : T} (hi : Disjoint (C.even i) Z)
    (hs : Disjoint (walkVertices (C.arm i s)) Z) (ht : Disjoint (walkVertices (C.arm i t)) Z)
    (hPair : (∃ c, C.attaches s c ∧ C.attaches t c) ∨ C.pure s t) :
    WalkIn H Zᶜ s.val t.val := by
  rcases hPair with ⟨c, hsc, htc⟩ | h
  · obtain ⟨x, hx, h₁⟩ := C.walk_to_core hi hs hsc
    obtain ⟨y, hy, h₂⟩ := C.walk_to_core hi ht htc
    have h := WalkIn.of_reachable ((C.connected_core i c).preconnected ⟨x, hx⟩ ⟨y, hy⟩)
    exact h₁.trans ((h.mono (fun _ hz => Set.disjoint_left.mp hi (C.core_in_even i c hz))).trans h₂.symm)
  · apply (C.pure_walk s t h i).mono
    intro x hx
    rcases hx with hx | hx
    · exact Set.disjoint_left.mp hi hx
    · obtain rfl | rfl := (Set.mem_insert_iff.mp hx).imp_right Set.mem_singleton_iff.mp
      · exact Set.disjoint_left.mp hs (C.arm i s).start_mem_support
      · exact Set.disjoint_left.mp ht (C.arm i t).start_mem_support

end ReturnCollar

/-- The two collars of a slab, with the original end graphs retained.
The ownership condition compares arms including their restored segments
by their original terminals. Thus opposite arms at the same central
contact may meet there, while distinct contacts have disjoint supports. -/
structure ReturnSlab (G H : SimpleGraph V) (D M A B : Set V) (q : ℕ) where
  ends : Bool → Set V
  keep_end : ∀ s, returnGraph G (ends s \ D) ≤ H
  terminal : Bool → Set V
  component : Bool → Type
  collar : ∀ s, ReturnCollar H (terminal s) q (component s)
  arm_ownership : ∀ (i : Bool → Fin q) {l r} (s : terminal l) (t : terminal r),
    s.val ≠ t.val → Disjoint (walkVertices ((collar l).arm (i l) s))
      (walkVertices ((collar r).arm (i r) t))
  arm_fixed_contact : ∀ side i (t : terminal side) ⦃x⦄,
    x ∈ ((ends false ∪ ends true) ∪ (A ∪ B)) →
    x ∈ walkVertices ((collar side).arm i t) → x = t.val
  classify : ∀ ⦃a b⦄, a ∈ A → b ∈ B → ∀ p : G.Walk a b, p.IsPath →
    walkVertices p ⊆ Dᶜ → ∀ I : ReturnSplit.Interval p M,
      (∃ s, walkVertices I.walk ⊆ ends s) ∨
        ∃ (side : Bool) (s t : terminal side),
          s.val = p.getVert I.first ∧ t.val = p.getVert I.last ∧
            ((∃ c, (collar side).attaches s c ∧ (collar side).attaches t c) ∨
              (collar side).pure s t)

namespace ReturnSlab

variable {H : SimpleGraph V} {D M A B : Set V} {q : ℕ}
variable (L : ReturnSlab G H D M A B q)

private def fixed : Set V := (L.ends false ∪ L.ends true) ∪ (A ∪ B)

/-- An original boundary vertex is blocked if a candidate separator
hits an arm issuing from it, or hits that vertex in a retained end graph. -/
private def blocked (i : Bool → Fin q) (Z : Set V) : Set V :=
  {v | (v ∈ L.fixed ∧ v ∈ Z) ∨
    ∃ s, ∃ hv : v ∈ L.terminal s, ¬ Disjoint (walkVertices ((L.collar s).arm (i s) ⟨v, hv⟩)) Z}

private theorem blocked_le_one [Finite V] (i : Bool → Fin q) {Z : Set V} (hZ : Z.ncard < 2) :
    (L.blocked i Z).ncard ≤ 1 := by
  classical
  have one : Z.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro x hx y hy
  rcases hx with hx | ⟨s, hxS, hx⟩ <;> rcases hy with hy | ⟨t, hyT, hy⟩
  · exact one hx.2 hy.2
  · obtain ⟨u, hu, huZ⟩ : ∃ u ∈ walkVertices ((L.collar t).arm (i t) ⟨y, hyT⟩), u ∈ Z := by
      simpa [Set.disjoint_left] using hy
    exact L.arm_fixed_contact t (i t) ⟨y, hyT⟩ hx.1 (one hx.2 huZ ▸ hu)
  · obtain ⟨u, hu, huZ⟩ : ∃ u ∈ walkVertices ((L.collar s).arm (i s) ⟨x, hxS⟩), u ∈ Z := by
      simpa [Set.disjoint_left] using hx
    exact (L.arm_fixed_contact s (i s) ⟨x, hxS⟩ hy.1 (one hy.2 huZ ▸ hu)).symm
  · obtain ⟨u, hu, huZ⟩ : ∃ u ∈ walkVertices ((L.collar s).arm (i s) ⟨x, hxS⟩), u ∈ Z := by
      simpa [Set.disjoint_left] using hx
    obtain ⟨v, hv, hvZ⟩ : ∃ v ∈ walkVertices ((L.collar t).arm (i t) ⟨y, hyT⟩), v ∈ Z := by
      simpa [Set.disjoint_left] using hy
    by_contra hne
    exact Set.disjoint_left.mp (L.arm_ownership i ⟨x, hxS⟩ ⟨y, hyT⟩ hne) hu (one huZ hvZ ▸ hv)

private theorem fixed_avoids {i : Bool → Fin q} {Z : Set V} {x : V}
    (hx : x ∈ L.fixed) (h : x ∉ L.blocked i Z) : x ∉ Z :=
  fun hZ => h (Or.inl ⟨hx, hZ⟩)

private theorem arm_avoids {i : Bool → Fin q} {Z : Set V} {s : Bool} (t : L.terminal s)
    (h : t.val ∉ L.blocked i Z) : Disjoint (walkVertices ((L.collar s).arm (i s) t)) Z := by
  by_contra h'
  exact h (Or.inr ⟨s, t.property, h'⟩)

include L in
/-- Routing on the two collars at once. Choose clean even sections,
push a possible separator back to at most one original contact, and
replace the elementary host path pieces on their own sides of the slab. -/
theorem linkage [Finite V] (hG : IsSevenConnected G) (hq : 2 ≤ q)
    (hD : D.ncard ≤ 5) (hA : 2 ≤ A.ncard) (hB : 2 ≤ B.ncard)
    (hAD : Disjoint A D) (hBD : Disjoint B D) :
    HasDisjointPaths H A B 2 := by
  classical
  apply return_linkage_of_interval_replacement hG hD hA hB hAD hBD (M := M)
  intro Z hZ
  choose i hi using fun s => (L.collar s).clean hq hZ
  refine ⟨L.blocked i Z, L.blocked_le_one i hZ, ?_, ?_⟩
  · exact fun _ hx => L.fixed_avoids (Or.inr hx.1) hx.2
  · intro a b ha hb p hp hpD I
    have hpD' : walkVertices p ⊆ Dᶜ := fun _ hx h => hpD hx (Or.inl h)
    have hKeep : walkVertices I.walk ⊆ (D ∪ L.blocked i Z)ᶜ := by
      intro x hx
      obtain ⟨j, rfl, _, _⟩ := I.vertex_position hx
      exact hpD (p.getVert_mem_support j)
    rcases L.classify ha hb p hp hpD' I with ⟨s, hEnd⟩ | ⟨side, s, t, hs, ht, hst⟩
    · have hFixed {x : V} (hx : x ∈ L.ends s) : x ∈ L.fixed := by
        cases s
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
      have hw : WalkIn G ((L.ends s \ D) \ Z) (p.getVert I.first) (p.getVert I.last) :=
        ⟨I.walk, fun _ hx => ⟨⟨hEnd hx, fun hd => hKeep hx (Or.inl hd)⟩,
          L.fixed_avoids (hFixed (hEnd hx)) (fun h => hKeep hx (Or.inr h))⟩⟩
      obtain ⟨w, hw⟩ := hw.reachable_returnGraph Set.sdiff_subset
      refine ⟨w.mapLe (L.keep_end s), fun x hx => ?_⟩
      change x ∈ (w.mapLe (L.keep_end s)).support at hx
      rw [Walk.support_mapLe_eq_support] at hx
      exact (hw hx).2
    · rw [← hs, ← ht]
      apply (L.collar side).route (hi side) (L.arm_avoids s ?_) (L.arm_avoids t ?_) hst
      · exact fun h => hKeep I.walk.start_mem_support (Or.inr (hs ▸ h))
      · exact fun h => hKeep I.walk.end_mem_support (Or.inr (ht ▸ h))

end ReturnSlab
end Paper2
