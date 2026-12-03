module

public import Paper2.OffsidePinwheel

@[expose] public section

namespace Paper2.OffsidePinwheel

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Two actual rails, with the 104 rung feet in the order they appear
between the four collar contacts. -/
structure OrderedRims (G : SimpleGraph V) where
  near : Fin 2 → V
  far : Fin 2 → V
  rail : ∀ s, G.Walk (near s) (far s)
  path : ∀ s, (rail s).IsPath
  disjoint : Pairwise fun s t => Disjoint (walkVertices (rail s)) (walkVertices (rail t))
  pos : Fin 2 → Fin 106 → ℕ
  ordered : ∀ s, StrictMono (pos s)
  first : ∀ s, pos s 0 = 0
  last : ∀ s, pos s (Fin.last 105) = (rail s).length

namespace OrderedRims

variable (P : OrderedRims G)

def railSide : OpenVertex → Fin 2
  | .inl (s, _) | .inr (s, _) => s

def railIndex : OpenVertex → Fin 106
  | .inl (_, i) => i.castSucc.succ
  | .inr (_, false) => 0
  | .inr (_, true) => Fin.last 105

private theorem rail_labels_injective :
    Function.Injective (fun v : OpenVertex => (railSide v, railIndex v)) := by
  intro u v h
  have hs := congrArg Prod.fst h
  have hi := congrArg (fun z => z.2.val) h
  rcases u with ⟨s, i⟩ | ⟨s, b⟩ <;> rcases v with ⟨t, j⟩ | ⟨t, c⟩
  · change s = t at hs
    change i.val + 1 = j.val + 1 at hi
    exact congrArg Sum.inl (Prod.ext hs (Fin.ext (Nat.add_right_cancel hi)))
  · cases c <;> change i.val + 1 = _ at hi
    · change i.val + 1 = 0 at hi
      omega
    · have := i.isLt
      change i.val + 1 = 105 at hi
      omega
  · cases b
    · change 0 = j.val + 1 at hi
      omega
    · have := j.isLt
      change 105 = j.val + 1 at hi
      omega
  · change s = t at hs
    subst t
    cases b <;> cases c <;> first | rfl | contradiction

theorem pos_le_length (s : Fin 2) (j : Fin 106) :
    P.pos s j ≤ (P.rail s).length :=
  (P.last s) ▸ (P.ordered s).monotone j.le_last

def vertex : OpenVertex ↪ V where
  toFun v := (P.rail (railSide v)).getVert (P.pos (railSide v) (railIndex v))
  inj' := by
    intro u v h
    change (P.rail (railSide u)).getVert (P.pos (railSide u) (railIndex u)) =
      (P.rail (railSide v)).getVert (P.pos (railSide v) (railIndex v)) at h
    have eq : railSide u = railSide v := by
      by_contra hn
      have hx := (P.rail (railSide u)).getVert_mem_support (P.pos (railSide u) (railIndex u))
      have hy := (P.rail (railSide v)).getVert_mem_support (P.pos (railSide v) (railIndex v))
      exact Set.disjoint_left.1 (P.disjoint hn) hx (h.symm ▸ hy)
    apply rail_labels_injective
    apply Prod.ext eq
    have h' : (P.rail (railSide v)).getVert (P.pos (railSide v) (railIndex u)) =
        (P.rail (railSide v)).getVert (P.pos (railSide v) (railIndex v)) := by
      exact (congrArg (fun s => (P.rail s).getVert (P.pos s (railIndex u))) eq).symm.trans h
    exact (P.ordered (railSide v)).injective ((P.path _).getVert_injOn
      (P.pos_le_length _ _) (P.pos_le_length _ _) h')

theorem vertex_mem_rail (v : OpenVertex) :
    P.vertex v ∈ (P.rail (railSide v)).support := (P.rail _).getVert_mem_support _

theorem vertex_near (s : Fin 2) : P.vertex (.inr (s, false)) = P.near s := by
  change (P.rail s).getVert (P.pos s 0) = _
  rw [P.first, Walk.getVert_zero]

theorem vertex_far (s : Fin 2) : P.vertex (.inr (s, true)) = P.far s := by
  change (P.rail s).getVert (P.pos s (Fin.last 105)) = _
  rw [P.last, Walk.getVert_length]

def rimSide : (e : OpenEdge) → (∀ i, e ≠ .rung i) → Fin 2
  | .rail s _, _ | .near s, _ | .far s, _ => s
  | .rung i, h => (h i rfl).elim

def rimIndex : (e : OpenEdge) → (∀ i, e ≠ .rung i) → Fin 105
  | .rail _ i, _ => i.castSucc.succ
  | .near _, _ => 0
  | .far _, _ => Fin.last 104
  | .rung i, h => (h i rfl).elim

theorem rimFirst (e : OpenEdge) (hn : ∀ i, e ≠ .rung i) :
    railSide e.first = rimSide e hn ∧ railIndex e.first = (rimIndex e hn).castSucc := by
  cases e with
  | rung i => exact (hn i rfl).elim
  | _ => exact ⟨rfl, rfl⟩

theorem rimLast (e : OpenEdge) (hn : ∀ i, e ≠ .rung i) :
    railSide e.last = rimSide e hn ∧ railIndex e.last = (rimIndex e hn).succ := by
  cases e with
  | rung i => exact (hn i rfl).elim
  | _ => exact ⟨rfl, rfl⟩

private def rimEdge (s : Fin 2) (i : Fin 105) : OpenEdge :=
  if h : i.val = 0 then .near s else if hi : i.val = 104 then .far s else
    .rail s ⟨i.val - 1, by have := i.isLt; omega⟩

private theorem edge_of_rim (e : OpenEdge) (he : ∀ i, e ≠ .rung i) :
    rimEdge (rimSide e he) (rimIndex e he) = e := by
  cases e with
  | near s => rfl
  | far s => rfl
  | rung i => exact (he i rfl).elim
  | rail s i =>
    have hi : i.val + 1 ≠ 104 := by have := i.isLt; omega
    simp [rimEdge, rimIndex, rimSide, hi]

theorem rim_labels_injective {e f : OpenEdge}
    (he : ∀ i, e ≠ .rung i) (hf : ∀ i, f ≠ .rung i)
    (hs : rimSide e he = rimSide f hf) (hi : rimIndex e he = rimIndex f hf) : e = f := by
  rw [← edge_of_rim e he, ← edge_of_rim f hf, hs, hi]

def step (e : OpenEdge) (he : ∀ i, e ≠ .rung i) :
    G.Walk (P.vertex e.first) (P.vertex e.last) := by
  let s := rimSide e he
  let j := rimIndex e he
  let a := P.pos s j.castSucc
  let b := P.pos s j.succ
  have hab : a ≤ b := (P.ordered s).monotone j.castSucc_le_succ
  have h₁ : (P.rail s).getVert a = P.vertex e.first := by
    change (P.rail s).getVert a = (P.rail (railSide e.first)).getVert _
    rw [(rimFirst e he).1, (rimFirst e he).2]
  have h₂ : ((P.rail s).drop a).getVert (b - a) = P.vertex e.last := by
    change ((P.rail s).drop a).getVert (b - a) = (P.rail (railSide e.last)).getVert _
    rw [(rimLast e he).1, (rimLast e he).2, Walk.drop_getVert, Nat.add_sub_of_le hab]
  exact (((P.rail s).drop a).take (b - a)).copy h₁ h₂

theorem step_path (e : OpenEdge) (he : ∀ i, e ≠ .rung i) : (P.step e he).IsPath := by
  unfold step
  rw [Walk.isPath_copy]
  exact ((P.path _).drop _).take _

theorem step_position (e : OpenEdge) (he : ∀ i, e ≠ .rung i) {x : V}
    (hx : x ∈ (P.step e he).support) :
    ∃ j, (P.rail (rimSide e he)).getVert j = x ∧
      P.pos (rimSide e he) (rimIndex e he).castSucc ≤ j ∧
      j ≤ P.pos (rimSide e he) (rimIndex e he).succ := by
  unfold step at hx
  rw [Walk.support_copy] at hx
  obtain ⟨i, hi, _⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  rw [Walk.take_getVert, Walk.drop_getVert] at hi
  let s := rimSide e he
  let k := rimIndex e he
  have horder := (P.ordered s).monotone k.castSucc_le_succ
  have hm := Nat.min_le_left (P.pos s k.succ - P.pos s k.castSucc) i
  change (P.rail s).getVert (P.pos s k.castSucc + min (P.pos s k.succ - P.pos s k.castSucc) i) = x at hi
  refine ⟨P.pos s k.castSucc + min (P.pos s k.succ - P.pos s k.castSucc) i, hi, ?_, ?_⟩
  · exact Nat.le_add_right _ _
  · change P.pos s k.castSucc + min (P.pos s k.succ - P.pos s k.castSucc) i ≤ P.pos s k.succ
    omega

theorem step_contact (e : OpenEdge) (he : ∀ i, e ≠ .rung i)
    (v : OpenVertex) (hx : P.vertex v ∈ (P.step e he).support) :
    v = e.first ∨ v = e.last := by
  obtain ⟨k, hk, hb, ha⟩ := P.step_position e he hx
  let s := rimSide e he
  have hside : railSide v = s := by
    by_contra hn
    exact Set.disjoint_left.1 (P.disjoint hn) (P.vertex_mem_rail v)
      (hk ▸ (P.rail s).getVert_mem_support k)
  have ht : (P.rail s).getVert k = (P.rail s).getVert (P.pos s (railIndex v)) := by
    exact hk.trans (by change (P.rail (railSide v)).getVert _ = _; rw [hside])
  have hpos := (P.path s).getVert_injOn (ha.trans (P.pos_le_length _ _)) (P.pos_le_length _ _) ht
  rw [hpos] at hb ha
  have hlo := (P.ordered s).le_iff_le.1 hb
  have hhi := (P.ordered s).le_iff_le.1 ha
  have between : railIndex v = (rimIndex e he).castSucc ∨ railIndex v = (rimIndex e he).succ := by
    have h₁ : (rimIndex e he).val ≤ (railIndex v).val := hlo
    have h₂ : (railIndex v).val ≤ (rimIndex e he).val + 1 := hhi
    by_cases h : (railIndex v).val = (rimIndex e he).val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (show (railIndex v).val = (rimIndex e he).val + 1 by omega))
  exact between.elim
    (fun h => Or.inl (rail_labels_injective (Prod.ext (hside.trans (rimFirst e he).1.symm)
      (h.trans (rimFirst e he).2.symm))))
    (fun h => Or.inr (rail_labels_injective (Prod.ext (hside.trans (rimLast e he).1.symm)
      (h.trans (rimLast e he).2.symm))))

/-- Disjoint ordered rungs and two actual rail walks give the open
ladder. All longitudinal sides and tails are the literal subpaths of
the original rails. -/
noncomputable def openLadder
    (rung : ∀ i : Fin 104,
      G.Walk (P.vertex (.inl (0, i))) (P.vertex (.inl (1, i))))
    (hPath : ∀ i, (rung i).IsPath)
    (hDisjoint : Pairwise fun i j => Disjoint (walkVertices (rung i)) (walkVertices (rung j)))
    (hClean : ∀ i s x, x ∈ (rung i).support → x ∈ (P.rail s).support →
      x = P.vertex (.inl (0, i)) ∨ x = P.vertex (.inl (1, i))) : OpenLadder G := by
  classical
  let W (e : OpenEdge) : G.Walk (P.vertex e.first) (P.vertex e.last) :=
    match e with
    | .rung i => rung i
    | .rail s i => P.step (.rail s i) (by intro _ h; cases h)
    | .near s => P.step (.near s) (by intro _ h; cases h)
    | .far s => P.step (.far s) (by intro _ h; cases h)
  have non_rung (e : OpenEdge) (he : ∀ i, e ≠ .rung i) : W e = P.step e he := by
    cases e with
    | rung i => exact (he i rfl).elim
    | _ => rfl
  have pos {e : OpenEdge} (he : ∀ i, e ≠ .rung i) {x : V} (h : x ∈ (W e).support) :
      x ∈ (P.rail (rimSide e he)).support := by
    rw [non_rung e he] at h
    obtain ⟨j, hj, _, _⟩ := P.step_position e he h
    exact hj ▸ (P.rail _).getVert_mem_support j
  refine ⟨P.vertex, W, ?_, ?_, ?_⟩
  · intro e
    cases e with
    | rung i => exact hPath i
    | _ => exact P.step_path _ (by intro _ h; cases h)
  · intro e v hv
    by_cases hr : ∃ i, e = .rung i
    · obtain ⟨i, rfl⟩ := hr
      exact (hClean i (railSide v) (P.vertex v) hv (P.vertex_mem_rail v)).elim
        (fun h => Or.inl (P.vertex.injective h)) (fun h => Or.inr (P.vertex.injective h))
    · have he := fun i h => hr ⟨i, h⟩
      exact P.step_contact e he v (non_rung e he ▸ hv)
  · intro e f hef x he hf
    by_cases er : ∃ i, e = .rung i
    · obtain ⟨i, rfl⟩ := er
      by_cases fr : ∃ j, f = .rung j
      · obtain ⟨j, rfl⟩ := fr
        exact (Set.disjoint_left.1 (hDisjoint (fun h => hef (congrArg OpenEdge.rung h))) he hf).elim
      · rcases hClean i _ x he (pos (fun i h => fr ⟨i, h⟩) hf) with h | h
        · exact ⟨_, h.symm⟩
        · exact ⟨_, h.symm⟩
    by_cases fr : ∃ j, f = .rung j
    · obtain ⟨i, rfl⟩ := fr
      rcases hClean i _ x hf (pos (fun j h => er ⟨j, h⟩) he) with h | h
      · exact ⟨_, h.symm⟩
      · exact ⟨_, h.symm⟩
    let en := fun i h => er ⟨i, h⟩
    let fn := fun i h => fr ⟨i, h⟩
    have es : rimSide e en = rimSide f fn := by
      by_contra h
      exact Set.disjoint_left.1 (P.disjoint h) (pos en he) (pos fn hf)
    have eneq : rimIndex e en ≠ rimIndex f fn := fun h => hef (rim_labels_injective en fn es h)
    obtain ⟨a, ha, ha₁, ha₂⟩ := P.step_position e en (non_rung e en ▸ he)
    obtain ⟨b, hb, hb₁, hb₂⟩ := P.step_position f fn (non_rung f fn ▸ hf)
    rw [es] at ha ha₁ ha₂
    let s := rimSide f fn
    have eq := (P.path s).getVert_injOn (ha₂.trans (P.pos_le_length _ _))
      (hb₂.trans (P.pos_le_length _ _)) (ha.trans hb.symm)
    rcases lt_or_gt_of_ne eneq with h | h
    · have he' : P.pos s (rimIndex e en).succ ≤ P.pos s (rimIndex f fn).castSucc :=
        (P.ordered s).monotone (show (rimIndex e en).succ ≤ (rimIndex f fn).castSucc from h)
      have heq : a = P.pos s (rimIndex e en).succ := le_antisymm ha₂
        (he'.trans (hb₁.trans_eq eq.symm))
      refine ⟨e.last, ?_⟩
      change (P.rail (railSide e.last)).getVert (P.pos (railSide e.last) (railIndex e.last)) = x
      rwa [(rimLast e en).1, (rimLast e en).2, es, ← heq]
    · have he' : P.pos s (rimIndex f fn).succ ≤ P.pos s (rimIndex e en).castSucc :=
        (P.ordered s).monotone (show (rimIndex f fn).succ ≤ (rimIndex e en).castSucc from h)
      have heq : b = P.pos s (rimIndex f fn).succ := le_antisymm hb₂
        (he'.trans (ha₁.trans_eq eq))
      refine ⟨f.last, ?_⟩
      change (P.rail (railSide f.last)).getVert (P.pos (railSide f.last) (railIndex f.last)) = x
      rwa [(rimLast f fn).1, (rimLast f fn).2, ← heq]

/-- An off-rail vertex strictly between two inner collar portals cannot
belong to the retained graph of the Return Lemma. -/
theorem _root_.Paper2.ReturnFrame.off_rails_avoids_retained {q n : ℕ}
    (F : ReturnFrame q (n + 1)) (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (ha : F.innerLeft ≤ a) (hb : b ≤ F.innerRight) {x : V}
    (hx : x ∈ D.cuts.slab a b) (hoff : ∀ r, x ∉ F.middleRail D r)
    {held nominated : Set (Fin q)} {deleted : Set V} :
    x ∉ F.retainedVertices D held nominated deleted := by
  intro h
  have portal (j : Fin (n + 1)) (hl : F.innerLeft ≤ j) (hr : j ≤ F.innerRight)
      (hp : x ∈ D.cuts.decomposition.portal j) : False := by
    obtain ⟨r, he⟩ := D.covers_portal j x hp
    exact hoff r (he ▸ D.contact_mem_route hl hr r)
  rcases h.1 with (hl | hr) | hm
  · exact portal _ le_rfl F.middleOrder (D.cuts.decomposition_portal _ ▸
      ⟨hl, D.cuts.right_anti ha hx.1⟩)
  · exact portal _ F.middleOrder le_rfl (D.cuts.decomposition_portal _ ▸
      ⟨D.cuts.left_mono hb hx.2, hr⟩)
  · obtain ⟨r, _, h⟩ := Set.mem_iUnion₂.1 hm
    exact hoff r h

/-- A rung in a fine section of the protected middle meets the retained
return graph only at its own endpoints. -/
theorem _root_.Paper2.ReturnFrame.interior_rung_avoids_retained {q n : ℕ}
    (F : ReturnFrame q (n + 1)) (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) (ha : F.innerLeft ≤ a) (hb : b ≤ F.innerRight) {x y : V}
    (p : G.Walk x y) (hslab : walkVertices p ⊆ D.cuts.slab a b)
    (hclean : ∀ z ∈ p.support, z ≠ x → z ≠ y → ∀ r, z ∉ (D.route hab r).support)
    {held nominated : Set (Fin q)} {deleted : Set V} {z : V}
    (hz : z ∈ p.support) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∉ F.retainedVertices D held nominated deleted := by
  apply F.off_rails_avoids_retained D ha hb (hslab hz)
  intro r hr
  apply hclean z hz hzx hzy r
  change z ∈ ({x | x ∈ (D.route hab r).support} : Set V)
  rw [← D.route_support_restrict F.middleOrder hab ha hb]
  exact ⟨hr, hslab hz⟩

private theorem path_mem_rail_or_rung (rung : ∀ i : Fin 104,
    G.Walk (P.vertex (.inl (0, i))) (P.vertex (.inl (1, i))))
    (hPath : ∀ i, (rung i).IsPath)
    (hDisjoint : Pairwise fun i j => Disjoint (walkVertices (rung i)) (walkVertices (rung j)))
    (hClean : ∀ i s x, x ∈ (rung i).support → x ∈ (P.rail s).support →
      x = P.vertex (.inl (0, i)) ∨ x = P.vertex (.inl (1, i)))
    (e : OpenEdge) {x : V} (hx : x ∈ ((P.openLadder rung hPath hDisjoint hClean).path e).support) :
    (∃ s, x ∈ (P.rail s).support) ∨ ∃ i, x ∈ (rung i).support := by
  cases e with
  | rung i => exact Or.inr ⟨i, hx⟩
  | rail s i =>
    have hn : ∀ j, OpenEdge.rail s i ≠ .rung j := by intro _ h; cases h
    obtain ⟨a, ha, _, _⟩ := P.step_position (.rail s i) hn hx
    exact Or.inl ⟨s, ha ▸ (P.rail s).getVert_mem_support a⟩
  | near s =>
    have hn : ∀ j, OpenEdge.near s ≠ .rung j := by intro _ h; cases h
    obtain ⟨a, ha, _, _⟩ := P.step_position (.near s) hn hx
    exact Or.inl ⟨s, ha ▸ (P.rail s).getVert_mem_support a⟩
  | far s =>
    have hn : ∀ j, OpenEdge.far s ≠ .rung j := by intro _ h; cases h
    obtain ⟨a, ha, _, _⟩ := P.step_position (.far s) hn hx
    exact Or.inl ⟨s, ha ▸ (P.rail s).getVert_mem_support a⟩

/-- Close the ladder on the actual protected rails by the exact Return
Lemma. The rung interiors are confined to the protected middle and
avoid its rails. -/
theorem ladderReturns_of_ordered_rungs [Finite V] {q n : ℕ} (D : RailDecomp G q (n + 1))
    (F : ReturnFrame q (n + 1)) (hG : IsSevenConnected G) (h : D.Homogeneous)
    {held nominated : Set (Fin q)} {deleted : Set V} (ρ : Fin 2 ↪ Fin q)
    (nom : range ρ = nominated) (hHeld : held ⊆ D.movingRails) (hNom : nominated ⊆ held)
    (hDeleted : deleted ⊆ D.stationaryVertices) (budget : deleted.ncard + held.ncard + 2 ≤ 7)
    (near : ∀ s, P.near s = D.contact F.innerLeft (ρ s))
    (far : ∀ s, P.far s = D.contact F.innerRight (ρ s))
    (same : ∀ s, walkVertices (P.rail s) ⊆ F.middleRail D (ρ s))
    (rung : ∀ i : Fin 104,
      G.Walk (P.vertex (.inl (0, i))) (P.vertex (.inl (1, i))))
    (hPath : ∀ i, (rung i).IsPath)
    (hDisjoint : Pairwise fun i j => Disjoint (walkVertices (rung i)) (walkVertices (rung j)))
    (hClean : ∀ i s x, x ∈ (rung i).support → x ∈ (P.rail s).support →
      x = P.vertex (.inl (0, i)) ∨ x = P.vertex (.inl (1, i)))
    (hSlab : ∀ i, walkVertices (rung i) ⊆ D.cuts.slab F.innerLeft F.innerRight)
    (hOff : ∀ i z, z ∈ (rung i).support →
      z ≠ P.vertex (.inl (0, i)) → z ≠ P.vertex (.inl (1, i)) → ∀ r, z ∉ F.middleRail D r) :
    Nonempty (LadderReturns (P.openLadder rung hPath hDisjoint hClean)) := by
  let L := P.openLadder rung hPath hDisjoint hClean
  have hnear : range L.near = F.nominatedVertices D nominated false := by
    change range (fun s => P.vertex (.inr (s, false))) = _
    simp only [P.vertex_near, near, ReturnFrame.nominatedVertices, ReturnFrame.inside]
    rw [← nom, ← Set.range_comp]
    rfl
  have hfar : range L.far = F.nominatedVertices D nominated true := by
    change range (fun s => P.vertex (.inr (s, true))) = _
    simp only [P.vertex_far, far, ReturnFrame.nominatedVertices, ReturnFrame.inside]
    rw [← nom, ← Set.range_comp]
    rfl
  have card : nominated.ncard = 2 := by
    rw [← nom, Set.ncard_range_of_injective ρ.injective, Nat.card_fin]
  apply ladderReturns_of_frame D F hG h hHeld hNom card hDeleted budget L hnear hfar
  intro e x hx
  have on_rail (s : Fin 2) (he : x ∈ (P.rail s).support) : x ∈ range L.far ∪ range L.near := by
    by_contra hn
    apply hx.2.2
    right
    refine ⟨Set.mem_iUnion₂.2 ⟨ρ s, hNom (nom ▸ Set.mem_range_self s), same s he⟩, ?_⟩
    rw [← hnear, ← hfar]
    exact fun he => hn (he.elim Or.inr Or.inl)
  rcases P.path_mem_rail_or_rung rung hPath hDisjoint hClean e hx.1 with ⟨s, hs⟩ | ⟨i, hi⟩
  · exact on_rail s hs
  · by_cases h₀ : x = P.vertex (.inl (0, i))
    · exact on_rail 0 (h₀.symm ▸ P.vertex_mem_rail (.inl (0, i)))
    by_cases h₁ : x = P.vertex (.inl (1, i))
    · exact on_rail 1 (h₁.symm ▸ P.vertex_mem_rail (.inl (1, i)))
    exact (F.off_rails_avoids_retained D le_rfl le_rfl (hSlab i hi) (hOff i x hi h₀ h₁) hx.2).elim

end OrderedRims
end Paper2.OffsidePinwheel
