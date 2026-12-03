module

public import Paper2.LinearSections
public import GraphMinor.Menger.SimpleGraph

@[expose] public section

namespace Paper2

open GraphMinor Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q m : ℕ}

/-- Linked nested cuts, with the contacts on each rail in their path order.
There are `m` portals and `m - 1` internal sections. -/
structure RailDecomp (G : SimpleGraph V) (q m : ℕ) where
  cuts : NestedVertexCuts G m
  proper : ∀ j, cuts.decomposition.portal j ⊂ cuts.decomposition.bag j.castSucc ∧
    cuts.decomposition.portal j ⊂ cuts.decomposition.bag j.succ
  first : Set V
  last : Set V
  rail : Fin q → PathFromTo G first last
  disjoint : Pairwise fun r s =>
    Disjoint {x | x ∈ (rail r).walk.support} {x | x ∈ (rail s).walk.support}
  contact : Fin m → Fin q → V
  contact_mem : ∀ j r, contact j r ∈ (rail r).walk.support ∧
    contact j r ∈ cuts.decomposition.portal j
  contact_unique : ∀ j r x, x ∈ (rail r).walk.support →
    x ∈ cuts.decomposition.portal j → x = contact j r
  covers_portal : ∀ j x, x ∈ cuts.decomposition.portal j →
    ∃ r, contact j r = x
  ordered [DecidableEq V] : ∀ r, Monotone fun j => (rail r).walk.support.idxOf (contact j r)

/-- A slab between two portals, including its two boundary portals. -/
def NestedVertexCuts.slab (C : NestedVertexCuts G m) (a b : Fin m) : Set V :=
  C.right a ∩ C.left b

theorem NestedVertexCuts.portal_subset_slab (C : NestedVertexCuts G m) {a b j : Fin m}
    (ha : a ≤ j) (hb : j ≤ b) : C.decomposition.portal j ⊆ C.slab a b := by
  rw [C.decomposition_portal]
  exact fun _ ⟨hl, hr⟩ => ⟨C.right_anti ha hr, C.left_mono hb hl⟩

private theorem walk_hits_separator {L R : Set V} (hcov : L ∪ R = univ)
    (hsep : ∀ ⦃x y⦄, x ∈ L \ R → y ∈ R \ L → ¬ G.Adj x y)
    {u v : V} (p : G.Walk u v) (hu : u ∈ L) (hv : v ∈ R) :
    ∃ x ∈ p.support, x ∈ L ∩ R := by
  induction p with
  | nil => exact ⟨_, by simp, hu, hv⟩
  | @cons u v w e p ih =>
    by_cases hr : u ∈ R
    · exact ⟨u, by simp, hu, hr⟩
    have hl : v ∈ L := by
      by_contra hn
      have h : v ∈ L ∪ R := hcov ▸ mem_univ v
      exact hsep ⟨hu, hr⟩ ⟨h.resolve_left hn, hn⟩ e
    obtain ⟨x, hx, hport⟩ := ih hl hv
    exact ⟨x, List.mem_cons_of_mem _ hx, hport⟩

private theorem path_stays_on_shore {L R : Set V} (hcov : L ∪ R = univ)
    (hsep : ∀ ⦃x y⦄, x ∈ L \ R → y ∈ R \ L → ¬ G.Adj x y)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hu : u ∈ L) (hv : v ∈ L)
    (unique : ∀ x y, x ∈ p.support → y ∈ p.support →
      x ∈ L ∩ R → y ∈ L ∩ R → x = y) :
    ∀ x ∈ p.support, x ∈ L := by
  classical
  intro x hx
  by_contra hn
  have hxr : x ∈ R := (show x ∈ L ∪ R from hcov ▸ mem_univ x).resolve_left hn
  let l := p.takeUntil x hx
  let r := p.dropUntil x hx
  obtain ⟨a, ha, hpa⟩ := walk_hits_separator hcov hsep l hu hxr
  obtain ⟨b, hb, hpb⟩ := walk_hits_separator hcov hsep r.reverse hv hxr
  rw [Walk.support_reverse, List.mem_reverse] at hb
  have eq := unique a b (p.support_takeUntil_subset_support hx ha)
    (p.support_dropUntil_subset_support hx hb) hpa hpb
  have hd := ((l.isPath_append r).1 (show (l.append r).IsPath by
    simpa only [l, r, p.take_spec hx] using hp)).2.2
  apply hd ha
  have hbne : b ≠ x := fun he => hn (he ▸ hpb.1)
  rw [← r.cons_tail_support, List.mem_cons] at hb
  exact eq ▸ hb.resolve_left hbne

/-- Taking any increasing subsequence of the cuts amalgamates the
intervening sections and absorbs the unused ends. -/
def NestedVertexCuts.select {n : ℕ} (C : NestedVertexCuts G m) (e : Fin n → Fin m)
    (he : StrictMono e) : NestedVertexCuts G n where
  left := C.left ∘ e
  right := C.right ∘ e
  left_mono := C.left_mono.comp he.monotone
  right_anti := C.right_anti.comp_monotone he.monotone
  covers j := C.covers (e j)
  no_cross j := C.no_cross (e j)

theorem NestedVertexCuts.select_portal {n : ℕ} (C : NestedVertexCuts G m)
    (e : Fin n → Fin m) (he : StrictMono e) (j : Fin n) :
    (C.select e he).decomposition.portal j = C.decomposition.portal (e j) := by
  rw [NestedVertexCuts.decomposition_portal, C.decomposition_portal]
  rfl

theorem NestedVertexCuts.slab_contains_neighbour (C : NestedVertexCuts G m) {a b : Fin m}
    {x y : V} (hx : x ∈ C.slab a b)
    (ha : x ∉ C.decomposition.portal a) (hb : x ∉ C.decomposition.portal b)
    (hxy : G.Adj x y) : y ∈ C.slab a b := by
  rw [C.decomposition_portal] at ha hb
  constructor
  · by_contra hn
    have hy := (show y ∈ C.left a ∪ C.right a from C.covers a ▸ mem_univ y).resolve_right hn
    exact C.no_cross a ⟨hy, hn⟩ ⟨hx.1, fun h => ha ⟨h, hx.1⟩⟩ hxy.symm
  · by_contra hn
    have hy := (show y ∈ C.left b ∪ C.right b from C.covers b ▸ mem_univ y).resolve_left hn
    exact C.no_cross b ⟨hx.2, fun h => hb ⟨hx.2, h⟩⟩ ⟨hy, hn⟩ hxy

private theorem NestedVertexCuts.select_left_bag {n : ℕ} (C : NestedVertexCuts G m)
    (e : Fin n → Fin m) (he : StrictMono e) (j : Fin n) :
    C.decomposition.bag (e j).castSucc ⊆ (C.select e he).decomposition.bag j.castSucc := by
  intro x hx
  change x ∈ C.leftAt (e j).castSucc ∩ C.rightBefore (e j).castSucc at hx
  change x ∈ (C.select e he).leftAt j.castSucc ∩ (C.select e he).rightBefore j.castSucc
  rw [NestedVertexCuts.leftAt_castSucc] at hx ⊢
  refine ⟨hx.1, ?_⟩
  by_cases hj : j.val = 0
  · simp [rightBefore, hj]
  · let i : Fin n := ⟨j.val - 1, by omega⟩
    have hi : i < j := show i.val < j.val by dsimp [i]; omega
    have hside := C.rightBefore_anti (show (e i).succ ≤ (e j).castSucc from he hi) hx.2
    rw [C.rightBefore_succ] at hside
    simpa only [rightBefore, Fin.val_castSucc, hj, dite_false, select, Function.comp_apply] using hside

private theorem NestedVertexCuts.select_right_bag {n : ℕ} (C : NestedVertexCuts G m)
    (e : Fin n → Fin m) (he : StrictMono e) (j : Fin n) :
    C.decomposition.bag (e j).succ ⊆ (C.select e he).decomposition.bag j.succ := by
  intro x hx
  change x ∈ C.leftAt (e j).succ ∩ C.rightBefore (e j).succ at hx
  change x ∈ (C.select e he).leftAt j.succ ∩ (C.select e he).rightBefore j.succ
  rw [NestedVertexCuts.rightBefore_succ] at hx ⊢
  refine ⟨?_, hx.2⟩
  by_cases hj : j.val + 1 < n
  · let i : Fin n := ⟨j.val + 1, hj⟩
    have hi : j < i := Nat.lt_succ_self _
    have hside := C.leftAt_mono (show (e j).succ ≤ (e i).castSucc from he hi) hx.1
    rw [C.leftAt_castSucc] at hside
    simpa only [leftAt, Fin.val_succ, hj, dite_true, select, Function.comp_apply] using hside
  · simp [leftAt, hj]

theorem NestedVertexCuts.select_proper {n : ℕ} (C : NestedVertexCuts G m)
    (e : Fin n → Fin m) (he : StrictMono e)
    (hp : ∀ j, C.decomposition.portal j ⊂ C.decomposition.bag j.castSucc ∧
      C.decomposition.portal j ⊂ C.decomposition.bag j.succ) (j : Fin n) :
    (C.select e he).decomposition.portal j ⊂ (C.select e he).decomposition.bag j.castSucc ∧
      (C.select e he).decomposition.portal j ⊂ (C.select e he).decomposition.bag j.succ := by
  rw [C.select_portal e he]
  exact ⟨(hp (e j)).1.trans_subset (C.select_left_bag e he j),
    (hp (e j)).2.trans_subset (C.select_right_bag e he j)⟩

theorem NestedVertexCuts.slab_mono (C : NestedVertexCuts G m) {a b c d : Fin m}
    (ha : a ≤ c) (hb : d ≤ b) : C.slab c d ⊆ C.slab a b :=
  fun _ h => ⟨C.right_anti ha h.1, C.left_mono hb h.2⟩

/-- An edge of a slab is owned by a fine section, including edges with
both endpoints in a portal. -/
theorem NestedVertexCuts.edge_in_fine_slab (C : NestedVertexCuts G (m + 1))
    {a b : Fin (m + 1)} (hab : a < b) {x y : V}
    (hx : x ∈ C.slab a b) (hy : y ∈ C.slab a b) (hxy : G.Adj x y) :
    ∃ i : Fin m, a ≤ i.castSucc ∧ i.succ ≤ b ∧
      x ∈ C.slab i.castSucc i.succ ∧ y ∈ C.slab i.castSucc i.succ := by
  classical
  let candidates := Finset.univ.filter fun j => a < j ∧ j ≤ b ∧ x ∈ C.left j ∧ y ∈ C.left j
  have hb : b ∈ candidates := Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, le_rfl, hx.2, hy.2⟩
  let j := candidates.min' ⟨b, hb⟩
  have hm : j ∈ candidates := candidates.min'_mem _
  obtain ⟨haj, hjb, hxl, hyl⟩ := (Finset.mem_filter.1 hm).2
  change a.val < j.val at haj
  let i : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
  have hji : i.succ = j := Fin.ext (by change i.val + 1 = j.val; dsimp [i]; omega)
  have hai : a ≤ i.castSucc := by change a.val ≤ i.val; dsimp [i]; omega
  have hib : i.succ ≤ b := hji ▸ hjb
  have hright : x ∈ C.right i.castSucc ∧ y ∈ C.right i.castSucc := by
    rcases hai.eq_or_lt with he | hlt
    · exact ⟨he ▸ hx.1, he ▸ hy.1⟩
    have hd : ¬ (x ∈ C.left i.castSucc ∧ y ∈ C.left i.castSucc) := by
      intro h
      have hm' : j ≤ i.castSucc := candidates.min'_le _ (Finset.mem_filter.2
        ⟨Finset.mem_univ _, hlt, le_trans (Nat.le_succ _) hib, h⟩)
      exact (not_lt_of_ge (hji ▸ hm') (show i.castSucc < i.succ from Nat.lt_succ_self _))
    have cx := (show x ∈ C.left i.castSucc ∪ C.right i.castSucc from
      C.covers i.castSucc ▸ mem_univ x)
    have cy := (show y ∈ C.left i.castSucc ∪ C.right i.castSucc from
      C.covers i.castSucc ▸ mem_univ y)
    constructor
    · by_contra hn
      have hxl := cx.resolve_right hn
      have hyn := fun hyl => hd ⟨hxl, hyl⟩
      exact C.no_cross i.castSucc ⟨hxl, hn⟩ ⟨cy.resolve_left hyn, hyn⟩ hxy
    · by_contra hn
      have hyl := cy.resolve_right hn
      have hxn := fun hxl => hd ⟨hxl, hyl⟩
      exact C.no_cross i.castSucc ⟨hyl, hn⟩ ⟨cx.resolve_left hxn, hxn⟩ hxy.symm
  exact ⟨i, hai, hib, ⟨hright.1, hji ▸ hxl⟩, ⟨hright.2, hji ▸ hyl⟩⟩

namespace RailDecomp

def select {n : ℕ} (D : RailDecomp G q m) (e : Fin n → Fin m)
    (he : StrictMono e) : RailDecomp G q n where
  cuts := D.cuts.select e he
  proper := D.cuts.select_proper e he D.proper
  first := D.first
  last := D.last
  rail := D.rail
  disjoint := D.disjoint
  contact := D.contact ∘ e
  contact_mem j r := by rw [D.cuts.select_portal e he]; exact D.contact_mem (e j) r
  contact_unique j r x hx hp :=
    D.contact_unique (e j) r x hx (D.cuts.select_portal e he j ▸ hp)
  covers_portal j x hx := D.covers_portal (e j) x (D.cuts.select_portal e he j ▸ hx)
  ordered r := (D.ordered r).comp he.monotone

theorem contact_injective (D : RailDecomp G q m) (j : Fin m) :
    Function.Injective (D.contact j) := by
  intro r s h
  by_contra hn
  exact Set.disjoint_left.1 (D.disjoint hn) (D.contact_mem j r).1
    (h ▸ (D.contact_mem j s).1)

noncomputable def portalEquiv (D : RailDecomp G q m) (j : Fin m) :
    Fin q ≃ ↥(D.cuts.decomposition.portal j) :=
  Equiv.ofBijective (fun r => ⟨D.contact j r, (D.contact_mem j r).2⟩)
    ⟨fun _ _ h => D.contact_injective j (congrArg Subtype.val h), fun x => by
      obtain ⟨r, hr⟩ := D.covers_portal j x x.2
      exact ⟨r, Subtype.ext hr⟩⟩

theorem portal_ncard (D : RailDecomp G q m) (j : Fin m) :
    (D.cuts.decomposition.portal j).ncard = q := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (D.portalEquiv j).symm, Nat.card_fin]

noncomputable abbrev position (D : RailDecomp G q m) (r : Fin q) (j : Fin m) : ℕ := by
  classical
  exact (D.rail r).walk.support.idxOf (D.contact j r)

theorem position_le_length (D : RailDecomp G q m) (r : Fin q) (j : Fin m) :
    D.position r j ≤ (D.rail r).walk.length := by
  classical
  have h := List.idxOf_lt_length_of_mem (D.contact_mem j r).1
  rwa [Walk.length_support, Nat.lt_succ_iff] at h

theorem getVert_position (D : RailDecomp G q m) (r : Fin q) (j : Fin m) :
    (D.rail r).walk.getVert (D.position r j) = D.contact j r := by
  classical
  exact (D.rail r).walk.getVert_support_idxOf (D.contact_mem j r).1

/-- The actual subpath between two contacts of a rail. -/
noncomputable def route (D : RailDecomp G q m) {a b : Fin m} (hab : a ≤ b) (r : Fin q) :
    G.Walk (D.contact a r) (D.contact b r) := by
  classical
  let p := (D.rail r).walk
  exact ((p.drop (D.position r a)).take (D.position r b - D.position r a)).copy
    (D.getVert_position r a) (by
      rw [Walk.drop_getVert, Nat.add_sub_of_le (D.ordered r hab), D.getVert_position])

theorem route_isPath (D : RailDecomp G q m) {a b : Fin m} (hab : a ≤ b) (r : Fin q) :
    (D.route hab r).IsPath := by
  unfold route
  rw [Walk.isPath_copy]
  exact ((D.rail r).isPath.drop _).take _

theorem route_length (D : RailDecomp G q m) {a b : Fin m} (hab : a ≤ b) (r : Fin q) :
    (D.route hab r).length = D.position r b - D.position r a := by
  unfold route
  rw [Walk.length_copy, Walk.take_length, Walk.drop_length, Nat.min_eq_left]
  exact Nat.sub_le_sub_right (D.position_le_length r b) _

theorem route_getVert (D : RailDecomp G q m) {a b : Fin m} (hab : a ≤ b) (r : Fin q)
    {i : ℕ} (hi : i ≤ D.position r b - D.position r a) :
    (D.route hab r).getVert i = (D.rail r).walk.getVert (D.position r a + i) := by
  unfold route
  rw [Walk.getVert_copy, Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right hi]

theorem route_vertex_position (D : RailDecomp G q m) {a b : Fin m} (hab : a ≤ b)
    (r : Fin q) {x : V} (hx : x ∈ (D.route hab r).support) :
    ∃ i, (D.rail r).walk.getVert i = x ∧ D.position r a ≤ i ∧ i ≤ D.position r b := by
  classical
  unfold route at hx
  rw [Walk.support_copy] at hx
  obtain ⟨i, hi, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.take_getVert, Walk.drop_getVert] at hi
  have hle := Nat.min_le_left (D.position r b - D.position r a) i
  have hord : D.position r a ≤ D.position r b := D.ordered r hab
  exact ⟨_, hi, by omega, by omega⟩

theorem mem_route_of_position (D : RailDecomp G q m) {a b : Fin m} (hab : a ≤ b)
    (r : Fin q) {i : ℕ} (ha : D.position r a ≤ i) (hb : i ≤ D.position r b) :
    (D.rail r).walk.getVert i ∈ (D.route hab r).support := by
  rw [← Nat.add_sub_of_le ha, ← D.route_getVert hab r (Nat.sub_le_sub_right hb _)]
  exact Walk.getVert_mem_support _ _

theorem contact_mem_route (D : RailDecomp G q m) {a b j : Fin m}
    (ha : a ≤ j) (hb : j ≤ b) (r : Fin q) :
    D.contact j r ∈ (D.route (ha.trans hb) r).support := by
  classical
  rw [← D.getVert_position r j]
  exact D.mem_route_of_position (ha.trans hb) r (D.ordered r ha) (D.ordered r hb)

theorem route_support_mono (D : RailDecomp G q m) {a b c d : Fin m}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : a ≤ c) (hb : d ≤ b) (r : Fin q) :
    {x | x ∈ (D.route hcd r).support} ⊆ {x | x ∈ (D.route hab r).support} := by
  classical
  intro x hx
  obtain ⟨i, rfl, hi, hj⟩ := D.route_vertex_position hcd r hx
  exact D.mem_route_of_position hab r ((D.ordered r ha).trans hi) (hj.trans (D.ordered r hb))

theorem route_support (D : RailDecomp G q m) {a b : Fin m} (hab : a ≤ b) (r : Fin q) :
    {x | x ∈ (D.route hab r).support} ⊆ {x | x ∈ (D.rail r).walk.support} := by
  intro x hx
  obtain ⟨i, he, _, hi⟩ := D.route_vertex_position hab r hx
  exact Walk.mem_support_iff_exists_getVert.mpr ⟨i, he, hi.trans (D.position_le_length r b)⟩

theorem route_in_slab (D : RailDecomp G q m) {a b : Fin m} (hab : a ≤ b) (r : Fin q) :
    {x | x ∈ (D.route hab r).support} ⊆ D.cuts.slab a b := by
  have ha := D.cuts.portal_subset_slab le_rfl hab (D.contact_mem a r).2
  have hb := D.cuts.portal_subset_slab hab le_rfl (D.contact_mem b r).2
  have unique (j : Fin m) (x y : V)
      (hx : x ∈ (D.route hab r).support) (hy : y ∈ (D.route hab r).support)
      (hxp : x ∈ D.cuts.decomposition.portal j)
      (hyp : y ∈ D.cuts.decomposition.portal j) : x = y :=
    (D.contact_unique j r x (D.route_support hab r hx) hxp).trans
      (D.contact_unique j r y (D.route_support hab r hy) hyp).symm
  intro x hx
  constructor
  · have hcover : D.cuts.right a ∪ D.cuts.left a = univ := by
      rw [union_comm, D.cuts.covers]
    apply path_stays_on_shore hcover
      (fun {_ _} hu hv e => D.cuts.no_cross a hv hu e.symm) _
      (D.route_isPath hab r) ha.1 hb.1 _ x hx
    intro u v hu hv hup hvp
    rw [inter_comm, ← D.cuts.decomposition_portal] at hup hvp
    exact unique a u v hu hv hup hvp
  · apply path_stays_on_shore (D.cuts.covers b) (D.cuts.no_cross b)
      _ (D.route_isPath hab r) ha.2 hb.2 _ x hx
    simpa only [D.cuts.decomposition_portal] using unique b

theorem route_support_restrict (D : RailDecomp G q m) {a b c d : Fin m}
    (hab : a ≤ b) (hcd : c ≤ d) (ha : a ≤ c) (hb : d ≤ b) (r : Fin q) :
    {x | x ∈ (D.route hab r).support} ∩ D.cuts.slab c d =
      {x | x ∈ (D.route hcd r).support} := by
  classical
  refine subset_antisymm ?_ fun _ hx =>
    ⟨D.route_support_mono hab hcd ha hb r hx, D.route_in_slab hcd r hx⟩
  rintro x ⟨hx, hxs⟩
  obtain ⟨i, he, hai, hib⟩ := D.route_vertex_position hab r hx
  have in_portal (j : Fin m) (hl : x ∈ D.cuts.left j) (hr : x ∈ D.cuts.right j) :
      i = D.position r j := by
    have hport : x ∈ D.cuts.decomposition.portal j :=
      D.cuts.decomposition_portal j ▸ ⟨hl, hr⟩
    have heq := D.contact_unique j r x (D.route_support hab r hx) hport
    exact (D.rail r).isPath.getVert_injOn (hib.trans (D.position_le_length r b))
      (D.position_le_length r j) (he.trans (heq.trans (D.getVert_position r j).symm))
  rw [← he]
  apply D.mem_route_of_position hcd r
  · by_contra! hn
    have hx' : x ∈ (D.route ha r).support :=
      he ▸ D.mem_route_of_position ha r hai hn.le
    exact hn.ne (in_portal c (D.route_in_slab ha r hx').2 hxs.1)
  · by_contra! hn
    have hx' : x ∈ (D.route hb r).support :=
      he ▸ D.mem_route_of_position hb r hn.le hib
    exact hn.ne (in_portal d hxs.2 (D.route_in_slab hb r hx').1).symm

theorem route_disjoint (D : RailDecomp G q m) {a b c d : Fin m}
    (hab : a ≤ b) (hcd : c ≤ d) {r s : Fin q} (hrs : r ≠ s) :
    Disjoint {x | x ∈ (D.route hab r).support} {x | x ∈ (D.route hcd s).support} :=
  (D.disjoint hrs).mono (D.route_support hab r) (D.route_support hcd s)

theorem routes_intersect_at_contact (D : RailDecomp G q m) {a b c d : Fin m}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (r : Fin q) {x : V}
    (hx : x ∈ (D.route hab r).support) (hy : x ∈ (D.route hcd r).support) :
    x = D.contact b r := by
  have hx' := D.route_in_slab hab r hx
  have hy' := D.route_in_slab hcd r hy
  apply D.contact_unique b r x (D.route_support hab r hx)
  rw [D.cuts.decomposition_portal]
  exact ⟨hx'.2, D.cuts.right_anti hbc hy'.1⟩

end RailDecomp
end Paper2
