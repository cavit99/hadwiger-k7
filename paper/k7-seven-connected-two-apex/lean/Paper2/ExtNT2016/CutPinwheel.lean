module

public import Paper2.ExtNT2016.PinwheelMinor

/-! Contract each unmarked segment up to a chosen edge from each end.
This permits feet of a cross to stay with their specified corners. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

def segmentEnd (e : LadderEdge) : Bool → LadderVertex
  | false => e.start
  | true => e.finish

def segmentHalf (S : LadderSubdivision G) (e : LadderEdge)
    (k : Fin (S.path e).length) : Bool → Set V
  | false => {x | x ∈ ((S.path e).take k.val).support}
  | true => {x | x ∈ ((S.path e).drop (k.val + 1)).support}

theorem segmentHalf_take_mem (e : LadderEdge) (k : Fin (S.path e).length)
    {j : ℕ} (hj : j ≤ k.val) :
    (S.path e).getVert j ∈ segmentHalf S e k false := by
  have h := ((S.path e).take k.val).getVert_mem_support j
  rw [Walk.take_getVert, min_eq_right hj] at h
  exact h

theorem segmentHalf_drop_mem (e : LadderEdge) (k : Fin (S.path e).length)
    {j : ℕ} (hj : k.val < j) :
    (S.path e).getVert j ∈ segmentHalf S e k true := by
  have h := ((S.path e).drop (k.val + 1)).getVert_mem_support (j - (k.val + 1))
  rw [Walk.drop_getVert, Nat.add_sub_of_le (by omega)] at h
  exact h

private theorem segmentHalf_root (e : LadderEdge) (k : Fin (S.path e).length) (b : Bool) :
    S.vertex (segmentEnd e b) ∈ segmentHalf S e k b := by
  cases b
  · exact ((S.path e).take k.val).start_mem_support
  · exact ((S.path e).drop (k.val + 1)).end_mem_support

private theorem segmentHalf_connected (e : LadderEdge) (k : Fin (S.path e).length) (b : Bool) :
    (G.induce (segmentHalf S e k b)).Connected := by
  cases b
  · exact ((S.path e).take k.val).connected_induce_support
  · exact ((S.path e).drop (k.val + 1)).connected_induce_support

private theorem segmentHalf_support (e : LadderEdge) (k : Fin (S.path e).length)
    (b : Bool) : segmentHalf S e k b ⊆ {x | x ∈ (S.path e).support} := by
  cases b
  · intro x hx
    have h : x ∈ ((S.path e).take k.val).support := hx
    rw [Walk.support_take] at h
    exact List.mem_of_mem_take h
  · intro x hx
    have h : x ∈ ((S.path e).drop (k.val + 1)).support := hx
    rw [Walk.drop_support_eq_support_drop_min] at h
    exact List.mem_of_mem_drop h

private theorem segmentHalf_disjoint (e : LadderEdge) (k : Fin (S.path e).length) :
    Disjoint (segmentHalf S e k false) (segmentHalf S e k true) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  let p := S.path e
  change x ∈ (p.take k.val).support at hx
  change x ∈ (p.drop (k.val + 1)).support at hy
  have hle : k.val + 1 ≤ p.length := k.isLt
  rw [Walk.support_take] at hx
  rw [Walk.drop_support_eq_support_drop_min, min_eq_left hle] at hy
  have hd := (S.isPath e).support_nodup
  rw [← List.take_append_drop (k.val + 1) p.support] at hd
  exact List.disjoint_of_nodup_append hd hx hy

private theorem segmentHalf_branch (e : LadderEdge) (k : Fin (S.path e).length) (b : Bool)
    {x : V} (hx : x ∈ segmentHalf S e k b) (h : x ∈ range S.vertex) :
    x = S.vertex (segmentEnd e b) := by
  cases b
  · by_contra hs
    have ht : x ≠ S.vertex e.finish := by
      intro he
      exact Set.disjoint_left.mp (segmentHalf_disjoint e k) hx
        (he.symm ▸ segmentHalf_root e k true)
    exact S.avoidsBranches e x (segmentHalf_support e k false hx) hs ht h
  · by_contra ht
    have hs : x ≠ S.vertex e.start := by
      intro he
      exact Set.disjoint_left.mp (segmentHalf_disjoint e k).symm hx
        (he.symm ▸ segmentHalf_root e k false)
    exact S.avoidsBranches e x (segmentHalf_support e k true hx) hs ht h

private theorem segmentHalf_contact (e : LadderEdge) (k : Fin (S.path e).length) :
    ∃ x ∈ segmentHalf S e k false, ∃ y ∈ segmentHalf S e k true, G.Adj x y :=
  ⟨_, ((S.path e).take k.val).end_mem_support, _,
    ((S.path e).drop (k.val + 1)).start_mem_support, (S.path e).adj_getVert_succ k.isLt⟩

variable {kept : Set (Fin 52)}

/-- One cut index per unmarked segment, with indices taken from its
original orientation. -/
abbrev SegmentCuts (S : LadderSubdivision G) (kept : Set (Fin 52)) :=
  ∀ e : {e // unmarked kept e}, Fin (S.path e.val).length

/-- The cut on each segment can be taken after its last start-owned foot.
An end-owned interior foot must be later in the segment orientation than
every start-owned interior foot on that segment. -/
theorem exists_segmentCuts_with_feet {ι : Type} [Fintype ι]
    (edge : ι → {e // unmarked kept e}) (pos : ι → ℕ) (atFinish : ι → Bool)
    (hpos₀ : ∀ i, atFinish i = true → 0 < pos i)
    (hpos : ∀ i, atFinish i = false → pos i < (S.path (edge i).val).length)
    (horder : ∀ i j, edge i = edge j → atFinish i = false → atFinish j = true → pos i < pos j) :
    ∃ C : SegmentCuts S kept, ∀ i,
      (S.path (edge i).val).getVert (pos i) ∈ segmentHalf S (edge i).val (C (edge i)) (atFinish i) := by
  classical
  let starts (e : {e // unmarked kept e}) := Finset.univ.filter fun i => edge i = e ∧ atFinish i = false
  let last (e) := (starts e).sup pos
  have hlen (e : {e // unmarked kept e}) : 0 < (S.path e.val).length := by
    have hn := segment_not_nil S e.val
    exact Nat.pos_of_ne_zero (fun h => hn (Walk.length_eq_zero_iff.mp h))
  have hlast (e) : last e < (S.path e.val).length := by
    have hb : last e ≤ (S.path e.val).length - 1 := by
      apply Finset.sup_le
      intro i hi
      obtain ⟨he, hs⟩ := (Finset.mem_filter.mp hi).2
      have h := hpos i hs
      rw [he] at h
      omega
    have := hlen e
    omega
  let C : SegmentCuts S kept := fun e => ⟨last e, hlast e⟩
  refine ⟨C, fun i => ?_⟩
  cases h : atFinish i
  · have hi : i ∈ starts (edge i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl, h⟩
    have he : pos i ≤ last (edge i) := Finset.le_sup (f := pos) hi
    exact segmentHalf_take_mem (edge i).val (C (edge i)) he
  · have he : last (edge i) ≤ pos i - 1 := by
      apply Finset.sup_le
      intro j hj
      obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hj).2
      have hlt := horder j i h₁ h₂ h
      omega
    exact segmentHalf_drop_mem (edge i).val (C (edge i)) (by
      change last (edge i) < pos i
      have := hpos₀ i h
      omega)

def cutRailBag (C : SegmentCuts S kept) (v : LadderVertex) : Set V :=
  {x | x = S.vertex v ∨ ∃ (e : {e // unmarked kept e}) (b : Bool),
    segmentEnd e.val b = v ∧ x ∈ segmentHalf S e.val (C e) b}

theorem segmentHalf_subset_cutRailBag (C : SegmentCuts S kept) (e : {e // unmarked kept e})
    (b : Bool) : segmentHalf S e.val (C e) b ⊆ cutRailBag C (segmentEnd e.val b) :=
  fun _ hx => Or.inr ⟨e, b, rfl, hx⟩

private theorem cutRailBag_connected (C : SegmentCuts S kept) (v : LadderVertex) :
    (G.induce (cutRailBag C v)).Connected := by
  let root : cutRailBag C v := ⟨S.vertex v, Or.inl rfl⟩
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, ?_⟩
  intro x
  rcases x.property with h | ⟨e, b, hb, hx⟩
  · have hx : x = root := Subtype.ext h
    rw [hx]
  · have hl : segmentHalf S e.val (C e) b ⊆ cutRailBag C v :=
      hb ▸ segmentHalf_subset_cutRailBag C e b
    have hr : S.vertex v ∈ segmentHalf S e.val (C e) b := hb ▸ segmentHalf_root e.val (C e) b
    exact ((segmentHalf_connected e.val (C e) b).preconnected ⟨_, hr⟩ ⟨_, hx⟩).map
      (G.induceHomOfLE hl).toHom

theorem cutRailBag_subset (C : SegmentCuts S kept) (v : LadderVertex) :
    cutRailBag C v ⊆ S.carrier.verts := by
  rintro x (rfl | ⟨e, b, _, hx⟩)
  · exact branch_mem_carrier S v
  · exact segment_subset S e.val (segmentHalf_support e.val (C e) b hx)

private theorem cutRailBag_branch (C : SegmentCuts S kept) {v : LadderVertex} {x : V}
    (hx : x ∈ cutRailBag C v) (h : x ∈ range S.vertex) : x = S.vertex v := by
  rcases hx with hx | ⟨e, b, hb, hx⟩
  · exact hx
  · exact (segmentHalf_branch e.val (C e) b hx h).trans (congrArg S.vertex hb)

private theorem cutRailBags_disjoint (C : SegmentCuts S kept) :
    Pairwise (fun u v => Disjoint (cutRailBag C u) (cutRailBag C v)) := by
  intro u v huv
  apply Set.disjoint_left.mpr
  intro x hx hy
  by_cases hr : x ∈ range S.vertex
  · exact huv (S.vertex.injective ((cutRailBag_branch C hx hr).symm.trans (cutRailBag_branch C hy hr)))
  · have ne (w : LadderVertex) : x ≠ S.vertex w := fun h => hr ⟨w, h.symm⟩
    rcases hx with h | ⟨e, b, hb, hx⟩
    · exact ne _ h
    rcases hy with h | ⟨f, d, hd, hy⟩
    · exact ne _ h
    by_cases hef : e.val = f.val
    · have h : e = f := Subtype.ext hef
      subst f
      have hbd : b ≠ d := by
        intro h
        subst d
        exact huv (hb.symm.trans hd)
      cases b <;> cases d
      · exact (hbd rfl).elim
      · exact Set.disjoint_left.mp (segmentHalf_disjoint e.val (C e)) hx hy
      · exact Set.disjoint_left.mp (segmentHalf_disjoint e.val (C e)).symm hx hy
      · exact (hbd rfl).elim
    · exact S.privateInteriors hef x
        (segmentHalf_support e.val (C e) b hx) (ne _) (ne _)
        (segmentHalf_support f.val (C f) d hy) (ne _) (ne _)

variable {hubs : Fin 2 ↪ V}

private theorem cutRail_disjoint_markedRung (C : SegmentCuts S kept)
    (v : LadderVertex) (i : kept) : Disjoint (cutRailBag C v) (S.interior (markedRung i.val)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hr := S.avoidsBranches _ x hy.1 hy.2.1 hy.2.2
  have ne (w : LadderVertex) : x ≠ S.vertex w := fun h => hr ⟨w, h.symm⟩
  rcases hx with h | ⟨e, b, _, hi⟩
  · exact ne _ h
  · exact S.privateInteriors (e.property i) x
      (segmentHalf_support e.val (C e) b hi) (ne _) (ne _) hy.1 hy.2.1 hy.2.2

private theorem singleton_connected (x : V) : (G.induce ({x} : Set V)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  let root : ↥({x} : Set V) := ⟨x, rfl⟩
  refine ⟨root, fun y => ?_⟩
  rw [show y = root from Subtype.ext y.property]

/-- Connected branch sets for selected vanes, independent of links on
the omitted marked rungs. -/
structure RetainedVanes (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (kept : Set (Fin 52)) where
  outside : Disjoint (range hubs) S.carrier.verts
  verts : kept → Set V
  connected : ∀ i, (G.induce (verts i)).Connected
  located : ∀ i, verts i ∩ S.carrier.verts ⊆ S.interior (markedRung i.val)
  avoidsHubs : ∀ i, Disjoint (verts i) (range hubs)
  separated : Pairwise (fun i j => Disjoint (verts i) (verts j))
  start : ∀ i, ∃ x ∈ verts i, G.Adj (S.vertex (markedRung i.val).start) x
  finish : ∀ i, ∃ x ∈ verts i, G.Adj (S.vertex (markedRung i.val).finish) x
  hub : ∀ i a, ∃ x ∈ verts i, G.Adj (hubs a) x

namespace RetainedVanes

def ofCast (M : FeasibleMould S hubs) (B : ∀ i : kept, VaneBag M i.val) :
    RetainedVanes S hubs kept where
  outside := M.outside
  verts i := (B i).verts
  connected i := (B i).connected
  located i _ hx := ((B i).located hx.1).resolve_right (fun he => he.1 (Or.inl hx.2))
  avoidsHubs i := (vaneRegion_disjoint_hubs M i.val).mono_left (B i).located
  separated i j h := (vaneRegions_disjoint M (fun he => h (Subtype.ext he))).mono
    (B i).located (B j).located
  start i := (B i).start
  finish i := (B i).finish
  hub i := (B i).hub

/-- The retained branch sets survive a ladder rerouting that keeps
their marked rungs and avoids their exterior vertices. -/
def transport (B : RetainedVanes S hubs kept) {S' : LadderSubdivision G}
    (hout : Disjoint (range hubs) S'.carrier.verts)
    (hstart : ∀ i : kept, S'.vertex (markedRung i.val).start = S.vertex (markedRung i.val).start)
    (hfinish : ∀ i : kept, S'.vertex (markedRung i.val).finish = S.vertex (markedRung i.val).finish)
    (hsegment : ∀ i : kept, S.interior (markedRung i.val) ⊆ S'.interior (markedRung i.val))
    (hcarrier : ∀ i : kept, B.verts i ∩ S'.carrier.verts ⊆ S.carrier.verts) :
    RetainedVanes S' hubs kept where
  outside := hout
  verts := B.verts
  connected := B.connected
  located i _ hx := hsegment i (B.located i ⟨hx.1, hcarrier i hx⟩)
  avoidsHubs := B.avoidsHubs
  separated := B.separated
  start i := by rw [hstart]; exact B.start i
  finish i := by rw [hfinish]; exact B.finish i
  hub := B.hub

def restrict (B : RetainedVanes S hubs kept) {remaining : Set (Fin 52)} (h : remaining ⊆ kept) :
    RetainedVanes S hubs remaining where
  outside := B.outside
  verts i := B.verts ⟨i.val, h i.property⟩
  connected i := B.connected ⟨i.val, h i.property⟩
  located i := B.located ⟨i.val, h i.property⟩
  avoidsHubs i := B.avoidsHubs ⟨i.val, h i.property⟩
  separated := by
    intro i j hij
    apply B.separated
    intro he
    exact hij (Subtype.ext (congrArg (fun z : kept => z.val) he))
  start i := B.start ⟨i.val, h i.property⟩
  finish i := B.finish ⟨i.val, h i.property⟩
  hub i := B.hub ⟨i.val, h i.property⟩

variable (B : RetainedVanes S hubs kept) (C : SegmentCuts S kept)

def bag : PinwheelVertex kept → Set V
  | .inl w => cutRailBag C w
  | .inr (.inl i) => B.verts i
  | .inr (.inr a) => {hubs a}

private theorem disjoint_rail_vane (v : LadderVertex) (i : kept) : Disjoint (cutRailBag C v) (B.verts i) :=
  Set.disjoint_left.mpr (fun _ hR hB => Set.disjoint_left.mp (cutRail_disjoint_markedRung C v i)
    hR (B.located i ⟨hB, cutRailBag_subset C v hR⟩))

private theorem bag_disjoint : Pairwise (fun u v => Disjoint (B.bag C u) (B.bag C v)) := by
  have sh (a : Fin 2) : ({hubs a} : Set V) ⊆ range hubs := singleton_subset_iff.mpr (mem_range_self _)
  rintro (u | (u | u)) (v | (v | v)) h
  · exact cutRailBags_disjoint C (fun h' => h (congrArg Sum.inl h'))
  · exact B.disjoint_rail_vane C u v
  · exact B.outside.symm.mono (cutRailBag_subset C u) (sh v)
  · exact (B.disjoint_rail_vane C v u).symm
  · exact B.separated (fun h' => h (congrArg (fun i => Sum.inr (Sum.inl i)) h'))
  · exact (B.avoidsHubs u).mono_right (sh v)
  · exact B.outside.mono (sh u) (cutRailBag_subset C v)
  · exact (B.avoidsHubs v).symm.mono_left (sh u)
  · exact Set.disjoint_singleton.2 (hubs.injective.ne (fun h' => h (congrArg (fun a => Sum.inr
      (Sum.inr a)) h')))

private theorem bag_contact {u v : PinwheelVertex kept} (h : pinwheelRelation kept u v) :
    ∃ x ∈ B.bag C u, ∃ y ∈ B.bag C v, G.Adj x y := by
  rcases u with u | (i | a) <;> rcases v with v | (j | b) <;> try exact False.elim h
  · obtain ⟨e, he, rfl, rfl⟩ := h
    obtain ⟨x, hx, y, hy, hxy⟩ := segmentHalf_contact e (C ⟨e, he⟩)
    exact ⟨x, segmentHalf_subset_cutRailBag C ⟨e, he⟩ false hx,
      y, segmentHalf_subset_cutRailBag C ⟨e, he⟩ true hy, hxy⟩
  · rcases h with rfl | rfl
    · exact ⟨_, Or.inl rfl, B.start j⟩
    · exact ⟨_, Or.inl rfl, B.finish j⟩
  · obtain ⟨x, hx, he⟩ := B.hub i b
    exact ⟨x, hx, hubs b, rfl, he.symm⟩

/-- Segment cuts and retained vane sets give a pinwheel minor model. -/
@[no_expose] def toMinorModel : MinorModel (pinwheel kept) G where
  bag := B.bag C
  connected := by
    rintro (v | (i | a))
    · exact cutRailBag_connected C v
    · exact B.connected i
    · exact singleton_connected (hubs a)
  disjoint := B.bag_disjoint C
  contact := by
    intro u v huv
    rcases huv.2 with h | h
    · exact B.bag_contact C h
    · obtain ⟨y, hy, x, hx, hxy⟩ := B.bag_contact C h
      exact ⟨x, hx, y, hy, hxy.symm⟩

theorem toMinorModel_bag (u : PinwheelVertex kept) : (B.toMinorModel C).bag u = B.bag C u := by
  rfl

end RetainedVanes

variable (M : FeasibleMould S hubs) (C : SegmentCuts S kept)
  (B : ∀ i : kept, VaneBag M i.val)

def cutBag : PinwheelVertex kept → Set V
  | .inl w => cutRailBag C w
  | .inr (.inl i) => (B i).verts
  | .inr (.inr a) => {hubs a}

/-- Variable segment cuts preserve all prescribed vane and hub contacts. -/
@[no_expose] def modelOfSegmentCuts : MinorModel (pinwheel kept) G :=
  (RetainedVanes.ofCast M B).toMinorModel C

theorem modelOfSegmentCuts_bag (u : PinwheelVertex kept) :
    (modelOfSegmentCuts M C B).bag u = cutBag M C B u := by
  rw [modelOfSegmentCuts, RetainedVanes.toMinorModel_bag]
  rcases u with _ | (_ | _) <;> rfl

theorem cutBag_disjoint_exterior {D : Set V} (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (havoid : ∀ i : kept, Disjoint D (vaneRegion M i.val)) (u : PinwheelVertex kept) :
    Disjoint D (cutBag M C B u) := by
  rcases u with v | (i | a)
  · exact Set.disjoint_left.2 (fun _ hx hy => hD hx (Or.inl (cutRailBag_subset C v hy)))
  · exact (havoid i).mono_right (B i).located
  · exact Set.disjoint_left.2 (fun _ hx hy => hD hx (Or.inr ⟨a, hy.symm⟩))

end Paper2.ExtNT2016
