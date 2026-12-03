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

private theorem cutRailBag_subset (C : SegmentCuts S kept) (v : LadderVertex) :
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

private theorem cutRail_disjoint_vane (M : FeasibleMould S hubs) (C : SegmentCuts S kept)
    (v : LadderVertex) (i : kept) : Disjoint (cutRailBag C v) (vaneRegion M i.val) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hy with hy | hy
  · have hr := S.avoidsBranches _ x hy.1 hy.2.1 hy.2.2
    have ne (w : LadderVertex) : x ≠ S.vertex w := fun h => hr ⟨w, h.symm⟩
    rcases hx with h | ⟨e, b, _, hi⟩
    · exact ne _ h
    · exact S.privateInteriors (e.property i) x
        (segmentHalf_support e.val (C e) b hi) (ne _) (ne _) hy.1 hy.2.1 hy.2.2
  · exact hy.1 (Or.inl (cutRailBag_subset C v hx))

private theorem singleton_connected (x : V) : (G.induce ({x} : Set V)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  let root : ↥({x} : Set V) := ⟨x, rfl⟩
  refine ⟨root, fun y => ?_⟩
  rw [show y = root from Subtype.ext y.property]

variable (M : FeasibleMould S hubs) (C : SegmentCuts S kept)
  (B : ∀ i : kept, VaneBag M i.val)

def cutBag : PinwheelVertex kept → Set V
  | .inl w => cutRailBag C w
  | .inr (.inl i) => (B i).verts
  | .inr (.inr a) => {hubs a}

private theorem cutBag_disjoint :
    Pairwise (fun u v => Disjoint (cutBag M C B u) (cutBag M C B v)) := by
  have sh (a : Fin 2) : ({hubs a} : Set V) ⊆ range hubs := singleton_subset_iff.mpr (mem_range_self _)
  rintro (u | (u | u)) (v | (v | v)) h
  · exact cutRailBags_disjoint C (fun h' => h (congrArg Sum.inl h'))
  · exact (cutRail_disjoint_vane M C u v).mono_right (B v).located
  · exact M.outside.symm.mono (cutRailBag_subset C u) (sh v)
  · exact ((cutRail_disjoint_vane M C v u).mono_right (B u).located).symm
  · exact (vaneRegions_disjoint M (fun h' => h (congrArg (fun i => Sum.inr (Sum.inl i))
      (Subtype.ext h')))).mono (B u).located (B v).located
  · exact (vaneRegion_disjoint_hubs M u.val).mono (B u).located (sh v)
  · exact M.outside.mono (sh u) (cutRailBag_subset C v)
  · exact (vaneRegion_disjoint_hubs M v.val).symm.mono (sh u) (B v).located
  · exact Set.disjoint_singleton.2 (hubs.injective.ne (fun h' => h (congrArg (fun a => Sum.inr
      (Sum.inr a)) h')))

private theorem cutBag_contact {u v : PinwheelVertex kept} (h : pinwheelRelation kept u v) :
    ∃ x ∈ cutBag M C B u, ∃ y ∈ cutBag M C B v, G.Adj x y := by
  rcases u with u | (i | a) <;> rcases v with v | (j | b) <;> try exact False.elim h
  · obtain ⟨e, he, rfl, rfl⟩ := h
    obtain ⟨x, hx, y, hy, hxy⟩ := segmentHalf_contact e (C ⟨e, he⟩)
    exact ⟨x, segmentHalf_subset_cutRailBag C ⟨e, he⟩ false hx,
      y, segmentHalf_subset_cutRailBag C ⟨e, he⟩ true hy, hxy⟩
  · rcases h with rfl | rfl
    · exact ⟨_, Or.inl rfl, (B j).start⟩
    · exact ⟨_, Or.inl rfl, (B j).finish⟩
  · obtain ⟨x, hx, he⟩ := (B i).hub b
    exact ⟨x, hx, hubs b, rfl, he.symm⟩

/-- Variable segment cuts preserve all prescribed vane and hub contacts. -/
@[no_expose] def modelOfSegmentCuts : MinorModel (pinwheel kept) G where
  bag := cutBag M C B
  connected := by
    rintro (v | (i | a))
    · exact cutRailBag_connected C v
    · exact (B i).connected
    · exact singleton_connected (hubs a)
  disjoint := cutBag_disjoint M C B
  contact := by
    intro u v huv
    rcases huv.2 with h | h
    · exact cutBag_contact M C B h
    · obtain ⟨y, hy, x, hx, hxy⟩ := cutBag_contact M C B h
      exact ⟨x, hx, y, hy, hxy.symm⟩

theorem modelOfSegmentCuts_bag (u : PinwheelVertex kept) :
    (modelOfSegmentCuts M C B).bag u = cutBag M C B u := by
  rfl

theorem cutBag_disjoint_exterior {D : Set V} (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (havoid : ∀ i : kept, Disjoint D (vaneRegion M i.val)) (u : PinwheelVertex kept) :
    Disjoint D (cutBag M C B u) := by
  rcases u with v | (i | a)
  · exact Set.disjoint_left.2 (fun _ hx hy => hD hx (Or.inl (cutRailBag_subset C v hy)))
  · exact (havoid i).mono_right (B i).located
  · exact Set.disjoint_left.2 (fun _ hx hy => hD hx (Or.inr ⟨a, hy.symm⟩))

end Paper2.ExtNT2016
