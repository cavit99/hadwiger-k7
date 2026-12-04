module

public import Paper2.ExtNT2016.CellCross
public import Paper2.ExtNT2016.FullCast
public import Paper2.ExtNT2016.CutPinwheel
import Paper2.ExtNT2016.RetainedVaneAvoidance

/-! Lifting a corner cross before contraction of the ladder subdivision.
The two path interiors reserve their own vertices before the minor is
built. The lifted model absorbs the prefixes into different rail bags. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

def walkInterior {u v : V} (p : G.Walk u v) : Set V :=
  {x | x ∈ p.support ∧ x ≠ u ∧ x ≠ v}

private def walkPrefix {u v : V} (p : G.Walk u v) : Set V :=
  {x | x ∈ p.dropLast.support}

theorem walkPrefix_eq {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hn : ¬ p.Nil) :
    {x | x ∈ p.dropLast.support} = {u} ∪ walkInterior p := by
  have h := p.support_dropLast_concat hn
  have hd := hp.support_nodup
  rw [← h] at hd
  have hv : v ∉ p.dropLast.support := fun hm => List.disjoint_of_nodup_append hd hm (by simp)
  ext x
  change x ∈ p.dropLast.support ↔ x = u ∨ (x ∈ p.support ∧ x ≠ u ∧ x ≠ v)
  by_cases hu : x = u
  · subst x
    exact ⟨fun _ => Or.inl rfl, fun _ => p.dropLast.start_mem_support⟩
  · rw [or_iff_right hu, ← h, List.mem_append, List.mem_singleton]
    exact ⟨fun hm => ⟨Or.inl hm, hu, fun he => hv (he ▸ hm)⟩,
      fun hm => hm.1.resolve_right hm.2.2⟩

theorem walk_interior_connected {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (hn : ¬ p.Nil) (hne : (walkInterior p).Nonempty) : (G.induce (walkInterior p)).Connected := by
  have he := walkPrefix_eq p hp hn
  have htail : ¬ p.dropLast.Nil := by
    obtain ⟨x, hx⟩ := hne
    have hm : x ∈ walkPrefix p := (Set.ext_iff.mp he x).mpr (Or.inr hx)
    change x ∈ p.dropLast.support at hm
    exact fun h => hx.2.1 (by simpa [Walk.nil_iff_support_eq.mp h] using hm)
  have hd := hp.dropLast.support_nodup
  rw [← p.dropLast.cons_support_tail htail, List.nodup_cons] at hd
  have hEq : walkInterior p = {x | x ∈ p.dropLast.tail.support} := by
    ext x
    have hb : x ∈ p.dropLast.support ↔ x = u ∨ x ∈ walkInterior p := Set.ext_iff.mp he x
    rw [← p.dropLast.cons_support_tail htail, List.mem_cons] at hb
    exact ⟨fun hx => (hb.mpr (Or.inr hx)).resolve_left hx.2.1,
      fun hx => (hb.mp (Or.inr hx)).resolve_left (fun he => hd.1 (he ▸ hx))⟩
  rw [hEq]
  exact p.dropLast.tail.connected_induce_support

/-- Reserve the two cross-path interiors when at most one vane has
already been omitted. -/
theorem exists_retained_vanes_for_cross {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    {kept : Set (Fin 52)} (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1)
    (hfree : ¬ HasK7Minor G) (D : Fin 2 → Set V)
    (hD : ∀ s, D s ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hc : ∀ s, (D s).Nonempty → (G.induce (D s)).Connected) :
    ∃ remaining : Set (Fin 52), remaining ⊆ kept ∧ remainingᶜ.ncard ≤ 3 ∧
      ∃ B' : RetainedVanes S hubs remaining, ∀ s i, Disjoint (D s) (B'.verts i) := by
  classical
  obtain ⟨avoid, havoid, hav⟩ := exists_omitted_retained_vanes B hkept hfree D hD hc
  let omitted := Subtype.val '' (↑avoid : Set kept)
  let remaining := kept \ omitted
  have hcard : omitted.ncard ≤ 2 := by
    rw [ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
    exact havoid
  have hs : remaining ⊆ kept := Set.sdiff_subset
  have hbound : remainingᶜ.ncard ≤ 3 := by
    have hsub : remainingᶜ ⊆ keptᶜ ∪ omitted := by
      intro i hi
      by_cases he : i ∈ kept
      · exact Or.inr (by
          by_contra hn
          exact hi ⟨he, hn⟩)
      · exact Or.inl he
    have hsum := (ncard_le_ncard hsub).trans (ncard_union_le ..)
    omega
  let B' := B.restrict hs
  refine ⟨remaining, hs, hbound, B', fun s i => ?_⟩
  exact hav ⟨i.val, hs i.property⟩ (fun hi => i.property.2 ⟨_, hi, rfl⟩) s

/-- Two disjoint paths with their feet in prescribed bags and their
interiors outside the model can be absorbed as two extra minor edges. -/
theorem exists_minorModel_with_two_path_edges {W : Type} {H : SimpleGraph W} (N : MinorModel H G)
    (u v : Fin 2 → W) (hu : u 0 ≠ u 1) (huv : ∀ s t, u s ≠ v t) {x y : Fin 2 → V}
    (P : ∀ s, G.Walk (x s) (y s)) (hp : ∀ s, (P s).IsPath)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support})
    (hx : ∀ s, x s ∈ N.bag (u s)) (hy : ∀ s, y s ∈ N.bag (v s))
    (havoid : ∀ s w, Disjoint (walkInterior (P s)) (N.bag w)) :
    IsMinor (H ⊔ fromEdgeSet {s(u 0, v 0)} ⊔ fromEdgeSet {s(u 1, v 1)}) G := by
  have hnil (s : Fin 2) : ¬ (P s).Nil := fun h =>
    Set.disjoint_left.mp (N.disjoint (huv s s)) (hx s) (h.eq.symm ▸ hy s)
  let D (s : Fin 2) := walkPrefix (P s)
  have hEq (s : Fin 2) : D s = {x s} ∪ walkInterior (P s) := walkPrefix_eq (P s) (hp s) (hnil s)
  have hD (s : Fin 2) : D s ⊆ {x | x ∈ (P s).support} := by
    rw [hEq]
    rintro z (hz | hz)
    · have he : z = x s := hz
      rw [he]
      exact (P s).start_mem_support
    · exact hz.1
  have hdisj : Disjoint (D 0) (D 1) := hpair.mono (hD 0) (hD 1)
  have hav (s : Fin 2) (w : W) (hw : w ≠ u s) :
      Disjoint (D s) (N.bag w) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rw [hEq] at hz
    rcases hz with hz | hz
    · have he : z = x s := hz
      exact Set.disjoint_left.mp (N.disjoint hw.symm) (hx s) (he ▸ hz')
    · exact Set.disjoint_left.mp (havoid s w) hz hz'
  have hmeet (s : Fin 2) : (N.bag (u s) ∩ D s).Nonempty :=
    ⟨x s, hx s, (P s).dropLast.start_mem_support⟩
  have hcontact (s : Fin 2) : ∃ z ∈ D s, ∃ w ∈ N.bag (v s), G.Adj z w :=
    ⟨(P s).penultimate, (P s).dropLast.end_mem_support, _, hy s,
      (P s).adj_penultimate (hnil s)⟩
  obtain ⟨N₀, hN₀, hN₀'⟩ := exists_minorModel_with_edge N (u 0) (v 0)
    (P 0).dropLast.connected_induce_support (hmeet 0) (fun w h => hav 0 w h) (hcontact 0)
  have hv10 : v 1 ≠ u 0 := (huv 0 1).symm
  have hav₁ {w : W} (hw : w ≠ u 1) : Disjoint (D 1) (N₀.bag w) := by
    by_cases he : w = u 0
    · subst w
      rw [hN₀, disjoint_union_right]
      exact ⟨hav 1 _ hu, hdisj.symm⟩
    · rw [hN₀' w he]
      exact hav 1 _ hw
  have hmeet₁ : (N₀.bag (u 1) ∩ D 1).Nonempty := by
    rw [hN₀' _ hu.symm]
    exact hmeet 1
  have hcontact₁ : ∃ z ∈ D 1, ∃ w ∈ N₀.bag (v 1), G.Adj z w := by
    rw [hN₀' _ hv10]
    exact hcontact 1
  obtain ⟨NJ, _, _⟩ := exists_minorModel_with_edge N₀ (u 1) (v 1)
    (P 1).dropLast.connected_induce_support hmeet₁ (fun _ h => hav₁ h) hcontact₁
  exact ⟨NJ⟩

private theorem hasK7Minor_of_cell_bags {kept : Set (Fin 52)} (N : MinorModel (pinwheel kept) G)
    (hkept : keptᶜ.ncard ≤ 3) (c : Fin 104) {x y : Fin 2 → V}
    (P : ∀ s, G.Walk (x s) (y s)) (hp : ∀ s, (P s).IsPath)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support})
    (hx : ∀ s, x s ∈ N.bag (.inl (s, c))) (hy : ∀ s, y s ∈ N.bag (.inl (1 - s, c + 1)))
    (havoid : ∀ s w, Disjoint (walkInterior (P s)) (N.bag w)) : HasK7Minor G := by
  have hcols : c ≠ c + 1 := by
    intro h
    exact LadderEdge.ends_ne (.rim 0 c) (congrArg (fun j => (0, j)) h)
  let u (s : Fin 2) : PinwheelVertex kept := .inl (s, c)
  let v (s : Fin 2) : PinwheelVertex kept := .inl (1 - s, c + 1)
  have huv (s t : Fin 2) : u s ≠ v t :=
    fun h => hcols (congrArg Prod.snd (Sum.inl.inj h))
  let J := pinwheel kept ⊔ fromEdgeSet {s(u 0, v 0)} ⊔ fromEdgeSet {s(u 1, v 1)}
  have hminor : IsMinor J G :=
    exists_minorModel_with_two_path_edges N u v (by simp [u]) huv P hp hpair hx hy havoid
  have hJ : pinwheel kept ≤ J := le_sup_left.trans le_sup_left
  have hcross (s : Fin 2) : J.Adj (u s) (v s) := by
    fin_cases s
    · exact Or.inl (Or.inr ⟨rfl, huv 0 0⟩)
    · exact Or.inr ⟨rfl, huv 1 1⟩
  exact (hasK7Minor_of_crossedCell hJ hkept (CrossedCell.ofDiagonals c hcross)).trans hminor

/-- Two disjoint paths between opposite branch vertices of one cell,
with interiors outside the ladder and the hubs, give a (K_7) minor
under the non-united mould hypothesis. -/
theorem hasK7Minor_of_cell_diagonal_paths {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (hn : ¬ United M) (c : Fin 104)
    (P : ∀ s : Fin 2, G.Walk (S.vertex (s, c)) (S.vertex (1 - s, c + 1)))
    (hp : ∀ s, (P s).IsPath)
    (hout : ∀ s x, x ∈ (P s).support → x ≠ S.vertex (s, c) → x ≠ S.vertex (1 - s, c + 1) →
      x ∉ S.carrier.verts ∪ range hubs)
    (hpair : Disjoint {x | x ∈ (P 0).support} {x | x ∈ (P 1).support}) : HasK7Minor G := by
  classical
  have hcols : c ≠ c + 1 := fun h =>
    LadderEdge.ends_ne (.rim 0 c) (congrArg (fun j => (0, j)) h)
  have hnil (s : Fin 2) : ¬ (P s).Nil := fun h =>
    hcols (congrArg Prod.snd (S.vertex.injective h.eq))
  let C (s : Fin 2) := walkInterior (P s)
  have hC (s : Fin 2) : C s ⊆ (S.carrier.verts ∪ range hubs)ᶜ :=
    fun x ⟨hx, h₁, h₂⟩ => hout s x hx h₁ h₂
  obtain ⟨omitted, hcount, havoids⟩ := exists_omitted_vanes M hn C hC
    (fun s => walk_interior_connected (P s) (hp s) (hnil s))
  let kept : Set (Fin 52) := (↑omitted : Set (Fin 52))ᶜ
  have hkept : keptᶜ.ncard ≤ 3 := by
    rw [show keptᶜ = (↑omitted : Set (Fin 52)) from compl_compl _, ncard_coe_finset]
    omega
  let B (i : kept) : VaneBag M i.val := Classical.choice (exists_vaneBag M i.val)
  exact hasK7Minor_of_cell_bags (modelOfVaneBags M kept B) hkept c P hp hpair
    (fun s => modelOfVaneBags_rail_root M kept B (s, c))
    (fun s => modelOfVaneBags_rail_root M kept B (1 - s, c + 1))
    (fun s w => modelOfVaneBags_disjoint_exterior M kept B (hC s)
      (fun i => havoids i.val i.property s) w)

/-- A cut-based cell cross can use any retained set of vanes whose
branch sets avoid the two path interiors. -/
theorem RetainedVanes.hasK7Minor_of_cell_paths_with_cuts {S : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} {kept : Set (Fin 52)} (B : RetainedVanes S hubs kept)
    (hkept : keptᶜ.ncard ≤ 3) (c : Fin 104) {x y : Fin 2 → V}
    (P : ∀ s, G.Walk (x s) (y s)) (hp : ∀ s, (P s).IsPath)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support})
    (hout : ∀ s, walkInterior (P s) ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (havoid : ∀ s i, Disjoint (walkInterior (P s)) (B.verts i))
    (C : SegmentCuts S kept)
    (hC : ∀ s, x s ∈ cutRailBag C (s, c) ∧ y s ∈ cutRailBag C (1 - s, c + 1)) :
    HasK7Minor G := by
  apply hasK7Minor_of_cell_bags (B.toMinorModel C) hkept c P hp hpair
  · intro s
    rw [RetainedVanes.toMinorModel_bag]
    exact (hC s).1
  · intro s
    rw [RetainedVanes.toMinorModel_bag]
    exact (hC s).2
  · intro s w
    rw [RetainedVanes.toMinorModel_bag]
    exact B.bag_disjoint_exterior C (hout s) (havoid s) w

/-- A cross whose feet can be assigned by segment cuts to opposite corners
gives a seven-clique minor. One marked rung may be discarded for the cuts,
in addition to the vanes reserved by the two path interiors. -/
theorem hasK7Minor_of_cell_paths_with_cuts {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (hn : ¬ United M) (c : Fin 104) {x y : Fin 2 → V}
    (P : ∀ s, G.Walk (x s) (y s)) (hp : ∀ s, (P s).IsPath) (hnil : ∀ s, ¬ (P s).Nil)
    (hout : ∀ s z, z ∈ (P s).support → z ≠ x s → z ≠ y s →
      z ∉ S.carrier.verts ∪ range hubs)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support})
    (excluded : Finset (Fin 52)) (hexcluded : excluded.card ≤ 1)
    (hcuts : ∀ kept : Set (Fin 52), Disjoint kept (↑excluded : Set (Fin 52)) →
      ∃ C : SegmentCuts S kept, ∀ s,
        x s ∈ cutRailBag C (s, c) ∧ y s ∈ cutRailBag C (1 - s, c + 1)) : HasK7Minor G := by
  classical
  let D (s : Fin 2) := walkInterior (P s)
  have hD (s : Fin 2) : D s ⊆ (S.carrier.verts ∪ range hubs)ᶜ :=
    fun z ⟨hz, hu, hv⟩ => hout s z hz hu hv
  obtain ⟨omitted, hcount, hav⟩ := exists_omitted_vanes M hn D hD
    (fun s => walk_interior_connected (P s) (hp s) (hnil s))
  let kept : Set (Fin 52) := (↑(omitted ∪ excluded) : Set (Fin 52))ᶜ
  have hkept : keptᶜ.ncard ≤ 3 := by
    rw [show keptᶜ = (↑(omitted ∪ excluded) : Set (Fin 52)) from compl_compl _, ncard_coe_finset]
    have := Finset.card_union_le omitted excluded
    omega
  obtain ⟨C, hC⟩ := hcuts kept (Set.disjoint_left.mpr fun _ hi he =>
    hi (Finset.mem_union_right omitted he))
  let B (i : kept) : VaneBag M i.val := Classical.choice (exists_vaneBag M i.val)
  exact (RetainedVanes.ofCast M B).hasK7Minor_of_cell_paths_with_cuts hkept c P hp hpair hD
    (fun s i => (hav i.val (fun hi => i.property (Finset.mem_union_left excluded hi)) s).mono_right
      (B i).located) C hC

private theorem exists_cellCuts_with_ordered_feet {S : LadderSubdivision G} {kept : Set (Fin 52)}
    (c : Fin 104) {x y : Fin 2 → V}
    (e : Fin 2 × Bool → LadderEdge) (pos : Fin 2 × Bool → ℕ) (finish : Fin 2 × Bool → Bool)
    (he : ∀ f, unmarked kept (e f))
    (hpos₀ : ∀ f, finish f = true → 0 < pos f)
    (hpos : ∀ f, finish f = false → pos f < (S.path (e f)).length)
    (horder : ∀ f g, e f = e g → finish f = false → finish g = true → pos f < pos g)
    (hstart : ∀ s, (S.path (e (s, false))).getVert (pos (s, false)) = x s ∧
      segmentEnd (e (s, false)) (finish (s, false)) = (s, c))
    (hend : ∀ s, (S.path (e (s, true))).getVert (pos (s, true)) = y s ∧
      segmentEnd (e (s, true)) (finish (s, true)) = (1 - s, c + 1)) :
    ∃ C : SegmentCuts S kept, ∀ s,
      x s ∈ cutRailBag C (s, c) ∧ y s ∈ cutRailBag C (1 - s, c + 1) := by
  let edge (f : Fin 2 × Bool) : {a // unmarked kept a} := ⟨e f, he f⟩
  obtain ⟨C, hc⟩ := exists_segmentCuts_with_feet edge pos finish hpos₀ hpos
    (fun f g h => horder f g (congrArg Subtype.val h))
  refine ⟨C, fun s => ⟨?_, ?_⟩⟩
  · have h := segmentHalf_subset_cutRailBag C (edge (s, false)) _ (hc (s, false))
    change (S.path (e (s, false))).getVert (pos (s, false)) ∈
      cutRailBag C (segmentEnd (e (s, false)) (finish (s, false))) at h
    rwa [(hstart s).1, (hstart s).2] at h
  · have h := segmentHalf_subset_cutRailBag C (edge (s, true)) _ (hc (s, true))
    change (S.path (e (s, true))).getVert (pos (s, true)) ∈
      cutRailBag C (segmentEnd (e (s, true)) (finish (s, true))) at h
    rwa [(hend s).1, (hend s).2] at h

/-- A cross with assigned feet on unmarked segments uses the retained
vane bags as they stand, with both path interiors reserved. -/
theorem RetainedVanes.hasK7Minor_of_ordered_cell_feet {S : LadderSubdivision G}
    {hubs : Fin 2 ↪ V} {kept : Set (Fin 52)} (B : RetainedVanes S hubs kept)
    (hkept : keptᶜ.ncard ≤ 3) (c : Fin 104) {x y : Fin 2 → V}
    (P : ∀ s, G.Walk (x s) (y s)) (hp : ∀ s, (P s).IsPath)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support})
    (hout : ∀ s, walkInterior (P s) ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (havoid : ∀ s i, Disjoint (walkInterior (P s)) (B.verts i))
    (e : Fin 2 × Bool → LadderEdge) (pos : Fin 2 × Bool → ℕ) (finish : Fin 2 × Bool → Bool)
    (he : ∀ f, unmarked kept (e f))
    (hpos₀ : ∀ f, finish f = true → 0 < pos f)
    (hpos : ∀ f, finish f = false → pos f < (S.path (e f)).length)
    (horder : ∀ f g, e f = e g → finish f = false → finish g = true → pos f < pos g)
    (hstart : ∀ s, (S.path (e (s, false))).getVert (pos (s, false)) = x s ∧
      segmentEnd (e (s, false)) (finish (s, false)) = (s, c))
    (hend : ∀ s, (S.path (e (s, true))).getVert (pos (s, true)) = y s ∧
      segmentEnd (e (s, true)) (finish (s, true)) = (1 - s, c + 1)) : HasK7Minor G := by
  obtain ⟨C, hC⟩ := exists_cellCuts_with_ordered_feet c e pos finish he hpos₀ hpos horder hstart hend
  exact B.hasK7Minor_of_cell_paths_with_cuts hkept c P hp hpair hout havoid C hC

/-- A cut-based cell cross can reserve its two paths after a prior
omission, provided the prior omission also frees any marked foot
segment that must be cut. -/
theorem RetainedVanes.hasK7Minor_of_ordered_cell_feet_with_reservations
    {S : LadderSubdivision G} {hubs : Fin 2 ↪ V} {kept : Set (Fin 52)}
    (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1) (c : Fin 104) {x y : Fin 2 → V}
    (P : ∀ s, G.Walk (x s) (y s)) (hp : ∀ s, (P s).IsPath) (hnil : ∀ s, ¬ (P s).Nil)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support})
    (hout : ∀ s, walkInterior (P s) ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (e : Fin 2 × Bool → LadderEdge) (pos : Fin 2 × Bool → ℕ) (finish : Fin 2 × Bool → Bool)
    (he : ∀ f, unmarked kept (e f))
    (hpos₀ : ∀ f, finish f = true → 0 < pos f)
    (hpos : ∀ f, finish f = false → pos f < (S.path (e f)).length)
    (horder : ∀ f g, e f = e g → finish f = false → finish g = true → pos f < pos g)
    (hstart : ∀ s, (S.path (e (s, false))).getVert (pos (s, false)) = x s ∧
      segmentEnd (e (s, false)) (finish (s, false)) = (s, c))
    (hend : ∀ s, (S.path (e (s, true))).getVert (pos (s, true)) = y s ∧
      segmentEnd (e (s, true)) (finish (s, true)) = (1 - s, c + 1)) : HasK7Minor G := by
  classical
  by_contra hfree
  obtain ⟨_, hsub, hcount, B', havoid⟩ := exists_retained_vanes_for_cross B hkept hfree
    (fun s => walkInterior (P s)) hout (fun s => walk_interior_connected (P s) (hp s) (hnil s))
  exact hfree (B'.hasK7Minor_of_ordered_cell_feet hcount c P hp hpair hout havoid e pos finish
    (fun f i => he f ⟨i.val, hsub i.property⟩) hpos₀ hpos horder hstart hend)

/-- A cross with a consistent assignment of four feet on subdivision
segments to the four corners of a cell gives a seven-clique minor.
The second index is false at a path start and true at its end. -/
theorem hasK7Minor_of_ordered_cell_feet {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (hn : ¬ United M) (c : Fin 104) {x y : Fin 2 → V}
    (P : ∀ s, G.Walk (x s) (y s)) (hp : ∀ s, (P s).IsPath) (hnil : ∀ s, ¬ (P s).Nil)
    (hout : ∀ s z, z ∈ (P s).support → z ≠ x s → z ≠ y s →
      z ∉ S.carrier.verts ∪ range hubs)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support})
    (excluded : Finset (Fin 52)) (hexcluded : excluded.card ≤ 1)
    (e : Fin 2 × Bool → LadderEdge) (pos : Fin 2 × Bool → ℕ) (finish : Fin 2 × Bool → Bool)
    (he : ∀ f i, e f = markedRung i → i ∈ excluded)
    (hpos₀ : ∀ f, finish f = true → 0 < pos f)
    (hpos : ∀ f, finish f = false → pos f < (S.path (e f)).length)
    (horder : ∀ f g, e f = e g → finish f = false → finish g = true → pos f < pos g)
    (hstart : ∀ s, (S.path (e (s, false))).getVert (pos (s, false)) = x s ∧
      segmentEnd (e (s, false)) (finish (s, false)) = (s, c))
    (hend : ∀ s, (S.path (e (s, true))).getVert (pos (s, true)) = y s ∧
      segmentEnd (e (s, true)) (finish (s, true)) = (1 - s, c + 1)) : HasK7Minor G := by
  apply hasK7Minor_of_cell_paths_with_cuts M hn c P hp hnil hout hpair excluded hexcluded
  intro kept hd
  exact exists_cellCuts_with_ordered_feet c e pos finish
    (fun f i hi => Set.disjoint_left.mp hd i.property (he f i.val hi))
    hpos₀ hpos horder hstart hend

end Paper2.ExtNT2016
