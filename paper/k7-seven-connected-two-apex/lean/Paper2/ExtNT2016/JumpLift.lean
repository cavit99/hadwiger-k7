module

public import Paper2.ExtNT2016.CrossLift
public import Paper2.ExtNT2016.DeletedLadder
public import Paper2.ExtNT2016.JumpFeet

/-! Reserve the path interior and cut the two supporting segments before
contracting a ladder jump to an edge of the pinwheel model. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {u v : V}

private structure FootCut (A : JumpFootChoice S u) (kept : Set (Fin 52)) where
  choice : ∀ e : {e // unmarked kept e}, Option (Fin (S.path e.val).length)
  supported : ∀ e k, choice e = some k → A.support = some e.val
  owns : ∀ C : SegmentCuts S kept, (∀ e k, choice e = some k → C e = k) →
    u ∈ cutRailBag C A.label

private theorem exists_footCut (A : JumpFootChoice S u) (kept : Set (Fin 52))
    (hfree : ∀ e, A.support = some e → unmarked kept e) : Nonempty (FootCut A kept) := by
  classical
  cases A with
  | branch _ hu =>
    refine ⟨⟨fun _ => none, ?_, fun _ _ => Or.inl hu⟩⟩
    intro _ _ he
    cases he
  | segment e b hu =>
    let A : JumpFootChoice S u := .segment e b hu
    obtain ⟨j, hj₀, hjl, hv⟩ := A.exists_segment_position rfl
    let f : {e // unmarked kept e} := ⟨e, hfree e rfl⟩
    let k : Fin (S.path f.val).length := ⟨if b then j - 1 else j, by
      change (if b then j - 1 else j) < (S.path e).length
      split <;> omega⟩
    let choice : ∀ g : {e // unmarked kept e}, Option (Fin (S.path g.val).length) :=
      Function.update (fun _ => none) f (some k)
    have hk : choice f = some k := Function.update_self ..
    refine ⟨⟨choice, ?_, ?_⟩⟩
    · intro g l he
      by_cases hf : g = f
      · subst g
        rfl
      · have hg : choice g = none := Function.update_of_ne hf ..
        rw [hg] at he
        cases he
    · intro C hC
      apply segmentHalf_subset_cutRailBag C f b
      rw [hC f k hk, ← hv]
      cases b with
      | false => exact segmentHalf_take_mem e k (Nat.le_refl j)
      | true =>
        apply segmentHalf_drop_mem e k
        change j - 1 < j
        omega

private theorem exists_jumpCuts {kept : Set (Fin 52)} (A : RailJumpFeet S u v)
    (hn : ¬ Cofacial S u v)
    (hu : ∀ e, A.first.support = some e → unmarked kept e)
    (hv : ∀ e, A.second.support = some e → unmarked kept e) :
    ∃ C : SegmentCuts S kept, u ∈ cutRailBag C A.first.label ∧ v ∈ cutRailBag C A.second.label := by
  obtain ⟨F⟩ := exists_footCut A.first kept hu
  obtain ⟨H⟩ := exists_footCut A.second kept hv
  let d (e : {e // unmarked kept e}) : Fin (S.path e.val).length :=
    ⟨0, Nat.pos_of_ne_zero (fun h => segment_not_nil S e.val (Walk.length_eq_zero_iff.mp h))⟩
  let C : SegmentCuts S kept := fun e => (F.choice e).getD ((H.choice e).getD (d e))
  refine ⟨C, F.owns C ?_, H.owns C ?_⟩
  · intro e k hk
    change (F.choice e).getD _ = k
    rw [hk]
    rfl
  · intro e k hk
    change (F.choice e).getD ((H.choice e).getD (d e)) = k
    rw [hk]
    cases hf : F.choice e with
    | none => rfl
    | some l => exact (A.distinct_supports hn (F.supported e l hf) (H.supported e k hk)).elim

private noncomputable def footVanes (e : Option LadderEdge) : Finset (Fin 52) :=
  open Classical in Finset.univ.filter (fun i => e = some (markedRung i))

private theorem mem_footVanes {e : Option LadderEdge} {i : Fin 52} :
    i ∈ footVanes e ↔ e = some (markedRung i) := by
  simp [footVanes]

private theorem footVanes_card (e : Option LadderEdge) : (footVanes e).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  exact markedRung_injective (Option.some.inj ((mem_footVanes.mp hi).symm.trans (mem_footVanes.mp hj)))

/-- A noncofacial path outside the ladder and the hubs supplies its edge
in a pinwheel minor after discarding at most three vanes. -/
theorem exists_pinwheelMinor_with_jump {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs)
    (hn : ¬ United M) (P : OffLadderPath S u v) (A : RailJumpFeet S u v)
    (hncf : ¬ Cofacial S u v) (hZ : ∀ x ∈ P.walk.support, x ∉ range hubs) :
    ∃ kept : Set (Fin 52), keptᶜ.ncard ≤ 3 ∧
      IsMinor (pinwheel kept ⊔ fromEdgeSet {s(.inl A.first.label, .inl A.second.label)}) G := by
  classical
  let I := walkInterior P.walk
  have hI : I ⊆ (S.carrier.verts ∪ range hubs)ᶜ :=
    fun x ⟨hx, hxu, hxv⟩ h => h.elim (P.internal_off x hx hxu hxv) (hZ x hx)
  obtain ⟨omitted, hom, hav⟩ := exists_omitted_vanes M hn (fun _ : Fin 1 => I)
    (fun _ => hI) (fun _ => walk_interior_connected P.walk P.isPath P.nontrivial)
  let left := footVanes A.first.support
  let right := footVanes A.second.support
  let gone := omitted ∪ (left ∪ right)
  let kept : Set (Fin 52) := (↑gone : Set (Fin 52))ᶜ
  have hkept : keptᶜ.ncard ≤ 3 := by
    rw [show keptᶜ = (↑gone : Set (Fin 52)) from compl_compl _, ncard_coe_finset]
    have h₁ := Finset.card_union_le omitted (left ∪ right)
    have h₂ := Finset.card_union_le left right
    have hl : left.card ≤ 1 := footVanes_card _
    have hr : right.card ≤ 1 := footVanes_card _
    change (omitted ∪ (left ∪ right)).card ≤ 3
    omega
  obtain ⟨C, hu, hv⟩ := exists_jumpCuts (kept := kept) A hncf
    (fun e h i hi => i.property (Finset.mem_union_right omitted
      (Finset.mem_union_left right (mem_footVanes.mpr (h.trans (congrArg some hi))))))
    (fun e h i hi => i.property (Finset.mem_union_right omitted
      (Finset.mem_union_right left (mem_footVanes.mpr (h.trans (congrArg some hi))))))
  let B (i : kept) : VaneBag M i.val := Classical.choice (exists_vaneBag M i.val)
  let N := modelOfSegmentCuts M C B
  let a : PinwheelVertex kept := .inl A.first.label
  let b : PinwheelVertex kept := .inl A.second.label
  have hNu : u ∈ N.bag a := by
    change u ∈ (modelOfSegmentCuts M C B).bag a
    rw [modelOfSegmentCuts_bag]
    exact hu
  have hNv : v ∈ N.bag b := by
    change v ∈ (modelOfSegmentCuts M C B).bag b
    rw [modelOfSegmentCuts_bag]
    exact hv
  let D : Set V := {x | x ∈ P.walk.dropLast.support}
  have hD : D = {u} ∪ I := walkPrefix_eq P.walk P.isPath P.nontrivial
  have hdisj (w : PinwheelVertex kept) (hw : w ≠ a) : Disjoint D (N.bag w) := by
    rw [hD]
    refine disjoint_union_left.mpr ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro x hx hx'
      exact Set.disjoint_left.mp (N.disjoint hw.symm) hNu ((Set.mem_singleton_iff.mp hx) ▸ hx')
    · change Disjoint I ((modelOfSegmentCuts M C B).bag w)
      rw [modelOfSegmentCuts_bag]
      exact cutBag_disjoint_exterior M C B hI
        (fun i => hav i.val (fun hi => i.property (Finset.mem_union_left (left ∪ right) hi)) 0) w
  obtain ⟨N', _, _⟩ := exists_minorModel_with_edge N a b P.walk.dropLast.connected_induce_support
    ⟨u, hNu, P.walk.dropLast.start_mem_support⟩ (fun w hw => hdisj w hw)
    ⟨P.walk.penultimate, P.walk.dropLast.end_mem_support, v, hNv, P.walk.adj_penultimate P.nontrivial⟩
  exact ⟨kept, hkept, ⟨N'⟩⟩

theorem lift_offLadderPath {Z : Set V} (h : S.carrier.verts ⊆ Zᶜ)
    {u v : ↥Zᶜ} (P : OffLadderPath (restrictLadder S h) u v) :
    ∃ Q : OffLadderPath S u.val v.val,
      Q.walk.support = P.walk.support.map Subtype.val ∧ (∀ x ∈ Q.walk.support, x ∉ Z) := by
  let f : delete G Z →g G := (Embedding.induce Zᶜ).toHom
  let q : G.Walk u.val v.val := P.walk.map f
  have hs : q.support = P.walk.support.map Subtype.val := Walk.support_map _ _
  refine ⟨⟨q, P.isPath.map Subtype.val_injective, (restrictLadder_mem_carrier S h u).mp P.start_mem,
    (restrictLadder_mem_carrier S h v).mp P.end_mem, ?_, ?_, ?_⟩, hs, ?_⟩
  · exact fun hq => P.nontrivial ((Walk.nil_map_iff f).mp hq)
  · intro x hx hxu hxv hc
    rw [hs, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact P.internal_off y hy (fun he => hxu (congrArg Subtype.val he))
      (fun he => hxv (congrArg Subtype.val he)) ((restrictLadder_mem_carrier S h y).mpr hc)
  · intro hl hc
    change q.length = 1 at hl
    rw [show q.length = P.walk.length from Walk.length_map _ _] at hl
    exact P.chord_if_short hl ((restrictLadder_adj_carrier S h u v).mpr hc)
  · intro x hx
    change x ∈ q.support at hx
    rw [hs, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property

end Paper2.ExtNT2016
