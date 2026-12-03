module

public import Paper2.ExtNT2016.TunnelJumpBudget
public import Paper2.ExtNT2016.RetainedJump

/-! Lifting jumps after two retained vane omissions. The marks of
the two feet can be discarded separately from the other omissions. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
  {kept : Set (Fin 52)}

theorem hasK7Minor_of_vaneChord_at_most_three_omitted (i j : kept) (hne : i ≠ j)
    (hkept : keptᶜ.ncard ≤ 3) : HasK7Minor (pinwheelWithVaneChord kept i j) := by
  obtain ⟨J, hJ, he, hi, hj, hm⟩ := pinwheelMinor_with_vaneChord_as_jump i j hne
  refine (hasK7Minor_of_remote_rail_jump_excluding_foot_omissions hJ hi hj ?_ he).trans hm
  refine (ncard_le_ncard (t := keptᶜ) ?_).trans hkept
  rintro q ⟨hq, hqi, hqj⟩ hk
  apply hq
  refine ⟨hk, ?_⟩
  intro h
  rcases h with h | h
  · exact hqi (congrArg markedColumn h)
  · exact hqj (congrArg markedColumn h)

private theorem two_distinct_vanes_hit (B : RetainedVanes S hubs kept)
    (hkept : keptᶜ.ncard ≤ 3) (hfree : ¬ HasK7Minor G) {D : Set V}
    (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ) (hconn : (G.induce D).Connected)
    {i j : kept} (hi : (D ∩ B.verts i).Nonempty) (hj : (D ∩ B.verts j).Nonempty) : i = j := by
  by_contra hne
  obtain ⟨u, huD, hu⟩ := hi
  obtain ⟨v, hvD, hv⟩ := hj
  obtain ⟨p⟩ := hconn.preconnected ⟨u, huD⟩ ⟨v, hvD⟩
  let f : G.induce D →g G := (Embedding.induce _).toHom
  have hP : ∃ p : G.Walk u v, {x | x ∈ p.support} ⊆ (S.carrier.verts ∪ range hubs)ᶜ := by
    refine ⟨p.map f, fun x hx => ?_⟩
    change x ∈ (p.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact hD y.property
  obtain ⟨i', j', hij', hJ⟩ := exterior_connector_gives_vaneChord B ⟨i, j, hne, u, hu, v, hv, hP⟩
  exact hfree ((hasK7Minor_of_vaneChord_at_most_three_omitted i' j' hij' hkept).trans hJ)

private theorem JumpFootChoice.marked_support_column {x : V} (A : JumpFootChoice S x) {i : Fin 52}
    (h : A.support = some (markedRung i)) : A.label.2 = markedColumn i := by
  cases A with
  | branch _ _ => cases h
  | segment e b hx =>
    have he : e = markedRung i := Option.some.inj h
    subst e
    cases b <;> rfl

private theorem columns_far_stride {i j : Fin 104} (h : JumpColumnsFar i j) :
    2 ≤ (j - i).val := by
  by_contra! hb
  have hc : (j - i).val = 0 ∨ (j - i).val = 1 := by omega
  rcases hc with hc | hc
  · exact h.1 (sub_eq_zero.mp (Fin.ext hc : j - i = 0)).symm
  · have he : j - i = 1 := Fin.ext hc
    exact h.2.1 (by rw [add_comm, ← he, sub_add_cancel])

private theorem rail_jump_extension_budget {u v : V} (A : RailJumpFeet S u v)
    (hkept : (jumpOtherOmissions kept A.first.label.2 A.second.label.2).ncard ≤ 3) :
    HasK7Minor (pinwheel kept ⊔ fromEdgeSet {s(.inl A.first.label, .inl A.second.label)}) := by
  let J := pinwheel kept ⊔ fromEdgeSet {s(.inl A.first.label, .inl A.second.label)}
  change HasK7Minor J
  have hne : (Sum.inl A.first.label : PinwheelVertex kept) ≠ .inl A.second.label :=
    fun h => A.opposite (congrArg Prod.fst (Sum.inl.inj h))
  have hadj : J.Adj (.inl A.first.label) (.inl A.second.label) := Or.inr ⟨rfl, hne⟩
  rcases h₁ : A.first.label with ⟨r, i⟩
  rcases h₂ : A.second.label with ⟨s, j⟩
  have hrails := A.opposite
  have hfar := A.separate
  rw [h₁, h₂] at hrails hfar hadj hkept
  change r ≠ s at hrails
  change JumpColumnsFar i j at hfar
  have hJ : pinwheel kept ≤ J := le_sup_left
  have hswap : jumpOtherOmissions kept j i = jumpOtherOmissions kept i j := by
    ext q
    change (q ∉ kept ∧ markedColumn q ≠ j ∧ markedColumn q ≠ i) ↔
      (q ∉ kept ∧ markedColumn q ≠ i ∧ markedColumn q ≠ j)
    exact and_congr_right (fun _ => and_comm)
  fin_cases r <;> fin_cases s
  · exact (hrails rfl).elim
  · exact hasK7Minor_of_remote_rail_jump_excluding_foot_omissions (J := J) hJ (columns_far_stride hfar)
      (columns_far_stride hfar.symm) hkept hadj
  · exact hasK7Minor_of_remote_rail_jump_excluding_foot_omissions (J := J) hJ (columns_far_stride hfar.symm)
      (columns_far_stride hfar) (hswap.symm ▸ hkept) hadj.symm
  · exact (hrails rfl).elim

/-- A jump in the hub-deleted graph gives a seven-clique minor with
two prior vane omissions, even if both feet need marked-rung cuts. -/
theorem hasK7Minor_of_retained_jump_with_two_omissions (B : RetainedVanes S hubs kept)
    (hkept : keptᶜ.ncard ≤ 2) {u v : V} (P : OffLadderPath S u v)
    (A : RailJumpFeet S u v) (hncf : ¬ Cofacial S u v)
    (hZ : ∀ x ∈ P.walk.support, x ∉ range hubs) : HasK7Minor G := by
  classical
  by_contra hfree
  let I := walkInterior P.walk
  have hI : I ⊆ (S.carrier.verts ∪ range hubs)ᶜ :=
    fun x ⟨hx, hxu, hxv⟩ h => h.elim (P.internal_off x hx hxu hxv) (hZ x hx)
  let bad : Set (Fin 52) := {i | ∃ q : kept, q.val = i ∧ (I ∩ B.verts q).Nonempty}
  have hbad : bad.ncard ≤ 1 := by
    rw [Set.ncard_le_one]
    rintro i ⟨q, rfl, hq⟩ j ⟨r, rfl, hr⟩
    have h := two_distinct_vanes_hit B (hkept.trans (by decide : 2 ≤ 3)) hfree hI
      (walk_interior_connected P.walk P.isPath P.nontrivial (hq.mono inter_subset_left)) hq hr
    exact congrArg Subtype.val h
  let foot : Set (Fin 52) :=
    {i | A.first.support = some (markedRung i) ∨ A.second.support = some (markedRung i)}
  let remaining := kept \ (bad ∪ foot)
  have hrem : (jumpOtherOmissions remaining A.first.label.2 A.second.label.2).ncard ≤ 3 := by
    have hsub : jumpOtherOmissions remaining A.first.label.2 A.second.label.2 ⊆ keptᶜ ∪ bad := by
      rintro i ⟨hi, h₀, h₁⟩
      by_cases hk : i ∈ kept
      · have h : i ∈ bad ∪ foot := by_contra fun h => hi ⟨hk, h⟩
        rcases h with h | h
        · exact Or.inr h
        · rcases h with h | h
          · exact (h₀ (A.first.marked_support_column h).symm).elim
          · exact (h₁ (A.second.marked_support_column h).symm).elim
      · exact Or.inl hk
    have hi := (ncard_le_ncard hsub).trans (ncard_union_le keptᶜ bad)
    omega
  have hsub : remaining ⊆ kept := sdiff_subset
  obtain ⟨C, hu, hv⟩ := exists_jumpCuts (kept := remaining) A hncf
    (fun e he i hi => i.property.2 (Or.inr (Or.inl (he.trans (congrArg some hi)))))
    (fun e he i hi => i.property.2 (Or.inr (Or.inr (he.trans (congrArg some hi)))))
  let B' := B.restrict hsub
  let N := B'.toMinorModel C
  let a : PinwheelVertex remaining := .inl A.first.label
  let b : PinwheelVertex remaining := .inl A.second.label
  have ha : u ∈ N.bag a := by
    change u ∈ (B'.toMinorModel C).bag a
    rw [RetainedVanes.toMinorModel_bag]
    exact hu
  have hb : v ∈ N.bag b := by
    change v ∈ (B'.toMinorModel C).bag b
    rw [RetainedVanes.toMinorModel_bag]
    exact hv
  have hI' (i : remaining) : Disjoint I (B'.verts i) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact i.property.2 (Or.inl ⟨⟨i.val, hsub i.property⟩, rfl, x, hx, hx'⟩)
  let D := {x | x ∈ P.walk.dropLast.support}
  have hD : D = {u} ∪ I := walkPrefix_eq P.walk P.isPath P.nontrivial
  have hprefix (w : PinwheelVertex remaining) (hw : w ≠ a) : Disjoint D (N.bag w) := by
    rw [hD]
    refine disjoint_union_left.mpr ⟨Set.disjoint_left.mpr ?_, ?_⟩
    · intro x hx hx'
      exact Set.disjoint_left.mp (N.disjoint hw.symm) ha ((Set.mem_singleton_iff.mp hx) ▸ hx')
    · change Disjoint I ((B'.toMinorModel C).bag w)
      rw [RetainedVanes.toMinorModel_bag]
      exact B'.bag_disjoint_exterior C hI hI' w
  obtain ⟨N', _, _⟩ := exists_minorModel_with_edge N a b P.walk.dropLast.connected_induce_support
    ⟨u, ha, P.walk.dropLast.start_mem_support⟩ (fun w hw => hprefix w hw)
    ⟨P.walk.penultimate, P.walk.dropLast.end_mem_support, v, hb, P.walk.adj_penultimate P.nontrivial⟩
  exact hfree ((rail_jump_extension_budget A hrem).trans ⟨N'⟩)

end Paper2.ExtNT2016
