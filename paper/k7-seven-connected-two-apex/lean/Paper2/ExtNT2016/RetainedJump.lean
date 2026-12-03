module

public import Paper2.ExtNT2016.RetainedVaneAvoidance
public import Paper2.ExtNT2016.JumpMinor

/-! Lift a ladder jump after the incident mark of a local rerouting
has been omitted. Only the other foot may require its own rung to be cut. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
  {kept : Set (Fin 52)}

/-- With one previous omission, a jump whose first foot needs no
retained marked rung cut still gives a seven-clique minor. -/
theorem hasK7Minor_of_retained_jump (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1)
    {u v : V} (P : OffLadderPath S u v) (A : RailJumpFeet S u v) (hncf : ¬ Cofacial S u v)
    (hZ : ∀ x ∈ P.walk.support, x ∉ range hubs)
    (hfirst : ∀ i : kept, A.first.support ≠ some (markedRung i.val)) : HasK7Minor G := by
  classical
  by_contra hfree
  let I := walkInterior P.walk
  have hI : I ⊆ (S.carrier.verts ∪ range hubs)ᶜ :=
    fun x ⟨hx, hxu, hxv⟩ h => h.elim (P.internal_off x hx hxu hxv) (hZ x hx)
  obtain ⟨avoid, havoid, hdisj⟩ := exists_omitted_retained_vanes B hkept hfree (fun _ : Fin 1 => I)
    (fun _ => hI) (fun _ => walk_interior_connected P.walk P.isPath P.nontrivial)
  let bad := Subtype.val '' (↑avoid : Set kept)
  let foot := {i | A.second.support = some (markedRung i)}
  let remaining := kept \ (bad ∪ foot)
  have hbad : bad.ncard ≤ 1 := by
    rw [ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
    exact havoid
  have hfoot : foot.ncard ≤ 1 := by
    rw [Set.ncard_le_one]
    intro i hi j hj
    exact markedRung_injective (Option.some.inj (hi.symm.trans hj))
  have hremaining : remainingᶜ.ncard ≤ 3 := by
    have hsub : remainingᶜ ⊆ keptᶜ ∪ (bad ∪ foot) := by
      intro i hi
      by_cases he : i ∈ kept
      · exact Or.inr (by
          by_contra hn
          exact hi ⟨he, hn⟩)
      · exact Or.inl he
    have hcard := (ncard_le_ncard hsub).trans (ncard_union_le ..)
    have hcard' := ncard_union_le bad foot
    omega
  have hs : remaining ⊆ kept := sdiff_subset
  obtain ⟨C, hu, hv⟩ := exists_jumpCuts (kept := remaining) A hncf
    (fun e he i hi => hfirst ⟨i.val, hs i.property⟩ (he.trans (congrArg some hi)))
    (fun e he i hi => i.property.2 (Or.inr (he.trans (congrArg some hi))))
  let B' := B.restrict hs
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
  have hI' (i : remaining) : Disjoint I (B'.verts i) :=
    hdisj ⟨i.val, hs i.property⟩ (fun h => i.property.2 (Or.inl ⟨_, h, rfl⟩)) 0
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
  exact hfree ((hasK7Minor_of_railJump_extension A hremaining).trans ⟨N'⟩)

end Paper2.ExtNT2016
