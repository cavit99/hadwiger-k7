module

public import Paper2.ExtNT2016.JumpLift
public import Paper2.ExtNT2016.RemoteRailJump
import Paper2.ExtNT2016.ChordTwist

/-! The jump case of the pinwheel theorem on the graph with the two
hubs deleted. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

private theorem JumpColumnsFar.two_le {i j : Fin 104} (h : JumpColumnsFar i j) :
    2 ≤ (j - i).val := by
  by_contra! hb
  have hc : (j - i).val = 0 ∨ (j - i).val = 1 := by omega
  rcases hc with hc | hc
  · exact h.1 (sub_eq_zero.mp (Fin.ext hc : j - i = 0)).symm
  · have he : j - i = 1 := Fin.ext hc
    exact h.2.1 (by rw [add_comm, ← he, sub_add_cancel])

private theorem rails_orientation {r s : Fin 2} (h : r ≠ s) :
    (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) := by
  fin_cases r <;> fin_cases s <;> first | exact (h rfl).elim | decide

theorem hasK7Minor_of_railJump_extension {u v : V} (A : RailJumpFeet S u v)
    {kept : Set (Fin 52)} (hkept : keptᶜ.ncard ≤ 3) :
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
  rw [h₁, h₂] at hrails hfar hadj
  change r ≠ s at hrails
  change JumpColumnsFar i j at hfar
  have hJ : pinwheel kept ≤ J := le_sup_left
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := rails_orientation hrails
  · exact hasK7Minor_of_remote_rail_jump hJ hfar.two_le hfar.symm.two_le hkept hadj
  · exact hasK7Minor_of_remote_rail_jump hJ hfar.symm.two_le hfar.two_le hkept hadj.symm

theorem hasK7Minor_of_offLadder_jump {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs)
    (hn : ¬ United M) {u v : V} (P : OffLadderPath S u v) (hncf : ¬ Cofacial S u v)
    (hZ : ∀ x ∈ P.walk.support, x ∉ range hubs) : HasK7Minor G := by
  obtain ⟨A⟩ := exists_railJumpFeet S P.start_mem P.end_mem hncf
  obtain ⟨_, hkept, hminor⟩ := exists_pinwheelMinor_with_jump M hn P A hncf hZ
  exact (hasK7Minor_of_railJump_extension A hkept).trans hminor

private theorem boundary_restrict {Z : Set V} (h : S.carrier.verts ⊆ Zᶜ) (F : LadderFace)
    (x : ↥Zᶜ) : x ∈ F.boundary (restrictLadder S h) ↔ x.val ∈ F.boundary S := by
  constructor
  · rintro ⟨e, he, hx⟩
    exact ⟨e, he, (restrictLadder_mem_support S h e x).mp hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨e, he, (restrictLadder_mem_support S h e x).mpr hx⟩

theorem hasK7Minor_of_jump_off_hubs {hubs : Fin 2 ↪ V} (M : FeasibleMould S hubs)
    (hj : LadderJump (ladderOffHubs S hubs M)) : HasK7Minor G := by
  classical
  by_cases hn : United M
  · exact hasK7Minor_of_united M hn
  let h : S.carrier.verts ⊆ (range hubs)ᶜ := fun _ hx hy => Set.disjoint_left.mp M.outside hy hx
  rw [ladderOffHubs_eq_restrict S hubs M h] at hj
  obtain ⟨u, v, hncf, ⟨P⟩⟩ := exists_path_of_jump (restrictLadder S h) hj
  obtain ⟨Q, _, hQ⟩ := lift_offLadderPath h P
  refine hasK7Minor_of_offLadder_jump M hn Q ?_ hQ
  rintro ⟨F, hu, hv⟩
  exact hncf ⟨F, (boundary_restrict h F u).mpr hu, (boundary_restrict h F v).mpr hv⟩

end Paper2.ExtNT2016
