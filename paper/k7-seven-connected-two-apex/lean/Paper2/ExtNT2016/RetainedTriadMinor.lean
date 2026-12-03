module

public import Paper2.ExtNT2016.StarLocalEscape
public import Paper2.ExtNT2016.TunnelLocalProtection
public import Paper2.ExtNT2016.TunnelRetainedJump

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- The local triad case also closes after a preceding reroute has
omitted one marked rung. The subsequent star exchange can omit one more. -/
theorem hasK7Minor_of_retained_localTriad [Finite V] {kept : Set (Fin 52)}
    (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1) (hc : IsKConnected 6 G)
    (C : ExteriorComponent G (S.carrier.verts ∪ range hubs))
    (hco : ∀ x ∈ componentFeet S (componentVerts C),
      ∀ y ∈ componentFeet S (componentVerts C), Cofacial S x y)
    (ht : LocalTriadFeet S (componentFeet S (componentVerts C))) : HasK7Minor G := by
  obtain ⟨s, i, hseed⟩ := exists_local_tripod_seed C hco ht
  obtain ⟨T, _, _, P, hv, hs, hnew, hP, _, hPH⟩ := exists_rerouted_star_jump B.outside hc s i hseed
  let B' := B.transport_after_local_rerouting (s, i + 1) T hv hs hnew
  have hbudget : (kept ∩ nonincidentMarks (s, i + 1))ᶜ.ncard ≤ 2 := by
    rw [compl_inter]
    exact (ncard_union_le _ _).trans (Nat.add_le_add hkept (omitted_nonincidentMarks _))
  obtain ⟨A⟩ := exists_railJumpFeet T P.start_mem P.end_mem hP
  exact hasK7Minor_of_retained_jump_with_two_omissions B' hbudget P A hP hPH

end Paper2.ExtNT2016
