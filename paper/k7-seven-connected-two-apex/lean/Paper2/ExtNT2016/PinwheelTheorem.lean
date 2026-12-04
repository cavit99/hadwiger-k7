module

public import Paper2.ExtNT2016.SameSegmentCarrierEscape
public import Paper2.ExtNT2016.SameSegmentDepartureMinor
public import Paper2.ExtNT2016.Reduction

/-! Norin and Thomas, Theorem 10.2, specialised to two hubs. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

theorem fullCastPlanarity : FullCastPlanarity := by
  intro V _ G S hubs M _ hc hfree
  classical
  by_contra hnp
  obtain ⟨S', N, hRigid, hN, hS, A, F, e, rev, o, d, T, hGet, hInterval, hF, hd, _, hmin⟩ :=
    exists_minimal_sameSegment_tripod_of_counterexample M hc hfree hnp
  have hR := rigid_bridges_off_hubs N hRigid
  dsimp only at hR
  rw [ladderOffHubs_eq_restrict S' hubs N hS] at hR
  obtain ⟨lo, hi, hLo, hHi, hBlock, x, hx, hxLo, hxHi, hxLeg, y, hy, hyOff, R, hRPath, hInt, hLeg⟩ :=
    exists_shelter_connector_away_from_segment (fourConnected_delete_hubs hc hubs)
      T hmin hR.1 hR.2
  exact hfree (hasK7Minor_of_shelter_connector_away_from_segment N hN hc hS T A F hF hd
    o hGet hInterval hLo hHi hBlock hx hxLo hxHi hxLeg hy hyOff R hRPath hInt hLeg)

/-- A two-hub feasible mould in a six-connected graph forces a
seven-clique minor or a planar graph after deletion of the two hubs. -/
theorem nt2016_10_2 : Paper2.OrdinaryPinwheel.NT2016_10_2 :=
  nt2016_10_2_iff_fullCastPlanarity.mpr fullCastPlanarity

end Paper2.ExtNT2016
