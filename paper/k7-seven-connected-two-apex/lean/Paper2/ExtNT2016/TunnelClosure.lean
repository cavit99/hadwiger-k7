module

public import Paper2.ExtNT2016.TunnelVanes
public import Paper2.ExtNT2016.RetainedTriadMinor

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A tunnel yields a seven-clique minor in a six-connected full
cast. The bypass is through one of the two incident faces. -/
theorem hasK7Minor_of_tunnel [Finite V] (U : TunnelSpan S (range hubs))
    (M : FeasibleMould S hubs) (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (hc : IsKConnected 6 G)
    (hbridge : ∀ x ∈ walkInterior U.reroute.bypass,
      ∃ C : ExteriorComponent G (S.carrier.verts ∪ range hubs), x ∈ componentVerts C ∧
        componentFeet S (componentVerts C) ⊆ U.firstFace.boundary S) :
    HasK7Minor G := by
  rcases U.hasK7Minor_or_local_component M hM hbridge with hK | ⟨T, C, ⟨B⟩, hco, ht⟩
  · exact hK
  · exact hasK7Minor_of_retained_localTriad B (omitted_tunnel_marks U.firstFace) hc C hco ht

end Paper2.ExtNT2016
