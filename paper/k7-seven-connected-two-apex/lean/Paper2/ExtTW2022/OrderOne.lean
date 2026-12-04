module

public import Paper2.Surfaces.TWRendition
import Paper2.Elementary
import Paper2.HandoffLifting

/-!
# The order-one boundary case of TW Lemma 31

At order one, the separator allowance is zero and the shallow vortex
grid is the complete graph on four vertices.

`RimCycleDrawing.lean` shows that disjoint paths along the rim cycle
have disjoint drawing supports. An intersection in one cell would
give that cell four contacts. The disc crossing theorem therefore
forces a society cross to alternate along the rim cycle.

`RimCross.lean` applies the GraphMinor cross-trimming theorem and
takes the four successive cycle sections as minor branch sets, adding
the interiors of the two crossing paths to their starting sets.
`VortexFreeSide.lean` gives a vortex-free rendition of the whole
graph in the cross-free case.
-/

public section

namespace Paper2.ExtTW2022

open Paper2.Surfaces SimpleGraph

/-- Order one consists of a four-cycle and both diagonals. -/
def shallowVortexGridOneIso : shallowVortexGrid 1 ≃g clique 4 := by
  letI : DecidableRel (shallowVortexGrid 1).Adj := by
    unfold shallowVortexGrid
    infer_instance
  have hadj : ∀ a b : Fin 1 × Fin (4 * 1),
      (shallowVortexGrid 1).Adj a b ↔ (clique 4).Adj a.2 b.2 := by decide
  exact
    { toEquiv :=
        { toFun := Prod.snd
          invFun := fun i => (0, i)
          left_inv := fun a => Prod.ext (Subsingleton.elim _ _) rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := fun {a b} => (hadj a b).symm }

/-- The grid outcome at order one is precisely a `K₄` minor. -/
theorem shallowVortexGrid_one_isMinor_iff {V : Type} {G : SimpleGraph V} :
    IsMinor (shallowVortexGrid 1) G ↔ IsMinor (clique 4) G := by
  constructor
  · intro h
    exact (show IsMinor (clique 4) (shallowVortexGrid 1) from
      ⟨MinorModel.ofHom shallowVortexGridOneIso.symm.toHom
        shallowVortexGridOneIso.symm.injective⟩).trans h
  · intro h
    exact (show IsMinor (shallowVortexGrid 1) (clique 4) from
      ⟨MinorModel.ofHom shallowVortexGridOneIso.toHom
        shallowVortexGridOneIso.injective⟩).trans h

end Paper2.ExtTW2022
