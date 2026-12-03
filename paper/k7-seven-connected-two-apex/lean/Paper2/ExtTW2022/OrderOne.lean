module

public import Paper2.Surfaces.TWRendition
import Paper2.Elementary
import Paper2.HandoffLifting

/-!
# The order-one boundary case of TW Lemma 31

At order one, the separator allowance is zero and the shallow vortex
grid is the complete graph on four vertices. The following is the
geometric argument for the crossed case.

The vertices of the outer cycle are precisely the rim vertices. An
edge of that cycle lies in a non-vortex cell and its two ends are on
the boundary of the cell: the rim vertices are nodes. In each such
cell, replace the cycle's edge arcs by chords between their contacts.
There are at most three contacts, so chords of different cycle edges
can meet only at their common ends. Distinct cells meet only at drawing
vertices, so this gives a simple drawing of the rim cycle in the
outer disc. Its order on the rim is the order on the outer circle,
up to reversal, by the cyclic order of common boundary points of
nested discs. This construction takes place in the intrinsic topology
of the outer disc.

A cross in that order can be trimmed to two paths that meet the rim
cycle only at their endpoints. This is the cross-trimming implication
in GraphMinor's `HP25.isCrossed_of_hasCross`. The four arcs of the
cycle between consecutive cross endpoints, together with the two
trimmed paths, form a subdivision of the complete graph on four
vertices. When the rim society is cross-free, the two-paths theorem
instead gives a vortex-free rendition of the whole graph. The latter
branch is formalised in `VortexFreeSide.lean`.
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
