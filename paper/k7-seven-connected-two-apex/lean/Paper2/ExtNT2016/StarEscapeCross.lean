module

public import Paper2.ExtNT2016.LadderObstructions
public import Paper2.ExtNT2016.LocalVaneProtection

/-! Lift a free cross on a face incident with a rerouted star. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

def LadderCross.Free {F : LadderFace} : LadderCross S F → Prop :=
  match F with
  | .rim _ => LadderCross.FreeOnRim
  | .cell _ => LadderCross.FreeOnCell

/-- A free escape cross on an incident face gives a seven-clique minor
with the vane bags retained by the star rerouting. -/
theorem hasK7Minor_of_free_cross_at_retained_star (b : LadderVertex)
    (B : RetainedVanes S hubs (nonincidentMarks b)) {F : LadderFace}
    (hF : S.vertex b ∈ F.boundary S) (X : LadderCross S F) (hX : X.Free)
    (hP : ∀ x ∈ X.first.walk.support, x ∉ range hubs)
    (hQ : ∀ x ∈ X.second.walk.support, x ∉ range hubs) : HasK7Minor G := by
  cases F with
  | rim s =>
    exact B.hasK7Minor_of_free_boundary_rim_cross (omitted_nonincidentMarks b) s
      X.q X.order X.first X.second hP hQ X.disjoint hX.1 hX.2
  | cell c =>
    let kept := nonincidentMarks b \ {j | (LadderFace.cell c).uses (markedRung j)}
    let B' := B.restrict (remaining := kept) sdiff_subset
    have hc : b.2 = c ∨ b.2 = c + 1 := (cell_face_at_branch S b.1 c b.2).mp hF
    have hkept := omitted_star_and_cell_marks b c hc
    have hcell (j : Fin 4) : unmarked kept (cellStep c j).1 := by
      intro i hi
      have hu : (LadderFace.cell c).uses (cellStep c j).1 := by
        fin_cases j
        · rfl
        · exact Or.inr rfl
        · rfl
        · exact Or.inl rfl
      have hm : (LadderFace.cell c).uses (markedRung i.val) := hi ▸ hu
      exact i.property.2 hm
    exact B'.hasK7Minor_of_free_boundary_cross hkept hcell
      X.q X.order X.first X.second hP hQ X.disjoint hX.1 hX.2

end Paper2.ExtNT2016
