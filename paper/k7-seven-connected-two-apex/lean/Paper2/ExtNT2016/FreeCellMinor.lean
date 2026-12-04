module

public import Paper2.ExtNT2016.FreeCell
public import Paper2.ExtNT2016.JumpLift
import Paper2.ExtNT2016.ChordTwist

/-! Lift a free rectangular face cross from the graph with hubs deleted. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A free cross of a cell in the hub-deleted graph yields a seven-clique
minor in the original host, including when its feet subdivide segments. -/
theorem hasK7Minor_of_free_cell_cross_off_hubs (M : FeasibleMould S hubs) (i : Fin 104)
    (h : S.carrier.verts ⊆ (range hubs)ᶜ) {T : LadderSubdivision (delete G (range hubs))}
    (hT : T = restrictLadder S h)
    (q : Fin 4 → Fin ((LadderFace.cell i).boundaryList T).length) (hq : StrictMono q)
    (P : OffLadderPath T (((LadderFace.cell i).boundaryList T).get (q 0))
      (((LadderFace.cell i).boundaryList T).get (q 2)))
    (Q : OffLadderPath T (((LadderFace.cell i).boundaryList T).get (q 1))
      (((LadderFace.cell i).boundaryList T).get (q 3)))
    (hd : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hsep : ∀ j k : Fin 4, (k = 0 ∨ k = 1) →
      ¬ (((LadderFace.cell i).boundaryList T).get (q k) ∈ (T.path (cellStep i j).1).support ∧
        ((LadderFace.cell i).boundaryList T).get (q (k + 2)) ∈ (T.path (cellStep i j).1).support))
    (hfree : ∀ j, ¬ (∀ k, ((LadderFace.cell i).boundaryList T).get (q k) ∈
      (T.path (cellStep i j).1).support ∨ ((LadderFace.cell i).boundaryList T).get (q k) ∈
      (T.path (cellStep i (j + 1)).1).support)) : HasK7Minor G := by
  classical
  by_cases hUnited : United M
  · exact hasK7Minor_of_united M hUnited
  subst T
  let L := (LadderFace.cell i).boundaryList (restrictLadder S h)
  let R := (LadderFace.cell i).boundaryList S
  have hmap : L.map Subtype.val = R := restrictLadder_boundaryList S h _
  have hlen : L.length = R.length := by simpa only [List.length_map] using congrArg List.length hmap
  let r (j : Fin 4) : Fin R.length := Fin.cast hlen (q j)
  have hr : StrictMono r := fun _ _ h => hq h
  have hget (j : Fin 4) : (L.get (q j)).val = R.get (r j) := by
    have he := congrArg (fun l : List V => l[(q j).val]?) hmap
    change (L.map Subtype.val)[(q j).val]? = R[(q j).val]? at he
    have h₁ : L[(q j).val]? = some (L.get (q j)) := List.getElem?_eq_getElem (q j).isLt
    have h₂ : R[(q j).val]? = some (R.get (r j)) :=
      List.getElem?_eq_getElem (show (q j).val < R.length from (r j).isLt)
    rw [List.getElem?_map, h₁, h₂] at he
    exact Option.some.inj he
  obtain ⟨P₀, hp, hpZ⟩ := lift_offLadderPath h P
  obtain ⟨Q₀, hq', hqZ⟩ := lift_offLadderPath h Q
  let P' : OffLadderPath S (R.get (r 0)) (R.get (r 2)) := hget 0 ▸ hget 2 ▸ P₀
  let Q' : OffLadderPath S (R.get (r 1)) (R.get (r 3)) := hget 1 ▸ hget 3 ▸ Q₀
  have hP' : P'.walk.support = P₀.walk.support := P₀.support_transport _ _
  have hQ' : Q'.walk.support = Q₀.walk.support := Q₀.support_transport _ _
  apply hasK7Minor_of_free_boundary_cross M hUnited r hr P' Q'
  · simpa only [hP'] using hpZ
  · simpa only [hQ'] using hqZ
  · apply Set.disjoint_left.mpr
    intro x hxp hxq
    change x ∈ P'.walk.support at hxp
    change x ∈ Q'.walk.support at hxq
    rw [hP', hp, List.mem_map] at hxp
    rw [hQ', hq', List.mem_map] at hxq
    obtain ⟨a, ha, rfl⟩ := hxp
    obtain ⟨b, hb, hab⟩ := hxq
    exact Set.disjoint_left.mp hd ha (Subtype.ext hab ▸ hb)
  · intro j k hk
    rw [← hget, ← hget, ← restrictLadder_mem_support S h, ← restrictLadder_mem_support S h]
    exact hsep j k hk
  · intro j H
    apply hfree j
    intro k
    specialize H k
    rw [← hget, ← restrictLadder_mem_support S h, ← restrictLadder_mem_support S h] at H
    exact H

end Paper2.ExtNT2016
