module

public import Paper2.RootedCylinderMinor
public import Paper2.HandoffStationary

/-! The two-return alternative in the single-apex case of Theorem 5.3. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {t r : ℕ}

namespace LinkedRingGrid

variable (left right : Fin 2 ↪ Fin t)

private def contract (i : CylinderCoordinate (r + 1) t) : CylinderCoordinate 12 t :=
  toLex (⟨min (ofLex i).1.val 11, by omega⟩, (ofLex i).2)

private def extend (hr : 11 ≤ r) (i : CylinderCoordinate 12 t) :
    CylinderCoordinate (r + 1) t :=
  toLex (⟨(ofLex i).1.val, by have := (ofLex i).1.isLt; omega⟩, (ofLex i).2)

private theorem contract_extend (hr : 11 ≤ r) (i : CylinderCoordinate 12 t) :
    contract (extend hr i) = i := by
  apply ofLex.injective
  refine Prod.ext (Fin.ext ?_) rfl
  change min (ofLex i).1.val 11 = (ofLex i).1.val
  have := (ofLex i).1.isLt
  omega

private theorem contracting_fiber_connected (hr : 11 ≤ r) (i : CylinderCoordinate 12 t) :
    ((linkedRingGrid r left right).induce {x | contract x = i}).Connected := by
  let G₀ := linkedRingGrid r left right
  let F := {x : CylinderCoordinate (r + 1) t | contract x = i}
  let origin : F := ⟨extend hr i, contract_extend hr i⟩
  apply (connected_iff_exists_forall_reachable (G := G₀.induce F)).mpr
  refine ⟨origin, ?_⟩
  rintro ⟨x, hx⟩
  let b := (ofLex i).1.val
  let j := (ofLex i).2
  have hrail : (ofLex x).2 = j := congrArg (fun q => (ofLex q).2) hx
  have hmin : min (ofLex x).1.val 11 = b := congrArg (fun q => (ofLex q).1.val) hx
  let extendVertex (d : ℕ) (hd : b + d ≤ r) (hm : min (b + d) 11 = b) : F :=
    ⟨toLex (⟨b + d, by omega⟩, j), ofLex.injective (Prod.ext (Fin.ext hm) rfl)⟩
  have step (d : ℕ) (hd : b + d ≤ r) (hm : min (b + d) 11 = b) :
      (G₀.induce F).Reachable origin (extendVertex d hd hm) := by
    induction d with
    | zero => exact Reachable.rfl
    | succ d ih =>
      have hd' : b + d ≤ r := by omega
      have hm' : min (b + d) 11 = b := by
        have := (ofLex i).1.isLt
        omega
      refine (ih hd' hm').trans (Adj.reachable ?_)
      exact Or.inl (Or.inr ⟨rfl, Or.inl (by change b + d + 1 = b + (d + 1); omega)⟩)
  let d := (ofLex x).1.val - b
  have he : b + d = (ofLex x).1.val := by dsimp [d]; omega
  have hx' := (ofLex x).1.isLt
  have h := step d (by omega) (by rw [he]; exact hmin)
  have hEq : extendVertex d (by omega) (by rw [he]; exact hmin) = ⟨x, hx⟩ := by
    apply Subtype.ext
    apply ofLex.injective
    exact Prod.ext (Fin.ext he) hrail.symm
  exact hEq ▸ h

/-- Contract the longitudinal tails after the twelfth ring, preserving
both endpoints of each return edge. -/
private def truncation (hr : 11 ≤ r) :
    MinorModel (linkedRingGrid 11 left right) (linkedRingGrid r left right) where
  bag i := {x | contract x = i}
  connected i := contracting_fiber_connected left right hr i
  disjoint := fun i j h => Set.disjoint_left.mpr (fun _ hi hj => h (hi.symm.trans hj))
  contact := by
    intro i j he
    rcases he with he | ⟨hne, k, he⟩
    · refine ⟨extend hr i, contract_extend hr i, extend hr j, contract_extend hr j, Or.inl ?_⟩
      rcases he with ⟨he, hx⟩ | ⟨he, hx⟩
      · exact Or.inl ⟨Fin.ext (congrArg (fun (i : Fin 12) => i.val) he), hx⟩
      · exact Or.inr ⟨he, hx⟩
    · have hlast (s : Fin t) : contract (toLex (Fin.last r, s)) = toLex (Fin.last 11, s) := by
        apply ofLex.injective
        exact Prod.ext (Fin.ext (by change min r 11 = 11; omega)) rfl
      have hne' (k : Fin 2) : toLex (0, left k) ≠ toLex (Fin.last r, right k) := by
        intro he
        have hv := congrArg (fun i => (ofLex i).1.val) he
        change 0 = r at hv
        omega
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, _, hlast _, Or.inr ⟨hne' k, k, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨_, hlast _, _, rfl, Or.inr ⟨(hne' k).symm, k, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- The exact twelve-ring linked graph is a minor of the longer one. -/
theorem truncate (hr : 11 ≤ r) :
    IsMinor (linkedRingGrid 11 left right) (linkedRingGrid r left right) :=
  ⟨truncation left right hr⟩

end LinkedRingGrid

/-- A singleton with a neighbour in each of six disjoint model bags
extends the six-clique minor. -/
theorem hasK7Minor_of_clean_clique (C : MinorModel (clique 6) G) (a : V)
    (root_avoids : ∀ i, a ∉ C.bag i)
    (sees : ∀ i, ∃ x ∈ C.bag i, G.Adj a x) : HasK7Minor G := by
  have impossible (p : StationaryPair 1) : False :=
    p.property.ne ((Fin.eq_zero p.val.1).trans (Fin.eq_zero p.val.2).symm)
  let single : StationaryCompletion G 1 C := {
    root := ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩
    support := fun p => (impossible p).elim
    connected := fun p => (impossible p).elim
    disjoint := fun p => (impossible p).elim
    avoids_roots := fun p => (impossible p).elim
    avoids_core := fun p => (impossible p).elim
    root_avoids_core := fun _ => root_avoids
    left_contact := fun p => (impossible p).elim
    right_contact := fun p => (impossible p).elim
    sees_core := fun _ => sees }
  exact ⟨single.model⟩

namespace CylindricalPortion.ExteriorReturns

variable {P : CylindricalPortion G S (2 * r + 1) t}

/-- If the clean block has at least twelve rings and admits two disjoint
return paths, Lemma 4.1 gives a six-clique minor whose bags each have
a clean-cylinder vertex. The unique apex adds the seventh bag. -/
theorem hasK7Minor_of_clean (B : ExteriorReturns P) (input : KNTWbdtw_4_1)
    (hr : 11 ≤ r) (a : V) (ha : a ∈ S)
    (clean : ∀ x ∈ P.core.verts, G.Adj x a) : HasK7Minor G := by
  obtain ⟨M, hM⟩ := B.linked_grid (by omega)
  obtain ⟨K⟩ := input P.circumference B.left B.right
  obtain ⟨T⟩ := LinkedRingGrid.truncate B.left B.right hr
  let N := K.comp T
  let C := N.comp M
  have root_avoids (i : Fin 6) : a ∉ C.bag i := by
    rintro ⟨v, _, hx⟩
    exact Set.disjoint_left.mp (hM v).2 hx ha
  have sees (i : Fin 6) : ∃ x ∈ C.bag i, G.Adj a x := by
    obtain ⟨v⟩ := (N.connected i).nonempty
    obtain ⟨x, hx, hcore⟩ := (hM v.val).1
    exact ⟨x, ⟨v.val, v.property, hx⟩, (clean x hcore).symm⟩
  exact hasK7Minor_of_clean_clique C a root_avoids sees

end CylindricalPortion.ExteriorReturns
end Paper2
