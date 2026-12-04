module

public import Paper2.CapStationaryArm

/-! Transfer a cap cross through its four endpoint prolongations. A
one-step cyclic rotation accommodates moving the fourth stationary
endpoint to the first position of the left portal interval. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {m m' : ℕ}
variable {boundary : Fin m ↪ V} {A A' : Set V}

def crossRank (i : Fin 2) (s : Bool) : Fin 4 :=
  if s then secondCrossEnd i else firstCrossEnd i

/-- The four old ends are retained in order or rotated by one place. -/
def relocateRank (left : Bool) (i : Fin 4) : Fin 4 :=
  if left then i - 1 else i

def relocatePair (left : Bool) : Fin 2 ≃ Fin 2 :=
  if left then Equiv.swap 0 1 else Equiv.refl _

def relocateDirection (left : Bool) (i : Fin 2) : Bool :=
  left && i == 0

theorem relocate_pairing : ∀ (left : Bool) (i : Fin 2) (s : Bool),
    relocateRank left (crossRank i s) =
      if s = relocateDirection left i then firstCrossEnd (relocatePair left i)
      else secondCrossEnd (relocatePair left i) := by decide

theorem crossRank_injective : Function.Injective (fun e : Fin 2 × Bool => crossRank e.1 e.2) := by decide

theorem crossRank_eq_pair {i j : Fin 2} {s t : Bool} (h : crossRank i s = crossRank j t) : i = j := by
  have he : (i,s) = (j,t) := crossRank_injective h
  exact congrArg Prod.fst he

/-- The real arms before the shifted portal. Old exterior paths and new
arms meet the new boundary just at the end they own. -/
structure CrossRelocation (X : RimCrossIn G boundary A) (target : Fin m' ↪ V) (A' : Set V) where
  left : Bool
  ends : Fin 4 → Fin m'
  ordered : StrictMono (fun i => ends (relocateRank left i))
  arm (i : Fin 4) : G.Walk (boundary (X.ends i)) (target (ends i))
  disjoint : Pairwise (fun i j => Disjoint (walkVertices (arm i)) (walkVertices (arm j)))
  armsInside : ∀ i, walkVertices (arm i) ⊆ A'
  oldInside : ∀ i, walkVertices (X.path i) ⊆ A'
  touchesOwn : ∀ i x, x ∈ walkVertices (arm i) → x ∈ range target → x = target (ends i)
  oldTouchesEnds : ∀ i x, x ∈ walkVertices (X.path i) → x ∈ range target →
    x = target (ends (crossRank i false)) ∨ x = target (ends (crossRank i true))
  separated : ∀ i j, j ≠ crossRank i false → j ≠ crossRank i true →
    Disjoint (walkVertices (X.path i)) (walkVertices (arm j))

namespace CrossRelocation

variable {X : RimCrossIn G boundary A} {target : Fin m' ↪ V} {A' : Set V}
variable (C : CrossRelocation X target A')

/-- The attachment arms then extend the actual two host paths, and
pruning the concatenations preserves their exact portal incidences. -/
noncomputable def cross : RimCrossIn G target A' := by
  classical
  let e := fun i s => relocateRank C.left (crossRank i s)
  let atArm (i : Fin 2) (s : Bool) := C.arm (e i s)
  have he (i : Fin 2) (s : Bool) :
      X.orientedEnd (relocatePair C.left i) (relocateDirection C.left i) s =
        boundary (X.ends (e i s)) := by
    rw [RimCrossIn.orientedEnd]
    exact congrArg (boundary ∘ X.ends) (relocate_pairing C.left i s).symm
  let old (i : Fin 2) := (X.oriented (relocatePair C.left i) (relocateDirection C.left i)).copy
    (he i false) (he i true)
  let p (i : Fin 2) := ((atArm i false).reverse.append (old i)).append (atArm i true)
  have old_support (i : Fin 2) : walkVertices (old i) = walkVertices (X.path (relocatePair C.left i)) := by
    refine Eq.trans ?_ (X.oriented_vertices (relocatePair C.left i) (relocateDirection C.left i))
    ext x
    change x ∈ (old i).support ↔ x ∈ (X.oriented (relocatePair C.left i) (relocateDirection C.left i)).support
    rw [Walk.support_copy]
  have supp (i : Fin 2) : walkVertices (p i) ⊆ walkVertices (old i) ∪ ⋃ s, walkVertices (atArm i s) := by
    intro y hy
    rcases (((atArm i false).reverse.append (old i)).mem_support_append_iff _).mp hy with hy | hy
    · rcases ((atArm i false).reverse.mem_support_append_iff _).mp hy with hy | hy
      · apply Or.inr
        apply mem_iUnion.mpr
        refine ⟨false,?_⟩
        change y ∈ (atArm i false).reverse.support at hy
        rwa [Walk.support_reverse,List.mem_reverse] at hy
      · exact Or.inl hy
    · exact Or.inr (mem_iUnion.mpr ⟨true,hy⟩)
  have e_id (i : Fin 2) (s : Bool) : e i s =
      crossRank (relocatePair C.left i) (s != relocateDirection C.left i) := by
    unfold e
    rw [relocate_pairing]
    cases s <;> cases relocateDirection C.left i <;> rfl
  have different {i j : Fin 2} (h : i ≠ j) (s t : Bool) : e i s ≠ e j t := by
    rw [e_id,e_id]
    intro he
    exact h ((relocatePair C.left).injective (crossRank_eq_pair he))
  have old_arm {i j : Fin 2} (h : i ≠ j) (s : Bool) :
      Disjoint (walkVertices (old i)) (walkVertices (atArm j s)) := by
    rw [old_support]
    refine C.separated (relocatePair C.left i) (e j s) ?_ ?_
    · rw [e_id]
      intro eq
      exact h.symm ((relocatePair C.left).injective (crossRank_eq_pair eq))
    · rw [e_id]
      intro eq
      exact h.symm ((relocatePair C.left).injective (crossRank_eq_pair eq))
  refine {
    ends := C.ends ∘ relocateRank C.left
    ordered := C.ordered
    path i := (p i).toPath.val
    isPath i := (p i).toPath.property
    inside := ?_
    avoids := ?_
    disjoint := ?_ }
  · intro i y hy
    rcases supp i ((p i).support_toPath_subset_support hy) with h | h
    · exact C.oldInside _ (old_support i ▸ h)
    · obtain ⟨s,hs⟩ := mem_iUnion.mp h
      exact C.armsInside _ hs
  · intro i y hy h₀ h₁ hb
    rcases supp i ((p i).support_toPath_subset_support hy) with h | h
    · have he := C.oldTouchesEnds _ y (old_support i ▸ h) hb
      have bad (s : Bool) : y ≠ target (C.ends (crossRank
          (relocatePair C.left i) s)) := by
        intro hs
        have hFalse := e_id i false
        have hTrue := e_id i true
        cases hv : relocateDirection C.left i <;> cases s <;> rw [hv] at hFalse hTrue
        · apply h₀
          exact hs.trans (congrArg (target ∘ C.ends) hFalse.symm)
        · apply h₁
          exact hs.trans (congrArg (target ∘ C.ends) hTrue.symm)
        · apply h₁
          exact hs.trans (congrArg (target ∘ C.ends) hTrue.symm)
        · apply h₀
          exact hs.trans (congrArg (target ∘ C.ends) hFalse.symm)
      exact he.elim (bad false) (bad true)
    · obtain ⟨s,hs⟩ := mem_iUnion.mp h
      have he := C.touchesOwn _ y hs hb
      cases s
      · exact h₀ he
      · exact h₁ he
  · apply Set.disjoint_left.mpr
    intro y hy hz
    have h : (0 : Fin 2) ≠ 1 := by decide
    rcases supp 0 ((p 0).support_toPath_subset_support hy) with h₀ | h₀ <;>
      rcases supp 1 ((p 1).support_toPath_subset_support hz) with h₁ | h₁
    · exact Set.disjoint_left.mp (X.disjoint_paths ((relocatePair C.left).injective.ne h))
        (old_support 0 ▸ h₀) (old_support 1 ▸ h₁)
    · obtain ⟨s,hs⟩ := mem_iUnion.mp h₁
      exact Set.disjoint_left.mp (old_arm h s) h₀ hs
    · obtain ⟨s,hs⟩ := mem_iUnion.mp h₀
      exact Set.disjoint_left.mp (old_arm h.symm s) h₁ hs
    · obtain ⟨s,hs⟩ := mem_iUnion.mp h₀
      obtain ⟨t,ht⟩ := mem_iUnion.mp h₁
      exact Set.disjoint_left.mp (C.disjoint (different h s t)) hs ht

end CrossRelocation

end Paper2.CapModels
