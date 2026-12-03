module

public import Paper2.CapPanelLayouts

/-! A longitudinal reflection exchanges the dominant end of a cap panel. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph

variable {r l k : ℕ} {T : Template r}

def flipCell : Equiv.Perm (Cell r) :=
  Equiv.prodCongr (Equiv.refl _) Fin.revPerm

def Template.flip (T : Template r) : Template r where
  bottom := T.bottom
  reserveColumn := T.reserveColumn.rev
  cross := T.cross.map (fun (x,y) => (flipCell x,flipCell y))
  stripBags i := (T.stripBags i).map flipCell

def flipVertex : Equiv.Perm (Vertex r) :=
  Equiv.sumCongr flipCell (Equiv.refl _)

theorem Template.flip_reserve (T : Template r) : T.flip.reserve = flipCell T.reserve := rfl

theorem relation_flip {x y : Vertex r} (h : T.relation x y) :
    T.flip.relation (flipVertex x) (flipVertex y) ∨ T.flip.relation (flipVertex y) (flipVertex x) := by
  cases x with
  | inr i =>
    cases y with
    | inl j => exact False.elim h
    | inr j => exact Or.inl h
  | inl x =>
    cases y with
    | inr j => exact Or.inl h
    | inl y =>
      rcases h with ⟨hx,hy,(⟨hrow,hcol⟩ | ⟨hcol,hrow⟩)⟩ | he
      · refine Or.inr (Or.inl ⟨?_,?_,Or.inl ⟨hrow.symm,?_⟩⟩)
        · exact fun h => hy (flipCell.injective h)
        · exact fun h => hx (flipCell.injective h)
        · change y.2.rev.val + 1 = x.2.rev.val
          rw [Fin.val_rev,Fin.val_rev]
          have hX := x.2.isLt
          have hY := y.2.isLt
          omega
      · refine Or.inl (Or.inl ⟨?_,?_,Or.inr ⟨?_,hrow⟩⟩)
        · exact fun h => hx (flipCell.injective h)
        · exact fun h => hy (flipCell.injective h)
        · exact congrArg Fin.rev hcol
      · exact Or.inl (Or.inr (List.mem_map.mpr ⟨(x,y),he,rfl⟩))

theorem Template.flip_k7 (hT : HasK7Minor T.graph) : HasK7Minor T.flip.graph := by
  apply hT.trans
  refine ⟨{
    bag x := {flipVertex x}
    connected := ?_
    disjoint := fun i j h => Set.disjoint_singleton.mpr (flipVertex.injective.ne h)
    contact := ?_ }⟩
  · intro x
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨flipVertex x,rfl⟩,fun y => ?_⟩
    have he : y = ⟨flipVertex x,rfl⟩ := Subtype.ext y.property
    rw [he]
  · intro i j hadj
    refine ⟨flipVertex i,rfl,flipVertex j,rfl,flipVertex.injective.ne hadj.1,?_⟩
    exact hadj.2.elim relation_flip (fun h => (relation_flip h).symm)

theorem rank_flip (h : l + k = 4) (e : Fin l ⊕ Fin k) :
    portalRank (show k + l = 4 by omega) ((Equiv.sumComm (Fin l) (Fin k)) e) =
      (portalRank h e).rev := by
  cases e with
  | inl j =>
    apply Fin.ext
    change k + j.val = (portalRank h (.inl j)).rev.val
    rw [Fin.val_rev]
    change k + j.val = 4 - (l - 1 - j.val + 1)
    have := j.isLt
    omega
  | inr j =>
    apply Fin.ext
    change k - 1 - j.val = (portalRank h (.inr j)).rev.val
    rw [Fin.val_rev]
    change k - 1 - j.val = 4 - (l + j.val + 1)
    have := j.isLt
    omega

/-- Reflect the two cap ends without changing any rail labels. -/
def PanelLayout.flip (L : PanelLayout T l k) : PanelLayout T.flip k l where
  count := by have := L.count; omega
  left := L.right
  right := L.left
  arm := L.arm.trans (Equiv.sumComm _ _).toEmbedding
  owner i s := flipCell (L.owner i s)
  avoidsReserve i s := flipCell.injective.ne (L.avoidsReserve i s)
  target := by
    intro i s
    have ht := L.target i s
    change flipCell (L.owner i s) = Sum.elim _ _ ((Equiv.sumComm _ _) (L.arm (i,s)))
    rw [ht]
    cases L.arm (i,s) <;> rfl
  perm := L.perm.trans Fin.revPerm
  reverse i := !(L.reverse i)
  alternating := by
    intro i s
    change portalRank _ ((Equiv.sumComm _ _) (L.arm (i,s))) = _
    rw [rank_flip L.count, L.alternating]
    change (if s = L.reverse i then firstCrossEnd (L.perm i) else secondCrossEnd (L.perm i)).rev =
      if s = !(L.reverse i) then firstCrossEnd (L.perm i).rev else secondCrossEnd (L.perm i).rev
    generalize L.perm i = j
    generalize L.reverse i = d
    cases s <;> cases d <;> fin_cases j <;> decide
  edgeIndex := by
    intro x y h
    obtain ⟨⟨x',y'⟩,he,hxy⟩ := List.mem_map.mp h
    obtain ⟨i,h₁,h₂⟩ := L.edgeIndex x' y' he
    refine ⟨i,?_,?_⟩
    · exact (congrArg Prod.fst hxy).symm.trans (congrArg flipCell h₁)
    · exact (congrArg Prod.snd hxy).symm.trans (congrArg flipCell h₂)

end Paper2.CapModels
