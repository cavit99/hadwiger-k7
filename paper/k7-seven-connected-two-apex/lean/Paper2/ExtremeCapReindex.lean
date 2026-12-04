module

public import Paper2.ExtremeCapCross

/-! Reverse the path rail order when the frequent triple is marked on
its last rather than its first rail. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}

/-- Reverse the indexing without changing any rail. -/
abbrev reverseRails (ρ : Fin t ↪ Fin q) : Fin t ↪ Fin q :=
  Fin.revPerm.toEmbedding.trans ρ

theorem reverseRails_apply (ρ : Fin t ↪ Fin q) (i : Fin t) : reverseRails ρ i = ρ i.rev := rfl

theorem reverseRails_range (ρ : Fin t ↪ Fin q) : range (reverseRails ρ) = range ρ := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.rev,by simp⟩

theorem reverseRails_side (ht : 2 ≤ t) (s : Fin 2) : (sideRail ht s.rev).rev = sideRail ht s := by
  apply Fin.ext
  fin_cases s <;> simp [Fin.val_rev, sideRail]
  omega

section

variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a ≤ b}

theorem reverseRails_carrier (ρ : Fin t ↪ Fin q) :
    D.advancingSectionVertices hab (reverseRails ρ) = D.advancingSectionVertices hab ρ := by
  apply Set.Subset.antisymm
  · exact PathRailShifts.component_labels_mono _ _ hab (reverseRails_range ρ).le
  · exact PathRailShifts.component_labels_mono _ _ hab (reverseRails_range ρ).ge

theorem reverseRails_stationary (ρ : Fin t ↪ Fin q) :
    D.advancingSectionStationary hab (reverseRails ρ) = D.advancingSectionStationary hab ρ := by
  ext x
  constructor
  · rintro ⟨s,hs,rfl,i,hi⟩
    exact ⟨s,hs,rfl,i.rev,hi⟩
  · rintro ⟨s,hs,rfl,i,hi⟩
    exact ⟨s,hs,rfl,i.rev,by simpa [reverseRails_apply] using hi⟩

theorem reverseRails_portals (ρ : Fin t ↪ Fin q) :
    range (D.stripEnd a b (reverseRails ρ)) = range (D.stripEnd a b ρ) := by
  ext x
  constructor
  · rintro ⟨i | i,rfl⟩
    · exact ⟨.inl i.rev,rfl⟩
    · exact ⟨.inr i.rev,rfl⟩
  · rintro ⟨i | i,rfl⟩
    · exact ⟨.inl i.rev,by simp [RailDecomp.stripEnd]⟩
    · exact ⟨.inr i.rev,by simp [RailDecomp.stripEnd]⟩

theorem reverseRails_exterior (ρ : Fin t ↪ Fin q) (A : Set V) :
    D.stripExteriorVertices (hab := hab) (reverseRails ρ) A = D.stripExteriorVertices (hab := hab) ρ A := by
  rw [RailDecomp.stripExteriorVertices,RailDecomp.stripExteriorVertices, reverseRails_carrier,reverseRails_portals]

end

/-- Rail reversal reverses the cross ranks within each of the two
boundary intervals. -/
def reverseRank (l : Fin 5) (i : Fin 4) : Fin 4 :=
  if h : i.val < l.val then ⟨l.val - 1 - i.val, by have := l.isLt; omega⟩
  else ⟨l.val + 3 - i.val, by omega⟩

theorem reverseRank_side (l : Fin 5) (i : Fin 4) : (reverseRank l i).val < l.val ↔ i.val < l.val := by
  have hi := i.isLt
  by_cases h : i.val < l.val
  · simp [reverseRank,h]
    omega
  · simp [reverseRank,h]
    omega

theorem reverseRank_anti (l : Fin 5) {i j : Fin 4} (h : i < j)
    (same : i.val < l.val ↔ j.val < l.val) : reverseRank l j < reverseRank l i := by
  have hi := i.isLt
  have hj := j.isLt
  change i.val < j.val at h
  by_cases hs : i.val < l.val
  · simp only [reverseRank,hs,same.mp hs,dite_true,Fin.lt_def]
    omega
  · have hs' : ¬ j.val < l.val := fun h => hs (same.mpr h)
    simp only [reverseRank,hs,hs',dite_false,Fin.lt_def]
    omega

def reverseCrossPerm (l : Fin 5) : Fin 2 ≃ Fin 2 :=
  if l.val % 2 = 0 then Equiv.swap 0 1 else Equiv.refl _

def reverseCrossDirection (l : Fin 5) (i : Fin 2) : Bool :=
  if l.val = 0 ∨ l.val = 4 then true
  else if l.val = 1 then decide (i = 1)
  else if l.val = 3 then decide (i = 0)
  else false

theorem reverseRank_pairing : ∀ (l : Fin 5) (i : Fin 2) (s : Bool),
    reverseRank l (if s then secondCrossEnd i else firstCrossEnd i) =
      (if s = reverseCrossDirection l i then firstCrossEnd (reverseCrossPerm l i)
        else secondCrossEnd (reverseCrossPerm l i)) := by decide

/-- On ordinary indices, reverse inside the left or right portal block. -/
def reversePortalIndex (t : ℕ) {m m' : ℕ} (i : Fin m)
    (h : i.val < t + t) (hm : t + t ≤ m') : Fin m' :=
  if i.val < t then ⟨t - 1 - i.val,by omega⟩
  else ⟨t + (t - 1 - (i.val - t)),by omega⟩

theorem reversePortalIndex_is_portal (t : ℕ) {m m' : ℕ} (i : Fin m)
    (h : i.val < t + t) (hm : t + t ≤ m') : (reversePortalIndex t i h hm).val < t + t := by
  by_cases h₁ : i.val < t <;> simp [reversePortalIndex,h₁] <;> omega

theorem reversePortalIndex_order {m m' t : ℕ} {ends : Fin 4 → Fin m} (ordered : StrictMono ends)
    (ordinary : ∀ i, (ends i).val < t + t) (hm : t + t ≤ m') (l : Fin 5)
    (side : ∀ i, (ends i).val < t ↔ i.val < l.val) :
    StrictMono (fun i => reversePortalIndex t (ends (reverseRank l i)) (ordinary (reverseRank l i)) hm) := by
  intro i j hij
  have il : (ends (reverseRank l i)).val < t ↔ i.val < l.val :=
    (side _).trans (reverseRank_side _ _)
  have jl : (ends (reverseRank l j)).val < t ↔ j.val < l.val :=
    (side _).trans (reverseRank_side _ _)
  have hi := ordinary (reverseRank l i)
  have hj := ordinary (reverseRank l j)
  change i.val < j.val at hij
  by_cases h₁ : (ends (reverseRank l i)).val < t <;>
    by_cases h₂ : (ends (reverseRank l j)).val < t <;>
    simp only [reversePortalIndex,h₁,h₂,ite_true,ite_false,Fin.lt_def]
  · have hal : reverseRank l j < reverseRank l i :=
      reverseRank_anti l hij (iff_of_true (il.mp h₁) (jl.mp h₂))
    have hc := ordered hal
    change (ends (reverseRank l j)).val < (ends (reverseRank l i)).val at hc
    change t - 1 - (ends (reverseRank l i)).val < t - 1 - (ends (reverseRank l j)).val
    omega

  · change t - 1 - (ends (reverseRank l i)).val < t + (t - 1 - ((ends (reverseRank l j)).val - t))
    omega
  · exact (h₁ (il.mpr (hij.trans (jl.mp h₂)))).elim
  · have hal : reverseRank l j < reverseRank l i := reverseRank_anti l hij
      (iff_of_false (fun h => h₁ (il.mpr h)) (fun h => h₂ (jl.mpr h)))
    have hc := ordered hal
    change (ends (reverseRank l j)).val < (ends (reverseRank l i)).val at hc
    change t + (t - 1 - ((ends (reverseRank l i)).val - t)) <
      t + (t - 1 - ((ends (reverseRank l j)).val - t))
    omega

variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a ≤ b}

theorem reversePortalIndex_point [Finite V] (ρ : Fin t ↪ Fin q) (A : Set V)
    (hA : A ⊆ D.stationaryVertices) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (i : Fin (t + t + (D.advancingSectionStationary hab ρ \ A).ncard)) (hi : i.val < t + t) :
    D.stripBoundary (hab := hab) (reverseRails ρ) A (fun j => moving j.rev) (fun j => advance j.rev) hA
      (reversePortalIndex t i hi (Nat.le_add_right _ _)) =
      D.stripBoundary (hab := hab) ρ A moving advance hA i := by
  by_cases hl : i.val < t
  · let j : Fin t := ⟨i.val,hl⟩
    have left : i = (j.castAdd t).castAdd _ := Fin.ext rfl
    have rev : reversePortalIndex t i hi (Nat.le_add_right _ (D.advancingSectionStationary hab (reverseRails ρ) \ A).ncard) =
        (j.rev.castAdd t).castAdd _ := by
      apply Fin.ext
      rw [reversePortalIndex,ite_eq_left hl]
      change t - 1 - i.val = j.rev.val
      rw [Fin.val_rev]
      change t - 1 - i.val = t - (i.val + 1)
      omega
    erw [rev,D.stripBoundary_left,left,D.stripBoundary_left]
    simp only [reverseRails_apply,Fin.rev_rev]
  · let j : Fin t := ⟨i.val - t,by omega⟩
    have right : i = (j.natAdd t).castAdd _ := Fin.ext (by change i.val = t + (i.val - t); omega)
    have rev : reversePortalIndex t i hi (Nat.le_add_right _ (D.advancingSectionStationary hab (reverseRails ρ) \ A).ncard) =
        (j.rev.natAdd t).castAdd _ := by
      apply Fin.ext
      rw [reversePortalIndex,ite_eq_right hl]
      change t + (t - 1 - (i.val - t)) = t + j.rev.val
      rw [Fin.val_rev]
      change t + (t - 1 - (i.val - t)) = t + (t - ((i.val - t) + 1))
      omega
    erw [rev,D.stripBoundary_right,right,D.stripBoundary_right]
    simp only [reverseRails_apply,Fin.rev_rev]

end Paper2.CapModels

namespace Paper2.GroupedRailSections.RepeatedExtremeTriple

open Set SimpleGraph SectionRailBoundary CapModels

variable {V : Type} {G : SimpleGraph V} {q n groups g w : ℕ}
variable {D : GroupedRailSections G q n groups g} {j : Fin n}
variable (T : RepeatedExtremeTriple D j w)

/-- Use the marked extreme as rail zero, preserving all actual
vertices, marked blocks and stationary labels. -/
abbrev reverseOrder : RepeatedExtremeTriple D j w where
  start := T.start
  length := T.length
  clean := T.clean
  t := T.t
  width := T.width
  rail := reverseRails T.rail
  advancing i := T.advancing i.rev
  path i k := (T.path i.rev k.rev).trans (by
    simp only [railLinearNext,Fin.val_rev]
    have hi := i.isLt
    have hk := k.isLt
    omega)
  closed i s h := (T.closed i.rev s h).imp_left (fun hs => (reverseRails_range T.rail).symm ▸ hs)
  side := T.side.rev
  a := T.a
  b := T.b
  c := T.c
  blocks := T.blocks
  left := T.left
  right := T.right
  active := T.active
  frequency := T.frequency
  collars := T.collars
  block_width := T.block_width
  separation := @T.separation
  marked := by
    intro i hi h
    obtain ⟨x,hx,ho,hab,hac,hbc,ha,hb,hc,ea,eb,ec,hr⟩ := T.marked i hi h
    have hp (a : Fin (groups + 1)) :
        range (D.grouped.contact a ∘ reverseRails T.rail) = range (D.grouped.contact a ∘ T.rail) := by
      rw [Set.range_comp,Set.range_comp,reverseRails_range]
    refine ⟨x, (reverseRails_carrier T.rail).symm ▸ hx, ?_,hab,hac,hbc,ha,hb,hc,ea,eb,ec,?_⟩
    · rw [hp,hp]
      exact ho
    · change x ∈ walkVertices
        (D.grouped.route h.le (T.rail (sideRail T.width T.side.rev).rev))
      rw [reverseRails_side T.width T.side]
      exact hr

theorem reverseOrder_side (h : T.side ≠ 0) : T.reverseOrder.side = 0 := by
  change T.side.rev = 0
  have h' := T.side.isLt
  apply Fin.ext
  rw [Fin.val_rev]
  have h'' : T.side.val ≠ 0 := fun he => h (Fin.ext he)
  omega

/-- The same two literal walks form an ordinary cross when the
path-rail order is reversed. -/
theorem reverse_order_cross [Finite V] (X : T.ExteriorCross)
    (ordinary : ∀ i, (X.ends i).val < T.t + T.t) :
    ∃ Y : T.reverseOrder.ExteriorCross, ∀ i, (Y.ends i).val < T.t + T.t := by
  let O := T.reverseOrder
  let hab := T.first_lt_last.le
  let stat := D.grouped.advancingSectionStationary hab O.rail \ O.triple
  let k := T.t + T.t + stat.ncard
  have hcap : T.t + T.t ≤ k := Nat.le_add_right _ _
  obtain ⟨l,hl,side⟩ := ordered_end_cutoff (t := T.t) X.ordered
  let L : Fin 5 := ⟨l,by omega⟩
  let e (i : Fin 4) : Fin k :=
    reversePortalIndex T.t (X.ends (reverseRank L i)) (ordinary (reverseRank L i)) hcap
  let C := D.grouped.stripBoundary (hab := hab) T.rail T.triple T.moving T.advances T.triple_actual.2.1
  let B := D.grouped.stripBoundary (hab := hab) O.rail O.triple O.moving O.advances O.triple_actual.2.1
  have order : StrictMono e := reversePortalIndex_order X.ordered ordinary hcap L side
  have boundary : range B ⊆ range C := by
    change range (D.grouped.stripBoundary (hab := hab) (reverseRails T.rail)
      T.triple O.moving O.advances O.triple_actual.2.1) ⊆ range C
    unfold C
    erw [RailDecomp.stripBoundary_range,RailDecomp.stripBoundary_range,
      reverseRails_portals,reverseRails_stationary]
  have inside : D.grouped.stripExteriorVertices (hab := hab) T.rail T.triple ⊆
      D.grouped.stripExteriorVertices (hab := hab) O.rail O.triple := by
    exact (reverseRails_exterior T.rail T.triple).ge
  have endpoint (i : Fin 2) (s : Bool) :
      X.orientedEnd (reverseCrossPerm L i) (reverseCrossDirection L i) s =
        B (e (if s then secondCrossEnd i else firstCrossEnd i)) := by
    unfold RimCrossIn.orientedEnd e B
    rw [← reverseRank_pairing L i s]
    exact (reversePortalIndex_point T.rail T.triple T.triple_actual.2.1 T.moving T.advances
      (X.ends (reverseRank L (if s then secondCrossEnd i else firstCrossEnd i))) (ordinary _)).symm
  let Y : T.reverseOrder.ExteriorCross := X.remap e order (reverseCrossPerm L)
    (reverseCrossDirection L) endpoint boundary inside
  exact ⟨Y,fun i => reversePortalIndex_is_portal T.t _ (ordinary (reverseRank L i)) hcap⟩

/-- The cap-cross case is impossible whenever all four ends are at
ordinary rail portals, with either marked extreme and either dominant
end of the strip. -/
theorem k7_of_ordinary_cross [Finite V] (hqw : q ≤ w) (X : T.ExteriorCross)
    (ordinary : ∀ i, (X.ends i).val < T.t + T.t) : HasK7Minor G := by
  by_cases side : T.side = 0
  · exact T.k7_of_ordinary_cross_from_zero hqw side X ordinary
  · obtain ⟨Y,hy⟩ := T.reverse_order_cross X ordinary
    exact T.reverseOrder.k7_of_ordinary_cross_from_zero hqw (T.reverseOrder_side side) Y hy

end Paper2.GroupedRailSections.RepeatedExtremeTriple
