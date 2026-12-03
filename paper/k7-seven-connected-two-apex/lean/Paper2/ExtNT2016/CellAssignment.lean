module

public import Paper2.OrdinaryPinwheel

/-! Assign the feet of a free cross on a quadrilateral to its corners
in cyclic order. Even slots are corners; odd slots are segment interiors.
Two feet in the same segment interior are listed in their segment order. -/

@[expose] public section

namespace Paper2.ExtNT2016

def cellSlotOnSegment (q : Fin 8) (i : Fin 4) : Prop :=
  q.val = 2 * i.val ∨ q.val = 2 * i.val + 1 ∨ q.val = 2 * (i + 1).val

instance (q : Fin 8) (i : Fin 4) : Decidable (cellSlotOnSegment q i) := by
  unfold cellSlotOnSegment
  infer_instance

def cellSlotCanOwn (q : Fin 8) (i : Fin 4) : Prop :=
  i.val = q.val / 2 ∨ (q.val % 2 = 1 ∧ i.val = (q.val / 2 + 1) % 4)

instance (q : Fin 8) (i : Fin 4) : Decidable (cellSlotCanOwn q i) := by
  unfold cellSlotCanOwn
  infer_instance

private def ordered (a b c d : Fin 8) : Prop :=
  a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ (a = b → a.val % 2 = 1) ∧
    (b = c → b.val % 2 = 1) ∧ (c = d → c.val % 2 = 1)

private instance (a b c d : Fin 8) : Decidable (ordered a b c d) := by
  unfold ordered
  infer_instance

private def separated (a c : Fin 8) : Prop :=
  ∀ i : Fin 4, ¬ (cellSlotOnSegment a i ∧ cellSlotOnSegment c i)

private instance (a c : Fin 8) : Decidable (separated a c) := by
  unfold separated
  infer_instance

private def free (a b c d : Fin 8) : Prop :=
  ∀ i : Fin 4, ¬ ((cellSlotOnSegment a i ∨ cellSlotOnSegment a (i + 1)) ∧
    (cellSlotOnSegment b i ∨ cellSlotOnSegment b (i + 1)) ∧
    (cellSlotOnSegment c i ∨ cellSlotOnSegment c (i + 1)) ∧
    (cellSlotOnSegment d i ∨ cellSlotOnSegment d (i + 1)))

private instance (a b c d : Fin 8) : Decidable (free a b c d) := by
  unfold free
  infer_instance

private def hasAssignment (a b c d : Fin 8) : Prop :=
  ∃ r : Fin 4, cellSlotCanOwn a r ∧ cellSlotCanOwn b (r + 1) ∧
    cellSlotCanOwn c (r + 2) ∧ cellSlotCanOwn d (r + 3)

private instance (a b c d : Fin 8) : Decidable (hasAssignment a b c d) := by
  unfold hasAssignment
  infer_instance

private theorem assignment_table : ∀ a b c d : Fin 8,
    ordered a b c d → separated a c → separated b d → free a b c d → hasAssignment a b c d := by
  decide

/-- Four cyclically listed feet of a free cell cross can be assigned to
all four corners. Equal consecutive slots represent distinct feet in the
same segment interior. The two free-cross conditions exclude a path with
both feet on one segment and a cross contained in two adjacent segments. -/
theorem exists_ordered_cell_assignment :
    ∀ a b c d : Fin 8, a ≤ b → b ≤ c → c ≤ d →
      (a = b → a.val % 2 = 1) → (b = c → b.val % 2 = 1) → (c = d → c.val % 2 = 1) →
      (∀ i, ¬ (cellSlotOnSegment a i ∧ cellSlotOnSegment c i)) →
      (∀ i, ¬ (cellSlotOnSegment b i ∧ cellSlotOnSegment d i)) →
      (∀ i, ¬ ((cellSlotOnSegment a i ∨ cellSlotOnSegment a (i + 1)) ∧
        (cellSlotOnSegment b i ∨ cellSlotOnSegment b (i + 1)) ∧
        (cellSlotOnSegment c i ∨ cellSlotOnSegment c (i + 1)) ∧
        (cellSlotOnSegment d i ∨ cellSlotOnSegment d (i + 1)))) →
      ∃ r : Fin 4, cellSlotCanOwn a r ∧ cellSlotCanOwn b (r + 1) ∧
        cellSlotCanOwn c (r + 2) ∧ cellSlotCanOwn d (r + 3) := by
  intro a b c d hab hbc hcd ha hb hc hac hbd hfree
  exact assignment_table a b c d ⟨hab, hbc, hcd, ha, hb, hc⟩ hac hbd hfree

/-- If two consecutive feet in a segment receive consecutive corners,
the first foot receives the first end in the cyclic order. -/
theorem cellSlots_same_segment_order (q : Fin 8) (i : Fin 4)
    (h₁ : cellSlotCanOwn q i) (h₂ : cellSlotCanOwn q (i + 1)) :
    i.val = q.val / 2 := by
  simp only [cellSlotCanOwn, Fin.val_add, Fin.val_one] at h₁ h₂
  have := q.isLt
  have := i.isLt
  omega

end Paper2.ExtNT2016
