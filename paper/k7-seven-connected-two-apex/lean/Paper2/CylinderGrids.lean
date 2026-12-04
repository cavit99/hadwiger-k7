module

public import Paper2.KNTWSections

/-! Cylinder graphs and the two exact KNTWbdtw minor statements used in Theorem 5.3. -/

@[expose] public section

namespace Paper2

open SimpleGraph SectionRailBoundary

/-- The cycle in the order of the selected rails. -/
def railCycle (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ (railCyclicNext i j ∨ railCyclicNext j i)
  symm := ⟨fun _ _ ⟨h, he⟩ => ⟨h.symm, he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Coordinates on the cylinder, ordered first by ring and then by rail. -/
abbrev CylinderCoordinate (r t : ℕ) := Lex (Fin r × Fin t)

/-- The Cartesian product of the cyclic rail order and a path on the rings. -/
def ringGrid (r t : ℕ) : SimpleGraph (CylinderCoordinate r t) where
  Adj i j :=
    ((ofLex i).1 = (ofLex j).1 ∧ (railCycle t).Adj (ofLex i).2 (ofLex j).2) ∨
    ((ofLex i).2 = (ofLex j).2 ∧
      ((ofLex i).1.val + 1 = (ofLex j).1.val ∨ (ofLex j).1.val + 1 = (ofLex i).1.val))
  symm := ⟨by
    rintro i j (⟨h, e⟩ | ⟨h, e⟩)
    · exact Or.inl ⟨h.symm, e.symm⟩
    · exact Or.inr ⟨h.symm, e.symm⟩⟩
  loopless := ⟨by
    rintro i (⟨_, e⟩ | ⟨_, e⟩)
    · exact e.ne rfl
    · omega⟩

/-- The cylinder with two end-to-end edges, with distinct endpoints
on each end as in KNTWbdtw Lemma 4.1. -/
def linkedRingGrid (r : ℕ) {t : ℕ} (left right : Fin 2 ↪ Fin t) :
    SimpleGraph (CylinderCoordinate (r + 1) t) where
  Adj i j := (ringGrid (r + 1) t).Adj i j ∨ i ≠ j ∧ ∃ k : Fin 2,
    (i = toLex (0, left k) ∧ j = toLex (Fin.last r, right k)) ∨
      (j = toLex (0, left k) ∧ i = toLex (Fin.last r, right k))
  symm := ⟨by
    rintro i j (he | ⟨hne, k, he⟩)
    · exact Or.inl he.symm
    · exact Or.inr ⟨hne.symm, k, he.symm⟩⟩
  loopless := ⟨by
    rintro i (he | ⟨hne, -⟩)
    · exact he.ne rfl
    · exact hne rfl⟩

/-- KNTWbdtw Lemma 4.1, stated on the exact twelve-ring graph. -/
def KNTWbdtw_4_1 : Prop :=
  ∀ {t : ℕ}, 3 ≤ t → ∀ (left right : Fin 2 ↪ Fin t),
    IsMinor (clique 6) (linkedRingGrid 11 left right)

def firstCrossEnd (i : Fin 2) : Fin 4 := ⟨i.val, by have := i.isLt; omega⟩

def secondCrossEnd (i : Fin 2) : Fin 4 := ⟨2 + i.val, by have := i.isLt; omega⟩

def capRing (r : ℕ) (i : Fin 2) : Fin (r + 1) := if i = 0 then 0 else Fin.last r

/-- The ring grid with a pair of alternating chords on each end, as in
KNTWbdtw Lemma 8.1. The order of the chord ends is given separately. -/
def doubleCrossedRingGrid (r : ℕ) {t : ℕ} (ends : Fin 2 → Fin 4 → Fin t) :
    SimpleGraph (CylinderCoordinate (r + 1) t) where
  Adj i j := (ringGrid (r + 1) t).Adj i j ∨ i ≠ j ∧ ∃ (s p : Fin 2),
    (i = toLex (capRing r s, ends s (firstCrossEnd p)) ∧
      j = toLex (capRing r s, ends s (secondCrossEnd p))) ∨
    (j = toLex (capRing r s, ends s (firstCrossEnd p)) ∧
      i = toLex (capRing r s, ends s (secondCrossEnd p)))
  symm := ⟨by
    rintro i j (he | ⟨hne, s, p, he⟩)
    · exact Or.inl he.symm
    · exact Or.inr ⟨hne.symm, s, p, he.symm⟩⟩
  loopless := ⟨by
    rintro i (he | ⟨hne, -⟩)
    · exact he.ne rfl
    · exact hne rfl⟩

/-- KNTWbdtw Lemma 8.1 in the ordered rail coordinates. -/
def KNTWbdtw_8_1 : Prop :=
  ∀ {t r : ℕ}, 5 ≤ t → 16 ≤ r + 1 → ∀ ends : Fin 2 → Fin 4 → Fin t,
    (∀ s, StrictMono (ends s)) → IsMinor (clique 6) (doubleCrossedRingGrid r ends)

end Paper2
