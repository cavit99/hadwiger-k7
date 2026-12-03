module

public import Paper2.HighTangle.CleanDiscLayout

@[expose] public section

namespace Paper2.HighTangle

/-- A common wall can contain any number of congruent holes with nested
working rectangles and a reserved horizontal row beside each hole. The
horizontal translations preserve the brick parity. -/
theorem exists_receiver_multihole_layout (copies rings q protectedVertices : ℕ) :
    ∃ (n : ℕ) (base : WallRectangle n) (hole : Fin copies → WallRectangle n)
      (working : Fin copies → Fin rings → WallRectangle n)
      (shift start : Fin copies → ℕ),
      base.left + 3 + 2 * q < base.right ∧
      (∀ c, Even (shift c) ∧ (hole c).left = base.left + shift c ∧
        (hole c).right = base.right + shift c ∧ (hole c).bottom = base.bottom ∧ (hole c).top = base.top) ∧
      (∀ c i, (working c i).contains (hole c) ∧ (hole c).top.val + 1 < (working c i).top.val ∧
        (working c i).left + 1 < start c ∧ start c + protectedVertices - 1 < (hole c).left) ∧
      (∀ c ⦃i j⦄, i < j → (working c i).contains (working c j)) ∧
      ∀ ⦃a b⦄, a < b →
        (hole a).right + 1 < (hole b).left ∧
        ∀ i j, (working a i).right + 1 < (working b j).left := by
  let width := 2 * q + 12
  let pitch := 4 * rings + 2 * protectedVertices + 2 * width + 30
  let n := (copies + 1) * pitch
  let shift (c : Fin copies) := c.val * pitch
  let start (c : Fin copies) := shift c + 2 * rings + 4
  have hp : pitch ≤ n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right pitch (Nat.succ_pos copies)
  have pitchSize : 2 * rings + protectedVertices + width + 12 < pitch := by
    dsimp [pitch]
    omega
  have colSize (c : Fin copies) : shift c + pitch ≤ n := by
    change c.val * pitch + pitch ≤ (copies + 1) * pitch
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right pitch (by have := c.isLt; omega)
  let b : Fin n := ⟨rings + 2, by omega⟩
  let t : Fin n := ⟨rings + 5, by omega⟩
  let makeHole (x : ℕ) (hx : x + pitch ≤ n) : WallRectangle n :=
    { left := x + 2 * rings + protectedVertices + 6
      right := x + 2 * rings + protectedVertices + 6 + width
      bottom := b
      top := t
      width := by dsimp [width]; omega
      right_bound := by omega
      inside_height := by change rings + 2 + 1 < rings + 5; omega
      above := by change rings + 5 + 1 < n; omega }
  let base := makeHole 0 (by simpa only [zero_add] using hp)
  let hole (c : Fin copies) := makeHole (shift c) (colSize c)
  let working (c : Fin copies) (i : Fin rings) : WallRectangle n := by
    have cap := i.isLt
    have cs := colSize c
    refine ⟨shift c + 2 * i.val + 2, shift c + (pitch - (2 * i.val + 4)),
      ⟨i.val + 1, by omega⟩, ⟨2 * rings + 12 - i.val, by omega⟩, ?_, ?_, ?_, ?_⟩
    · dsimp [pitch]
      omega
    · omega
    · change i.val + 1 + 1 < 2 * rings + 12 - i.val
      omega
    · change 2 * rings + 12 - i.val + 1 < n
      omega
  refine ⟨n, base, hole, working, shift, start, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [base, makeHole, width]
    omega
  · intro c
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · have e : Even pitch := ⟨2 * rings + protectedVertices + width + 15, by dsimp [pitch]; omega⟩
      exact e.mul_left _
    · dsimp [hole, base, makeHole]
      omega
    · dsimp [hole, base, makeHole]
      omega
  · intro c i
    have cap := i.isLt
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp [working, hole, makeHole]
      omega
    · dsimp [working, hole, makeHole, pitch]
      omega
    · change i.val + 1 < rings + 2
      omega
    · change rings + 5 < 2 * rings + 12 - i.val
      omega
    · change rings + 5 + 1 < 2 * rings + 12 - i.val
      omega
    · dsimp [working, start]
      omega
    · dsimp [hole, makeHole, start]
      omega
  · intro c i j hij
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hij
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [working]
      omega
    · dsimp [working, pitch]
      omega
    · change i.val + 1 < j.val + 1
      omega
    · change 2 * rings + 12 - j.val < 2 * rings + 12 - i.val
      omega
  · intro a b hab
    have h : shift a + pitch ≤ shift b := by
      change a.val * pitch + pitch ≤ b.val * pitch
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right pitch hab
    refine ⟨?_, ?_⟩
    · dsimp [hole, makeHole]
      omega
    · intro i j
      dsimp [working]
      omega

end Paper2.HighTangle
