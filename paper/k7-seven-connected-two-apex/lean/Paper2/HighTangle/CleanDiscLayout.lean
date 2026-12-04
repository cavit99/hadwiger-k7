module

public import Paper2.HighTangle.CleanDiscWall

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Set SimpleGraph

/-- An enclosure rectangle with room for alternating top-side detours. -/
structure WallRectangle (n : ℕ) where
  left : ℕ
  right : ℕ
  bottom : Fin n
  top : Fin n
  width : left + 8 < right
  right_bound : right + 1 < 2 * n + 1
  inside_height : bottom.val + 1 < top.val
  above : top.val + 1 < n

/-- The lattice points strictly inside the boundary bands of a rectangle. -/
def WallRectangle.interior {n : ℕ} (R : WallRectangle n) : Set (WallVertex n) :=
  {v | R.left + 1 < v.1.val ∧ v.1.val < R.right ∧ R.bottom < v.2 ∧ v.2 < R.top}

/-- The boundary bands of an inner rectangle lie strictly inside the outer
rectangle. -/
def WallRectangle.contains {n : ℕ} (outer inner : WallRectangle n) : Prop :=
  outer.left + 1 < inner.left ∧ inner.right + 1 < outer.right ∧
  outer.bottom < inner.bottom ∧ inner.top < outer.top

theorem WallRectangle.alternating_feet {n : ℕ} (R : WallRectangle n) :
    ∃ a : ℕ, R.left + 1 < a ∧ a + 3 < R.right ∧ Even (a + R.top.val) := by
  by_cases h : Even (R.left + 2 + R.top.val)
  · exact ⟨R.left + 2, by omega, by have := R.width; omega, h⟩
  · refine ⟨R.left + 3, by omega, by have := R.width; omega, ?_⟩
    rw [show R.left + 3 + R.top.val = R.left + 2 + R.top.val + 1 by omega, Nat.even_add_one]
    exact h

/-- Arbitrarily many copies of nested working rectangles and guarded
subwalls fit into one finite wall. The guards in a copy lie inside every
working rectangle of that copy, and the copies have disjoint column ranges. -/
theorem exists_wall_enclosure_layout (copies layers guards width : ℕ) :
    ∃ (n : ℕ) (working : Fin copies → Fin layers → WallRectangle n)
      (guard : Fin copies → Fin guards → WallRectangle n),
      (∀ c ⦃i j⦄, i < j → (working c i).contains (working c j)) ∧
      (∀ c i j, (working c i).contains (guard c j)) ∧
      (∀ c ⦃i j⦄, i < j → (guard c i).right + 1 < (guard c j).left) ∧
      (∀ ⦃a b⦄, a < b → ∀ i j, (working a i).right + 1 < (working b j).left) ∧
      ∀ c j, ∃ f : sphereWallSimpleGraph width ↪g sphereWallSimpleGraph n,
        range f ⊆ (guard c j).interior := by
  let pitch := 2 * width + 12
  let span := 4 * layers + (guards + 1) * pitch + 12
  let n := (copies + 1) * span
  let base (i : Fin copies) := i.val * span
  let start (c : Fin copies) (i : Fin guards) := base c + 2 * layers + 5 + i.val * pitch
  have hpitch : pitch ≤ (guards + 1) * pitch := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right pitch (Nat.succ_pos guards)
  have hpitch_pos : 12 ≤ pitch := by dsimp [pitch]; omega
  have hspan : span ≤ n := by
    simpa only [n, Nat.one_mul] using Nat.mul_le_mul_right span (Nat.succ_pos copies)
  have hvroom : 2 * layers + width + 10 < n := by
    dsimp [span, pitch] at hpitch hspan
    omega
  have hbase (c : Fin copies) : base c + span ≤ n := by
    change c.val * span + span ≤ (copies + 1) * span
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right span (by have := c.isLt; omega)
  have hstart (c : Fin copies) (i : Fin guards) : start c i + 2 * width + 8 ≤
      base c + 2 * layers + guards * pitch + 1 := by
    have hi : (i.val + 1) * pitch ≤ guards * pitch := Nat.mul_le_mul_right pitch i.isLt
    rw [Nat.succ_mul] at hi
    dsimp [start, pitch] at hi ⊢
    omega
  have hp (c : Fin copies) (i : Fin guards) : start c i + 2 * width + 8 < base c + span := by
    have h := hstart c i
    dsimp [span]
    rw [show (guards + 1) * pitch = guards * pitch + pitch from Nat.succ_mul guards pitch]
    omega
  let working (c : Fin copies) (i : Fin layers) : WallRectangle n := by
    have hi := i.isLt
    have hc := hbase c
    refine ⟨base c + 2 * i.val + 2, base c + (span - (2 * i.val + 4)),
      ⟨i.val + 1, by omega⟩, ⟨2 * layers + width + 9 - i.val, by omega⟩, ?_, ?_, ?_, ?_⟩
    · dsimp [span]
      omega
    · omega
    · change i.val + 1 + 1 < 2 * layers + width + 9 - i.val
      omega
    · change 2 * layers + width + 9 - i.val + 1 < n
      omega
  let guard (c : Fin copies) (i : Fin guards) : WallRectangle n := by
    have hc := hbase c
    have hs := hp c i
    refine ⟨start c i, start c i + (2 * width + 9),
      ⟨layers + 2, by omega⟩, ⟨layers + width + 7, by omega⟩, by omega, by omega, ?_, ?_⟩
    · change layers + 2 + 1 < layers + width + 7
      omega
    · change layers + width + 7 + 1 < n
      omega
  refine ⟨n, working, guard, ?_, ?_, ?_, ?_, ?_⟩
  · intro c i j hij
    have h : i.val < j.val := hij
    have hj := j.isLt
    dsimp [WallRectangle.contains, working]
    change base c + 2 * i.val + 2 + 1 < base c + 2 * j.val + 2 ∧ _ ∧
      i.val + 1 < j.val + 1 ∧ 2 * layers + width + 9 - j.val < 2 * layers + width + 9 - i.val
    dsimp [span]
    omega
  · intro c i j
    have h := hstart c j
    have hi := i.isLt
    dsimp [WallRectangle.contains, working, guard]
    change _ ∧ _ ∧ i.val + 1 < layers + 2 ∧ layers + width + 7 < 2 * layers + width + 9 - i.val
    dsimp [span, start] at h ⊢
    rw [show (guards + 1) * pitch = guards * pitch + pitch from Nat.succ_mul guards pitch]
    dsimp [pitch] at h ⊢
    omega
  · intro c i j hij
    have h : (i.val + 1) * pitch ≤ j.val * pitch := Nat.mul_le_mul_right pitch hij
    rw [Nat.succ_mul] at h
    dsimp [guard, start, pitch] at h ⊢
    omega
  · intro a b hab i j
    have h : (a.val + 1) * span ≤ b.val * span := Nat.mul_le_mul_right span hab
    rw [Nat.succ_mul] at h
    dsimp [working, base]
    omega
  · intro c i
    let x := if Even (start c i + 2 + (layers + 4)) then start c i + 2 else start c i + 3
    have hx : start c i + 2 ≤ x ∧ x ≤ start c i + 3 := by dsimp [x]; split <;> omega
    have hEven : Even (x + (layers + 4)) := by
      dsimp [x]
      split <;> rename_i h
      · exact h
      · rw [show start c i + 3 + (layers + 4) = start c i + 2 + (layers + 4) + 1 by omega,
          Nat.even_add_one]
        exact h
    have hright := (guard c i).right_bound
    change start c i + (2 * width + 9) + 1 < 2 * n + 1 at hright
    obtain ⟨f, hf⟩ := wall_translate_embedding (n := n) (m := width) (a := x) (b := layers + 4)
      (by omega) (by omega) hEven
    refine ⟨f, ?_⟩
    rintro _ ⟨v, rfl⟩
    change start c i + 1 < (f v).1.val ∧ (f v).1.val < start c i + (2 * width + 9) ∧
      layers + 2 < (f v).2.val ∧ (f v).2.val < layers + width + 7
    rw [(hf v).1, (hf v).2]
    have := v.1.isLt
    have := v.2.isLt
    omega

end Paper2.HighTangle
