module

public import Paper2.Surfaces.RootedPrefixes

/-! Selecting the witness edges for the linkage in Lemma 3.5. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem crossing_dart {a z : V} (p : G.Walk a z) (level : V → ℕ) {t : ℕ}
    (ha : level a < t) (hz : t ≤ level z) :
    ∃ e ∈ p.darts, level e.fst < t ∧ t ≤ level e.snd := by
  induction p with
  | nil => omega
  | @cons u v w h q ih =>
    by_cases hv : t ≤ level v
    · exact ⟨⟨(u,v),h⟩,by rw [Walk.darts_cons]; exact List.mem_cons_self,ha,hv⟩
    · obtain ⟨e,he,hlo,hhi⟩ := ih (by omega) hz
      exact ⟨e,by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ he,hlo,hhi⟩

/-- A path to a sufficiently high distance level supplies spaced witness
edges. The lower and upper endpoints of each edge are both separated
from the path's ends and from all endpoints of the other witness edges. -/
theorem spaced_edges_along_walk {a z : V} (p : G.Walk a z) (level : V → ℕ)
    {m gap step : ℕ} (hstep : ∀ ⦃u v⦄, G.Adj u v → level v ≤ level u + step)
    (hspan : level a + (m+1) * (gap + 2*step + 1) ≤ level z) :
    ∃ e : Fin m → G.Dart,
      (∀ i, e i ∈ p.darts ∧ level a + gap ≤ level (e i).fst ∧
        level (e i).fst < level (e i).snd ∧ level (e i).snd + gap ≤ level z) ∧
      ∀ i k, i < k → level (e i).snd + gap ≤ level (e k).fst := by
  let width := gap + 2*step + 1
  let threshold (i : Fin m) := level a + (i.val+1)*width
  have hstart (i : Fin m) : level a + width ≤ threshold i := by
    have h := Nat.mul_le_mul_right width (Nat.succ_pos i.val)
    exact Nat.add_le_add_left (by simpa only [Nat.one_mul] using h) _
  have hend (i : Fin m) : threshold i + width ≤ level z := by
    calc
      threshold i + width = level a + (i.val+2)*width := by dsimp [threshold]; ring
      _ ≤ level a + (m+1)*width := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by have := i.isLt; omega)) _
      _ ≤ level z := hspan
  have crossings (i : Fin m) :=
    crossing_dart p level (show level a < threshold i by
      have := hstart i
      dsimp [width] at this
      omega) (show threshold i ≤ level z by have := hend i; omega)
  choose e he hlo hhi using crossings
  have inc (i : Fin m) := hstep (e i).adj
  refine ⟨e,fun i => ⟨he i, ?_⟩,?_⟩
  · have h₁ := hstart i
    have h₂ := hend i
    have h₃ := inc i
    have h₄ := hlo i
    have h₅ := hhi i
    dsimp [width] at h₁ h₂
    omega
  · intro i k hik
    have hsep : threshold i + width ≤ threshold k := by
      calc
        threshold i + width = level a + (i.val+2)*width := by dsimp [threshold]; ring
        _ ≤ threshold k := Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (by have := Fin.lt_def.mp hik; omega)) _
    have h₁ := inc i
    have h₂ := inc k
    have h₃ := hlo i
    have h₄ := hhi k
    dsimp [width] at hsep
    omega

end Paper2.Surfaces
