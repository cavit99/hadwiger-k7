module

public import Paper2.CapShortenedCross

/-! The boundary order when the unique stationary endpoint is moved
to the side with at most one other endpoint. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph

variable {t m : ℕ}

def shiftToLeft (t : ℕ) (old : Fin 4 → Fin m) : Bool := decide (t ≤ (old 1).val)

def shifts (t : ℕ) (old : Fin 4 → Fin m) (i : Fin 4) : Prop :=
  if shiftToLeft t old then (old i).val < t else t ≤ (old i).val

instance (t : ℕ) (old : Fin 4 → Fin m) (i : Fin 4) : Decidable (shifts t old i) := by
  unfold shifts
  infer_instance

theorem unique_shift {old : Fin 4 → Fin m} (ordered : StrictMono old)
    {i j : Fin 4} (hi : i ≠ 3) (hj : j ≠ 3) (si : shifts t old i) (sj : shifts t old j) : i = j := by
  by_cases he : t ≤ (old 1).val
  · have hzero {k : Fin 4} (hk : shifts t old k) : k = 0 := by
      have h : (old k).val < t := by simpa [shifts,shiftToLeft,he] using hk
      by_contra hn
      have hj : (1 : Fin 4) ≤ k := Fin.pos_of_ne_zero hn
      have hk' : (old 1).val ≤ (old k).val := ordered.monotone hj
      omega
    exact (hzero si).trans (hzero sj).symm
  · have htwo {k : Fin 4} (hk : shifts t old k) (hne : k ≠ 3) : k = 2 := by
      have hs : t ≤ (old k).val := by simpa [shifts,shiftToLeft,he] using hk
      have hgt : (1 : Fin 4) < k := by
        by_contra! h
        have h' : (old k).val ≤ (old 1).val := ordered.monotone h
        omega
      apply Fin.ext
      have hk' := k.isLt
      have hne' : k.val ≠ 3 := fun h => hne (Fin.ext h)
      change 1 < k.val at hgt
      omega
    exact (htwo si hi).trans (htwo sj hj).symm

/-- The extra endpoint goes to the far contact, and the one retained
ordinary endpoint on that side, if present, goes to rail zero. -/
def relocatedEnd (t : ℕ) (ht : 2 ≤ t) (old : Fin 4 → Fin m)
    (ordinary : ∀ i, i ≠ 3 → (old i).val < t+t) (i : Fin 4) : Fin (t+t+0) :=
  if hi : i = 3 then
    if shiftToLeft t old then ⟨0,by omega⟩ else ⟨t+t-1,by omega⟩
  else
    if shifts t old i then
      if shiftToLeft t old then ⟨t-1,by omega⟩ else ⟨t,by omega⟩
    else ⟨(old i).val,ordinary i hi⟩

theorem relocatedEnd_order (ht : 2 ≤ t) (old : Fin 4 → Fin m) (ordered : StrictMono old)
    (ordinary : ∀ i, i ≠ 3 → (old i).val < t+t) :
    StrictMono (fun i => relocatedEnd t ht old ordinary (relocateRank (shiftToLeft t old) i)) := by
  have h₀ : (old 0).val < t + t := ordinary 0 (by decide)
  have h₁ : (old 1).val < t + t := ordinary 1 (by decide)
  have h₂ : (old 2).val < t + t := ordinary 2 (by decide)
  have h01 : (old 0).val < (old 1).val := ordered (by decide : (0 : Fin 4) < 1)
  have h12 : (old 1).val < (old 2).val := ordered (by decide : (1 : Fin 4) < 2)
  let e := fun i => relocatedEnd t ht old ordinary (relocateRank (shiftToLeft t old) i)
  have hs : shiftToLeft t old = true ↔ t ≤ (old 1).val := by simp [shiftToLeft]
  suffices h : e 0 < e 1 ∧ e 1 < e 2 ∧ e 2 < e 3 by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  by_cases hm : t ≤ (old 1).val
  · have shift : shiftToLeft t old = true := hs.mpr hm
    have z : (e 0).val = 0 := by simp [e,relocateRank,shift,show (0 : Fin 4) - 1 = 3 by decide,relocatedEnd]
    have y : (e 1).val = if (old 0).val < t then t - 1 else (old 0).val := by
      by_cases h : (old 0).val < t <;>
        simp [e,relocateRank,shift,relocatedEnd,shifts,h]
    have x : (e 2).val = (old 1).val := by
      simp [e,relocateRank,shift,show (2 : Fin 4) - 1 = 1 by decide,relocatedEnd,shifts,Nat.not_lt_of_ge hm]
    have w : (e 3).val = (old 2).val := by
      have h : ¬ (old 2).val < t := by omega
      simp [e,relocateRank,shift,show (3 : Fin 4) - 1 = 2 by decide,relocatedEnd,shifts,h]
    simp only [Fin.lt_def,z,y,x,w]
    by_cases h : (old 0).val < t <;> simp [h] <;> omega
  · have shift : shiftToLeft t old = false := Bool.eq_false_iff.mpr (fun h => hm (hs.mp h))
    have z : (e 0).val = (old 0).val := by
      have h : ¬ t ≤ (old 0).val := by omega
      simp [e,relocateRank,shift,relocatedEnd,shifts,h]
    have y : (e 1).val = (old 1).val := by simp [e,relocateRank,shift,relocatedEnd,shifts,hm]
    have x : (e 2).val = if t ≤ (old 2).val then t else (old 2).val := by
      by_cases h : t ≤ (old 2).val <;> simp [e,relocateRank,shift,relocatedEnd,shifts,h]
    have w : (e 3).val = t+t-1 := by simp [e,relocateRank,shift,relocatedEnd]
    simp only [Fin.lt_def,z,y,x,w]
    by_cases h : t ≤ (old 2).val <;> simp [h] <;> omega

end Paper2.CapModels
