module

public import Paper2.SectionLocality

/-! Order-preserving movements of occupied positions in a path of rails. -/

@[expose] public section

namespace Paper2.PathRailShifts

open Set
open scoped BigOperators

variable {p t : ℕ}

abbrev Positions (p t : ℕ) := Fin p ↪o Fin t

/-- Move one occupied position to an adjacent vacancy, or keep all
positions. Injectivity of the new placement certifies vacancy. -/
inductive Move : Positions p t → Positions p t → Prop where
  | stay (s) : Move s s
  | slide {s d : Positions p t} (i : Fin p)
      (next : (s i).val + 1 = (d i).val ∨ (d i).val + 1 = (s i).val)
      (rest : ∀ j, j ≠ i → d j = s j) : Move s d

/-- One placement per transverse section, in longitudinal order. -/
inductive Route : ℕ → Positions p t → Positions p t → Prop where
  | nil (s) : Route 0 s s
  | step {m s d e} : Move s d → Route m d e → Route (m + 1) s e

theorem Move.reverse {s d : Positions p t} (h : Move s d) : Move d s := by
  cases h with
  | stay => exact .stay _
  | slide i next rest => exact .slide i next.symm (fun j hj => (rest j hj).symm)

theorem Route.append {m n : ℕ} {s d e : Positions p t}
    (h : Route m s d) (h' : Route n d e) : Route (m + n) s e := by
  induction h with
  | nil _ => simpa only [Nat.zero_add] using h'
  | step h r ih =>
    simpa only [Nat.succ_add] using (Route.step h (ih h'))

theorem Route.reverse {m : ℕ} {s d : Positions p t} (h : Route m s d) : Route m d s := by
  induction h with
  | nil _ => exact .nil _
  | step h r ih => exact ih.append (.step h.reverse (.nil _))

theorem Route.idle (s : Positions p t) (n : ℕ) : Route n s s := by
  induction n with
  | zero => exact .nil s
  | succ n ih => exact .step (.stay s) ih

theorem Route.pad {m n : ℕ} {s d : Positions p t} (h : Route m s d) (hle : m ≤ n) : Route n s d := by
  have r := h.append (Route.idle d (n - m))
  rwa [Nat.add_sub_of_le hle] at r

def bottom (h : p ≤ t) : Positions p t := Fin.castLEOrderEmb h

theorem position_ge_index (s : Positions p t) (i : Fin p) : i.val ≤ (s i).val := by
  cases p with
  | zero => exact i.elim0
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := s.strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
      change (s j.castSucc).val < (s j.succ).val at h
      change j.val ≤ (s j.castSucc).val at ih
      exact Nat.succ_le_of_lt (ih.trans_lt h)

def weight (s : Positions p t) : ℕ := ∑ i, (s i).val

theorem weight_le (s : Positions p t) (ht : p ≤ t) : weight s ≤ t * t := by
  unfold weight
  calc
    (∑ i, (s i).val) ≤ ∑ _ : Fin p, t := Finset.sum_le_sum (fun i _ => (s i).isLt.le)
    _ = p * t := by simp
    _ ≤ t * t := Nat.mul_le_mul_right _ ht

private theorem step_toward_bottom (ht : p ≤ t) (s : Positions p t) (hne : s ≠ bottom ht) :
    ∃ d, Move s d ∧ weight d + 1 = weight s := by
  classical
  let bad := Finset.univ.filter (fun i : Fin p => i.val < (s i).val)
  have nonempty : bad.Nonempty := by
    by_contra h
    apply hne
    ext i
    apply le_antisymm
    · by_contra hn
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hn⟩⟩
    · exact position_ge_index s i
  let i := bad.min' nonempty
  have above : i.val < (s i).val := (Finset.mem_filter.mp (bad.min'_mem nonempty)).2
  have smaller (j : Fin p) (hj : j < i) : (s j).val = j.val := by
    apply le_antisymm _ (position_ge_index s j)
    by_contra hn
    exact (not_le_of_gt hj) (bad.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hn⟩))
  let vacant : Fin t := ⟨(s i).val - 1, (Nat.sub_le _ _).trans_lt (s i).isLt⟩
  let f (j : Fin p) := if j = i then vacant else s j
  have hfn : StrictMono f := by
    intro j k hjk
    by_cases hj : j = i
    · have hk : k ≠ i := fun he => hjk.ne (hj.trans he.symm)
      simp only [f, ite_eq_left hj, ite_eq_right hk]
      exact ((Nat.sub_le _ _ : vacant.val ≤ (s i).val)).trans_lt (s.strictMono (hj ▸ hjk))
    · by_cases hk : k = i
      · simp only [f, ite_eq_right hj, ite_eq_left hk]
        have hji : j < i := hk ▸ hjk
        have eq := smaller j hji
        change j.val < i.val at hji
        change (s j).val < (s i).val - 1
        omega
      · simpa only [f, ite_eq_right hj, ite_eq_right hk] using s.strictMono hjk
  let d : Positions p t := OrderEmbedding.ofStrictMono f hfn
  have rest (j : Fin p) (hj : j ≠ i) : d j = s j := by
    change f j = _
    simp [f, hj]
  have at_i : (d i).val + 1 = (s i).val := by
    change (f i).val + 1 = (s i).val
    simp only [f, ite_true]
    change (s i).val - 1 + 1 = (s i).val
    omega
  refine ⟨d, .slide i (Or.inr at_i) rest, ?_⟩
  have er : (∑ j ∈ (Finset.univ.erase i), (d j).val) =
      ∑ j ∈ (Finset.univ.erase i), (s j).val := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [rest j (Finset.ne_of_mem_erase hj)]
  have h₁ := Finset.sum_erase_add Finset.univ (fun j => (d j).val) (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add Finset.univ (fun j => (s j).val) (Finset.mem_univ i)
  unfold weight
  omega

/-- Packing an ordered set of occupied positions to the bottom uses at
most its initial sum of rail indices. -/
theorem pack_bottom (ht : p ≤ t) (s : Positions p t) :
    ∃ m ≤ weight s, Route m s (bottom ht) := by
  generalize he : weight s = w
  induction w using Nat.strong_induction_on generalizing s with
  | h w ih =>
    by_cases h : s = bottom ht
    · subst s
      exact ⟨0, Nat.zero_le _, .nil _⟩
    · obtain ⟨d, move, diff⟩ := step_toward_bottom ht s h
      obtain ⟨m, hm, r⟩ := ih (weight d) (by omega) d rfl
      exact ⟨m + 1, by omega, .step move r⟩

/-- Shift from one increasing placement to any other in at most
`2t²` sections, and keep the placement in spare sections. -/
theorem route_bound (ht : p ≤ t) (s d : Positions p t) : Route (2 * t ^ 2) s d := by
  obtain ⟨m, hm, h⟩ := pack_bottom ht s
  obtain ⟨n, hn, h'⟩ := pack_bottom ht d
  have hs := hm.trans (weight_le s ht)
  have hd := hn.trans (weight_le d ht)
  apply (h.append h'.reverse).pad
  rw [pow_two]
  omega

end Paper2.PathRailShifts
