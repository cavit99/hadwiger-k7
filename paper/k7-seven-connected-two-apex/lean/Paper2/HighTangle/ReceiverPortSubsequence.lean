module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Paper2.HighTangle

private theorem receiver_snoc_strictMono {A : Type} [LinearOrder A] {k : ℕ}
    {f : Fin (k + 1) → A} (mono : StrictMono f) {x : A} (last : f (Fin.last k) < x) :
    StrictMono (Fin.snoc f x) := by
  intro i j h
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt h)
  rcases j.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
  · simpa only [Fin.snoc_castSucc] using mono (Fin.castSucc_lt_castSucc_iff.1 h)
  · rw [Fin.snoc_castSucc, Fin.snoc_last]
    exact (mono.monotone (Fin.le_last i)).trans_lt last

private theorem receiver_port_heights {A : Type} [LinearOrder A] {n k : ℕ}
    (f : Fin n → A)
    (short : ¬ ∃ g : Fin (k + 1) → Fin n, StrictMono g ∧ StrictMono (f ∘ g)) :
    ∃ h : Fin n → Fin k, ∀ ⦃i j⦄, i < j → f i < f j → h i < h j := by
  classical
  let grows (i : Fin n) (m : ℕ) :=
    ∃ g : Fin (m + 1) → Fin n, StrictMono g ∧ StrictMono (f ∘ g) ∧ g (Fin.last m) = i
  have limited (i : Fin n) (m : ℕ) (hm : grows i m) : m < k := by
    by_contra! bad
    obtain ⟨g, hg, hf, _⟩ := hm
    let restrict := Fin.castLE (Nat.succ_le_succ bad)
    exact short ⟨g ∘ restrict, hg.comp (Fin.strictMono_castLE _), hf.comp (Fin.strictMono_castLE _)⟩
  let choices (i : Fin n) := (Finset.range k).filter (grows i)
  have member (i : Fin n) (m : ℕ) : m ∈ choices i ↔ grows i m := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨limited i m h, h⟩⟩
  have nonempty (i : Fin n) : (choices i).Nonempty := by
    refine ⟨0, (member i 0).2 ⟨fun _ => i, ?_, ?_, rfl⟩⟩ <;>
      (intro x y h; change x.val < y.val at h; omega)
  let height (i : Fin n) := (choices i).max' (nonempty i)
  have valid (i : Fin n) : height i ∈ choices i := Finset.max'_mem _ _
  let rank (i : Fin n) : Fin k := ⟨height i, limited i _ ((member i _).1 (valid i))⟩
  refine ⟨rank, ?_⟩
  intro i j order rises
  obtain ⟨g, hg, hf, endAt⟩ := (member i _).1 (valid i)
  have higher : grows j (height i + 1) := by
    let next : Fin (height i + 1 + 1) → Fin n := Fin.snoc (α := fun _ => Fin n) g j
    refine ⟨next, receiver_snoc_strictMono hg (endAt.symm ▸ order), ?_, Fin.snoc_last _ _⟩
    have eq : f ∘ next = Fin.snoc (f ∘ g) (f j) := by
      funext t
      rcases t.eq_castSucc_or_eq_last with ⟨t, rfl⟩ | rfl <;>
        simp only [next, Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last]
    rw [eq]
    apply receiver_snoc_strictMono hf
    change f (g (Fin.last (height i))) < f j
    rwa [endAt]
  change height i < height j
  exact Nat.lt_of_succ_le (Finset.le_max' _ _ ((member j _).2 higher))

/-- A sufficiently large planted set of outlets has a subsequence whose
boundary order agrees, up to reversal, with the assigned slot order. -/
theorem receiver_port_monotone_subsequence {A : Type} [LinearOrder A] {n k : ℕ}
    (large : k * k < n) (f : Fin n → A) (injective : Function.Injective f) :
    ∃ g : Fin (k + 1) ↪ Fin n, StrictMono g ∧ (StrictMono (f ∘ g) ∨ StrictAnti (f ∘ g)) := by
  classical
  by_cases hk : k = 0
  · subst k
    let g : Fin (0 + 1) → Fin n := fun _ => ⟨0, by omega⟩
    have mono : StrictMono g := by
      intro i j h
      change i.val < j.val at h
      omega
    refine ⟨⟨g, mono.injective⟩, mono, Or.inl ?_⟩
    intro i j h
    change i.val < j.val at h
    omega
  by_contra fails
  have noOrd : ¬ ∃ g : Fin (k + 1) → Fin n, StrictMono g ∧ StrictMono (f ∘ g) := by
    rintro ⟨g, hg, hs⟩
    exact fails ⟨⟨g, hg.injective⟩, hg, Or.inl hs⟩
  have noRev : ¬ ∃ g : Fin (k + 1) → Fin n, StrictMono g ∧ StrictMono (OrderDual.toDual ∘ f ∘ g) := by
    rintro ⟨g, hg, hs⟩
    exact fails ⟨⟨g, hg.injective⟩, hg, Or.inr (fun _ _ h => hs h)⟩
  obtain ⟨up, grows⟩ := receiver_port_heights f noOrd
  obtain ⟨down, falls⟩ := receiver_port_heights (A := Aᵒᵈ) (OrderDual.toDual ∘ f) noRev
  let paired (i : Fin n) := (up i, down i)
  have distinct ⦃i j : Fin n⦄ (h : i < j) : paired i ≠ paired j := by
    rcases lt_or_gt_of_ne (injective.ne h.ne) with lt | gt
    · exact fun eq => (grows h lt).ne (congrArg Prod.fst eq)
    · exact fun eq => (falls h gt).ne (congrArg Prod.snd eq)
  have pairInj : Function.Injective paired := by
    intro i j eq
    by_contra ne
    exact (lt_or_gt_of_ne ne).elim (fun h => distinct h eq) (fun h => distinct h eq.symm)
  have count := Fintype.card_le_of_injective paired pairInj
  simp only [Fintype.card_fin, Fintype.card_prod] at count
  exact large.not_ge count

end Paper2.HighTangle
