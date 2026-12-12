import SevenColour.ExtensionCheck
import SevenColour.Bridge

namespace SevenColour.Census

structure Admissible (n g m : ℕ) : Prop where
  four : count n m.testBit ≤ 4
  largest : ∀ p < n, count (n+1) (extension n g m p) ≤ count n m.testBit
  union : ∀ i j, i < j → j ≤ n → extension n g m i j = true →
    count (n+1) (fun k => extension n g m i k || extension n g m j k) ≤ 6
  mixed : ∀ a b c, monochrome n g m a b c = false

variable {n g m : ℕ} {next : List ℕ}

theorem step (covered : CoveredStep n g next.toArray) (bound : m < 2^n)
    (ok : Admissible n g m) :
    ∃ child ∈ next, ∃ w, relabel n g m child w = true := by
  obtain ⟨row,eq⟩ := covered
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp eq
  have l : row.length = 2^n := by simpa using len
  have lt : m < ((List.range (2^n)).zip row).length := by simp [l,bound]
  have test := List.all_eq_true.mp all _ (List.getElem_mem lt)
  simp only [List.getElem_zip,List.getElem_range] at test
  unfold check at test
  dsimp only at test
  split at test
  · exact (not_lt_of_ge ok.four (of_decide_eq_true test)).elim
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    exact (not_lt_of_ge (ok.largest _ test.1) test.2).elim
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    exact (not_lt_of_ge (ok.union _ _ test.1.1.1 test.1.1.2 test.1.2) test.2).elim
  · rw [ok.mixed] at test
    contradiction
  split at test
  · contradiction
  rename_i child lookup
  exact ⟨child,by simpa using Array.mem_of_getElem? lookup,_,test⟩

theorem permutation {child w : ℕ} (check : relabel n g m child w = true) :
    ∃ f : Fin (n+1) ≃ Fin (n+1), ∀ i j : Fin (n+1),
      extension n g m i j = bit child (f i) (f j) := by
  have all (i : Fin (n+1)) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp check i.val (List.mem_range.mpr i.isLt))
  let f (i : Fin (n+1)) : Fin (n+1) := ⟨perm w i, Nat.lt_succ_of_le (of_decide_eq_true (all i).1)⟩
  have pairs (i j : Fin (n+1)) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (all i).2 j.val (List.mem_range.mpr j.isLt))
  have inj : Function.Injective f := by
    intro i j eq
    have e : perm w i = perm w j := congrArg Fin.val eq
    have b := (pairs i j).1
    simp [e] at b
    exact Fin.ext b
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,
    fun i j => eq_of_beq ((pairs i j).2)⟩

#print axioms step
#print axioms permutation
end SevenColour.Census
