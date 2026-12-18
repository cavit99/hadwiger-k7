import PaperFour.RepeatCut

namespace PaperFour.SimpleOdd
open C21 C21.Graph Finset
open scoped Classical
theorem simple_odd : ∀ (V : Type) (F : SimpleGraph V) (n : ℕ) (z : ℕ → V), Odd n → z n = z 0 → (∀ i, i < n → F.Adj (z i) (z (i+1))) → (∀ m : ℕ, ∀ w : ℕ → V, Odd m → w m = w 0 → (∀ i, i < m → F.Adj (w i) (w (i+1))) → n ≤ m) → Function.Injective (fun i : Fin n => z i.val) := by
  intro V F n z hn hz hadj hmin i j hij
  have noRepeat (a b : Fin n) (hab : a.val < b.val)
      (heq : z a.val = z b.val) : False := by
    obtain ⟨m, w, hm, hw, hwalk, hlt⟩ :=
      PaperFour.RepeatCut.repeat_cut V F n z hn hz hadj a.val b.val hab b.isLt heq
    exact (not_lt_of_ge (hmin m w hm hw hwalk)) hlt
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (noRepeat i j hlt hij).elim
  · exact Fin.ext heq
  · exact (noRepeat j i hgt hij.symm).elim

end PaperFour.SimpleOdd

#print axioms PaperFour.SimpleOdd.simple_odd
