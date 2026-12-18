import PaperFour.SimpleOdd

namespace PaperFour.OddLength
open C21 C21.Graph Finset
open scoped Classical
theorem odd_length : ∀ (V : Type) (F : SimpleGraph V) (n : ℕ) (z : ℕ → V), Odd n → z n = z 0 → (∀ i, i < n → F.Adj (z i) (z (i+1))) → (∀ m : ℕ, ∀ w : ℕ → V, Odd m → w m = w 0 → (∀ i, i < m → F.Adj (w i) (w (i+1))) → n ≤ m) → (∀ a b c : V, F.Adj a b → F.Adj b c → ¬ F.Adj c a) → ∀ [Fintype V], Fintype.card V = 7 → n = 5 ∨ n = 7 := by
  intro V F n z hn hz hadj hmin htri inst hcard
  have hinj : Function.Injective (fun i : Fin n => z i.val) :=
    PaperFour.SimpleOdd.simple_odd V F n z hn hz hadj hmin
  have hle : n ≤ 7 := by
    simpa only [Fintype.card_fin, hcard] using
      Fintype.card_le_of_injective (fun i : Fin n => z i.val) hinj
  have hne₁ : n ≠ 1 := by
    intro h
    have h01 : F.Adj (z 0) (z 1) := hadj 0 (by omega)
    have hclose : z 1 = z 0 := by simpa only [h] using hz
    rw [hclose] at h01
    have hirr := F.loopless
    rcases hirr with ⟨hirr⟩
    exact @hirr (z 0) h01
  have hne₃ : n ≠ 3 := by
    intro h
    have h01 : F.Adj (z 0) (z 1) := hadj 0 (by omega)
    have h12 : F.Adj (z 1) (z 2) := hadj 1 (by omega)
    have h20 : F.Adj (z 2) (z 3) := hadj 2 (by omega)
    have hclose : z 3 = z 0 := by simpa only [h] using hz
    rw [hclose] at h20
    exact htri (z 0) (z 1) (z 2) h01 h12 h20
  obtain ⟨k, hk⟩ := hn
  omega

end PaperFour.OddLength

#print axioms PaperFour.OddLength.odd_length
