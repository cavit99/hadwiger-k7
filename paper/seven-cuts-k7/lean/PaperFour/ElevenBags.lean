import PaperFour

namespace PaperFour.ElevenBags
open C21 C21.Graph Finset
open scoped Classical
theorem eleven_bags : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (X Y Z R : Finset (Fin G.n)), ((∀ i, t i ∈ M i) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j))) → ((X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, Disjoint (M i) X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, Disjoint (M i) Y)) ∧ (Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i, Disjoint (M i) Z)) ∧ (R.Nonempty ∧ (∀ u ∈ R, ∀ v ∈ R, Within G.graph (fun z => z ∈ R) u v) ∧ (∀ i, Disjoint (M i) R)) ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint X R ∧ Disjoint Y Z ∧ Disjoint Y R ∧ Disjoint Z R) → let B := fun i : Fin 11 => if h : i.val < 7 then M ⟨i.val,h⟩ else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else R; (∀ i, (B i).Nonempty) ∧ (∀ i, (∀ u ∈ (B i), ∀ v ∈ (B i), Within G.graph (fun z => z ∈ (B i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  intro G t M X Y Z R hM hExtra
  rcases hM with ⟨ht, hMc, hMd⟩
  rcases hExtra with
    ⟨⟨hX, hXc, hMX⟩, ⟨hY, hYc, hMY⟩, ⟨hZ, hZc, hMZ⟩, ⟨hR, hRc, hMR⟩,
      hXY, hXZ, hXR, hYZ, hYR, hZR⟩
  let B := fun i : Fin 11 =>
    if h : i.val < 7 then M ⟨i.val, h⟩
    else if i.val = 7 then X else if i.val = 8 then Y else if i.val = 9 then Z else R
  change (∀ i, (B i).Nonempty) ∧
    (∀ i, ∀ u ∈ B i, ∀ v ∈ B i, Within G.graph (fun z => z ∈ B i) u v) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j))
  have bM (i : Fin 11) (hi : i.val < 7) : B i = M ⟨i.val, hi⟩ := by
    simp [B, hi]
  have bX (i : Fin 11) (hi : i.val = 7) : B i = X := by
    have hn : ¬ i.val < 7 := by omega
    simp [B, hn, hi]
  have bY (i : Fin 11) (hi : i.val = 8) : B i = Y := by
    have hn : ¬ i.val < 7 := by omega
    have h7 : i.val ≠ 7 := by omega
    simp [B, hn, h7, hi]
  have bZ (i : Fin 11) (hi : i.val = 9) : B i = Z := by
    have hn : ¬ i.val < 7 := by omega
    have h7 : i.val ≠ 7 := by omega
    have h8 : i.val ≠ 8 := by omega
    simp [B, hn, h7, h8, hi]
  have bR (i : Fin 11) (hi : i.val = 10) : B i = R := by
    have hn : ¬ i.val < 7 := by omega
    have h7 : i.val ≠ 7 := by omega
    have h8 : i.val ≠ 8 := by omega
    have h9 : i.val ≠ 9 := by omega
    simp [B, hn, h7, h8, h9]
  have late (i : Fin 11) (hi : ¬ i.val < 7) :
      i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by
    have hb := i.isLt
    omega
  have bags (i : Fin 11) : (B i).Nonempty ∧
      (∀ u ∈ B i, ∀ v ∈ B i, Within G.graph (fun z => z ∈ B i) u v) := by
    by_cases hi : i.val < 7
    · rw [bM i hi]
      exact ⟨⟨t ⟨i.val, hi⟩, ht ⟨i.val, hi⟩⟩, hMc ⟨i.val, hi⟩⟩
    · rcases late i hi with h7 | h8 | h9 | h10
      · rw [bX i h7]
        exact ⟨hX, hXc⟩
      · rw [bY i h8]
        exact ⟨hY, hYc⟩
      · rw [bZ i h9]
        exact ⟨hZ, hZc⟩
      · rw [bR i h10]
        exact ⟨hR, hRc⟩
  have ordered (i j : Fin 11) (hij : i.val < j.val) : Disjoint (B i) (B j) := by
    by_cases hi : i.val < 7
    · rw [bM i hi]
      by_cases hj : j.val < 7
      · rw [bM j hj]
        apply hMd
        intro he
        have hv : i.val = j.val := congrArg (fun k : Fin 7 => k.val) he
        omega
      · rcases late j hj with h7 | h8 | h9 | h10
        · rw [bX j h7]
          exact hMX _
        · rw [bY j h8]
          exact hMY _
        · rw [bZ j h9]
          exact hMZ _
        · rw [bR j h10]
          exact hMR _
    · have hj : ¬ j.val < 7 := by omega
      rcases late i hi with h7 | h8 | h9 | h10
      · rcases late j hj with k7 | k8 | k9 | k10
        · omega
        · rw [bX i h7, bY j k8]
          exact hXY
        · rw [bX i h7, bZ j k9]
          exact hXZ
        · rw [bX i h7, bR j k10]
          exact hXR
      · rcases late j hj with k7 | k8 | k9 | k10
        · omega
        · omega
        · rw [bY i h8, bZ j k9]
          exact hYZ
        · rw [bY i h8, bR j k10]
          exact hYR
      · rcases late j hj with k7 | k8 | k9 | k10
        · omega
        · omega
        · omega
        · rw [bZ i h9, bR j k10]
          exact hZR
      · have hb := j.isLt
        omega
  refine ⟨fun i => (bags i).1, fun i => (bags i).2, ?_⟩
  intro i j hij
  have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
  by_cases hlt : i.val < j.val
  · exact ordered i j hlt
  · have hgt : j.val < i.val := by omega
    exact (ordered j i hgt).symm

end PaperFour.ElevenBags

#print axioms PaperFour.ElevenBags.eleven_bags
