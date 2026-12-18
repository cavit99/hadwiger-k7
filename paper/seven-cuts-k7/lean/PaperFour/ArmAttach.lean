import PaperFour.ArmOutside
import PaperFour.ArmJoin

namespace PaperFour.ArmAttach
open C21 C21.Graph Finset
open scoped Classical
theorem arm_attach : ∀ (G : Graph) (A : Finset (Fin G.n)) (C : Fin 3 → Finset (Fin G.n)), (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → ((∀ i, C i ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j))) → ∀ a ∈ A, ∃ i : Fin 3, ∃ Z ⊆ A, C i ⊆ Z ∧ a ∈ Z ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ ∀ j, j ≠ i → Disjoint Z (C j) := by
  classical
  intro G A C hA h a ha
  rcases h with ⟨hC, hdisj⟩
  let S : Finset (Fin G.n) := Finset.univ.biUnion C
  have hS (x : Fin G.n) : x ∈ S ↔ ∃ i : Fin 3, x ∈ C i := by
    simp [S, Finset.mem_biUnion]
  by_cases haS : a ∈ S
  · obtain ⟨i, hai⟩ := (hS a).mp haS
    refine ⟨i, C i, (hC i).1, ?_, hai, (hC i).2.2, ?_⟩
    · intro x hx
      exact hx
    · intro j hji
      exact hdisj i j hji.symm
  · have hSA : S ⊆ A := by
      intro x hx
      obtain ⟨i, hxi⟩ := (hS x).mp hx
      exact (hC i).1 hxi
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := (hC (0 : Fin 3)).2.1
      exact ⟨x, (hS x).mpr ⟨0, hx⟩⟩
    have haDiff : a ∈ A \ S := Finset.mem_sdiff.mpr ⟨ha, haS⟩
    obtain ⟨W, hW, haW, hWconn, w, hw, b, hb, hadj⟩ :=
      PaperFour.ArmOutside.arm_outside G A S hA hSA hSne a haDiff
    obtain ⟨i, hbi⟩ := (hS b).mp hb
    refine ⟨i, W ∪ C i, ?_, ?_, Finset.mem_union.mpr (Or.inl haW), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxW | hxi
      · exact (Finset.mem_sdiff.mp (hW hxW)).1
      · exact (hC i).1 hxi
    · intro x hx
      exact Finset.mem_union.mpr (Or.inr hx)
    · exact PaperFour.ArmJoin.arm_join G W (C i) hWconn (hC i).2.2
        ⟨w, hw, b, hbi, hadj⟩
    · intro j hji
      apply Finset.disjoint_left.mpr
      intro x hx hxj
      rcases Finset.mem_union.mp hx with hxW | hxi
      · exact (Finset.mem_sdiff.mp (hW hxW)).2 ((hS x).mpr ⟨j, hxj⟩)
      · exact Finset.disjoint_left.mp (hdisj i j hji.symm) hxi hxj

end PaperFour.ArmAttach

#print axioms PaperFour.ArmAttach.arm_attach
