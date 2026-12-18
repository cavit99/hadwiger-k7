import PaperFour.ArmAttach

namespace PaperFour.ArmExtend
open C21 C21.Graph Finset
open scoped Classical
theorem arm_extend : ∀ (G : Graph) (A : Finset (Fin G.n)) (x y : Fin 3 → Fin G.n) (C : Fin 3 → Finset (Fin G.n)), (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → ((∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j))) → ∀ r : Fin G.n, (∃ a ∈ A, G.graph.Adj r a) → ∃ C : Fin 3 → Finset (Fin G.n), (∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∃ i, (∃ a ∈ (C i), G.graph.Adj r a) := by
  intro G A x y C hA hC r hr
  obtain ⟨hcore, hdisj⟩ := hC
  obtain ⟨a, ha, hra⟩ := hr
  obtain ⟨i, Z, hZA, hCZ, haZ, hZconn, hZdisj⟩ :=
    PaperFour.ArmAttach.arm_attach G A C hA
      ⟨fun j => ⟨(hcore j).1, (hcore j).2.1, (hcore j).2.2.1⟩, hdisj⟩ a ha
  let D (j : Fin 3) := if j = i then Z else C j
  have hDi : D i = Z := if_pos rfl
  have hDother (j : Fin 3) (hj : j ≠ i) : D j = C j := if_neg hj
  refine ⟨D, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · rw [hj, hDi]
      obtain ⟨p, hp, hxp⟩ := (hcore i).2.2.2.1
      obtain ⟨q, hq, hyq⟩ := (hcore i).2.2.2.2
      exact ⟨hZA, ⟨a, haZ⟩, hZconn, ⟨p, hCZ hp, hxp⟩, ⟨q, hCZ hq, hyq⟩⟩
    · rw [hDother j hj]
      exact hcore j
  · intro j k hjk
    by_cases hj : j = i
    · have hk : k ≠ i := fun hk => hjk (hj.trans hk.symm)
      rw [hj, hDi, hDother k hk]
      exact hZdisj k hk
    · by_cases hk : k = i
      · rw [hk, hDi, hDother j hj]
        exact (hZdisj j hj).symm
      · rw [hDother j hj, hDother k hk]
        exact hdisj j k hjk
  · exact ⟨i, a, hDi.symm ▸ haZ, hra⟩

end PaperFour.ArmExtend

#print axioms PaperFour.ArmExtend.arm_extend
