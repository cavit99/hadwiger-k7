import PaperFour.ExceptionChoice

namespace PaperFour.JointExceptions
open C21 C21.Graph Finset
open scoped Classical
theorem joint_exceptions : ∀ (G : Graph) (W J H : Finset (Fin G.n)), Disjoint W J → Disjoint W H → Disjoint J H → (∀ z ∈ J, G.deg z = 7 ∧ ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) ∧ (∀ v ∈ K, v ∉ W → G.deg v = 7 → v = z)) → (∀ z ∈ H, G.deg z = 7 ∧ ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) ∧ (∀ v ∈ K, v ∉ W → G.deg v = 7 → v = z)) → let family := (univ : Finset (Finset (Fin G.n))).filter (fun K => K.card = 5 ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b)); family.card ≤ 4 → 3 ≤ J.card → 3 ≤ H.card → False := by
  classical
  intro G W J H hWJ hWH hJH hJ hH
  let family := (univ : Finset (Finset (Fin G.n))).filter
    (fun K => K.card = 5 ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b))
  change family.card ≤ 4 → 3 ≤ J.card → 3 ≤ H.card → False
  intro hfamily hcJ hcH
  have hW : Disjoint W (J ∪ H) := by
    apply Finset.disjoint_left.mpr
    intro z hzW hz
    rcases Finset.mem_union.mp hz with hzJ | hzH
    · exact Finset.disjoint_left.mp hWJ hzW hzJ
    · exact Finset.disjoint_left.mp hWH hzW hzH
  obtain ⟨f, hf, hinj⟩ :=
    PaperFour.ExceptionChoice.exception_choice G W (J ∪ H) hW (by
      intro z hz
      rcases Finset.mem_union.mp hz with hzJ | hzH
      · exact hJ z hzJ
      · exact hH z hzH)
  have hcard : (J ∪ H).card ≤ family.card :=
    Finset.card_le_card_of_injOn f hf hinj
  rw [Finset.card_union_of_disjoint hJH] at hcard
  omega

end PaperFour.JointExceptions

#print axioms PaperFour.JointExceptions.joint_exceptions
