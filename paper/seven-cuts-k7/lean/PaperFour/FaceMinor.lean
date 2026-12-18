import PaperFour.FaceBags
import PaperFour.FaceContacts
import PaperFour.TriangleLift

namespace PaperFour.FaceMinor
open C21 C21.Graph Finset
open scoped Classical
theorem face_minor : ∀ (G : Graph) (t : Fin 3 → Fin G.n) (C Z : Finset (Fin G.n)) (U : Fin 3 → Finset (Fin G.n)), (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → ((∀ i, U i ⊆ C ∧ (U i).Nonempty ∧ (∀ u ∈ (U i), ∀ v ∈ (U i), Within G.graph (fun z => z ∈ (U i)) u v) ∧ (∃ u ∈ U i, ∀ j, G.graph.Adj (t j) u)) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j) ∧ (∃ a ∈ (U i), ∃ b ∈ (U j), G.graph.Adj a b))) → (Disjoint C Z ∧ Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ j, t j ∉ C ∧ t j ∉ Z) ∧ (∀ x ∈ C, ∃ z ∈ Z, G.graph.Adj x z)) → (∀ i, ∃ z ∈ Z, G.graph.Adj (t i) z) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t C Z U ht hU hZ htZ
  let B : Fin 4 → Finset (Fin G.n) :=
    fun i => if hi : i.val < 3 then U ⟨i.val, hi⟩ else Z
  rcases PaperFour.FaceBags.face_bags G t C Z U ht hU hZ with
    ⟨hne, hconn, hdisj, hout⟩
  rcases PaperFour.FaceContacts.face_contacts G t C Z U ht hU hZ htZ with
    ⟨hcontact, hroot⟩
  exact PaperFour.TriangleLift.triangle_lift G t B ht
    ⟨hne, hconn, hdisj⟩ hout hcontact hroot

end PaperFour.FaceMinor

#print axioms PaperFour.FaceMinor.face_minor
