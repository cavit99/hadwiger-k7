import PaperFour.StarModel

namespace PaperFour.TableLift
open C21 C21.Graph Finset
open scoped Classical
theorem table_lift : ∀ (G : Graph) (n : ℕ) (B : Fin n → Finset (Fin G.n)) (M : List (Fin n × Fin n)) (S : Fin 7 → Finset (Fin n)) (r : Fin 7 → Fin n), (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ e ∈ M, (∃ a ∈ B (e.1), ∃ b ∈ B (e.2), G.graph.Adj a b)) → ((∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ (∀ i, r i ∈ S i) ∧ (∀ i, ∀ j ∈ S i, j ≠ r i → (((r i),(j)) ∈ M ∨ ((j),(r i)) ∈ M)) ∧ (∀ i j, i ≠ j → ∃ u ∈ S i, ∃ v ∈ S j, (((u),(v)) ∈ M ∨ ((v),(u)) ∈ M))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G n B M S r hNonempty hWithin hDisjoint hEdges hCertificate
  rcases hCertificate with ⟨hGroups, hRoots, hStar, hAcross⟩
  have contact (u v : Fin n) (h : (u, v) ∈ M ∨ (v, u) ∈ M) :
      ∃ a ∈ B u, ∃ b ∈ B v, G.graph.Adj a b := by
    rcases h with huv | hvu
    · exact hEdges (u, v) huv
    · obtain ⟨b, hb, a, ha, hba⟩ := hEdges (v, u) hvu
      exact ⟨a, ha, b, hb, hba.symm⟩
  refine PaperFour.StarModel.star_model G n B S r
    hNonempty hWithin hDisjoint hGroups hRoots ?_ ?_
  · intro i j hj hne
    exact contact (r i) j (hStar i j hj hne)
  · intro i j hne
    obtain ⟨u, hu, v, hv, h⟩ := hAcross i j hne
    exact ⟨u, hu, v, hv, contact u v h⟩

end PaperFour.TableLift

#print axioms PaperFour.TableLift.table_lift
