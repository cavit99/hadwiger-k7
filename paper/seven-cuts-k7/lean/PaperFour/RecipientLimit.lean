import PaperFour.SenderStable
import PaperFour.ChargeReceive

namespace PaperFour.RecipientLimit
open C21 C21.Graph Finset
open scoped Classical
theorem recipient_limit : ∀ (G : Graph) (I L W F Z : Finset (Fin G.n)) (p : Fin G.n → ℕ), Z ⊆ I.filter (fun x => p x = 5) → (∀ v ∈ I, 5 ≤ p v ∧ G.deg v ≤ p v + 2 ∧ (p v = 5 → G.deg v = 7 ∧ W \ F ⊆ G.neighbours v)) → (∀ z ∈ Z, ∀ v ∈ I ∪ L, G.graph.Adj z v → 8 ≤ G.deg v ∧ (W \ F ⊆ G.neighbours v → 9 ≤ G.deg v)) → (∀ v, ∀ S ⊆ G.neighbours v, G.graph.IsIndepSet (↑S : Set (Fin G.n)) → S.card + 5 ≤ G.deg v) → (∀ v ∈ I ∪ L, 0 < (Z ∩ G.neighbours v).card → 8 ≤ G.deg v ∧ (Z ∩ G.neighbours v).card + 5 ≤ G.deg v ∧ (W \ F ⊆ G.neighbours v → 9 ≤ G.deg v)) := by
  intro G I L W F Z p hZ hI hAdj hBound
  have hIndep := PaperFour.SenderStable.sender_stable G I L W F Z p hZ hI hAdj
  have hReceive := PaperFour.ChargeReceive.charge_receive G Z hIndep hBound
  intro v hv hPos
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hPos
  obtain ⟨hzZ, hzN⟩ := Finset.mem_inter.mp hz
  have hzv : G.graph.Adj z v := ((G.mem_neighbours v z).mp hzN).symm
  obtain ⟨hEight, hNine⟩ := hAdj z hzZ v hv hzv
  exact ⟨hEight, hReceive v, hNine⟩

end PaperFour.RecipientLimit

#print axioms PaperFour.RecipientLimit.recipient_limit
