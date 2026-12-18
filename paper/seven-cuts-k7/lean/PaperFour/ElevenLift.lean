import PaperFour.ElevenGraph
import PaperFour.ElevenHept

namespace PaperFour.ElevenLift
open C21 C21.Graph Finset
open scoped Classical
theorem eleven_lift : ∀ (G : Graph) (B : Fin 11 → Finset (Fin G.n)), let inc := fun i : Fin 7 => (⟨i.val, by omega⟩ : Fin 11); let touch := fun i j : Fin 11 => (∃ a ∈ (B i), ∃ b ∈ (B j), G.graph.Adj a b); let sees := fun a b : Fin 11 => touch a b ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), touch (inc i) a ∧ touch (inc i) b) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), touch (inc i) a ∨ touch (inc i) b); ((∀ i, (B i).Nonempty) ∧ (∀ i, (∀ u ∈ (B i), ∀ v ∈ (B i), Within G.graph (fun z => z ∈ (B i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j))) → (∀ i j : Fin 7, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → touch (inc i) (inc j)) → sees 7 8 → sees 9 10 → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G B
  dsimp only
  intro hB hTouch h78 h910
  obtain ⟨H, hMinor, hCycle, hHigh⟩ :=
    PaperFour.ElevenGraph.eleven_graph G B hB hTouch
  let inc : Fin 7 → Fin 11 := fun i => ⟨i.val, by omega⟩
  let touch : Fin 11 → Fin 11 → Prop :=
    fun i j => ∃ a ∈ B i, ∃ b ∈ B j, G.graph.Adj a b
  have liftContact (i : Fin 7) (x : Fin 11) (hx : 7 ≤ x.val) :
      touch (inc i) x → H.Adj (inc i) x := by
    have hne : inc i ≠ x := by
      intro he
      have hv : i.val = x.val := congrArg Fin.val he
      have hi := i.isLt
      omega
    exact hHigh (inc i) x hne (Or.inr hx)
  have liftSees (a b : Fin 11) (hab : a ≠ b) (ha : 7 ≤ a.val) (hb : 7 ≤ b.val)
      (hs : touch a b ∧
        (∀ i ∈ ([0, 1, 4] : List (Fin 7)), touch (inc i) a ∧ touch (inc i) b) ∧
        (∀ i ∈ ([2, 3, 5, 6] : List (Fin 7)), touch (inc i) a ∨ touch (inc i) b)) :
      H.Adj a b ∧
        (∀ i ∈ ([0, 1, 4] : List (Fin 7)), H.Adj (inc i) a ∧ H.Adj (inc i) b) ∧
        (∀ i ∈ ([2, 3, 5, 6] : List (Fin 7)), H.Adj (inc i) a ∨ H.Adj (inc i) b) := by
    refine ⟨hHigh a b hab (Or.inl ha) hs.1, ?_, ?_⟩
    · intro i hi
      obtain ⟨hia, hib⟩ := hs.2.1 i hi
      exact ⟨liftContact i a ha hia, liftContact i b hb hib⟩
    · intro i hi
      rcases hs.2.2 i hi with hia | hib
      · exact Or.inl (liftContact i a ha hia)
      · exact Or.inr (liftContact i b hb hib)
  have hK := PaperFour.ElevenHept.eleven_hept H hCycle
    (liftSees 7 8 (by decide) (by decide) (by decide) h78)
    (liftSees 9 10 (by decide) (by decide) (by decide) h910)
  exact hK.trans hMinor

end PaperFour.ElevenLift

#print axioms PaperFour.ElevenLift.eleven_lift
