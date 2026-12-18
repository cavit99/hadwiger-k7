import PaperFour.LinkInsert

namespace PaperFour.HeptUnion
open C21 C21.Graph Finset
open scoped Classical
theorem hept_union : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Finset (Fin G.n)), let split := fun (X Y : Finset (Fin G.n)) => (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, t i ∉ X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, t i ∉ Y)) ∧ Disjoint X Y ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i ∈ ([0,1,4] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∧ (∃ a ∈ Y, G.graph.Adj (t i) a)) ∧ (∀ i ∈ ([2,3,5,6] : List (Fin 7)), (∃ a ∈ X, G.graph.Adj (t i) a) ∨ (∃ a ∈ Y, G.graph.Adj (t i) a)); split X Y → ((X ∪ Y).Nonempty ∧ (∀ u ∈ (X ∪ Y), ∀ v ∈ (X ∪ Y), Within G.graph (fun z => z ∈ (X ∪ Y)) u v) ∧ (∀ i, t i ∉ (X ∪ Y))) ∧ ∀ i, (∃ a ∈ (X ∪ Y), G.graph.Adj (t i) a) := by
  intro G t X Y
  dsimp only
  intro h
  rcases h with ⟨⟨hx, hX, htX⟩, ⟨_, hY, htY⟩, _, ⟨a, ha, b, hb, hab⟩, hD, hW⟩
  have liftX : ∀ z ∈ X, z ∈ X ∪ Y :=
    fun _ hz => Finset.mem_union.mpr (Or.inl hz)
  have liftY : ∀ z ∈ Y, z ∈ X ∪ Y :=
    fun _ hz => Finset.mem_union.mpr (Or.inr hz)
  have pX : ∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X ∪ Y) u v :=
    fun u hu v hv => Within.mono liftX (hX u hu v hv)
  have pY : ∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ X ∪ Y) u v :=
    fun u hu v hv => Within.mono liftY (hY u hu v hv)
  have pAB : Within G.graph (fun z => z ∈ X ∪ Y) a b :=
    Within.step (Within.refl (liftX a ha)) hab (liftY b hb)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := hx
    exact ⟨v, liftX v hv⟩
  · intro u hu v hv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact pX u hu v hv
    · exact (pX u hu a ha).trans (pAB.trans (pY b hb v hv))
    · exact (pY u hu b hb).trans (pAB.reverse.trans (pX a ha v hv))
    · exact pY u hu v hv
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (htX i) (htY i)
  · have hcover : ∀ i : Fin 7,
        i ∈ ([0,1,4] : List (Fin 7)) ∨ i ∈ ([2,3,5,6] : List (Fin 7)) := by
      decide
    intro i
    have hi : (∃ a ∈ X, G.graph.Adj (t i) a) ∨
        (∃ a ∈ Y, G.graph.Adj (t i) a) :=
      (hcover i).elim (fun hd => Or.inl (hD i hd).1) (hW i)
    rcases hi with ⟨v, hv, ht⟩ | ⟨v, hv, ht⟩
    · exact ⟨v, liftX v hv, ht⟩
    · exact ⟨v, liftY v hv, ht⟩

end PaperFour.HeptUnion

#print axioms PaperFour.HeptUnion.hept_union
