import PaperFour.Bundle

namespace PaperFour.SixReach
open C21 C21.Graph Finset
open scoped Classical
theorem six_reach : ∀ (G : Graph) (X : Finset (Fin G.n)), KConnected 7 G → X.card = 6 → (∀ u ∈ (Xᶜ), ∀ v ∈ (Xᶜ), Within G.graph (fun z => z ∈ (Xᶜ)) u v) := by
  classical
  intro G X hK hX u hu v hv
  by_contra hreach
  let A : Finset (Fin G.n) :=
    Finset.univ.filter (fun z => Within G.graph (fun w => w ∈ (Xᶜ)) u z)
  have hA (z : Fin G.n) :
      z ∈ A ↔ Within G.graph (fun w => w ∈ (Xᶜ)) u z := by
    simp [A]
  have huA : u ∈ A := (hA u).2 (.refl hu)
  have hvA : v ∉ A := fun hz => hreach ((hA v).1 hz)
  have hsep : G.Separated A ({v} : Finset (Fin G.n)) := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro z hz hzv
      have he : z = v := Finset.mem_singleton.mp hzv
      rw [he] at hz
      exact hvA hz
    · intro z hz w hw hadj
      have he : w = v := Finset.mem_singleton.mp hw
      rw [he] at hadj
      exact hreach (.step ((hA z).1 hz) hadj hv)
  have hboundary : G.boundary A ⊆ X := by
    intro z hz
    obtain ⟨hzA, a, ha, haz⟩ := Bundle.boundary_mem_iff.mp hz
    by_contra hzX
    have hzC : z ∈ (Xᶜ) := Finset.mem_compl.mpr hzX
    exact hzA ((hA z).2 (.step ((hA a).1 ha) haz hzC))
  have hlower : 7 ≤ (G.boundary A).card :=
    hK.2 A {v} ⟨u, huA⟩ ⟨v, by simp⟩ hsep
  have hupper : (G.boundary A).card ≤ X.card := Finset.card_le_card hboundary
  omega

end PaperFour.SixReach

#print axioms PaperFour.SixReach.six_reach
