import PaperFour

namespace PaperFour.ColourToShores
open C21 C21.Graph Finset
open scoped Classical
theorem colour_to_shores : ∀ (G : Graph) (T : Finset (Fin G.n)), (G.graph.induce (↑T : Set (Fin G.n))).Colorable 2 → (∃ R C : Finset (Fin G.n), Disjoint R C ∧ R ∪ C = T ∧ (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) ∧ (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y)) := by
  classical
  intro G T hc
  obtain ⟨c⟩ := hc
  let shore (i : Fin 2) : Finset (Fin G.n) :=
    (Finset.univ.filter (fun x : (↑T : Set (Fin G.n)) => c x = i)).image Subtype.val
  have hmem (i : Fin 2) (x : Fin G.n) :
      x ∈ shore i ↔ ∃ hx : x ∈ (↑T : Set (Fin G.n)), c ⟨x, hx⟩ = i := by
    dsimp only [shore]
    constructor
    · intro hx
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hx
      subst x
      exact ⟨u.property, (Finset.mem_filter.mp hu).2⟩
    · rintro ⟨hx, hi⟩
      exact Finset.mem_image.mpr
        ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hindep (i : Fin 2) : ∀ x ∈ shore i, ∀ y ∈ shore i, ¬ G.graph.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxT, hxi⟩ := (hmem i x).mp hx
    obtain ⟨hyT, hyi⟩ := (hmem i y).mp hy
    have he : (G.graph.induce (↑T : Set (Fin G.n))).Adj ⟨x, hxT⟩ ⟨y, hyT⟩ :=
      hxy
    exact c.valid he (hxi.trans hyi.symm)
  refine ⟨shore 0, shore 1, ?_, ?_, hindep 0, hindep 1⟩
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨hxT, h0⟩ := (hmem 0 x).mp hx
    obtain ⟨hyT, h1⟩ := (hmem 1 x).mp hy
    exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
  · have htwo : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    ext x
    rw [Finset.mem_union]
    constructor
    · rintro (hx | hx)
      · obtain ⟨hxT, _⟩ := (hmem 0 x).mp hx
        exact hxT
      · obtain ⟨hxT, _⟩ := (hmem 1 x).mp hx
        exact hxT
    · intro hx
      have hxT : x ∈ (↑T : Set (Fin G.n)) := hx
      rcases htwo (c ⟨x, hxT⟩) with h0 | h1
      · exact Or.inl ((hmem 0 x).mpr ⟨hxT, h0⟩)
      · exact Or.inr ((hmem 1 x).mpr ⟨hxT, h1⟩)

end PaperFour.ColourToShores

#print axioms PaperFour.ColourToShores.colour_to_shores
