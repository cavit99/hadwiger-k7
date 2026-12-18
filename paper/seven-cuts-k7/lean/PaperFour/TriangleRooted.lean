import PaperFour.TriangleLift

namespace PaperFour.TriangleRooted
open C21 C21.Graph Finset
open scoped Classical
theorem triangle_rooted : ∀ (G : Graph) (t : Fin 3 → Fin G.n) (r : Fin 4 → Fin G.n), (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → Function.Injective r → (∀ i j, G.graph.Adj (t i) (r j)) → (∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, (∀ j, M.bag j (r j)) ∧ (∀ i j, ¬ M.bag j (t i))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G t r ht _ htr hmodel
  obtain ⟨M, hr, havoid⟩ := hmodel
  let B : Fin 4 → Finset (Fin G.n) := fun j => Finset.univ.filter (M.bag j)
  have hmem (j : Fin 4) (v : Fin G.n) : v ∈ B j ↔ M.bag j v := by
    simp [B]
  have hwithin (j : Fin 4) (x y : Fin G.n)
      (hx : M.bag j x) (hy : M.bag j y) :
      Within G.graph (M.bag j) x y := by
    cases M
    first
    | solve_by_elim
    | grind
  have hdisj (i j : Fin 4) (hij : i ≠ j) (v : Fin G.n)
      (hi : M.bag i v) (hj : M.bag j v) : False := by
    cases M
    first
    | solve_by_elim
    | apply hij
      solve_by_elim
    | simp only [Pairwise, Function.onFun, Set.disjoint_left, Set.mem_setOf_eq] at *
      solve_by_elim
    | grind
  have hcontact (i j : Fin 4) (hij : i ≠ j) :
      ∃ a, M.bag i a ∧ ∃ b, M.bag j b ∧ G.graph.Adj a b := by
    have ha : (⊤ : SimpleGraph (Fin 4)).Adj i j := by
      first
      | exact hij
      | simpa using hij
    cases M
    first
    | solve_by_elim
    | suffices h : ∃ a b, M.bag i a ∧ M.bag j b ∧ G.graph.Adj a b by
        obtain ⟨a, b, hia, hjb, hab⟩ := h
        exact ⟨a, hia, b, hjb, hab⟩
      solve_by_elim
    | grind
  apply PaperFour.TriangleLift.triangle_lift G t B ht
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      exact ⟨r j, (hmem j (r j)).2 (hr j)⟩
    · intro j x hx y hy
      exact (hwithin j x y ((hmem j x).1 hx) ((hmem j y).1 hy)).mono
        (fun v hv => (hmem j v).2 hv)
    · intro i j hij
      apply Finset.disjoint_left.mpr
      intro v hi hj
      exact hdisj i j hij v ((hmem i v).1 hi) ((hmem j v).1 hj)
  · intro i j hv
    exact havoid i j ((hmem j (t i)).1 hv)
  · intro i j hij
    obtain ⟨a, hia, b, hjb, hab⟩ := hcontact i j hij
    exact ⟨a, (hmem i a).2 hia, b, (hmem j b).2 hjb, hab⟩
  · intro i j
    exact ⟨r j, (hmem j (r j)).2 (hr j), htr i j⟩

end PaperFour.TriangleRooted

#print axioms PaperFour.TriangleRooted.triangle_rooted
