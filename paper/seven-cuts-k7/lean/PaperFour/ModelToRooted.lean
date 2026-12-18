import PaperFour.ExtendRooted

namespace PaperFour.ModelToRooted
open C21 C21.Graph Finset
open scoped Classical
theorem model_to_rooted : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)) (R : Finset (Fin 7)), Function.Injective t → (∀ i, t i ∉ A) → ∀ (M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph), (∀ i : ↥R, M.bag i (t i.val)) → (∀ i x, M.bag i x → x ∈ A ∪ R.image t) → ∃ Z : Fin 7 → Finset (Fin G.n), (∀ i, t i ∈ Z i ∧ Z i ⊆ insert (t i) A) ∧ (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧ (∀ i, (∀ x ∈ (Z i), ∀ y ∈ (Z i), Within G.graph (fun z => z ∈ (Z i)) x y)) ∧ (∀ i j, i ≠ j → (G.graph.Adj (t i) (t j) ∨ (i ∈ R ∧ j ∈ R)) → (∃ x ∈ (Z i), ∃ y ∈ (Z j), G.graph.Adj x y)) := by
  classical
  intro G t A R ht hout M hroot hsupport
  have bag_disj (i j : ↥R) (hij : i ≠ j) (x : Fin G.n)
      (hxi : M.bag i x) (hxj : M.bag j x) : False := by
    cases M
    first
    | solve_by_elim
    | exact hij (by solve_by_elim)
    | simp only [Pairwise, Set.disjoint_left] at *
      solve_by_elim
  have bag_conn (i : ↥R) (x y : Fin G.n) (hx : M.bag i x)
      (hy : M.bag i y) : Within G.graph (fun z => M.bag i z) x y := by
    cases M <;> solve_by_elim
  have bag_edge (i j : ↥R) (hij : (⊤ : SimpleGraph (↥R)).Adj i j) :
      ∃ x, M.bag i x ∧ ∃ y, M.bag j y ∧ G.graph.Adj x y := by
    first
    | cases M <;> solve_by_elim
    | have h : ∃ x y, M.bag i x ∧ M.bag j y ∧ G.graph.Adj x y := by
        cases M <;> solve_by_elim
      obtain ⟨x, y, hx, hy, he⟩ := h
      exact ⟨x, hx, y, hy, he⟩
    | have h : ∃ x y, G.graph.Adj x y ∧ M.bag i x ∧ M.bag j y := by
        cases M <;> solve_by_elim
      obtain ⟨x, y, he, hx, hy⟩ := h
      exact ⟨x, hx, y, hy, he⟩
  let X : Fin 7 → Finset (Fin G.n) := fun i =>
    if hi : i ∈ R then Finset.univ.filter (M.bag ⟨i, hi⟩) else ∅
  have memX (i : ↥R) (x : Fin G.n) : x ∈ X i.val ↔ M.bag i x := by
    simp only [X, dif_pos i.property, Finset.mem_filter, Finset.mem_univ, true_and]
  have hXroot : ∀ i ∈ R, t i ∈ X i ∧ X i ⊆ A ∪ R.image t := by
    intro i hi
    let r : ↥R := ⟨i, hi⟩
    refine ⟨(memX r (t i)).2 (hroot r), ?_⟩
    intro x hx
    exact hsupport r x ((memX r x).1 hx)
  have hXdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (X i) (X j) := by
    intro i hi j hj hij
    let r : ↥R := ⟨i, hi⟩
    let s : ↥R := ⟨j, hj⟩
    have hrs : r ≠ s := fun h => hij (congrArg Subtype.val h)
    refine Finset.disjoint_left.2 ?_
    intro x hx hy
    exact bag_disj r s hrs x ((memX r x).1 hx) ((memX s x).1 hy)
  have hXconn :
      ∀ i ∈ R, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y := by
    intro i hi x hx y hy
    let r : ↥R := ⟨i, hi⟩
    exact Within.mono (fun z hz => (memX r z).2 hz)
      (bag_conn r x y ((memX r x).1 hx) ((memX r y).1 hy))
  have hXedge :
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y := by
    intro i hi j hj hij
    let r : ↥R := ⟨i, hi⟩
    let s : ↥R := ⟨j, hj⟩
    have hrs : r ≠ s := fun h => hij (congrArg Subtype.val h)
    have he : (⊤ : SimpleGraph (↥R)).Adj r s := by
      first | exact hrs | simpa using hrs
    obtain ⟨x, hx, y, hy, hxy⟩ := bag_edge r s he
    exact ⟨x, (memX r x).2 hx, y, (memX s y).2 hy, hxy⟩
  exact ⟨fun i => if i ∈ R then X i else {t i},
    PaperFour.ExtendRooted.extend_rooted G t A R X ht hout
      hXroot hXdisj hXconn hXedge⟩

end PaperFour.ModelToRooted

#print axioms PaperFour.ModelToRooted.model_to_rooted
