import PaperFour

namespace PaperFour.RootUnion
open C21 C21.Graph Finset
open scoped Classical
theorem bag_within
    (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Fin 7 → Finset (Fin G.n))
    (ht : ∀ i, t i ∈ X i ∧ t i ∈ Y i)
    (hconn :
      ∀ i,
        (∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧
          (∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y))
    (i : Fin 7) {x y : Fin G.n} (hx : x ∈ X i ∪ Y i) (hy : y ∈ X i ∪ Y i) :
    Within G.graph (fun z => z ∈ X i ∪ Y i) x y := by
  have hmonoX {a b : Fin G.n} (p : Within G.graph (fun z => z ∈ X i) a b) :
      Within G.graph (fun z => z ∈ X i ∪ Y i) a b :=
    Within.mono (fun z hz => Finset.mem_union_left (Y i) hz) p
  have hmonoY {a b : Fin G.n} (p : Within G.graph (fun z => z ∈ Y i) a b) :
      Within G.graph (fun z => z ∈ X i ∪ Y i) a b :=
    Within.mono (fun z hz => Finset.mem_union_right (X i) hz) p
  rcases Finset.mem_union.mp hx with hxX | hxY
  · rcases Finset.mem_union.mp hy with hyX | hyY
    · exact hmonoX ((hconn i).1 x hxX y hyX)
    · exact (hmonoX ((hconn i).1 x hxX (t i) (ht i).1)).trans
        (hmonoY ((hconn i).2 (t i) (ht i).2 y hyY))
  · rcases Finset.mem_union.mp hy with hyX | hyY
    · exact (hmonoY ((hconn i).2 x hxY (t i) (ht i).2)).trans
        (hmonoX ((hconn i).1 (t i) (ht i).1 y hyX))
    · exact hmonoY ((hconn i).2 x hxY y hyY)
theorem bag_disjoint
    {n : ℕ} (X Y : Fin 7 → Finset (Fin n))
    (hXX : ∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (Y i) (Y j))
    (hXY : ∀ i j, i ≠ j → Disjoint (X i) (Y j))
    {i j : Fin 7} (hij : i ≠ j) :
    Disjoint (X i ∪ Y i) (X j ∪ Y j) := by
  simp only [disjoint_union_left, disjoint_union_right]
  exact ⟨⟨(hXX i j hij).1, Disjoint.symm (hXY j i hij.symm)⟩, ⟨hXY i j hij, (hXX i j hij).2⟩⟩
theorem bag_edge
    (G : Graph) (X Y : Fin 7 → Finset (Fin G.n))
    (hedge :
      ∀ i j, i ≠ j →
        (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y) ∨
          (∃ x ∈ Y i, ∃ y ∈ Y j, G.graph.Adj x y))
    {i j : Fin 7} (hij : i ≠ j) :
    ∃ x ∈ X i ∪ Y i, ∃ y ∈ X j ∪ Y j, G.graph.Adj x y := by
  rcases hedge i j hij with hX | hY
  · rcases hX with ⟨x, hx, y, hy, hadj⟩
    exact ⟨x, mem_union_left _ hx, y, mem_union_left _ hy, hadj⟩
  · rcases hY with ⟨x, hx, y, hy, hadj⟩
    exact ⟨x, mem_union_right _ hx, y, mem_union_right _ hy, hadj⟩
theorem reachable_of_within
    {V : Type _} {G : SimpleGraph V} {S : Set V} {x y : V}
    (p : Within G (fun z => z ∈ S) x y) :
    ∃ (hx : x ∈ S) (hy : y ∈ S), (SimpleGraph.induce S G).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | refl h =>
    exact ⟨h, h, SimpleGraph.Reachable.refl _⟩
  | step q adj hz ih =>
    obtain ⟨hx, hy, r⟩ := ih
    exact ⟨hx, hz, r.trans (SimpleGraph.Adj.reachable adj)⟩


theorem union_minor : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X Y : Fin 7 → Finset (Fin G.n)), Function.Injective t →
(∀ i, t i ∈ X i ∧ t i ∈ Y i) →
(∀ i j, i ≠ j → Disjoint (X i) (X j) ∧ Disjoint (Y i) (Y j)) →
(∀ i j, i ≠ j → Disjoint (X i) (Y j)) →
(∀ i, (∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y)) →
(∀ i j, i ≠ j → (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y) ∨ (∃ x ∈ Y i, ∃ y ∈ Y j, G.graph.Adj x y)) →
C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G t X Y _ ht hXX hXY hc he
  refine ⟨{ bag := fun i z => z ∈ X i ∪ Y i
            inhabited := fun i => ⟨t i, mem_union_left _ (ht i).1⟩
            exclusive := ?_
            connected := ?_
            contact := ?_ }⟩
  · intro i j x hx hy
    by_contra hij
    exact disjoint_left.mp (bag_disjoint X Y hXX hXY hij) hx hy
  · intro i x y hx hy
    exact bag_within G t X Y ht hc i hx hy
  · intro i j hij
    obtain ⟨x,hx,y,hy,h⟩ := bag_edge G X Y he (i := i) (j := j) (by simpa using hij)
    exact ⟨x,y,hx,hy,h⟩

end PaperFour.RootUnion

#print axioms PaperFour.RootUnion.union_minor
