import PaperFour.JoinShores
import PaperFour.ShoreOrder
import PaperFour.HostBipartite

namespace PaperFour.OrderedHost
open C21 C21.Graph Finset
open scoped Classical
private theorem orderedHost_row_union_card
    (G : Graph) (R C : Finset (Fin G.n)) (hRC : Disjoint R C)
    (hR : ∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y)
    (hmax : ∀ U ⊆ R ∪ C, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4)
    (r : Fin 3 → Fin G.n) (c : Fin 4 → Fin G.n)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hrR : ∀ i, r i ∈ R) (hcC : ∀ j, c j ∈ C) (I : Finset (Fin 3)) :
    I.card ≤ (I.biUnion fun i =>
      Finset.univ.filter (fun j : Fin 4 => G.graph.Adj (r i) (c j))).card := by
  let J := I.biUnion fun i =>
    Finset.univ.filter (fun j : Fin 4 => G.graph.Adj (r i) (c j))
  let K : Finset (Fin 4) := Finset.univ \ J
  let A := I.image r
  let B := K.image c
  have hAR : A ⊆ R := by
    intro a ha
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp ha
    rw [← e]
    exact hrR i
  have hBC : B ⊆ C := by
    intro b hb
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hb
    rw [← e]
    exact hcC j
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp hRC (hAR ha) (hBC hb)
  have hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.graph.Adj a b := by
    intro a ha b hb e
    obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp hb
    apply (Finset.mem_sdiff.mp hj).2
    change j ∈ I.biUnion fun i =>
      Finset.univ.filter (fun j : Fin 4 => G.graph.Adj (r i) (c j))
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [ei, ej]
  have hsub : A ∪ B ⊆ R ∪ C := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union.mpr (Or.inl (hAR hx))
    · exact Finset.mem_union.mpr (Or.inr (hBC hx))
  have hind : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ¬ G.graph.Adj x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hR x (hAR hx) y (hAR hy)
    · exact hcross x hx y hy
    · exact fun e => hcross y hy x hx e.symm
    · exact hC x (hBC hx) y (hBC hy)
  have hA : A.card = I.card := Finset.card_image_of_injective I hr
  have hB : B.card = K.card := Finset.card_image_of_injective K hc
  have hsize := hmax (A ∪ B) hsub hind
  rw [Finset.card_union_of_disjoint hdisj, hA, hB] at hsize
  have hJK : Disjoint J K := Finset.disjoint_left.mpr fun _ hj hk =>
    (Finset.mem_sdiff.mp hk).2 hj
  have hcover : J ∪ K = Finset.univ := by
    ext j
    by_cases hj : j ∈ J <;> simp [K, hj]
  have hcols : J.card + K.card = 4 := by
    rw [← Finset.card_union_of_disjoint hJK, hcover]
    simp
  change I.card ≤ J.card
  omega
private theorem orderedHost_assemble
    (G : Graph) (R C : Finset (Fin G.n)) (hRC : Disjoint R C)
    (hR : ∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y)
    (r : Fin 3 → Fin G.n) (c : Fin 4 → Fin G.n)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hrR : ∀ x, x ∈ R ↔ ∃ i, r i = x)
    (hcC : ∀ x, x ∈ C ↔ ∃ j, c j = x)
    (L : List (Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4)))
    (hcanon :
      let S := fun i : Fin 3 =>
        Finset.univ.filter (fun j : Fin 4 => G.graph.Adj (r i) (c j))
      ∃ (p : Fin 3 ≃ Fin 3) (q : Fin 4 ≃ Fin 4),
        (Finset.image (⇑q) (S (p 0)), Finset.image (⇑q) (S (p 1)),
          Finset.image (⇑q) (S (p 2))) ∈ L) :
    ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧
      (∀ x, x ∈ R ∪ C ↔ ∃ i, t i = x) ∧
      (∀ i j : Fin 4, ¬ G.graph.Adj (t (Fin.castAdd 3 i)) (t (Fin.castAdd 3 j))) ∧
      (∀ i j : Fin 3, ¬ G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.natAdd 4 j))) ∧
      ∃ N : Fin 3 → Finset (Fin 4), (N 0, N 1, N 2) ∈ L ∧
        ∀ i : Fin 3, ∀ j : Fin 4,
          G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.castAdd 3 j)) ↔ j ∈ N i := by
  classical
  obtain ⟨p, q, hpq⟩ := hcanon
  obtain ⟨t, ht, htCover, htC, htR⟩ :=
    PaperFour.JoinShores.join_shores G R C r c hRC hr hc hrR hcC p q
  obtain ⟨htIndC, htIndR, htCross⟩ :=
    PaperFour.ShoreOrder.shore_order G R C r c hRC hr hc hrR hcC hR hC
      p q t ⟨htC, htR⟩
  let N : Fin 3 → Finset (Fin 4) := fun i =>
    Finset.image (⇑q) (Finset.univ.filter (fun j : Fin 4 => G.graph.Adj (r (p i)) (c j)))
  exact ⟨t, ht, htCover, htIndC, htIndR, N, hpq, htCross⟩

theorem ordered_host : ∀ (G : Graph) (R C : Finset (Fin G.n)), Disjoint R C → (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) → (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y) → (∀ U ⊆ R ∪ C, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4) → C.card = 4 → ∀ (r : Fin 3 → Fin G.n) (c : Fin 4 → Fin G.n), Function.Injective r → Function.Injective c → (∀ x, x ∈ R ↔ ∃ i, r i = x) → (∀ x, x ∈ C ↔ ∃ i, c i = x) → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ R ∪ C ↔ ∃ i, t i = x) ∧ (∀ i j : Fin 4, ¬ G.graph.Adj (t (Fin.castAdd 3 i)) (t (Fin.castAdd 3 j))) ∧ (∀ i j : Fin 3, ¬ G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.natAdd 4 j))) ∧ ∃ N : Fin 3 → Finset (Fin 4), (N 0,N 1,N 2) ∈ ([(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))] ++ [(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4))),(({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)),({0,1,2,3} : Finset (Fin 4)))]) ∧ (∀ i : Fin 3, ∀ j : Fin 4, G.graph.Adj (t (Fin.natAdd 4 i)) (t (Fin.castAdd 3 j)) ↔ j ∈ N i) := by
  classical
  intro G R C hRC hR hC hmax _ r c hr hc hrR hcC
  let S : Fin 3 → Finset (Fin 4) := fun i =>
    Finset.univ.filter (fun j : Fin 4 => G.graph.Adj (r i) (c j))
  have hHall : ∀ I : Finset (Fin 3), I.card ≤ (I.biUnion S).card := by
    intro I
    exact orderedHost_row_union_card G R C hRC hR hC hmax r c hr hc
      (fun i => (hrR (r i)).2 ⟨i, rfl⟩)
      (fun j => (hcC (c j)).2 ⟨j, rfl⟩) I
  refine orderedHost_assemble G R C hRC hR hC r c hr hc hrR hcC _ ?_
  exact FullBipartite.full_bipartite S hHall

end PaperFour.OrderedHost

#print axioms PaperFour.OrderedHost.ordered_host
