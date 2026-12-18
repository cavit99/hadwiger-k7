import PaperFour

namespace PaperFour.FourVertexSplitOrTwoPairs
open C21 C21.Graph Finset
open scoped Classical
private def fourBits (a b c d e f : Bool) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 => a
  | 1, 0 => a
  | 0, 2 => b
  | 2, 0 => b
  | 0, 3 => c
  | 3, 0 => c
  | 1, 2 => d
  | 2, 1 => d
  | 1, 3 => e
  | 3, 1 => e
  | 2, 3 => f
  | 3, 2 => f
  | _, _ => false

private def fourCandidates : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3},
   {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
   {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}

private theorem fourBits_certificate (a b c d e f : Bool) :
    ∃ P ∈ fourCandidates,
      let K := Finset.univ \ P
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → fourBits a b c d e f i j = false) ∧
        ((P ≠ ∅ ∧
          ∀ i ∈ K, ∀ j ∈ K, i ≠ j → fourBits a b c d e f i j = true) ∨
         (P.card = 2 ∧ K.card = 2 ∧
          (∀ i ∈ K, ∀ j ∈ K, i ≠ j → fourBits a b c d e f i j = false) ∧
          ∃ i ∈ P, ∃ j ∈ K, fourBits a b c d e f i j = true)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem four_vertex_split_or_two_pairs : ∀ (G : Graph) (W : Finset (Fin G.n)), W.card = 4 → (∃ P K : Finset (Fin G.n), P.Nonempty ∧ Disjoint P K ∧ P ∪ K = W ∧ G.graph.IsIndepSet (↑P : Set (Fin G.n)) ∧ (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.graph.Adj x y)) ∨ (∃ P Q : Finset (Fin G.n), P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q ∧ P ∪ Q = W ∧ G.graph.IsIndepSet (↑P : Set (Fin G.n)) ∧ G.graph.IsIndepSet (↑Q : Set (Fin G.n)) ∧ ∃ x ∈ P, ∃ y ∈ Q, G.graph.Adj x y) := by
  have bits_eq (b : Fin 4 → Fin 4 → Bool)
      (hs : ∀ i j, b i j = b j i) (hd : ∀ i, b i i = false) (i j : Fin 4) :
      fourBits (b 0 1) (b 0 2) (b 0 3) (b 1 2) (b 1 3) (b 2 3) i j =
        b i j := by
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hd _).symm
    | exact hs _ _
  have bool_eq (p q : Bool) (h : p = true ↔ q = true) : p = q := by
    cases p <;> cases q
    · rfl
    · cases h.mpr rfl
    · cases h.mp rfl
    · rfl
  classical
  intro G W hW
  have hn : Fintype.card ↥W = 4 := by simpa using hW
  let e : Fin 4 ≃ ↥W := ((Fintype.equivFin ↥W).trans (finCongr hn)).symm
  let f : Fin 4 ↪ Fin G.n :=
    ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have hcover : (Finset.univ : Finset (Fin 4)).map f = W := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv
      rw [← hi]
      exact (e i).property
    · intro hv
      refine Finset.mem_map.mpr ⟨e.symm ⟨v, hv⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
  let a (i j : Fin 4) : Bool := decide (G.graph.Adj (f i) (f j))
  have ha (i j : Fin 4) : a i j = true ↔ G.graph.Adj (f i) (f j) :=
    ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
  have haSymm (i j : Fin 4) : a i j = a j i := by
    apply bool_eq
    exact (ha i j).trans ((G.graph.adj_comm (f i) (f j)).trans (ha j i).symm)
  have haDiag (i : Fin 4) : a i i = false := by
    apply bool_eq
    constructor
    · intro h
      exact (G.graph.loopless.irrefl (f i) ((ha i i).mp h)).elim
    · intro h
      cases h
  let E := fourBits (a 0 1) (a 0 2) (a 0 3) (a 1 2) (a 1 3) (a 2 3)
  have hE (i j : Fin 4) : E i j = true ↔ G.graph.Adj (f i) (f j) := by
    have heq : E i j = a i j := bits_eq a haSymm haDiag i j
    rw [heq]
    exact ha i j
  have liftPair (S : Finset (Fin 4)) (R : Fin G.n → Fin G.n → Prop)
      (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R (f i) (f j)) :
      ∀ x ∈ S.map f, ∀ y ∈ S.map f, x ≠ y → R x y := by
    intro x hx y hy hxy
    obtain ⟨i, hi, hix⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, hjy⟩ := Finset.mem_map.mp hy
    have hij : i ≠ j := by
      intro heq
      exact hxy (hix.symm.trans ((congrArg (fun k => f k) heq).trans hjy))
    rw [← hix, ← hjy]
    exact hS i hi j hj hij
  have liftIndep (S : Finset (Fin 4))
      (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → E i j = false) :
      G.graph.IsIndepSet (↑(S.map f) : Set (Fin G.n)) := by
    intro x hx y hy hxy
    refine liftPair S (fun u v => ¬ G.graph.Adj u v) ?_ x hx y hy hxy
    intro i hi j hj hij hadj
    have ht := (hE i j).mpr hadj
    rw [hS i hi j hj hij] at ht
    cases ht
  obtain ⟨P, _, hP, hcases⟩ :=
    fourBits_certificate (a 0 1) (a 0 2) (a 0 3) (a 1 2) (a 1 3) (a 2 3)
  let K : Finset (Fin 4) := Finset.univ \ P
  have hd : Disjoint (P.map f) (K.map f) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, hi, hiv⟩ := Finset.mem_map.mp hv
    obtain ⟨j, hj, hjv⟩ := Finset.mem_map.mp hw
    have hij : i = j := f.injective (hiv.trans hjv.symm)
    have hj' : j ∉ P := (Finset.mem_sdiff.mp hj).2
    exact hj' (hij ▸ hi)
  have hu : P.map f ∪ K.map f = W := by
    have hpk : P ∪ K = Finset.univ := by
      ext i
      by_cases hi : i ∈ P <;> simp [K, hi]
    rw [← Finset.map_union, hpk, hcover]
  rcases hcases with ⟨hne, hclique⟩ | ⟨hp, hk, hind, i, hi, j, hj, hlink⟩
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    left
    refine ⟨P.map f, K.map f, ⟨f i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩,
      hd, hu, liftIndep P hP, liftPair K G.graph.Adj ?_⟩
    intro x hx y hy hxy
    exact (hE x y).mp (hclique x hx y hy hxy)
  · right
    refine ⟨P.map f, K.map f, ?_, ?_, hd, hu, liftIndep P hP, liftIndep K hind,
      f i, Finset.mem_map.mpr ⟨i, hi, rfl⟩,
      f j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, (hE i j).mp hlink⟩
    · simpa only [Finset.card_map] using hp
    · simpa only [Finset.card_map] using hk

end PaperFour.FourVertexSplitOrTwoPairs

#print axioms PaperFour.FourVertexSplitOrTwoPairs.four_vertex_split_or_two_pairs
