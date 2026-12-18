import PaperFour.NontrivialTables
import PaperFour.ReduceTables
import PaperFour.NoSeven

namespace PaperFour.DenseAlternatives
open C21 C21.Graph Finset
open scoped Classical
private theorem dense_compl_adj_iff_nonadj
    (G : Graph) (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    {i j : Fin 7} (hij : i ≠ j) :
    G.graphᶜ.Adj (t i) (t j) ↔ ¬ G.graph.Adj (t i) (t j) := by
  have hne : t i ≠ t j := fun h => hij (ht h)
  first
  | exact ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
  | simp [SimpleGraph.compl_adj, hne]

private theorem dense_retain_c7
    (G : Graph) (T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (f : Fin 7 → Fin 7 → Bool)
    (hf : ∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j)))
    (hcycle : ∀ i j, i ≠ j → (f i j = true ↔ i + 1 = j ∨ j + 1 = i)) :
    ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
      (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
      (∀ i j, G.graphᶜ.Adj (s i) (s j) ↔ i + 1 = j ∨ j + 1 = i) := by
  refine ⟨t, ht, hT, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    have hloop : ¬ G.graphᶜ.Adj (t i) (t i) := by simp
    have hsucc : ¬ (i + 1 = i ∨ i + 1 = i) := by
      fin_cases i <;> decide
    exact iff_of_false hloop hsucc
  · exact (dense_compl_adj_iff_nonadj G t ht hij).trans
      ((hf i j hij).symm.trans (hcycle i j hij))
private theorem dense_label_cut
    (G : Graph) (T : Finset (Fin G.n)) (hcard : T.card = 7) :
    ∃ (t : Fin 7 → Fin G.n) (f : Fin 7 → Fin 7 → Bool),
      Function.Injective t ∧
      (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧
      (∀ i j, f i j = true ↔ G.graphᶜ.Adj (t i) (t j)) ∧
      (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) := by
  classical
  have h : Fintype.card ↥T = 7 := by simpa using hcard
  let e : Fin 7 ≃ ↥T := ((Fintype.equivFin ↥T).trans (finCongr h)).symm
  let t : Fin 7 → Fin G.n := fun i => (e i).val
  have ht : Function.Injective t := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hT : ∀ x, x ∈ T ↔ ∃ i, t i = x := by
    intro x
    constructor
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    · rintro ⟨i, hi⟩
      rw [← hi]
      exact (e i).property
  let f : Fin 7 → Fin 7 → Bool :=
    fun i j => if G.graphᶜ.Adj (t i) (t j) then true else false
  have hf : ∀ i j, f i j = true ↔ G.graphᶜ.Adj (t i) (t j) := by
    intro i j
    change (if G.graphᶜ.Adj (t i) (t j) then true else false) = true ↔
      G.graphᶜ.Adj (t i) (t j)
    by_cases hij : G.graphᶜ.Adj (t i) (t j) <;> simp [hij]
  refine ⟨t, f, ht, hT, hf, ?_⟩
  intro i j hij
  exact (hf i j).trans (dense_compl_adj_iff_nonadj G t ht hij)
private theorem dense_label_bounds
    (G : Graph) (T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hmem : ∀ i, t i ∈ T)
    (f : Fin 7 → Fin 7 → Bool)
    (hf : ∀ i j, f i j = true ↔ G.graphᶜ.Adj (t i) (t j))
    (htriangle : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      G.graphᶜ.Adj x y → G.graphᶜ.Adj y z → ¬ G.graphᶜ.Adj z x)
    (hbound : ∀ I ⊆ T, G.graphᶜ.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 4) :
    (∀ i j k, f i j = true → f j k = true → f k i = false) ∧
      (∀ I : Finset (Fin 7),
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i j = false) → I.card ≤ 4) := by
  constructor
  · intro i j k hij hjk
    have hn := htriangle (t i) (hmem i) (t j) (hmem j) (t k) (hmem k)
      ((hf i j).mp hij) ((hf j k).mp hjk)
    cases hki : f k i with
    | false => rfl
    | true => exact (hn ((hf k i).mp hki)).elim
  · intro I hI
    have hsub : I.image t ⊆ T := by
      intro x hx
      obtain ⟨i, _, hix⟩ := Finset.mem_image.mp hx
      rw [← hix]
      exact hmem i
    have hind : G.graphᶜ.IsIndepSet (↑(I.image t) : Set (Fin G.n)) := by
      intro x hx y hy hxy hadj
      have hx' : x ∈ I.image t := hx
      have hy' : y ∈ I.image t := hy
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx'
      obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hy'
      have hij : i ≠ j := by
        intro h
        exact hxy (hix.symm.trans ((congrArg t h).trans hjy))
      have ha : G.graphᶜ.Adj (t i) (t j) := by
        simpa only [hix, hjy] using hadj
      have hb := (hf i j).mpr ha
      simp [hI i hi j hj hij] at hb
    simpa only [Finset.card_image_of_injective I ht] using hbound (I.image t) hsub hind
private theorem dense_retain_row
    (G : Graph) (T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (rows : List (List (Fin 7 × Fin 7)))
    (p : Equiv.Perm (Fin 7)) (M : List (Fin 7 × Fin 7))
    (hM : M ∈ rows)
    (hrow : ∀ i j : Fin 7, i ≠ j →
      ((M.contains (i, j) || M.contains (j, i)) = true ↔
        G.graphᶜ.Adj (t (p i)) (t (p j)))) :
    ∃ s : Fin 7 → Fin G.n, Function.Injective s ∧
      (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧
      ∃ N ∈ rows, let f := fun i j : Fin 7 => N.contains (i, j) || N.contains (j, i)
        ∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (s i) (s j)) := by
  let s : Fin 7 → Fin G.n := fun i => t (p i)
  have hs : Function.Injective s := ht.comp p.injective
  refine ⟨s, hs, ?_, M, hM, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (hT x).mp hx
      refine ⟨p.symm i, ?_⟩
      change t (p (p.symm i)) = x
      rw [p.apply_symm_apply]
      exact hi
    · rintro ⟨i, hi⟩
      exact (hT x).mpr ⟨p i, hi⟩
  · change ∀ i j : Fin 7, i ≠ j →
      ((M.contains (i, j) || M.contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))
    intro i j hij
    exact (hrow i j hij).trans (dense_compl_adj_iff_nonadj G s hs hij)
private theorem dense_table_input
    (G : Graph) (T : Finset (Fin G.n))
    (hcrit : G.Critical) (hconn : KConnected 7 G) (hcard : T.card = 7)
    (hcut : PaperFour.Cut G T) (hneigh : ∀ x, G.neighbours x ≠ T)
    (htwo : ∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T,
      Within G.graph (fun z => z ∉ T) a b ∨
      Within G.graph (fun z => z ∉ T) a c ∨
      Within G.graph (fun z => z ∉ T) b c)
    (hnoindep : ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n)))) :
    ∃ (t : Fin 7 → Fin G.n) (f : Fin 7 → Fin 7 → Bool),
      Function.Injective t ∧
      (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧
      (∀ i j, f i j = true ↔ G.graphᶜ.Adj (t i) (t j)) ∧
      (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) ∧
      (∀ i, f i i = false) ∧
      (∀ i j, f i j = f j i) ∧
      (∀ i j k, f i j = true → f j k = true → f k i = false) ∧
      (∀ I : Finset (Fin 7),
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i j = false) → I.card ≤ 4) := by
  obtain ⟨htriangle, hbound⟩ :=
    PaperFour.DenseBranch.dense_branch G T hcrit hconn hcard hcut hneigh htwo hnoindep
  obtain ⟨t, f, ht, hT, hcompl, hnonadj⟩ := dense_label_cut G T hcard
  have hmem (i : Fin 7) : t i ∈ T := (hT (t i)).2 ⟨i, rfl⟩
  obtain ⟨htri, hind⟩ := dense_label_bounds G T t ht hmem f hcompl htriangle hbound
  refine ⟨t, f, ht, hT, hcompl, hnonadj, ?_, ?_, htri, hind⟩
  · intro i
    cases hi : f i i with
    | false => rfl
    | true =>
      exfalso
      exact ((hcompl i i).1 hi).ne rfl
  · intro i j
    have hsym : f i j = true ↔ f j i = true :=
      ⟨fun h => (hcompl j i).2 ((hcompl i j).1 h).symm,
       fun h => (hcompl i j).2 ((hcompl j i).1 h).symm⟩
    cases hi : f i j <;> cases hj : f j i <;> simp [hi, hj] at hsym ⊢
theorem dense_alternatives : ∀ (G : Graph) (T : Finset (Fin G.n)), G.Critical → KConnected 7 G → T.card = 7 →
    PaperFour.Cut G T → (∀ x, G.neighbours x ≠ T) →
    (∀ a ∉ T, ∀ b ∉ T, ∀ c ∉ T, Within G.graph (fun z => z ∉ T) a b ∨
      Within G.graph (fun z => z ∉ T) a c ∨ Within G.graph (fun z => z ∉ T) b c) →
    ¬ (∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) →
∀ (A B : Finset (Fin G.n)), G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t) → (∀ t : Fin 7 → Fin G.n, Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → let linked := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) U) ∧ Y ⊆ insert (t c) (insert (t d) U) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); let rooted := fun (U : Finset (Fin G.n)) (R : List (Fin 7)) => ∃ M : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph, (∀ i : ↥R.toFinset, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ U ∪ R.toFinset.image t); let good := fun (U : Finset (Fin G.n)) (f : Fin 7 → Fin 7 → Bool) => (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked U a b c d → f i j = true → [a,b,c,d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) ∧ (∀ a b c d : Fin 7, [a,b,c,d].Nodup → ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) → linked U a b c d ∧ linked U a c b d ∧ linked U a d b c → rooted U [a,b,c,d]); ∀ f : Fin 7 → Fin 7 → Bool, (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) → good A f ∧ good B f) → (∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ (∀ i j, G.graphᶜ.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i)) ∨ (∃ r : Fin G.n, ∃ X Y : Finset (Fin G.n), X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ r ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = r) ∨ (∃ s : Fin 7 → Fin G.n, Function.Injective s ∧ (∀ x, x ∈ T ↔ ∃ i, s i = x) ∧ ∃ M ∈ [([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)),([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)),([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7))], let f := fun x y : Fin 7 => M.contains (x,y) || M.contains (y,x); (∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (s i) (s j)))) := by
  intro G T hc hk hT hcut hn hw ht A B hs hgood
  obtain ⟨t,hi,hr,h⟩ := PaperFour.NontrivialTables.nontrivial_tables G T hc hk hT hcut hn hw ht
  rcases h with hcy | ⟨E,he,hf⟩
  · exact Or.inl ⟨t,hi,hr,hcy⟩
  · right
    let f := fun x y : Fin 7 => E.contains (x,y) || E.contains (y,x)
    have hiff : ∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j)) := by
      intro i j hij
      exact (hf i j).trans (show (t i ≠ t j ∧ ¬ G.graph.Adj (t i) (t j)) ↔ _ from and_iff_right (hi.ne hij))
    obtain ⟨ha,hb⟩ := hgood t hi hr f hiff
    exact PaperFour.ReduceTables.reduce_tables G T t A B hs hi hr E he hiff ha hb (PaperFour.NoSeven.exclude_clique_minor G hc hk)

end PaperFour.DenseAlternatives

#print axioms PaperFour.DenseAlternatives.dense_alternatives
