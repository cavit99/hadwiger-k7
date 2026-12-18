import PaperFour.FiveRootForestPacking
import PaperFour.FixedSingleMatePath
import PaperFour.CompletionC5
import PaperFour.CompletionC6
import PaperFour.CompletionC7
import PaperFour.CompletionC8
import PaperFour.CompletionC9

namespace PaperFour.CompletionTableForestRowsWithOwnedBags
open C21 C21.Graph Finset
open scoped Classical
private def completionRowRoot (l : List (Fin 7)) (i : Fin 5) : Fin 7 :=
  (l[i.val]?).getD 0

private def completionRowParent (l : List (Option (Fin 5))) (i : Fin 5) :
    Option (Fin 5) :=
  (l[i.val]?).getD none

private def completionRowPair (a b : Fin 7) : Fin 7 × Fin 7 :=
  if a < b then (a, b) else (b, a)

private def CompletionRowOrderData (E : List (Fin 7 × Fin 7)) (q : Fin 7 × Fin 7)
    (s : Fin 5 → Fin 7) (p : Fin 5 → Option (Fin 5)) : Prop :=
  q.1 < q.2 ∧
  Function.Injective s ∧
  (∀ v : Fin 7, (v ≠ q.1 ∧ v ≠ q.2) ↔ ∃ i : Fin 5, s i = v) ∧
  (∀ i j : Fin 5, p j = some i → i < j) ∧
  ∀ i j : Fin 5, i < j →
    (p j = some i ↔ completionRowPair (s i) (s j) ∈ E)

private theorem completionRowOrderData_of_table
    (E : List (Fin 7 × Fin 7)) (q : Fin 7 × Fin 7)
    (h : ∃ Q : List (Fin 7 × Fin 7),
      (E, Q) ∈
        ([([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], [(2,6)]),
          ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)], [(4,6),(5,6)]),
          ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
            [(1,2),(1,3),(1,4),(2,6),(3,6),(4,6)]),
          ([(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], [(2,6),(3,6),(4,6)]),
          ([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], [(1,3),(1,4),(1,5)])] :
          List (List (Fin 7 × Fin 7) × List (Fin 7 × Fin 7))) ∧ q ∈ Q) :
    ∃ (s : Fin 5 → Fin 7) (p : Fin 5 → Option (Fin 5)), CompletionRowOrderData E q s p := by
  obtain ⟨Q, hrow, hq⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with hr | hr | hr | hr | hr
  all_goals
    have he := congrArg Prod.fst hr
    have hQ := congrArg Prod.snd hr
    dsimp only at he hQ
    subst E
    subst Q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rotate_left
  rcases hq with hq | hq
  rotate_left 2
  rcases hq with hq | hq | hq | hq | hq | hq
  rotate_left 6
  rcases hq with hq | hq | hq
  rotate_left 3
  rcases hq with hq | hq | hq
  rotate_left 3
  all_goals subst q
  refine ⟨completionRowRoot [3,0,5,1,4],
    completionRowParent [none,some 0,some 1,some 2,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [3,1,0,2,5],
    completionRowParent [none,some 0,some 1,some 2,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [3,1,0,2,4],
    completionRowParent [none,some 0,some 1,some 2,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [6,3,4,5,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [6,2,4,5,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [6,2,3,5,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [1,3,4,5,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [1,2,4,5,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [1,2,3,5,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [1,3,4,5,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [1,2,4,5,0],
    completionRowParent [none,none,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [1,2,3,5,0],
    completionRowParent [none,none,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [6,4,5,2,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [6,3,5,2,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  rotate_left
  refine ⟨completionRowRoot [6,3,4,2,0],
    completionRowParent [none,some 0,some 0,some 0,some 3], ?_⟩
  all_goals
    unfold CompletionRowOrderData Function.Injective
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.exists_fin_succ,
      Fin.exists_fin_zero, List.mem_cons, List.not_mem_nil, imp_iff_not_or,
      and_true, or_false]
    first
    | decide
    | norm_num [completionRowRoot, completionRowParent, completionRowPair,
        Fin.lt_def, Fin.ext_iff] <;> decide
private def completionRowOwnsIn (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) : Prop :=
  (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
  ∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i, j) ∈ m)

private theorem completionRow_vertexPair_eq {G : Graph} {t : Fin 7 → Fin G.n}
    (ht : Function.Injective t) {i j a b : Fin 7} (hij : i < j) (hab : a < b) :
    ({t i, t j} : Finset (Fin G.n)) = {t a, t b} ↔ (i, j) = (a, b) := by
  constructor
  · intro h
    have hi : t i ∈ ({t a, t b} : Finset (Fin G.n)) := by rw [← h]; simp
    have hj : t j ∈ ({t a, t b} : Finset (Fin G.n)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, ht.eq_iff] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact False.elim ((ne_of_lt hij) (hi.trans hj.symm))
    · exact Prod.ext hi hj
    · have hji : j < i := by simpa only [hi, hj] using hab
      exact False.elim (lt_asymm hij hji)
    · exact False.elim ((ne_of_lt hij) (hi.trans hj.symm))
  · intro h
    have hi : i = a := congrArg Prod.fst h
    have hj : j = b := congrArg Prod.snd h
    rw [hi, hj]

private theorem completionRowOwnsIn_image (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (m : Finset (Fin 7 × Fin 7)) (hm : ∀ r ∈ m, r.1 < r.2) (g : Fin G.n → Fin 6) :
    completionRowOwnsIn G A T t m g ↔
      (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        (g x = g y ↔ ({x, y} : Finset (Fin G.n)) ∈
          m.image (fun r => ({t r.1, t r.2} : Finset (Fin G.n)))) := by
  have hmem (i j : Fin 7) (hij : i < j) :
      ({t i, t j} : Finset (Fin G.n)) ∈
        m.image (fun r => ({t r.1, t r.2} : Finset (Fin G.n))) ↔ (i, j) ∈ m := by
    constructor
    · intro h
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp h
      have hir : (i, j) = r :=
        (completionRow_vertexPair_eq (G := G) ht hij (hm r hr)).mp he.symm
      rwa [hir]
    · intro h
      exact Finset.mem_image.mpr ⟨(i, j), h, rfl⟩
  have hroot (i : Fin 7) : t i ∈ T := (hT (t i)).mpr ⟨i, rfl⟩
  constructor
  · rintro ⟨hp, ho⟩
    refine ⟨hp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := (hT x).mp hx
    obtain ⟨j, hj⟩ := (hT y).mp hy
    subst x
    subst y
    have hne : i ≠ j := fun h => hxy (congrArg t h)
    rcases lt_or_gt_of_ne hne with hij | hji
    · rw [hmem i j hij]
      exact ho i j hij
    · have hcomm : g (t i) = g (t j) ↔ g (t j) = g (t i) := eq_comm
      have hpair : ({t i, t j} : Finset (Fin G.n)) = {t j, t i} := by
        ext z
        simp [or_comm]
      rw [hcomm, hpair, hmem j i hji]
      exact ho j i hji
  · rintro ⟨hp, ho⟩
    refine ⟨hp, ?_⟩
    intro i j hij
    rw [← hmem i j hij]
    exact ho (t i) (hroot i) (t j) (hroot j) (fun h => (ne_of_lt hij) (ht h))
private theorem completionRow_mate_path (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x) (hAT : Disjoint A T)
    (q e : Fin 7 × Fin 7) (hq : q.1 < q.2) (he : e.1 < e.2)
    (hd : [q.1, q.2, e.1, e.2].Nodup) (f : Fin G.n → Fin 6)
    (hf : completionRowOwnsIn G A T t {q} f)
    (hno : ¬ ∃ g, completionRowOwnsIn G A T t {q, e} g) :
    Within G.graph (fun x => x ∈ A ∪ T ∧ (f x = f (t e.1) ∨ f x = f (t e.2)))
      (t e.1) (t e.2) := by
  have hroot (i : Fin 7) : t i ∈ T := (hT (t i)).mpr ⟨i, rfl⟩
  have hsingle : ∀ r ∈ ({q} : Finset (Fin 7 × Fin 7)), r.1 < r.2 := by
    intro r hr
    rw [Finset.mem_singleton.mp hr]
    exact hq
  have hdouble : ∀ r ∈ ({q, e} : Finset (Fin 7 × Fin 7)), r.1 < r.2 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr
    · rwa [hr]
    · rwa [hr]
  apply FixedSingleMatePath.fixed_single_mate_path G T A
    (t q.1) (t q.2) (t e.1) (t e.2) f
  · simpa [List.nodup_cons, ht.eq_iff] using hd
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx <;> rw [hx] <;> exact hroot _
  · exact hAT
  · simpa only [Finset.image_singleton] using
      (completionRowOwnsIn_image G A T t ht hT {q} hsingle f).mp hf
  · rintro ⟨g, hg⟩
    exact ⟨g, (completionRowOwnsIn_image G A T t ht hT {q, e} hdouble g).mpr
      (by simpa only [Finset.image_insert, Finset.image_singleton] using hg)⟩ |> hno

private theorem completionRow_pack (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (q : Fin 7 × Fin 7)
    (f : Fin G.n → Fin 6) (s : Fin 5 → Fin 7) (p : Fin 5 → Option (Fin 5))
    (ht : Function.Injective t) (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (hAT : Disjoint A T)
    (hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j))
    (hf : completionRowOwnsIn G A T t {q} f)
    (hno : ∀ e ∈ E, [q.1, q.2, e.1, e.2].Nodup →
      ¬ ∃ g, completionRowOwnsIn G A T t {q, e} g)
    (hdata : CompletionRowOrderData E q s p) :
    ∃ M : C21.Model (⊤ : SimpleGraph (Fin 5)) G.graph,
      (∀ i, M.bag i (t (s i))) ∧
      ∀ i x, M.bag i x → x ∈ A ∪ T ∧ f x ≠ f (t q.1) := by
  obtain ⟨hq, hs, hrest, hp, hparent⟩ := hdata
  have hoff (i : Fin 5) : s i ≠ q.1 ∧ s i ≠ q.2 :=
    (hrest (s i)).mpr ⟨i, rfl⟩
  have hcolour (i : Fin 5) (b : Fin 7) (hib : s i ≠ b) :
      f (t (s i)) ≠ f (t b) := by
    intro h
    rcases lt_or_gt_of_ne hib with hlt | hlt
    · have heq : (s i, b) = q := Finset.mem_singleton.mp ((hf.2 _ _ hlt).mp h)
      exact (hoff i).1 (congrArg Prod.fst heq)
    · have heq : (b, s i) = q := Finset.mem_singleton.mp ((hf.2 _ _ hlt).mp h.symm)
      exact (hoff i).2 (congrArg Prod.snd heq)
  let H := (A ∪ T).filter (fun x => f x ≠ f (t q.1))
  have hroot (i : Fin 5) : t (s i) ∈ H := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_union_right A ((hT _).mpr ⟨s i, rfl⟩), hcolour i q.1 (hoff i).1⟩
  have hcolinj : Function.Injective (fun i : Fin 5 => f (t (s i))) := by
    intro i j h
    by_contra hij
    exact hcolour i (s j) (fun hh => hij (hs hh)) h
  have hmissing (i j : Fin 5) (hij : i < j)
      (hna : ¬ G.graph.Adj (t (s i)) (t (s j))) : p j = some i := by
    apply (hparent i j hij).mpr
    rcases lt_or_gt_of_ne (fun h => (ne_of_lt hij) (hs h)) with hlt | hlt
    · simpa only [completionRowPair, if_pos hlt] using
        (hE (s i) (s j)).mpr ⟨hlt, hna⟩
    · simpa only [completionRowPair, if_neg (not_lt_of_ge hlt.le)] using
        (hE (s j) (s i)).mpr ⟨hlt, fun ha => hna ha.symm⟩
  have hmate (i j : Fin 5) (he : (s i, s j) ∈ E) :
      Within G.graph (fun x => x ∈ H ∧ (f x = f (t (s i)) ∨ f x = f (t (s j))))
        (t (s i)) (t (s j)) := by
    have hlt := ((hE (s i) (s j)).mp he).1
    have hd : [q.1, q.2, s i, s j].Nodup := by
      simp [List.nodup_cons, ne_of_lt hq, ne_of_lt hlt,
        Ne.symm (hoff i).1, Ne.symm (hoff i).2, Ne.symm (hoff j).1, Ne.symm (hoff j).2]
    have hw := completionRow_mate_path G A T t ht hT hAT q (s i, s j) hq hlt hd
      f hf (hno (s i, s j) he hd)
    apply hw.mono
    intro x hx
    refine ⟨Finset.mem_filter.mpr ⟨hx.1, ?_⟩, hx.2⟩
    intro hxq
    rcases hx.2 with hi | hj
    · exact hcolour i q.1 (hoff i).1 (hi.symm.trans hxq)
    · exact hcolour j q.1 (hoff j).1 (hj.symm.trans hxq)
  have hpaths (i j : Fin 5) (hij : p j = some i) :
      Within G.graph (fun x => x ∈ H ∧ (f x = f (t (s i)) ∨ f x = f (t (s j))))
        (t (s i)) (t (s j)) := by
    have hil := hp i j hij
    have he := (hparent i j hil).mp hij
    rcases lt_or_gt_of_ne (fun h => (ne_of_lt hil) (hs h)) with hlt | hlt
    · exact hmate i j (by simpa only [completionRowPair, if_pos hlt] using he)
    · have hw := (hmate j i (by
        simpa only [completionRowPair, if_neg (not_lt_of_ge hlt.le)] using he)).reverse
      exact hw.mono (fun _ hx => ⟨hx.1, hx.2.symm⟩)
  obtain ⟨M, hM, hMH⟩ :=
    FiveRootForestPacking.five_root_forest_packing G H (fun i => t (s i)) f p
      (ht.comp hs) hroot hcolinj hp hmissing hpaths
  exact ⟨M, hM, fun i x hx => Finset.mem_filter.mp (hMH i x hx)⟩
private theorem completionRow_reindex {I V : Type} {G : SimpleGraph V}
    (k : I → Fin 5) (hk : Function.Injective k)
    (M : C21.Model (⊤ : SimpleGraph (Fin 5)) G) :
    ∃ N : C21.Model (⊤ : SimpleGraph I) G,
      ∀ i x, N.bag i x ↔ M.bag (k i) x := by
  have hne {i j : I} (h : i ≠ j) : k i ≠ k j := fun e => h (hk e)
  have hadj {i j : I} (h : (⊤ : SimpleGraph I).Adj i j) :
      (⊤ : SimpleGraph (Fin 5)).Adj (k i) (k j) := by
    change i ≠ j at h
    change k i ≠ k j
    exact hne h
  refine ⟨{
    bag := fun i => M.bag (k i)
    inhabited := ?_
    exclusive := ?_
    connected := ?_
    contact := ?_
  }, fun _ _ => Iff.rfl⟩
  · intro i
    first
    | exact M.inhabited (k i)
    | solve_by_elim [M.inhabited]
  · first
    | intro i j h
      solve_by_elim [M.exclusive]
    | intros
      solve_by_elim [M.exclusive]
    | cases M
      intros
      grind
  · first
    | intro i
      solve_by_elim [M.connected]
    | intros
      solve_by_elim [M.connected]
  · first
    | intro i j h
      solve_by_elim [M.contact]
    | intros
      solve_by_elim [M.contact]
private theorem completionRow_same_bag {I V : Type} {H : SimpleGraph I} {G : SimpleGraph V}
    (M : C21.Model H G) {i j : I} {x : V} (hi : M.bag i x) (hj : M.bag j x) :
    i = j := by
  first
  | solve_by_elim [M.exclusive]
  | by_contra hne
    have hb := And.intro hi hj
    first
    | solve_by_elim [M.exclusive]
    | have hd : Disjoint (M.bag i : Set V) (M.bag j : Set V) := by
        solve_by_elim [M.exclusive]
      exact Set.disjoint_left.mp hd hi hj
    | cases M
      grind

theorem completion_table_forest_rows_with_owned_bags : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (q : Fin 7 × Fin 7) (f : Fin G.n → Fin 6), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → Disjoint A T → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∃ Q : List (Fin 7 × Fin 7), (E,Q) ∈ ([([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(2,6)]), ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)],[(4,6),(5,6)]), ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(1,2),(1,3),(1,4),(2,6),(3,6),(4,6)]), ([(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(2,6),(3,6),(4,6)]), ([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(1,3),(1,4),(1,5)])] : List (List (Fin 7 × Fin 7) × List (Fin 7 × Fin 7))) ∧ q ∈ Q) → let ownsIn := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)); ownsIn {q} f → (∀ e ∈ E, [q.1,q.2,e.1,e.2].Nodup → ¬ ∃ g, ownsIn {q,e} g) → let R := (univ : Finset (Fin 7)) \ {q.1,q.2}; ∃ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ insert (t i.val) A ∧ f x ≠ f (t q.1)) := by
  intro G A T t E q f ht hT hAT hE htable
  dsimp only
  intro hf hno
  obtain ⟨s, p, hdata⟩ := completionRowOrderData_of_table E q htable
  obtain ⟨M, hroots, hsupp⟩ :=
    completionRow_pack G A T t E q f s p ht hT hAT hE hf hno hdata
  have hrest : ∀ b : Fin 7, (b ≠ q.1 ∧ b ≠ q.2) ↔ ∃ j : Fin 5, s j = b :=
    hdata.2.2.1
  let R := (univ : Finset (Fin 7)) \ {q.1, q.2}
  have hcover (i : ↥R) : ∃ j : Fin 5, s j = i.val := by
    apply (hrest i.val).mp
    have hi : i.val ∈ (univ : Finset (Fin 7)) \ {q.1, q.2} := i.property
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp hi).2
  choose k hk using hcover
  have hkinj : Function.Injective k := by
    intro i j hij
    apply Subtype.ext
    rw [← hk i, ← hk j, hij]
  obtain ⟨N, hN⟩ := completionRow_reindex k hkinj M
  change ∃ N : C21.Model (⊤ : SimpleGraph (↥R)) G.graph,
    (∀ i, N.bag i (t i.val)) ∧
    ∀ i x, N.bag i x → x ∈ insert (t i.val) A ∧ f x ≠ f (t q.1)
  refine ⟨N, ?_, ?_⟩
  · intro i
    exact (hN i (t i.val)).mpr (by simpa only [hk i] using hroots (k i))
  · intro i x hix
    have hm := (hN i x).mp hix
    obtain ⟨hx, hcol⟩ := hsupp (k i) x hm
    refine ⟨?_, hcol⟩
    rcases Finset.mem_union.mp hx with hxA | hxT
    · exact Finset.mem_insert_of_mem hxA
    · obtain ⟨b, hb⟩ := (hT x).mp hxT
      have hqcol : f (t q.1) = f (t q.2) :=
        (hf.2 q.1 q.2 hdata.1).mpr (by simp)
      have hb1 : b ≠ q.1 := by
        intro he
        apply hcol
        rw [← hb, he]
      have hb2 : b ≠ q.2 := by
        intro he
        apply hcol
        rw [← hb, he]
        exact hqcol.symm
      obtain ⟨j, hj⟩ := (hrest b).mp ⟨hb1, hb2⟩
      have hjx : M.bag j x := by
        rw [← hb, ← hj]
        exact hroots j
      have hij : k i = j := completionRow_same_bag M hm hjx
      have hxroot : x = t i.val := by
        rw [← hb, ← hj, ← hij, hk i]
      exact Finset.mem_insert.mpr (Or.inl hxroot)

end PaperFour.CompletionTableForestRowsWithOwnedBags

#print axioms PaperFour.CompletionTableForestRowsWithOwnedBags.completion_table_forest_rows_with_owned_bags
