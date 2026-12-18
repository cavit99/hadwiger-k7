import PaperFour.CompletionC8
import PaperFour.FixedSingleMatePath
import PaperFour.FiveRootForestPacking
import PaperFour.HiddenSide
import PaperFour.ModelToRooted

namespace PaperFour.CEightFinishFromProtectedSingle
open C21 C21.Graph Finset
open scoped Classical
private theorem ceight_ordered_image_pair {V : Type*} [DecidableEq V]
    {t : Fin 7 → V} (ht : Function.Injective t)
    {i j k l : Fin 7} (hij : i < j) (hkl : k < l) :
    ({t i, t j} : Finset V) = {t k, t l} ↔ (i, j) = (k, l) := by
  constructor
  · intro h
    have hi : t i ∈ ({t k, t l} : Finset V) := by rw [← h]; simp
    have hj : t j ∈ ({t k, t l} : Finset V) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have hi' := ht hi
      have hj' := ht hj
      omega
    · exact Prod.ext (ht hi) (ht hj)
    · have hi' := ht hi
      have hj' := ht hj
      omega
    · have hi' := ht hi
      have hj' := ht hj
      omega
  · intro h
    have hi : i = k := congrArg Prod.fst h
    have hj : j = l := congrArg Prod.snd h
    rw [hi, hj]

private theorem ceight_indexed_ownership {V : Type*} [DecidableEq V]
    (T : Finset V) (t : Fin 7 → V) (g : V → Fin 6)
    (ht : Function.Injective t) (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (m : Finset (Fin 7 × Fin 7)) (hm : ∀ q ∈ m, q.1 < q.2) :
    (∀ i j, i < j → (g (t i) = g (t j) ↔ (i, j) ∈ m)) ↔
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        (g x = g y ↔ {x, y} ∈ m.image (fun q => ({t q.1, t q.2} : Finset V)))) := by
  have hmem (i j : Fin 7) (hij : i < j) :
      ({t i, t j} : Finset V) ∈ m.image (fun q => ({t q.1, t q.2} : Finset V)) ↔
        (i, j) ∈ m := by
    constructor
    · intro h
      obtain ⟨⟨k, l⟩, hkl, he⟩ := Finset.mem_image.mp h
      have he' : (k, l) = (i, j) :=
        (ceight_ordered_image_pair ht (hm (k, l) hkl) hij).mp he
      simpa only [he'] using hkl
    · intro h
      exact Finset.mem_image.mpr ⟨(i, j), h, rfl⟩
  have htT (i : Fin 7) : t i ∈ T := (hT (t i)).2 ⟨i, rfl⟩
  constructor
  · intro h x hx y hy hxy
    obtain ⟨i, hi⟩ := (hT x).mp hx
    obtain ⟨j, hj⟩ := (hT y).mp hy
    subst x
    subst y
    have hij : i ≠ j := fun he => hxy (congrArg t he)
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (h i j hij).trans (hmem i j hij).symm
    · have hs : ({t i, t j} : Finset V) = {t j, t i} := by
        ext z
        simp [or_comm]
      rw [hs]
      exact (eq_comm : g (t i) = g (t j) ↔ g (t j) = g (t i)).trans
        ((h j i hji).trans (hmem j i hji).symm)
  · intro h i j hij
    exact (h (t i) (htT i) (t j) (htT j)
      (fun he => (ne_of_lt hij) (ht he))).trans (hmem i j hij)

private theorem ceight_disjoint_completion_26 (i j : Fin 7) :
    let E := ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] :
      List (Fin 7 × Fin 7))
    (i,j) ∈ E → i ≠ 2 → i ≠ 6 → j ≠ 2 → j ≠ 6 → (i,j) ≠ (1,5) →
      ∃ p ∈ E, [2,6,i,j,p.1,p.2].Nodup := by
  intro E he hi2 hi6 hj2 hj6 hnot
  have hcert := (PaperFour.CompletionC8.completion_c8).1 (2,6) (by decide)
  have hc : ∃ p ∈ E,
      (p.1 ≠ 2 ∧ p.1 ≠ 6 ∧ p.2 ≠ 2 ∧ p.2 ≠ 6) ∧
        p.1 ≠ i ∧ p.1 ≠ j ∧ p.2 ≠ i ∧ p.2 ≠ j := by
    exact (hcert.2 (i,j) he ⟨hi2, hi6, hj2, hj6⟩).2
      (by simpa only [List.mem_singleton] using hnot)
  have hord (q : Fin 7 × Fin 7) (hq : q ∈ E) : q.1 < q.2 := by
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨p, hp, ⟨hp12, hp16, hp22, hp26⟩, hpi, hpj, hqi, hqj⟩ := hc
  have h26 : (2 : Fin 7) ≠ 6 := by decide
  refine ⟨p, hp, ?_⟩
  simp [List.nodup_cons, h26, hi2.symm, hi6.symm, hj2.symm, hj6.symm,
    hp12.symm, hp16.symm, hp22.symm, hp26.symm, hpi.symm, hpj.symm,
    hqi.symm, hqj.symm, ne_of_lt (hord (i,j) he), ne_of_lt (hord p hp)]
private theorem ceight_protected_single_paths
    (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (f : Fin G.n → Fin 6) (hAT : Disjoint A T)
    (ht : Function.Injective t) (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x) :
    let E := ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] :
      List (Fin 7 × Fin 7))
    (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) →
    let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) =>
      (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
        ∀ i j, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)
    owns {(2,6)} f →
    Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f (t 1) ∨ f z = f (t 5)))
      (t 1) (t 5) →
    (∀ e ∈ E, ∀ p ∈ E, [(2 : Fin 7),6,e.1,e.2,p.1,p.2].Nodup →
      ¬ ∃ g, owns {(2,6),e} g) →
    ∀ i j, (i,j) ∈ E → i ≠ 2 → i ≠ 6 → j ≠ 2 → j ≠ 6 →
      Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f (t i) ∨ f z = f (t j)))
        (t i) (t j) := by
  intro E hE owns hf h15 hno i j he hi2 hi6 hj2 hj6
  by_cases he15 : (i,j) = (1,5)
  · have hi : i = 1 := congrArg Prod.fst he15
    have hj : j = 5 := congrArg Prod.snd he15
    rw [hi, hj]
    exact h15
  obtain ⟨p, hp, hnp⟩ := ceight_disjoint_completion_26 i j he hi2 hi6 hj2 hj6 he15
  have hij := ((hE i j).mp he).1
  have h26 : (2 : Fin 7) < 6 := by decide
  have hn : [t 2, t 6, t i, t j].Nodup := by
    simp [List.nodup_cons, ht.eq_iff, ne_of_lt h26, hi2.symm, hi6.symm,
      hj2.symm, hj6.symm, ne_of_lt hij]
  have hs : {t 2, t 6, t i, t j} ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · exact (hT x).2 ⟨2, h.symm⟩
    · exact (hT x).2 ⟨6, h.symm⟩
    · exact (hT x).2 ⟨i, h.symm⟩
    · exact (hT x).2 ⟨j, h.symm⟩
  have hm₁ (q : Fin 7 × Fin 7) (hq : q ∈ ({(2,6)} : Finset (Fin 7 × Fin 7))) :
      q.1 < q.2 := by
    rw [Finset.mem_singleton.mp hq]
    exact h26
  have hm₂ (q : Fin 7 × Fin 7) (hq : q ∈ ({(2,6),(i,j)} : Finset (Fin 7 × Fin 7))) :
      q.1 < q.2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h
    · rw [h]
      exact h26
    · rw [h]
      exact hij
  apply PaperFour.FixedSingleMatePath.fixed_single_mate_path G T A
    (t 2) (t 6) (t i) (t j) f hn hs hAT
  · refine ⟨hf.1, ?_⟩
    simpa only [Finset.image_singleton] using
      (ceight_indexed_ownership T t f ht hT {(2,6)} hm₁).mp hf.2
  · intro hex
    obtain ⟨g, hgc, hge⟩ := hex
    apply hno (i,j) he p hp hnp
    refine ⟨g, hgc, (ceight_indexed_ownership T t g ht hT {(2,6),(i,j)} hm₂).mpr ?_⟩
    simpa only [Finset.image_insert, Finset.image_singleton] using hge
private def ceight_forest_root (i : Fin 5) : Fin 7 :=
  if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 4 else if i = 3 then 5 else 0

private theorem ceight_pack_off_26
    (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (f : Fin G.n → Fin 6) (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (hcol : ∀ i j : Fin 7, i < j →
      (f (t i) = f (t j) ↔ (i,j) ∈ ({(2,6)} : Finset (Fin 7 × Fin 7)))) :
    let E := ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] :
      List (Fin 7 × Fin 7))
    (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) →
    (∀ i j, (i,j) ∈ E → i ≠ 2 → i ≠ 6 → j ≠ 2 → j ≠ 6 →
      Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f (t i) ∨ f z = f (t j)))
        (t i) (t j)) →
    ∃ M : Model (⊤ : SimpleGraph (Fin 5)) G.graph,
      (∀ i : Fin 5, M.bag i (t (ceight_forest_root i))) ∧
        ∀ (i : Fin 5) (x : Fin G.n), M.bag i x →
          x ∈ A ∨ ∃ j : Fin 5, t (ceight_forest_root j) = x := by
  intro E hE hpaths
  let r := ceight_forest_root
  let p : Fin 5 → Option (Fin 5) := fun j =>
    if j = 0 then none else if j = 4 then some 3 else some 0
  let H := (A ∪ T).filter (fun x => f x ≠ f (t 2))
  have hri : Function.Injective r := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hr (i : Fin 5) : r i ≠ 2 ∧ r i ≠ 6 := by
    fin_cases i <;> decide
  have hrs (j : Fin 7) : j ≠ 2 → j ≠ 6 → ∃ i : Fin 5, r i = j := by
    fin_cases j
    · exact fun _ _ => ⟨4, rfl⟩
    · exact fun _ _ => ⟨0, rfl⟩
    · exact fun h _ => (h rfl).elim
    · exact fun _ _ => ⟨1, rfl⟩
    · exact fun _ _ => ⟨2, rfl⟩
    · exact fun _ _ => ⟨3, rfl⟩
    · exact fun _ h => (h rfl).elim
  have hsep (i j : Fin 7) (hi2 : i ≠ 2) (hi6 : i ≠ 6) (hij : i ≠ j) :
      f (t i) ≠ f (t j) := by
    intro he
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hp := Finset.mem_singleton.mp ((hcol i j hlt).mp he)
      exact hi2 (congrArg Prod.fst hp)
    · have hp := Finset.mem_singleton.mp ((hcol j i hlt).mp he.symm)
      exact hi6 (congrArg Prod.snd hp)
  have hkeep (i : Fin 5) : f (t (r i)) ≠ f (t 2) :=
    hsep (r i) 2 (hr i).1 (hr i).2 (hr i).1
  have hroot (i : Fin 5) : t (r i) ∈ H :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_union_right A ((hT _).mpr ⟨r i, rfl⟩), hkeep i⟩
  have hfc : Function.Injective (fun i : Fin 5 => f (t (r i))) := by
    intro i j he
    by_contra hij
    exact hsep (r i) (r j) (hr i).1 (hr i).2 (fun h => hij (hri h)) he
  have horder (i j : Fin 5) : p j = some i → i < j := by
    fin_cases i <;> fin_cases j <;> decide
  have hparent (i j : Fin 5) :
      i < j → ((r i,r j) ∈ E ∨ (r j,r i) ∈ E) → p j = some i := by
    fin_cases i <;> fin_cases j <;> decide
  have hedge (i j : Fin 5) :
      p j = some i → (r i,r j) ∈ E ∨ (r j,r i) ∈ E := by
    fin_cases i <;> fin_cases j <;> decide
  have hmissing (i j : Fin 5) (hij : i < j) (hn : ¬ G.graph.Adj (t (r i)) (t (r j))) :
      p j = some i := by
    apply hparent i j hij
    rcases lt_or_gt_of_ne (fun he => (ne_of_lt hij) (hri he)) with hh | hh
    · exact Or.inl ((hE (r i) (r j)).mpr ⟨hh, hn⟩)
    · exact Or.inr ((hE (r j) (r i)).mpr ⟨hh, fun ha => hn ha.symm⟩)
  have hpath (i j : Fin 5) (hij : p j = some i) :
      Within G.graph (fun z => z ∈ H ∧ (f z = f (t (r i)) ∨ f z = f (t (r j))))
        (t (r i)) (t (r j)) := by
    have hw : Within G.graph
        (fun z => z ∈ A ∪ T ∧ (f z = f (t (r i)) ∨ f z = f (t (r j))))
        (t (r i)) (t (r j)) := by
      rcases hedge i j hij with he | he
      · exact hpaths (r i) (r j) he (hr i).1 (hr i).2 (hr j).1 (hr j).2
      · have h := hpaths (r j) (r i) he (hr j).1 (hr j).2 (hr i).1 (hr i).2
        exact h.reverse.mono (fun _ hz => ⟨hz.1, hz.2.symm⟩)
    apply hw.mono
    intro z hz
    refine ⟨Finset.mem_filter.mpr ⟨hz.1, ?_⟩, hz.2⟩
    rcases hz.2 with he | he
    · exact he ▸ hkeep i
    · exact he ▸ hkeep j
  obtain ⟨M, hM, hMH⟩ :=
    PaperFour.FiveRootForestPacking.five_root_forest_packing G H (fun i => t (r i))
      f p (ht.comp hri) hroot hfc horder hmissing hpath
  refine ⟨M, hM, ?_⟩
  intro i x hx
  obtain ⟨hxAT, hx2⟩ := Finset.mem_filter.mp (hMH i x hx)
  rcases Finset.mem_union.mp hxAT with hxA | hxT
  · exact Or.inl hxA
  obtain ⟨j, hj⟩ := (hT x).mp hxT
  have hj2 : j ≠ 2 := by
    intro he
    apply hx2
    rw [← hj, he]
  have hj6 : j ≠ 6 := by
    intro he
    apply hx2
    rw [← hj, he]
    exact ((hcol 2 6 (by decide)).mpr (by simp)).symm
  obtain ⟨k, hk⟩ := hrs j hj2 hj6
  exact Or.inr ⟨k, (congrArg t hk).trans hj⟩
private theorem ceight_reindex_model {I J V : Type} {G : SimpleGraph V}
    (u : I → J) (hu : Function.Injective u) (M : Model (⊤ : SimpleGraph J) G) :
    ∃ N : Model (⊤ : SimpleGraph I) G, ∀ i x, N.bag i x ↔ M.bag (u i) x := by
  refine ⟨{ bag := fun i => M.bag (u i)
            inhabited := ?_
            exclusive := ?_
            connected := ?_
            contact := ?_ }, ?hbag⟩
  case hbag =>
    intro i x
    rfl
  all_goals
    cases M
    first
    | solve_by_elim
    | intro i
      solve_by_elim
    | intros
      solve_by_elim
    | intro i j
      have hne (h : i ≠ j) : u i ≠ u j := fun he => h (hu he)
      have hadj (h : (⊤ : SimpleGraph I).Adj i j) :
          (⊤ : SimpleGraph J).Adj (u i) (u j) := by
        have h' : i ≠ j := by first | exact h | simpa using h
        first | exact hne h' | simpa using hne h'
      first
      | solve_by_elim
      | intros
        solve_by_elim
    | intros
      apply hu
      solve_by_elim
private theorem ceight_root_packed_model
    (G : Graph) (A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (ht : Function.Injective t) (hA : ∀ i, t i ∉ A)
    (M : Model (⊤ : SimpleGraph (Fin 5)) G.graph)
    (hM : ∀ i : Fin 5, M.bag i (t (ceight_forest_root i)))
    (hMA : ∀ (i : Fin 5) (x : Fin G.n), M.bag i x →
      x ∈ A ∨ ∃ j : Fin 5, t (ceight_forest_root j) = x) :
    ∃ Z : Fin 7 → Finset (Fin G.n),
      (∀ i, t i ∈ Z i ∧ Z i ⊆ insert (t i) A) ∧
      (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
      (∀ i, ∀ x ∈ Z i, ∀ y ∈ Z i, Within G.graph (fun z => z ∈ Z i) x y) ∧
      ∀ i j, i ≠ j →
        G.graph.Adj (t i) (t j) ∨ (i ≠ 2 ∧ i ≠ 6) ∧ (j ≠ 2 ∧ j ≠ 6) →
        ∃ x ∈ Z i, ∃ y ∈ Z j, G.graph.Adj x y := by
  let R : Finset (Fin 7) := Finset.univ.image ceight_forest_root
  have hR (i : Fin 7) : i ∈ R ↔ i ≠ 2 ∧ i ≠ 6 := by
    fin_cases i <;> decide
  have hr (i : ↥R) : ∃ j : Fin 5, ceight_forest_root j = (i : Fin 7) := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    exact ⟨j, hj⟩
  let u : ↥R → Fin 5 := fun i => Classical.choose (hr i)
  have hu (i : ↥R) : ceight_forest_root (u i) = (i : Fin 7) :=
    Classical.choose_spec (hr i)
  have hui : Function.Injective u := by
    intro i j he
    apply Subtype.ext
    rw [← hu i, ← hu j, he]
  obtain ⟨N, hN⟩ := ceight_reindex_model u hui M
  have hNt (i : ↥R) : N.bag i (t (i : Fin 7)) := by
    apply (hN i _).mpr
    rw [← hu i]
    exact hM (u i)
  have hNA (i : ↥R) (x : Fin G.n) (hx : N.bag i x) : x ∈ A ∪ R.image t := by
    rcases hMA (u i) x ((hN i x).mp hx) with hxA | ⟨j, hj⟩
    · exact Finset.mem_union_left _ hxA
    · apply Finset.mem_union_right A
      exact Finset.mem_image.mpr
        ⟨ceight_forest_root j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩
  obtain ⟨Z, hZ, hd, hc, he⟩ :=
    PaperFour.ModelToRooted.model_to_rooted G t A R ht hA N hNt hNA
  refine ⟨Z, hZ, hd, hc, ?_⟩
  intro i j hij h
  apply he i j hij
  rcases h with h | ⟨hi, hj⟩
  · exact Or.inl h
  · exact Or.inr ⟨(hR i).mpr hi, (hR j).mpr hj⟩
theorem ceight_finish_from_protected_single : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (f : Fin G.n → Fin 6), G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → let E := ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)); (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ (∀ i j, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)); owns {(2,6)} f → Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f (t 1) ∨ f z = f (t 5))) (t 1) (t 5) → (∀ e ∈ E, ∀ p ∈ E, [(2 : Fin 7),6,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ g, owns {(2,6),e} g) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G A B T t f hsep hpart ht hT hBc hBa E hE owns hf h15 hno
  have htT (i : Fin 7) : t i ∈ T := (hT (t i)).mpr ⟨i, rfl⟩
  have htA (i : Fin 7) : t i ∉ A := ((hpart (t i)).mp (htT i)).1
  have htB (i : Fin 7) : t i ∉ B := ((hpart (t i)).mp (htT i)).2
  have hAT : Disjoint A T := Finset.disjoint_left.mpr
    (fun x hxA hxT => ((hpart x).mp hxT).1 hxA)
  have hpaths := ceight_protected_single_paths G A T t f hAT ht hT hE hf h15 hno
  obtain ⟨M, hMt, hMA⟩ := ceight_pack_off_26 G A T t f ht hT hf.2 hE hpaths
  obtain ⟨Z, hZ, hZd, hZc, hZe⟩ := ceight_root_packed_model G A t ht htA M hMt hMA
  obtain ⟨hZB, _⟩ := PaperFour.HiddenSide.hidden_side G t A B Z hsep.1 htB hZ hBa
  let W (i : Fin 7) (x : Fin G.n) : Prop :=
    (x ∈ Z i ∧ (i = 2 → x = t i)) ∨ (i = 6 ∧ x ∈ B)
  have hWt (i : Fin 7) : W i (t i) := Or.inl ⟨(hZ i).1, fun _ => rfl⟩
  have hWz (i : Fin 7) (hi : i ≠ 2) (x : Fin G.n) (hx : x ∈ Z i) : W i x :=
    Or.inl ⟨hx, fun he => (hi he).elim⟩
  have hWd (i j : Fin 7) (hij : i ≠ j) (x : Fin G.n) (hi : W i x) (hj : W j x) :
      False := by
    rcases hi with ⟨hi, _⟩ | ⟨hi, hxi⟩ <;> rcases hj with ⟨hj, _⟩ | ⟨hj, hxj⟩
    · exact Finset.disjoint_left.mp (hZd i j hij) hi hj
    · exact Finset.disjoint_left.mp (hZB i) hi hxj
    · exact Finset.disjoint_left.mp (hZB j) hj hxi
    · exact hij (hi.trans hj.symm)
  have hWfrom (i : Fin 7) (x : Fin G.n) (hx : W i x) :
      Within G.graph (W i) (t i) x := by
    rcases hx with ⟨hxZ, hx2⟩ | ⟨hi6, hxB⟩
    · by_cases hi2 : i = 2
      · rw [hx2 hi2]
        exact Within.refl (hWt i)
      · exact (hZc i (t i) (hZ i).1 x hxZ).mono (hWz i hi2)
    · obtain ⟨y, hy, hey⟩ := hBa i
      have hw : Within G.graph (W i) (t i) y :=
        (Within.refl (hWt i)).step hey (Or.inr ⟨hi6, hy⟩)
      exact hw.trans ((hBc y hy x hxB).mono (fun _ hz => Or.inr ⟨hi6, hz⟩))
  have hWc (i : Fin 7) (x y : Fin G.n) (hx : W i x) (hy : W i y) :
      Within G.graph (W i) x y :=
    (hWfrom i x hx).reverse.trans (hWfrom i y hy)
  have ht2adj (k : Fin 7) (hk2 : k ≠ 2) (hk6 : k ≠ 6) :
      G.graph.Adj (t 2) (t k) := by
    have hleft (l : Fin 7) : (l,2) ∉ E := by fin_cases l <;> decide
    have hright (l : Fin 7) : (2,l) ∈ E → l = 6 := by fin_cases l <;> decide
    by_contra hn
    rcases lt_or_gt_of_ne hk2 with hlt | hlt
    · exact hleft k ((hE k 2).mpr ⟨hlt, fun ha => hn ha.symm⟩)
    · exact hk6 (hright k ((hE 2 k).mpr ⟨hlt, hn⟩))
  have hWe (i j : Fin 7) (hij : i ≠ j) :
      ∃ x, W i x ∧ ∃ y, W j y ∧ G.graph.Adj x y := by
    by_cases hi6 : i = 6
    · obtain ⟨x, hx, he⟩ := hBa j
      exact ⟨x, Or.inr ⟨hi6, hx⟩, t j, hWt j, he.symm⟩
    by_cases hj6 : j = 6
    · obtain ⟨y, hy, he⟩ := hBa i
      exact ⟨t i, hWt i, y, Or.inr ⟨hj6, hy⟩, he⟩
    by_cases hi2 : i = 2
    · subst i
      exact ⟨t 2, hWt 2, t j, hWt j, ht2adj j hij.symm hj6⟩
    by_cases hj2 : j = 2
    · subst j
      exact ⟨t i, hWt i, t 2, hWt 2, (ht2adj i hij hi6).symm⟩
    obtain ⟨x, hx, y, hy, he⟩ :=
      hZe i j hij (Or.inr ⟨⟨hi2, hi6⟩, ⟨hj2, hj6⟩⟩)
    exact ⟨x, hWz i hi2 x hx, y, hWz j hj2 y hy, he⟩
  let N : Model (⊤ : SimpleGraph (Fin 7)) G.graph :=
    { bag := W
      inhabited := by
        intro i
        exact ⟨t i, hWt i⟩
      exclusive := by
        first
        | exact hWd
        | intros
          solve_by_elim
        | intros
          by_contra h
          solve_by_elim
        | intro i j hij
          exact Set.disjoint_left.mpr (fun hx hy => hWd i j hij _ hx hy)
      connected := by
        first
        | exact hWc
        | intros
          solve_by_elim
      contact := by
        intro i j hij
        have hne : i ≠ j := by first | exact hij | simpa using hij
        obtain ⟨x, hx, y, hy, he⟩ := hWe i j hne
        first
        | exact ⟨x, hx, y, hy, he⟩
        | exact ⟨x, y, hx, hy, he⟩ }
  exact ⟨N⟩

end PaperFour.CEightFinishFromProtectedSingle

#print axioms PaperFour.CEightFinishFromProtectedSingle.ceight_finish_from_protected_single
