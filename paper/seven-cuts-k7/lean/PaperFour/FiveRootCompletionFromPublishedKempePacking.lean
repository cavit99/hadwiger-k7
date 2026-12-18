import PaperFour.FixedSingleMatePath

namespace PaperFour.FiveRootCompletionFromPublishedKempePacking
open C21 C21.Graph Finset
open scoped Classical
private theorem fiveRoot_orderedPair_eq {V : Type*} [DecidableEq V]
    (t : Fin 7 → V) (ht : Function.Injective t)
    {a b i j : Fin 7} (hab : a < b) (hij : i < j)
    (he : ({t a, t b} : Finset V) = {t i, t j}) :
    a = i ∧ b = j := by
  have ha₀ : t a ∈ ({t i, t j} : Finset V) := by
    rw [← he]
    simp
  have hb₀ : t b ∈ ({t i, t j} : Finset V) := by
    rw [← he]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₀ hb₀
  rcases ha₀ with ha | ha <;> rcases hb₀ with hb | hb
  · exact ((ne_of_lt hab) ((ht ha).trans (ht hb).symm)).elim
  · exact ⟨ht ha, ht hb⟩
  · have hji : j < i := by
      rw [← ht ha, ← ht hb]
      exact hab
    exact (lt_asymm hij hji).elim
  · exact ((ne_of_lt hab) ((ht ha).trans (ht hb).symm)).elim
private theorem fiveRoot_exactOn_image
    (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (ht : Function.Injective t)
    (hT : ∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (m : Finset (Fin 7 × Fin 7)) (hm : ∀ p ∈ m, p.1 < p.2)
    (g : Fin G.n → Fin 6) :
    ((∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i, j) ∈ m)) ↔
    ((∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        (g x = g y ↔ {x, y} ∈ m.image
          (fun p => ({t p.1, t p.2} : Finset (Fin G.n))))) := by
  classical
  have hmem (i j : Fin 7) (hij : i < j) :
      ({t i, t j} : Finset (Fin G.n)) ∈
          m.image (fun p => ({t p.1, t p.2} : Finset (Fin G.n))) ↔
        (i, j) ∈ m := by
    constructor
    · intro h
      obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := fiveRoot_orderedPair_eq t ht
        (a := a) (b := b) (i := i) (j := j) (hm (a, b) hab) hij he
      have hp : (a, b) = (i, j) := Prod.ext ha hb
      rw [← hp]
      exact hab
    · intro h
      exact Finset.mem_image.mpr ⟨(i, j), h, rfl⟩
  constructor
  · rintro ⟨hp, hc⟩
    refine ⟨hp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := (hT x).mp hx
    obtain ⟨j, hj⟩ := (hT y).mp hy
    rw [← hi, ← hj] at hxy ⊢
    have hne : i ≠ j := fun h => hxy (congrArg t h)
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (hc i j hij).trans (hmem i j hij).symm
    · have hs : ({t i, t j} : Finset (Fin G.n)) = {t j, t i} := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
      rw [hs]
      exact (eq_comm : g (t i) = g (t j) ↔ g (t j) = g (t i)).trans
        ((hc j i hji).trans (hmem j i hji).symm)
  · rintro ⟨hp, hc⟩
    refine ⟨hp, ?_⟩
    intro i j hij
    have hi : t i ∈ T := (hT (t i)).mpr ⟨i, rfl⟩
    have hj : t j ∈ T := (hT (t j)).mpr ⟨j, rfl⟩
    exact (hc (t i) hi (t j) hj (fun h => (ne_of_lt hij) (ht h))).trans
      (hmem i j hij)
private theorem fiveRoot_requested_path
    (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (q : Fin 7 × Fin 7) (f : Fin G.n → Fin 6)
    (ht : Function.Injective t)
    (hT : ∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (hdis : Disjoint A T) (hq : q.1 < q.2)
    (i j : Fin 7) (hij : i < j) (hn : [q.1, q.2, i, j].Nodup) :
    let exactOn := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) =>
      (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ a b : Fin 7, a < b → (g (t a) = g (t b) ↔ (a, b) ∈ m)
    exactOn {q} f →
      (¬ ∃ g : Fin G.n → Fin 6, exactOn {q, (i, j)} g) →
      Within G.graph
        (fun x => x ∈ A ∪ T ∧ (f x = f (t i) ∨ f x = f (t j)))
        (t i) (t j) := by
  classical
  dsimp only
  intro hf hno
  have hn' : [t q.1, t q.2, t i, t j].Nodup := by
    first
    | exact List.Nodup.map ht hn
    | exact hn.map ht
    | simpa [List.nodup_cons, ht.eq_iff] using hn
  have hsub : ({t q.1, t q.2, t i, t j} : Finset (Fin G.n)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h
    · exact (hT x).mpr ⟨q.1, h.symm⟩
    · exact (hT x).mpr ⟨q.2, h.symm⟩
    · exact (hT x).mpr ⟨i, h.symm⟩
    · exact (hT x).mpr ⟨j, h.symm⟩
  have hsingle : ∀ p ∈ ({q} : Finset (Fin 7 × Fin 7)), p.1 < p.2 := by
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact hq
  have hdouble : ∀ p ∈ ({q, (i, j)} : Finset (Fin 7 × Fin 7)), p.1 < p.2 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with hp | hp
    · rw [hp]
      exact hq
    · rw [hp]
      exact hij
  refine PaperFour.FixedSingleMatePath.fixed_single_mate_path G T A
    (t q.1) (t q.2) (t i) (t j) f hn' hsub hdis ?_ ?_
  · simpa only [Finset.image_singleton] using
      (fiveRoot_exactOn_image G A T t ht hT {q} hsingle f).mp hf
  · rintro ⟨g, hg⟩
    apply hno
    refine ⟨g, (fiveRoot_exactOn_image G A T t ht hT {q, (i, j)} hdouble g).mpr ?_⟩
    simpa only [Finset.image_insert, Finset.image_singleton] using hg
private theorem fiveRoot_demand_card (D : SimpleGraph (Fin 5))
    (htriangle : ∀ i j k : Fin 5, i < j → j < k →
      D.Adj i j → D.Adj i k → D.Adj j k → False) :
    ((univ : Finset (Fin 5 × Fin 5)).filter
      (fun p => p.1 < p.2 ∧ D.Adj p.1 p.2)).card ≤ 6 := by
  classical
  let e (i j : Fin 5) : ℕ := if D.Adj i j then 1 else 0
  let b (i j : Fin 5) : ℕ := if i < j ∧ D.Adj i j then 1 else 0
  have hb_lt (i j : Fin 5) (h : i < j) : b i j = e i j := by
    simp [b, e, h]
  have hb_ge (i j : Fin 5) (h : ¬ i < j) : b i j = 0 := by
    simp [b, h]
  have sum5 (w : Fin 5 → ℕ) :
      Finset.univ.sum w = w 0 + (w 1 + (w 2 + (w 3 + w 4))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero] <;> rfl
  have hcount :
      ((univ : Finset (Fin 5 × Fin 5)).filter
        (fun p => p.1 < p.2 ∧ D.Adj p.1 p.2)).card =
        (univ : Finset (Fin 5)).sum (fun i => univ.sum (b i)) := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type, b]
  rw [hcount]
  simp only [sum5]
  simp (disch := decide) only [hb_lt, hb_ge, Nat.zero_add, Nat.add_zero]
  have htri (i j k : Fin 5) (hij : i < j) (hjk : j < k) :
      e i j + e i k + e j k ≤ 2 := by
    by_cases h₁ : D.Adj i j <;> by_cases h₂ : D.Adj i k <;> by_cases h₃ : D.Adj j k
    · exact (htriangle i j k hij hjk h₁ h₂ h₃).elim
    all_goals simp [e, h₁, h₂, h₃]
  have hs := Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add (htri 0 1 2 (by decide) (by decide))
        (htri 0 1 3 (by decide) (by decide)))
      (Nat.add_le_add (htri 0 1 4 (by decide) (by decide))
        (htri 0 2 3 (by decide) (by decide))))
    (Nat.add_le_add
      (Nat.add_le_add (htri 0 2 4 (by decide) (by decide))
        (htri 0 3 4 (by decide) (by decide)))
      (Nat.add_le_add
        (Nat.add_le_add (htri 1 2 3 (by decide) (by decide))
          (htri 1 2 4 (by decide) (by decide)))
        (Nat.add_le_add (htri 1 3 4 (by decide) (by decide))
          (htri 2 3 4 (by decide) (by decide)))))
  omega
private theorem fiveRoot_palette
    {n : ℕ} (t : Fin 7 → Fin n) (q : Fin 7 × Fin 7) (f : Fin n → Fin 6)
    (hq : q.1 < q.2)
    (hf : ∀ i j : Fin 7, i < j →
      (f (t i) = f (t j) ↔ (i, j) ∈ ({q} : Finset (Fin 7 × Fin 7)))) :
    let R := (univ : Finset (Fin 7)) \ {q.1, q.2}
    ∃ (r : Fin 5 ≃ ↥R) (encode : Fin 6 → Fin 5),
      (∀ i, f (t (r i).val) ≠ f (t q.1)) ∧
      (∀ i, encode (f (t (r i).val)) = i) ∧
      Set.InjOn encode {a | a ≠ f (t q.1)} := by
  classical
  let R := (univ : Finset (Fin 7)) \ {q.1, q.2}
  change ∃ (r : Fin 5 ≃ ↥R) (encode : Fin 6 → Fin 5),
    (∀ i, f (t (r i).val) ≠ f (t q.1)) ∧
    (∀ i, encode (f (t (r i).val)) = i) ∧
    Set.InjOn encode {a | a ≠ f (t q.1)}
  have hR : R.card = 5 := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Finset.card_pair (ne_of_lt hq)]
  let r : Fin 5 ≃ ↥R := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, hR])
  have hne (i : ↥R) : i.val ≠ q.1 ∧ i.val ≠ q.2 := by
    have hi : i.val ∈ (univ : Finset (Fin 7)) \ {q.1, q.2} := i.property
    have hi' := (Finset.mem_sdiff.mp hi).2
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hi'
  have hpair {i j : Fin 7} (hne' : i ≠ j) (he : f (t i) = f (t j)) :
      (i = q.1 ∧ j = q.2) ∨ (j = q.1 ∧ i = q.2) := by
    rcases lt_or_gt_of_ne hne' with hij | hji
    · have h := Finset.mem_singleton.mp ((hf i j hij).mp he)
      exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · have h := Finset.mem_singleton.mp ((hf j i hji).mp he.symm)
      exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  let w (i : Fin 5) := f (t (r i).val)
  have hkeep (i : Fin 5) : w i ≠ f (t q.1) := by
    intro he
    rcases hpair (hne (r i)).1 he with h | h
    · exact (hne (r i)).1 h.1
    · exact (hne (r i)).2 h.2
  have hw : Function.Injective w := by
    intro i j he
    by_contra hij
    have hval : (r i).val ≠ (r j).val :=
      fun h => hij (r.injective (Subtype.ext h))
    rcases hpair hval he with h | h
    · exact (hne (r i)).1 h.1
    · exact (hne (r i)).2 h.2
  have himage : (univ : Finset (Fin 5)).image w =
      (univ : Finset (Fin 6)).erase (f (t q.1)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
      exact Finset.mem_erase.mpr ⟨fun h => hkeep i (hi.trans h), Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ hw,
        Finset.card_erase_of_mem (Finset.mem_univ (f (t q.1)))]
      simp
  have hsurj {a : Fin 6} (ha : a ≠ f (t q.1)) : ∃ i, w i = a := by
    have hm : a ∈ (univ : Finset (Fin 5)).image w := by
      rw [himage]
      exact Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i, hi⟩
  have hleft := Function.leftInverse_invFun hw
  refine ⟨r, Function.invFun w, hkeep, hleft, ?_⟩
  intro a ha b hb he
  obtain ⟨i, hi⟩ := hsurj ha
  obtain ⟨j, hj⟩ := hsurj hb
  rw [← hi, ← hj, hleft i, hleft j] at he
  exact hi.symm.trans ((congrArg w he).trans hj)
private def fiveRoot_demand {V : Type*} (H : SimpleGraph V)
    (s : Fin 5 → V) : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬ H.Adj (s i) (s j)
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, fun e => h.2 e.symm⟩
  loopless := by
    constructor
    intro i h
    exact h.1 rfl
private theorem fiveRoot_demand_bound
    (G : Graph) (T : Finset (Fin G.n)) (s : Fin 5 → Fin G.n)
    (hs : Function.Injective s) (hsT : ∀ i, s i ∈ T)
    (hstable : ∀ I : Finset (Fin G.n), I ⊆ T →
      G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) :
    ((univ : Finset (Fin 5 × Fin 5)).filter
      (fun p => p.1 < p.2 ∧ (fiveRoot_demand G.graph s).Adj p.1 p.2)).card ≤ 6 := by
  classical
  apply fiveRoot_demand_card
  intro i j k _ _ hij hik hjk
  change i ≠ j ∧ ¬ G.graph.Adj (s i) (s j) at hij
  change i ≠ k ∧ ¬ G.graph.Adj (s i) (s k) at hik
  change j ≠ k ∧ ¬ G.graph.Adj (s j) (s k) at hjk
  let I : Finset (Fin G.n) := {s i, s j, s k}
  have hmem {x : Fin G.n} (hx : x ∈ I) : x = s i ∨ x = s j ∨ x = s k := by
    simpa only [I, Finset.mem_insert, Finset.mem_singleton] using hx
  have hsub : I ⊆ T := by
    intro x hx
    rcases hmem hx with rfl | rfl | rfl
    · exact hsT i
    · exact hsT j
    · exact hsT k
  have hind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro a ha b hb hab
    change a ∈ I at ha
    change b ∈ I at hb
    rcases hmem ha with rfl | rfl | rfl <;> rcases hmem hb with rfl | rfl | rfl
    all_goals
      first
      | exact (hab rfl).elim
      | exact hij.2
      | exact hik.2
      | exact hjk.2
      | exact fun e => hij.2 e.symm
      | exact fun e => hik.2 e.symm
      | exact fun e => hjk.2 e.symm
  have hcard : I.card = 3 := by
    have hnot : s i ∉ ({s j, s k} : Finset (Fin G.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hij.1 (hs h), fun h => hik.1 (hs h)⟩
    change (insert (s i) ({s j, s k} : Finset (Fin G.n))).card = 3
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_pair (show s j ≠ s k from fun h => hjk.1 (hs h))]
  have hle := hstable I hsub hind
  omega
private theorem fiveRoot_numbered_side (G : Graph) (S : Finset (Fin G.n)) :
    ∃ (J : Graph) (e : Fin J.n ≃ ↥S), ∀ x y : Fin J.n,
      J.graph.Adj x y ↔ G.graph.Adj (e x).val (e y).val := by
  classical
  let e : Fin S.card ≃ ↥S := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe])
  let H : SimpleGraph (Fin S.card) :=
    SimpleGraph.comap (fun x => (e x).val) G.graph
  let J : Graph := by
    first
    | exact ⟨S.card, H⟩
    | exact ⟨S.card, H, fun _ _ => Classical.propDecidable _⟩
  exact ⟨J, e, fun _ _ => Iff.rfl⟩

private theorem fiveRoot_within_numbered
    (G J : Graph) (S : Finset (Fin G.n)) (e : Fin J.n ≃ ↥S)
    (hAdj : ∀ x y : Fin J.n, J.graph.Adj x y ↔ G.graph.Adj (e x).val (e y).val)
    (B : Fin G.n → Prop) {x y : Fin G.n}
    (p : Within G.graph (fun v => v ∈ S ∧ B v) x y) :
    Within J.graph (fun u => B (e u).val)
      (e.symm ⟨x, p.start.1⟩) (e.symm ⟨y, p.finish.1⟩) := by
  induction p with
  | refl h =>
    apply Within.refl
    simpa only [Equiv.apply_symm_apply] using h.2
  | step q adj hz ih =>
    refine Within.step ih ?_ ?_
    · apply (hAdj _ _).mpr
      simpa only [Equiv.apply_symm_apply] using adj
    · simpa only [Equiv.apply_symm_apply] using hz.2
private theorem fiveRoot_packed_side
    (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (q : Fin 7 × Fin 7) (f : Fin G.n → Fin 6)
    (pack : ∀ (J : Graph) (s : Fin 5 → Fin J.n) (g : Fin J.n → Fin 5)
        (D : SimpleGraph (Fin 5)),
      Function.Injective s →
      (∀ u v : Fin J.n, J.graph.Adj u v → g u ≠ g v) →
      (∀ i : Fin 5, g (s i) = i) →
      ((univ : Finset (Fin 5 × Fin 5)).filter
        (fun p => p.1 < p.2 ∧ D.Adj p.1 p.2)).card ≤ 6 →
      (∀ i j : Fin 5, D.Adj i j →
        Within J.graph (fun z : Fin J.n => g z = i ∨ g z = j) (s i) (s j)) →
      ∃ M : C21.Model D J.graph, ∀ i : Fin 5, M.bag i (s i))
    (ht : Function.Injective t)
    (hT : ∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (hdis : Disjoint A T) (hq : q.1 < q.2)
    (hstable : ∀ I : Finset (Fin G.n), I ⊆ T →
      G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) :
    let exactOn := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) =>
      (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i, j) ∈ m)
    exactOn {q} f →
    (∀ i j : Fin 7, i < j → [q.1, q.2, i, j].Nodup →
      ¬ G.graph.Adj (t i) (t j) → ¬ ∃ g : Fin G.n → Fin 6, exactOn {q, (i, j)} g) →
    let R := (univ : Finset (Fin 7)) \ {q.1, q.2}
    let S := (A ∪ T).filter (fun x => f x ≠ f (t q.1))
    ∃ (r : Fin 5 ≃ ↥R) (J : Graph) (e : Fin J.n ≃ ↥S)
      (s : Fin 5 → Fin J.n)
      (M : C21.Model (fiveRoot_demand G.graph (fun i => t (r i).val)) J.graph),
      (∀ x y, J.graph.Adj x y ↔ G.graph.Adj (e x).val (e y).val) ∧
      (∀ i, (e (s i)).val = t (r i).val) ∧ (∀ i, M.bag i (s i)) := by
  classical
  dsimp only
  intro hf hforce
  obtain ⟨r, encode, hkeep, hencode, hinj⟩ := fiveRoot_palette t q f hq hf.2
  let S := (A ∪ T).filter (fun x => f x ≠ f (t q.1))
  obtain ⟨J, e, hAdj⟩ := fiveRoot_numbered_side G S
  let a (i : Fin 5) := t (r i).val
  have haT (i : Fin 5) : a i ∈ T := (hT (a i)).mpr ⟨(r i).val, rfl⟩
  have hai : Function.Injective a := by
    intro i j h
    exact r.injective (Subtype.ext (ht h))
  have haS (i : Fin 5) : a i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr (haT i)), hkeep i⟩
  let s (i : Fin 5) := e.symm ⟨a i, haS i⟩
  have hsval (i : Fin 5) : (e (s i)).val = a i := by
    simp only [s, Equiv.apply_symm_apply]
  have hsi : Function.Injective s := by
    intro i j h
    exact hai ((hsval i).symm.trans ((congrArg (fun u => (e u).val) h).trans (hsval j)))
  let g (u : Fin J.n) := encode (f (e u).val)
  have hgs (i : Fin 5) : g (s i) = i := by
    change encode (f (e (s i)).val) = i
    rw [hsval]
    exact hencode i
  have hgproper (u v : Fin J.n) (huv : J.graph.Adj u v) : g u ≠ g v := by
    have hu := Finset.mem_filter.mp (e u).property
    have hv := Finset.mem_filter.mp (e v).property
    intro h
    exact hf.1 _ hu.1 _ hv.1 ((hAdj u v).mp huv) (hinj hu.2 hv.2 h)
  have hne (i : Fin 5) : (r i).val ≠ q.1 ∧ (r i).val ≠ q.2 := by
    have hi : (r i).val ∈ (univ : Finset (Fin 7)) \ {q.1, q.2} := (r i).property
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp hi).2
  have sortedPath (i j : Fin 5) (hij : (r i).val < (r j).val)
      (hnadj : ¬ G.graph.Adj (a i) (a j)) :
      Within J.graph (fun u => g u = i ∨ g u = j) (s i) (s j) := by
    have hn : [q.1, q.2, (r i).val, (r j).val].Nodup := by
      simp [List.nodup_cons, ne_of_lt hq, ne_of_lt hij, (hne i).1.symm,
        (hne i).2.symm, (hne j).1.symm, (hne j).2.symm]
    have p := fiveRoot_requested_path G A T t q f ht hT hdis hq
      (r i).val (r j).val hij hn hf (hforce _ _ hij hn hnadj)
    have pS : Within G.graph (fun x => x ∈ S ∧ (f x = f (a i) ∨ f x = f (a j)))
        (a i) (a j) := p.mono (by
          intro x hx
          refine ⟨Finset.mem_filter.mpr ⟨hx.1, ?_⟩, hx.2⟩
          rcases hx.2 with hi | hj
          · exact fun h => hkeep i (hi.symm.trans h)
          · exact fun h => hkeep j (hj.symm.trans h))
    have pJ : Within J.graph (fun u => f (e u).val = f (a i) ∨ f (e u).val = f (a j))
        (s i) (s j) := fiveRoot_within_numbered G J S e hAdj _ pS
    refine pJ.mono (fun u hu => ?_)
    rcases hu with hi | hj
    · exact Or.inl ((congrArg encode hi).trans (hencode i))
    · exact Or.inr ((congrArg encode hj).trans (hencode j))
  let D := fiveRoot_demand G.graph a
  have hpaths (i j : Fin 5) (hij : D.Adj i j) :
      Within J.graph (fun u => g u = i ∨ g u = j) (s i) (s j) := by
    change i ≠ j ∧ ¬ G.graph.Adj (a i) (a j) at hij
    have hne' : (r i).val ≠ (r j).val := fun h => hij.1 (r.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hne' with h | h
    · exact sortedPath i j h hij.2
    · exact (sortedPath j i h (fun hadj => hij.2 hadj.symm)).reverse.mono
        (fun _ hu => hu.elim Or.inr Or.inl)
  obtain ⟨M, hM⟩ := pack J s g D hsi hgproper hgs
    (fiveRoot_demand_bound G T a hai haT hstable) hpaths
  exact ⟨r, J, e, s, M, hAdj, hsval, hM⟩
theorem five_root_completion_from_published_kempe_packing : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (q : Fin 7 × Fin 7) (f : Fin G.n → Fin 6), (∀ (J : Graph) (s : Fin 5 → Fin J.n) (g : Fin J.n → Fin 5) (D : SimpleGraph (Fin 5)), Function.Injective s → (∀ u v : Fin J.n, J.graph.Adj u v → g u ≠ g v) → (∀ i : Fin 5, g (s i) = i) → ((univ : Finset (Fin 5 × Fin 5)).filter (fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ D.Adj p.1 p.2)).card ≤ 6 → (∀ i j : Fin 5, D.Adj i j → Within J.graph (fun z : Fin J.n => g z = i ∨ g z = j) (s i) (s j)) → ∃ M : C21.Model D J.graph, ∀ i : Fin 5, M.bag i (s i)) → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → Disjoint A T → q.1 < q.2 → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let exactOn := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)); exactOn {q} f → (∀ i j : Fin 7, i < j → [q.1,q.2,i,j].Nodup → ¬ G.graph.Adj (t i) (t j) → ¬ ∃ g : Fin G.n → Fin 6, exactOn {q,(i,j)} g) → let R := (univ : Finset (Fin 7)) \ {q.1,q.2}; ∃ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i : ↥R, M.bag i (t i.val)) ∧ (∀ (i : ↥R) (x : Fin G.n), M.bag i x → x ∈ insert (t i.val) A ∧ f x ≠ f (t q.1)) := by
  classical
  intro G A T t q f pack ht hT hdis hq hstable
  dsimp only
  intro hf hforce
  let R := (univ : Finset (Fin 7)) \ {q.1, q.2}
  let S := (A ∪ T).filter (fun x => f x ≠ f (t q.1))
  obtain ⟨r, J, e, s, M, hAdj, hsval, hM⟩ :=
    fiveRoot_packed_side G A T t q f pack ht hT hdis hq hstable hf hforce
  let B (i : ↥R) : Set (Fin G.n) :=
    {x | ∃ u : Fin J.n, M.bag (r.symm i) u ∧ (e u).val = x}
  have hroot (i : ↥R) : B i (t i.val) := by
    refine ⟨s (r.symm i), hM _, ?_⟩
    rw [hsval, Equiv.apply_symm_apply]
  have hsourceDisj (i j : Fin 5) (hij : i ≠ j) (u : Fin J.n)
      (hi : M.bag i u) (hj : M.bag j u) : False := by
    first
    | have hd : Disjoint (M.bag i) (M.bag j) := by
        cases M
        solve_by_elim
      exact Set.disjoint_left.mp hd hi hj
    | cases M
      solve_by_elim
  have hbagDisj : Pairwise (fun i j : ↥R => Disjoint (B i) (B j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    obtain ⟨u, hu, hux⟩ := hi
    obtain ⟨v, hv, hvx⟩ := hj
    have huv : u = v := e.injective (Subtype.ext (hux.trans hvx.symm))
    exact hsourceDisj _ _ (fun h => hij (r.symm.injective h)) u hu (huv ▸ hv)
  have hban {i j : ↥R} {x : Fin G.n} (hij : i ≠ j) (hi : B i x) (hj : B j x) :
      False :=
    Set.disjoint_left.mp (hbagDisj hij) hi hj
  have hexclusive {i j : ↥R} {x : Fin G.n} (hi : B i x) (hj : B j x) : i = j := by
    by_contra hij
    exact hban hij hi hj
  have hsourceEdge (i j : Fin 5)
      (hij : (fiveRoot_demand G.graph (fun k => t (r k).val)).Adj i j) :
      ∃ u v, M.bag i u ∧ M.bag j v ∧ J.graph.Adj u v := by
    first
    | cases M
      solve_by_elim
    | have h : ∃ u, M.bag i u ∧ ∃ v, M.bag j v ∧ J.graph.Adj u v := by
        cases M
        solve_by_elim
      obtain ⟨u, hu, v, hv, huv⟩ := h
      exact ⟨u, v, hu, hv, huv⟩
    | cases M
      aesop
  have htouch (i j : ↥R) (hij : i ≠ j) :
      ∃ x y, B i x ∧ B j y ∧ G.graph.Adj x y := by
    by_cases h : G.graph.Adj (t i.val) (t j.val)
    · exact ⟨_, _, hroot i, hroot j, h⟩
    · have hd : (fiveRoot_demand G.graph (fun k => t (r k).val)).Adj
          (r.symm i) (r.symm j) := by
        change r.symm i ≠ r.symm j ∧ ¬ G.graph.Adj
          (t (r (r.symm i)).val) (t (r (r.symm j)).val)
        exact ⟨fun he => hij (r.symm.injective he), by simpa only [Equiv.apply_symm_apply]⟩
      obtain ⟨u, v, hu, hv, huv⟩ := hsourceEdge _ _ hd
      exact ⟨_, _, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, (hAdj u v).mp huv⟩
  have liftWithin (i : ↥R) {u v : Fin J.n}
      (p : Within J.graph (M.bag (r.symm i)) u v) :
      Within G.graph (B i) (e u).val (e v).val := by
    induction p with
    | refl h => exact .refl ⟨_, h, rfl⟩
    | step p adj hz ih => exact .step ih ((hAdj _ _).mp adj) ⟨_, hz, rfl⟩
  let N : C21.Model (⊤ : SimpleGraph (↥R)) G.graph := by
    constructor
    case bag => exact B
    case exclusive =>
      first
      | exact hbagDisj
      | intro i j h
        exact hbagDisj h
      | repeat' intro
        solve_by_elim [hexclusive, hban]
    all_goals
      first
      | exact fun i => ⟨t i.val, hroot i⟩
      | exact htouch
      | exact fun h => htouch _ _ h
      | intro i j h
        obtain ⟨x, y, hx, hy, hxy⟩ := htouch i j h
        exact ⟨x, hx, y, hy, hxy⟩
      | intro i x y hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        apply liftWithin i
        cases M
        solve_by_elim
      | intro i
        let F : SimpleGraph.Hom (J.graph.induce (M.bag (r.symm i)))
            (G.graph.induce (B i)) :=
          ⟨fun u => ⟨(e u.val).val, ⟨u.val, u.property, rfl⟩⟩,
            by
              intro u v huv
              exact (hAdj u.val v.val).mp huv⟩
        have hsurj : Function.Surjective F := by
          intro x
          obtain ⟨u, hu, he⟩ := x.property
          exact ⟨⟨u, hu⟩, Subtype.ext he⟩
        have hc : (J.graph.induce (M.bag (r.symm i))).Connected := by
          cases M
          solve_by_elim
        first
        | exact hc.map F hsurj
        | exact hc.map hsurj
        | constructor
          all_goals
            first
            | exact ⟨⟨t i.val, hroot i⟩⟩
            | intro x y
              obtain ⟨x', rfl⟩ := hsurj x
              obtain ⟨y', rfl⟩ := hsurj y
              obtain ⟨p⟩ := hc.preconnected x' y'
              exact ⟨p.map F⟩
  refine ⟨N, hroot, ?_⟩
  intro i x hx
  change B i x at hx
  have hxS : x ∈ S := by
    obtain ⟨u, hu, he⟩ := hx
    rw [← he]
    exact (e u).property
  obtain ⟨hxAT, hxcol⟩ := Finset.mem_filter.mp hxS
  refine ⟨?_, hxcol⟩
  rcases Finset.mem_union.mp hxAT with hxA | hxT
  · exact Finset.mem_insert.mpr (Or.inr hxA)
  obtain ⟨j, hj⟩ := (hT x).mp hxT
  have hqcol : f (t q.2) = f (t q.1) :=
    ((hf.2 q.1 q.2 hq).mpr (Finset.mem_singleton.mpr rfl)).symm
  have hj₁ : j ≠ q.1 := fun h => hxcol (by rw [← hj, h])
  have hj₂ : j ≠ q.2 := fun h => hxcol (by rw [← hj, h]; exact hqcol)
  let k : ↥R := ⟨j, Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, by simp [hj₁, hj₂]⟩⟩
  have hxk : B k x := by
    rw [← hj]
    exact hroot k
  have hik : i = k := hexclusive hx hxk
  exact Finset.mem_insert.mpr
    (Or.inl (hj.symm.trans (congrArg (fun l : ↥R => t l.val) hik).symm))

end PaperFour.FiveRootCompletionFromPublishedKempePacking

#print axioms PaperFour.FiveRootCompletionFromPublishedKempePacking.five_root_completion_from_published_kempe_packing
