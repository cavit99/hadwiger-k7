import PaperFour.CutExchangeDecode
import PaperFour.CompletionSinglePropagation

namespace PaperFour.BipartiteSinglePropagatesAlongCertifiedWalk
open C21 C21.Graph Finset
open scoped Classical
private abbrev WalkEdge := Fin 7 × Fin 7

private def walkEnds (e : WalkEdge) : Finset (Fin 7) := {e.1, e.2}

private def walkRow (R : Finset (Fin 7)) (e : WalkEdge) : Fin 7 :=
  if e.1 ∈ R then e.1 else e.2

private def walkCol (R : Finset (Fin 7)) (e : WalkEdge) : Fin 7 :=
  if e.1 ∈ R then e.2 else e.1

private def walkPair {V : Type*} [DecidableEq V] (t : Fin 7 → V)
    (e : WalkEdge) : Finset V := {t e.1, t e.2}

private theorem walk_ends_oriented (R : Finset (Fin 7)) (e : WalkEdge) :
    walkEnds e = {walkRow R e, walkCol R e} := by
  ext i
  by_cases h : e.1 ∈ R <;> simp [walkEnds, walkRow, walkCol, h, or_comm]

private theorem walk_pair_oriented {V : Type*} [DecidableEq V] (t : Fin 7 → V)
    (R : Finset (Fin 7)) (e : WalkEdge) :
    walkPair t e = {t (walkRow R e), t (walkCol R e)} := by
  ext v
  by_cases h : e.1 ∈ R <;> simp [walkPair, walkRow, walkCol, h, or_comm]

private theorem walk_row_col (R : Finset (Fin 7)) (e : WalkEdge)
    (h : e.1 ∈ R ↔ e.2 ∉ R) :
    walkRow R e ∈ R ∧ walkCol R e ∉ R := by
  by_cases he : e.1 ∈ R
  · simpa [walkRow, walkCol, he] using h.mp he
  · have hc : e.2 ∈ R := by
      by_contra hn
      exact he (h.mpr hn)
    simp [walkRow, walkCol, he, hc]

private theorem walk_row_nonadj (G : Graph) (t : Fin 7 → Fin G.n)
    (R : Finset (Fin 7)) (e : WalkEdge)
    (h : ¬ G.graph.Adj (t e.1) (t e.2)) :
    ¬ G.graph.Adj (t (walkRow R e)) (t (walkCol R e)) := by
  by_cases he : e.1 ∈ R
  · simpa [walkRow, walkCol, he] using h
  · have hs : ¬ G.graph.Adj (t e.2) (t e.1) := fun ha => h ha.symm
    simpa [walkRow, walkCol, he] using hs

private theorem walk_pair_unique {V : Type*} [DecidableEq V] (t : Fin 7 → V)
    (ht : Function.Injective t) {e p : WalkEdge}
    (he : e.1 < e.2) (hp : p.1 < p.2) (h : walkPair t e = walkPair t p) :
    e = p := by
  have h₁ : e.1 = p.1 ∨ e.1 = p.2 := by
    have hm : t e.1 ∈ walkPair t p := h ▸ (by simp [walkPair])
    simpa only [walkPair, Finset.mem_insert, Finset.mem_singleton, ht.eq_iff] using hm
  have h₂ : e.2 = p.1 ∨ e.2 = p.2 := by
    have hm : t e.2 ∈ walkPair t p := h ▸ (by simp [walkPair])
    simpa only [walkPair, Finset.mem_insert, Finset.mem_singleton, ht.eq_iff] using hm
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (he.ne (h₁.trans h₂.symm)).elim
  · exact Prod.ext h₁ h₂
  · rw [h₁, h₂] at he
    exact (lt_asymm hp he).elim
  · exact (he.ne (h₁.trans h₂.symm)).elim

private def walkExact (G : Graph) (A T : Finset (Fin G.n))
    (M : Finset (Finset (Fin G.n))) (f : Fin G.n → Fin 6) : Prop :=
  (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (f u = f v ↔ {u, v} ∈ M)

private def walkOwns (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (m : Finset WalkEdge) : Prop :=
  ∃ f : Fin G.n → Fin 6,
    (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
    ∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i, j) ∈ m)

private theorem walk_exact_iff (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (m : Finset WalkEdge) (ho : ∀ e ∈ m, e.1 < e.2) (f : Fin G.n → Fin 6) :
    walkExact G A T (m.image (walkPair t)) f ↔
      (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
      ∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i, j) ∈ m) := by
  have hmem (i j : Fin 7) (hij : i < j) :
      walkPair t (i, j) ∈ m.image (walkPair t) ↔ (i, j) ∈ m := by
    constructor
    · intro h
      obtain ⟨e, he, hp⟩ := Finset.mem_image.mp h
      have heq : e = (i, j) := walk_pair_unique t ht (ho e he) hij hp
      simpa only [heq] using he
    · intro h
      exact Finset.mem_image.mpr ⟨(i, j), h, rfl⟩
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i j hij
    exact (h.2 _ ((hT _).mpr ⟨i, rfl⟩) _ ((hT _).mpr ⟨j, rfl⟩)
      (fun he => hij.ne (ht he))).trans (hmem i j hij)
  · intro h
    refine ⟨h.1, ?_⟩
    intro u hu v hv huv
    obtain ⟨i, hi⟩ := (hT u).mp hu
    obtain ⟨j, hj⟩ := (hT v).mp hv
    have hne : i ≠ j := by
      intro he
      apply huv
      rw [← hi, ← hj, he]
    rw [← hi, ← hj]
    rcases lt_trichotomy i j with hij | hij | hji
    · exact (h.2 i j hij).trans (hmem i j hij).symm
    · exact (hne hij).elim
    · have hs : walkPair t (j, i) = {t i, t j} := by
        ext v
        simp [walkPair, or_comm]
      rw [← hs, (eq_comm : f (t i) = f (t j) ↔ f (t j) = f (t i))]
      exact (h.2 j i hji).trans (hmem j i hji).symm
private def walkLinked (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (m : Finset WalkEdge) : Prop :=
  ∃ L : WalkEdge → Finset (Fin G.n),
    (∀ e ∈ m, L e ⊆ A ∪ T ∧ L e ∩ T = walkPair t e ∧
      ∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v) ∧
    ∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)

private theorem walk_not_linked (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (r e d : WalkEdge) (hre : r ≠ e)
    (hrd : r ≠ d) (hed : e ≠ d) (a b c d' x y : Fin G.n)
    (he : walkPair t e = {a, b}) (hd : walkPair t d = {c, d'})
    (hr : walkPair t r = {x, y}) (hn : ¬ walkLinked G A T t {r, e, d}) :
    ¬ ∃ X Y Z : Finset (Fin G.n),
      X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
      X ∩ T = {a, b} ∧ Y ∩ T = {c, d'} ∧ Z ∩ T = {x, y} ∧
      ∀ S : Finset (Fin G.n), S = X ∨ S = Y ∨ S = Z →
        ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v := by
  rintro ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ, hXT, hYT, hZT, hc⟩
  apply hn
  let L : WalkEdge → Finset (Fin G.n) := fun s =>
    if s = e then X else if s = d then Y else Z
  have hLe : L e = X := by simp [L]
  have hLd : L d = Y := by simp [L, hed.symm]
  have hLr : L r = Z := by simp [L, hre, hrd]
  refine ⟨L, ?_, ?_⟩
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with hs | hs | hs
    · rw [hs, hLr, hr]
      exact ⟨hZ, hZT, hc Z (Or.inr (Or.inr rfl))⟩
    · rw [hs, hLe, he]
      exact ⟨hX, hXT, hc X (Or.inl rfl)⟩
    · rw [hs, hLd, hd]
      exact ⟨hY, hYT, hc Y (Or.inr (Or.inl rfl))⟩
  · intro s hs k hk hsk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs hk
    rcases hs with hs | hs | hs <;> rcases hk with hk | hk | hk <;>
      rw [hs, hk] at hsk ⊢ <;>
      first
      | exact (hsk rfl).elim
      | simp only [hLe, hLd, hLr]
        first
        | exact hXY
        | exact hXY.symm
        | exact hXZ
        | exact hXZ.symm
        | exact hYZ
        | exact hYZ.symm
private theorem walk_disjoint_pair {a b c d : Fin 7}
    (h : Disjoint ({a, b} : Finset (Fin 7)) {c, d}) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have hd (i j : Fin 7) (hi : i ∈ ({a, b} : Finset (Fin 7)))
      (hj : j ∈ ({c, d} : Finset (Fin 7))) : i ≠ j := by
    intro he
    exact Finset.disjoint_left.mp h hi (he.symm ▸ hj)
  exact ⟨hd a c (by simp) (by simp), hd a d (by simp) (by simp),
    hd b c (by simp) (by simp), hd b d (by simp) (by simp)⟩

private theorem walk_switch (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (R : Finset (Fin 7)) (a : Fin 7)
    (hAT : Disjoint A T) (ht : Function.Injective t)
    (hT : ∀ v, v ∈ T ↔ ∃ i : Fin 7, t i = v) (ha : a ∈ R)
    (r s e d : WalkEdge)
    (hra : walkRow R r = a) (hsa : walkRow R s = a)
    (hyr : walkCol R r ∉ R) (hzs : walkCol R s ∉ R)
    (hr : r.1 < r.2 ∧ ¬ G.graph.Adj (t r.1) (t r.2))
    (hs : s.1 < s.2 ∧ ¬ G.graph.Adj (t s.1) (t s.2))
    (he : e.1 < e.2 ∧ ¬ G.graph.Adj (t e.1) (t e.2))
    (hd : d.1 < d.2 ∧ ¬ G.graph.Adj (t d.1) (t d.2))
    (hrs : r ≠ s) (hre : r ≠ e) (hrd : r ≠ d)
    (hse : s ≠ e) (hsd : s ≠ d) (hed : e ≠ d)
    (hED : Disjoint (walkEnds e) (walkEnds d))
    (hER : Disjoint (walkEnds e) (walkEnds r))
    (hDR : Disjoint (walkEnds d) (walkEnds r))
    (hES : Disjoint (walkEnds e) (walkEnds s))
    (hDS : Disjoint (walkEnds d) (walkEnds s))
    (hnr : ¬ walkLinked G A T t {r, e, d})
    (hns : ¬ walkLinked G A T t {s, e, d})
    (hne : ¬ walkOwns G A T t {r, e})
    (hnd : ¬ walkOwns G A T t {r, d}) :
    walkOwns G A T t {r} → walkOwns G A T t {s} := by
  classical
  let y := walkCol R r
  let z := walkCol R s
  have hEr : walkEnds r = {a, y} := by
    simpa only [hra] using walk_ends_oriented R r
  have hEs : walkEnds s = {a, z} := by
    simpa only [hsa] using walk_ends_oriented R s
  have hPr : walkPair t r = {t a, t y} := by
    simpa only [hra] using walk_pair_oriented t R r
  have hPs : walkPair t s = {t a, t z} := by
    simpa only [hsa] using walk_pair_oriented t R s
  have hyz : y ≠ z := by
    intro hyz
    apply hrs
    apply walk_pair_unique t ht hr.1 hs.1
    rw [hPr, hPs, hyz]
  have hay : a ≠ y := by
    intro h
    have hy : y ∈ R := h ▸ ha
    exact hyr hy
  have haz : a ≠ z := by
    intro h
    have hz : z ∈ R := h ▸ ha
    exact hzs hz
  rw [hEr] at hER hDR
  rw [hEs] at hES hDS
  obtain ⟨h13, h14, h23, h24⟩ :=
    walk_disjoint_pair (a := e.1) (b := e.2) (c := d.1) (d := d.2) hED
  obtain ⟨h15, h16, h25, h26⟩ :=
    walk_disjoint_pair (a := e.1) (b := e.2) hER
  obtain ⟨h35, h36, h45, h46⟩ :=
    walk_disjoint_pair (a := d.1) (b := d.2) hDR
  obtain ⟨_, h17, _, h27⟩ := walk_disjoint_pair (a := e.1) (b := e.2) hES
  obtain ⟨_, h37, _, h47⟩ := walk_disjoint_pair (a := d.1) (b := d.2) hDS
  have h12 := he.1.ne
  have h34 := hd.1.ne
  have hnodup : [t e.1, t e.2, t d.1, t d.2, t a, t y, t z].Nodup := by
    simp [List.nodup_cons, ht.eq_iff, h12, h13, h14, h15, h16, h17,
      h23, h24, h25, h26, h27, h34, h35, h36, h37, h45, h46, h47, hay, haz, hyz]
  have hTall (i : Fin 7) : t i ∈ T := (hT _).mpr ⟨i, rfl⟩
  have hTcard : T.card = 7 := by
    have hEq : T = (Finset.univ : Finset (Fin 7)).image t := by
      ext v
      simp [hT v]
    rw [hEq, Finset.card_image_of_injective _ ht] <;> simp
  have hterm : {t e.1, t e.2, t d.1, t d.2, t a, t y, t z} = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h | h | h | h | h | h <;> rw [h] <;> apply hTall
    · have hc : ({t e.1, t e.2, t d.1, t d.2, t a, t y, t z} :
          Finset (Fin G.n)).card = 7 := by
        simpa using List.toFinset_card_of_nodup hnodup
      rw [hTcard, hc]
  have hxy : ¬ G.graph.Adj (t a) (t y) := by
    simpa only [hra] using walk_row_nonadj G t R r hr.2
  have hxz : ¬ G.graph.Adj (t a) (t z) := by
    simpa only [hsa] using walk_row_nonadj G t R s hs.2
  have singleOrder (u : WalkEdge) (hu : u.1 < u.2) :
      ∀ k ∈ ({u} : Finset WalkEdge), k.1 < k.2 := by
    intro k hk
    simpa only [Finset.mem_singleton.mp hk] using hu
  have noDouble (u : WalkEdge) (hu : u.1 < u.2) (h : ¬ walkOwns G A T t {r, u}) :
      ¬ ∃ f, walkExact G A T {{t a, t y}, walkPair t u} f := by
    rintro ⟨f, hf⟩
    have ho : ∀ k ∈ ({r, u} : Finset WalkEdge), k.1 < k.2 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk | hk
      · rw [hk]
        exact hr.1
      · rw [hk]
        exact hu
    apply h
    refine ⟨f, (walk_exact_iff G A T t ht hT {r, u} ho f).mp ?_⟩
    simpa only [Finset.image_insert, Finset.image_singleton, hPr] using hf
  rintro ⟨f, hf⟩
  have hfr : walkExact G A T {{t a, t y}} f := by
    have hc := (walk_exact_iff G A T t ht hT {r} (singleOrder r hr.1) f).mpr hf
    simpa only [Finset.image_singleton, hPr] using hc
  have prop := CompletionSinglePropagation.completion_single_propagation
    G A T (t e.1) (t e.2) (t d.1) (t d.2) (t a) (t y) (t z) f
    hAT hnodup hterm he.2 hd.2 hxy hxz
  obtain ⟨g, hg, _⟩ := prop hfr
    (noDouble e he.1 hne) (noDouble d hd.1 hnd)
    (walk_not_linked G A T t r e d hre hrd hed _ _ _ _ _ _ rfl rfl hPr hnr)
    (walk_not_linked G A T t s e d hse hsd hed _ _ _ _ _ _ rfl rfl hPs hns)
  refine ⟨g, (walk_exact_iff G A T t ht hT {s} (singleOrder s hs.1) g).mp ?_⟩
  simpa only [Finset.image_singleton, hPs, walkExact] using hg
private theorem walk_triple_eq (m : Finset WalkEdge) (hm : m.card = 3)
    (r e d : WalkEdge) (hr : r ∈ m) (he : e ∈ m) (hd : d ∈ m)
    (hre : r ≠ e) (hrd : r ≠ d) (hed : e ≠ d) :
    ({r, e, d} : Finset WalkEdge) = m := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk | hk
    · exact hk.symm ▸ hr
    · exact hk.symm ▸ he
    · exact hk.symm ▸ hd
  · have h₁ : e ∉ ({d} : Finset WalkEdge) := by simpa using hed
    have h₂ : r ∉ ({e, d} : Finset WalkEdge) := by simp [hre, hrd]
    rw [hm, Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁,
      Finset.card_singleton]

theorem bipartite_single_propagates_along_certified_walk : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (R : Finset (Fin 7)) (E : List (Fin 7 × Fin 7)) (w : List (List (Fin 7 × Fin 7))), Disjoint A T → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → R.card = 3 → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ e ∈ E, e.1 ∈ R ↔ e.2 ∉ R) → w ≠ [] → (w.zip w.tail).all (fun p : List (Fin 7 × Fin 7) × List (Fin 7 × Fin 7) => (p.1.filter (fun e : Fin 7 × Fin 7 => p.2.contains e)).length == 2) = true → w.all (fun m : List (Fin 7 × Fin 7) => decide (m.length = 3 ∧ (m.flatMap (fun e : Fin 7 × Fin 7 => [e.1,e.2])).Nodup) && m.all (fun e : Fin 7 × Fin 7 => E.contains e)) = true → E.all (fun q : Fin 7 × Fin 7 => E.all (fun e : Fin 7 × Fin 7 => E.all (fun p : Fin 7 × Fin 7 => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun m : List (Fin 7 × Fin 7) => m.contains q && m.contains e && m.contains p)))) = true → let S := (w.map List.toFinset).toFinset; let owns := fun (m : Finset (Fin 7 × Fin 7)) => ∃ f : Fin G.n → Fin 6, (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); let linked := fun (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ A ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z : Fin G.n => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ m ∈ S, ¬ linked m ∧ (∀ d : Finset (Fin 7 × Fin 7), d ⊆ m → d.card = 2 → ¬ owns d)) → ∀ (a : Fin 7) (q p : Fin 7 × Fin 7), a ∈ R → a ∈ ({q.1,q.2} : Finset (Fin 7)) → a ∈ ({p.1,p.2} : Finset (Fin 7)) → (∃ m ∈ S, q ∈ m) → (∃ m ∈ S, p ∈ m) → owns {q} → owns {p} := by
  classical
  intro G A T t R E w hAT ht hT hR hE hcross hw hzip hwalk hcomplete
  intro S owns linked hbad a q p ha haq hap hq hp hown
  change (∀ m ∈ S, ¬ walkLinked G A T t m ∧
    ∀ d : Finset WalkEdge, d ⊆ m → d.card = 2 → ¬ walkOwns G A T t d) at hbad
  change walkOwns G A T t {q} at hown
  change walkOwns G A T t {p}
  obtain ⟨_, hspec, hconn⟩ :=
    CutExchangeDecode.cut_exchange_decode G t E w hE hw hzip hwalk hcomplete
  have spec (m : Finset WalkEdge) (hm : m ∈ S) := (hspec m).mp hm
  have edge (m : Finset WalkEdge) (hm : m ∈ S) (e : WalkEdge) (he : e ∈ m) :=
    (spec m hm).2.1 e he
  have disj (m : Finset WalkEdge) (hm : m ∈ S) {e d : WalkEdge}
      (he : e ∈ m) (hd : d ∈ m) (hed : e ≠ d) :
      Disjoint (walkEnds e) (walkEnds d) :=
    (spec m hm).2.2 e he d hd hed
  have side (m : Finset WalkEdge) (hm : m ∈ S) (e : WalkEdge) (he : e ∈ m) :
      walkRow R e ∈ R ∧ walkCol R e ∉ R :=
    walk_row_col R e (hcross e ((hE e.1 e.2).mpr (edge m hm e he)))
  have rowInj (m : Finset WalkEdge) (hm : m ∈ S) {e d : WalkEdge}
      (he : e ∈ m) (hd : d ∈ m) (hr : walkRow R e = walkRow R d) : e = d := by
    by_contra hne
    have he' : walkRow R e ∈ walkEnds e := by
      rw [walk_ends_oriented R e]
      exact Finset.mem_insert_self _ _
    have hd' : walkRow R e ∈ walkEnds d := by
      rw [hr, walk_ends_oriented R d]
      exact Finset.mem_insert_self _ _
    exact Finset.disjoint_left.mp (disj m hm he hd hne) he' hd'
  have rowExists (m : Finset WalkEdge) (hm : m ∈ S) :
      ∃ r ∈ m, walkRow R r = a := by
    have hsub : m.image (walkRow R) ⊆ R := by
      intro i hi
      obtain ⟨e, he, hei⟩ := Finset.mem_image.mp hi
      rw [← hei]
      exact (side m hm e he).1
    have hinj : Set.InjOn (walkRow R) (↑m : Set WalkEdge) := by
      intro e he d hd hed
      exact rowInj m hm he hd hed
    have hcard : (m.image (walkRow R)).card = m.card := by
      first
      | exact Finset.card_image_of_injOn hinj
      | exact Finset.card_image_iff.mpr hinj
    have himage : m.image (walkRow R) = R :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, (spec m hm).1, hR])
    have ha' : a ∈ m.image (walkRow R) := by
      rw [himage]
      exact ha
    exact Finset.mem_image.mp ha'
  have rowOf (m : Finset WalkEdge) (hm : m ∈ S) (e : WalkEdge) (he : e ∈ m)
      (h : a ∈ walkEnds e) : walkRow R e = a := by
    rw [walk_ends_oriented R e] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact h.symm
    · have hcol : walkCol R e ∈ R := by
        rw [← h]
        exact ha
      exact ((side m hm e he).2 hcol).elim
  have noDouble (m : Finset WalkEdge) (hm : m ∈ S) (r e : WalkEdge)
      (hr : r ∈ m) (he : e ∈ m) (hre : r ≠ e) :
      ¬ walkOwns G A T t {r, e} := by
    have hsub : ({r, e} : Finset WalkEdge) ⊆ m := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk | hk
      · exact hk.symm ▸ hr
      · exact hk.symm ▸ he
    have hnot : r ∉ ({e} : Finset WalkEdge) := by simpa using hre
    have hcard : ({r, e} : Finset WalkEdge).card = 2 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
    exact (hbad m hm).2 {r, e} hsub hcard
  have transfer (m n : Finset WalkEdge) (hm : m ∈ S) (hn : n ∈ S)
      (hIcard : (m ∩ n).card = 2) (r s : WalkEdge) (hrm : r ∈ m) (hsn : s ∈ n)
      (hra : walkRow R r = a) (hsa : walkRow R s = a)
      (hf : walkOwns G A T t {r}) : walkOwns G A T t {s} := by
    by_cases hrs : r = s
    · simpa only [hrs] using hf
    have hrn : r ∉ n := fun h => hrs (rowInj n hn h hsn (hra.trans hsa.symm))
    have hsm : s ∉ m := fun h => hrs (rowInj m hm hrm h (hra.trans hsa.symm))
    obtain ⟨e, d, hed, hI⟩ : ∃ e d : WalkEdge, e ≠ d ∧ m ∩ n = {e, d} := by
      first
      | exact Finset.card_eq_two.mp hIcard
      | simpa only [eq_comm, and_comm] using Finset.card_eq_two.mp hIcard
    have heI : e ∈ m ∩ n := by rw [hI]; simp
    have hdI : d ∈ m ∩ n := by rw [hI]; simp
    obtain ⟨hem, hen⟩ := Finset.mem_inter.mp heI
    obtain ⟨hdm, hdn⟩ := Finset.mem_inter.mp hdI
    have hre : r ≠ e := fun h => hrn (h.symm ▸ hen)
    have hrd : r ≠ d := fun h => hrn (h.symm ▸ hdn)
    have hse : s ≠ e := fun h => hsm (h.symm ▸ hem)
    have hsd : s ≠ d := fun h => hsm (h.symm ▸ hdm)
    have hmEq := walk_triple_eq m (spec m hm).1 r e d hrm hem hdm hre hrd hed
    have hnEq := walk_triple_eq n (spec n hn).1 s e d hsn hen hdn hse hsd hed
    exact walk_switch G A T t R a hAT ht hT ha r s e d hra hsa
      (side m hm r hrm).2 (side n hn s hsn).2
      (edge m hm r hrm) (edge n hn s hsn) (edge m hm e hem) (edge m hm d hdm)
      hrs hre hrd hse hsd hed
      (disj m hm hem hdm hed) (disj m hm hem hrm hre.symm)
      (disj m hm hdm hrm hrd.symm) (disj n hn hen hsn hse.symm)
      (disj n hn hdn hsn hsd.symm)
      (by rw [hmEq]; exact (hbad m hm).1) (by rw [hnEq]; exact (hbad n hn).1)
      (noDouble m hm r e hrm hem hre) (noDouble m hm r d hrm hdm hrd) hf
  obtain ⟨m, hm, hqm⟩ := hq
  obtain ⟨n, hn, hpn⟩ := hp
  have hqa : walkRow R q = a := rowOf m hm q hqm haq
  have hpa : walkRow R p = a := rowOf n hn p hpn hap
  let exchange : Finset WalkEdge → Finset WalkEdge → Prop :=
    fun u v => u ≠ v ∧ (u ∩ v).card = 2
  have exchangeSymm (u v : Finset WalkEdge) (h : exchange u v) : exchange v u := by
    change u ≠ v ∧ (u ∩ v).card = 2 at h
    change v ≠ u ∧ (v ∩ u).card = 2
    exact ⟨h.1.symm, by rw [Finset.inter_comm v u]; exact h.2⟩
  have exchangeIrrefl (u : Finset WalkEdge) (h : exchange u u) : False := by
    change u ≠ u ∧ (u ∩ u).card = 2 at h
    exact h.1 rfl
  let L : SimpleGraph (Finset WalkEdge) :=
    { Adj := exchange
      symm := by
        first
        | intro u v h
          exact exchangeSymm u v h
        | constructor
          intro u v h
          exact exchangeSymm u v h
      loopless := by
        first
        | intro u h
          exact exchangeIrrefl u h
        | constructor
          intro u h
          exact exchangeIrrefl u h }
  have path : Within L (fun u => u ∈ S) m n :=
    hconn L (by intro u hu v hv; rfl) m hm n hn
  have stepCard {u v : Finset WalkEdge} (h : L.Adj u v) :
      (u ∩ v).card = 2 :=
    (show u ≠ v ∧ (u ∩ v).card = 2 from h).2
  let P : Finset WalkEdge → Prop :=
    fun u => ∀ r ∈ u, walkRow R r = a → walkOwns G A T t {r}
  have along (u v : Finset WalkEdge) (h : Within L (fun k => k ∈ S) u v) :
      P u → P v := by
    induction h with
    | refl hu => exact fun h => h
    | step prev adj hz ih =>
        intro hu
        dsimp only [P] at hu ih ⊢
        intro s hs hsa
        obtain ⟨r, hr, hra⟩ := rowExists _ prev.finish
        exact transfer _ _ prev.finish hz (stepCard adj) r s hr hs hra hsa (ih hu r hr hra)
  have hbase : P m := by
    dsimp only [P]
    intro r hr hra
    have heq := rowInj m hm hqm hr (hqa.trans hra.symm)
    simpa only [heq] using hown
  exact along m n path hbase p hpn hpa

end PaperFour.BipartiteSinglePropagatesAlongCertifiedWalk

#print axioms PaperFour.BipartiteSinglePropagatesAlongCertifiedWalk.bipartite_single_propagates_along_certified_walk
