import PaperFour.OddAlternatives
import PaperFour.TriangleFreeFour
import PaperFour.BagModel

namespace PaperFour.SmallFourMinorOrComplementSquare
open C21 C21.Graph Finset
open scoped Classical
private theorem four_vertices_nodup {V : Type*} {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    [a, b, c, d].Nodup := by
  simp [List.nodup_cons, hab, hac, had, hbc, hbd, hcd,
    hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]

private theorem complement_degree_three_configuration
    {V : Type} [Fintype V] (F : SimpleGraph V)
    (hV : Fintype.card V = 7)
    (htri : ∀ a b c : V, F.Adj a b → F.Adj b c → ¬ F.Adj c a)
    (hind : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) → S.card ≤ 3)
    (hsq : ∀ a b c d : V, [a, b, c, d].Nodup →
      F.Adj a b → F.Adj b c → F.Adj c d → F.Adj d a → False)
    (v : V) (hdegree : (Finset.univ.filter (fun x => F.Adj v x)).card = 3) :
    ∃ A : Finset V, A.card = 3 ∧
      (∀ a ∈ A, ∀ a' ∈ A, ¬ F.Adj a a') ∧
      ∃ b c : V, b ∉ A ∧ c ∉ A ∧ b ≠ c ∧ ¬ F.Adj b c ∧
        ∀ a ∈ A, ¬ F.Adj a b ∨ ¬ F.Adj a c := by
  classical
  have hloop (x : V) : ¬ F.Adj x x := by
    obtain ⟨h⟩ := F.loopless
    first | exact h x | exact h
  let N (x : V) : Finset V := Finset.univ.filter (fun y => F.Adj x y)
  have hN (x y : V) : y ∈ N x ↔ F.Adj x y := by simp [N]
  have hNi (x : V) : ∀ a ∈ N x, ∀ b ∈ N x, ¬ F.Adj a b := by
    intro a ha b hb e
    exact htri x a b ((hN x a).mp ha) e ((hN x b).mp hb).symm
  have hNd (x : V) : (N x).card ≤ 3 := hind _ (hNi x)
  let A := N v
  have hAc : A.card = 3 := hdegree
  have hvA : v ∉ A := fun h => hloop v ((hN v v).mp h)
  have hIns (S : Finset V) (x : V) (hx : x ∉ S) :
      (insert x S).card = S.card + 1 := by
    first
    | exact Finset.card_insert_of_notMem hx
    | exact Finset.card_insert_of_not_mem hx
  let B : Finset V := Finset.univ \ insert v A
  have hB (x : V) : x ∈ B ↔ x ≠ v ∧ x ∉ A := by
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
  have hBc : B.card = 3 := by
    change (Finset.univ \ insert v A).card = 3
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      hV, hIns A v hvA, hAc]
  have hbA (b : ↥B) : b.val ∉ A := ((hB b.val).mp b.property).2
  have hbv (b : ↥B) : b.val ≠ v := ((hB b.val).mp b.property).1
  have haB (a : V) (ha : a ∈ A) (b : ↥B) : a ≠ b.val :=
    fun e => hbA b (e ▸ ha)
  have hva (a : V) (ha : a ∈ A) : v ≠ a :=
    fun e => hvA (e.symm ▸ ha)
  have hex (b : ↥B) : ∃ a ∈ A, F.Adj b.val a := by
    by_contra hn
    have hnone (a : V) (ha : a ∈ A) : ¬ F.Adj b.val a :=
      fun e => hn ⟨a, ha, e⟩
    have hi : ∀ x ∈ insert b.val A, ∀ y ∈ insert b.val A, ¬ F.Adj x y := by
      intro x hx y hy e
      rcases Finset.mem_insert.mp hx with hxb | hx
      · rcases Finset.mem_insert.mp hy with hyb | hy
        · rw [hxb, hyb] at e
          exact hloop b.val e
        · rw [hxb] at e
          exact hnone y hy e
      · rcases Finset.mem_insert.mp hy with hyb | hy
        · rw [hyb] at e
          exact hnone x hx e.symm
        · exact hNi v x hx y hy e
    have hc := hind _ hi
    rw [hIns A b.val (hbA b), hAc] at hc
    omega
  let l (b : ↥B) : V := Classical.choose (hex b)
  have hl (b : ↥B) : l b ∈ A ∧ F.Adj b.val (l b) :=
    Classical.choose_spec (hex b)
  have hu (b : ↥B) (a : V) (ha : a ∈ A) (e : F.Adj b.val a) : a = l b := by
    by_contra hn
    exact hsq v a b.val (l b)
      (four_vertices_nodup (hva a ha) (hbv b).symm (hva _ (hl b).1)
        (haB a ha b) hn (haB _ (hl b).1 b).symm)
      ((hN v a).mp ha) e.symm (hl b).2 ((hN v (l b)).mp (hl b).1).symm
  by_cases hg : ∃ b c : ↥B, l b ≠ l c ∧ ¬ F.Adj b.val c.val
  · obtain ⟨b, c, hlne, hbc⟩ := hg
    have hne : b.val ≠ c.val := fun e => hlne (congrArg l (Subtype.ext e))
    refine ⟨A, hAc, hNi v, b.val, c.val, hbA b, hbA c, hne, hbc, ?_⟩
    intro a ha
    by_cases e : F.Adj a b.val
    · exact Or.inr (fun e' => hlne ((hu b a ha e.symm).symm.trans (hu c a ha e'.symm)))
    · exact Or.inl e
  · exfalso
    have hlink (b c : ↥B) (hne : l b ≠ l c) : F.Adj b.val c.val := by
      by_contra hn
      exact hg ⟨b, c, hne, hn⟩
    have hother (b : ↥B) : ∃ c : ↥B, l c ≠ l b := by
      by_contra hn
      have he (c : ↥B) : l c = l b := by
        by_contra hne
        exact hn ⟨c, hne⟩
      have hs : insert v B ⊆ N (l b) := by
        intro x hx
        apply (hN (l b) x).mpr
        rcases Finset.mem_insert.mp hx with e | hx
        · rw [e]
          exact ((hN v (l b)).mp (hl b).1).symm
        · have hadj : F.Adj x (l (⟨x, hx⟩ : ↥B)) := (hl ⟨x, hx⟩).2
          rw [he ⟨x, hx⟩] at hadj
          exact hadj.symm
      have hc := Finset.card_le_card hs
      rw [hIns B v (fun h => ((hB v).mp h).1 rfl), hBc] at hc
      have hd := hNd (l b)
      omega
    have hinj : Function.Injective l := by
      intro b c he
      by_contra hn
      obtain ⟨d, hdb⟩ := hother b
      have hdc : l d ≠ l c := fun e => hdb (e.trans he.symm)
      have hbd : b.val ≠ d.val := fun e => hdb (congrArg l (Subtype.ext e.symm))
      have hcd : c.val ≠ d.val := fun e => hdc (congrArg l (Subtype.ext e.symm))
      have hbc : b.val ≠ c.val := fun e => hn (Subtype.ext e)
      have hcl : F.Adj c.val (l b) := by rw [he]; exact (hl c).2
      exact hsq (l b) b.val d.val c.val
        (four_vertices_nodup (haB _ (hl b).1 b) (haB _ (hl b).1 d)
          (haB _ (hl b).1 c) hbd hbc hcd.symm)
        (hl b).2.symm (hlink d b hdb).symm (hlink d c hdc) hcl
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    let b : ↥B := ⟨b₀, hb₀⟩
    obtain ⟨c, hcb⟩ := hother b
    have hs : B ⊆ ({b.val, c.val} : Finset V) := by
      intro x hx
      by_contra hn
      have hxb : x ≠ b.val := fun e => hn (by simp [e])
      have hxc : x ≠ c.val := fun e => hn (by simp [e])
      let d : ↥B := ⟨x, hx⟩
      have hdb : l d ≠ l b := fun e => hxb (congrArg Subtype.val (hinj e))
      have hdc : l d ≠ l c := fun e => hxc (congrArg Subtype.val (hinj e))
      exact htri b.val c.val d.val (hlink b c hcb.symm)
        (hlink c d hdc.symm) (hlink d b hdb)
    have hbc : b.val ≠ c.val := fun e => hcb (congrArg l (Subtype.ext e.symm))
    have hmem : b.val ∉ ({c.val} : Finset V) := by simpa using hbc
    have hp : ({b.val, c.val} : Finset V).card = 2 := by
      simp [hIns _ _ hmem]
    have hc := Finset.card_le_card hs
    omega
private theorem complement_degree_two_configuration
    {V : Type} [Fintype V] (F : SimpleGraph V)
    (hV : Fintype.card V = 7)
    (htri : ∀ a b c : V, F.Adj a b → F.Adj b c → ¬ F.Adj c a)
    (hind : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) → S.card ≤ 3)
    (hdeg : ∀ x : V, (Finset.univ.filter (fun y => F.Adj x y)).card ≤ 2) :
    ∃ A : Finset V, A.card = 3 ∧
      (∀ a ∈ A, ∀ a' ∈ A, ¬ F.Adj a a') ∧
      ∃ b c : V, b ∉ A ∧ c ∉ A ∧ b ≠ c ∧ ¬ F.Adj b c ∧
        ∀ a ∈ A, ¬ F.Adj a b ∨ ¬ F.Adj a c := by
  classical
  let Indep (S : Finset V) := ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b
  have hloop (x : V) : ¬ F.Adj x x := by
    obtain ⟨h⟩ := F.loopless
    first | exact h x | exact h
  have hins (S : Finset V) (x : V) (hx : x ∉ S) :
      (insert x S).card = S.card + 1 := by
    first
    | exact Finset.card_insert_of_notMem hx
    | exact Finset.card_insert_of_not_mem hx
  have hiins (S : Finset V) (x : V) (hi : Indep S)
      (hx : ∀ y ∈ S, ¬ F.Adj x y) : Indep (insert x S) := by
    intro a ha b hb e
    rcases Finset.mem_insert.mp ha with ha | ha
    · rcases Finset.mem_insert.mp hb with hb | hb
      · rw [ha, hb] at e
        exact hloop x e
      · rw [ha] at e
        exact hx b hb e
    · rcases Finset.mem_insert.mp hb with hb | hb
      · rw [hb] at e
        exact hx a ha e.symm
      · exact hi a ha b hb e
  have hipair (a b : V) (hab : ¬ F.Adj a b) : Indep ({a, b} : Finset V) := by
    apply hiins
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact hloop b
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact hab
  have hthree (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ({a, b, c} : Finset V).card = 3 := by
    have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset V) := by simpa using hbc
    rw [hins _ _ ha, hins _ _ hb, Finset.card_singleton]
  rcases PaperFour.OddAlternatives.odd_alternatives V F hV htri with hc | h5 | h7
  · exfalso
    obtain ⟨c⟩ := hc
    let S (i : Fin 2) : Finset V := Finset.univ.filter (fun x => c x = i)
    have hm (i : Fin 2) (x : V) : x ∈ S i ↔ c x = i := by simp [S]
    have hi (i : Fin 2) : Indep (S i) := by
      intro x hx y hy e
      have he : c x ≠ c y := by
        first
        | exact c.valid e
        | exact c.map_rel e
        | exact c.map_rel' e
      exact he (((hm i x).mp hx).trans ((hm i y).mp hy).symm)
    have hd : Disjoint (S 0) (S 1) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (by decide : (0 : Fin 2) ≠ 1)
        (((hm 0 x).mp hx).symm.trans ((hm 1 x).mp hy))
    have hu : S 0 ∪ S 1 = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, hm]
      exact (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (c x)
    have hs := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, hV] at hs
    have h0 := hind _ (hi 0)
    have h1 := hind _ (hi 1)
    omega
  · obtain ⟨t, ht, he⟩ := h5
    let S : Finset V := Finset.univ.image t
    let B : Finset V := Finset.univ \ S
    have hS : S.card = 5 := by
      rw [show S = Finset.univ.image t from rfl,
        Finset.card_image_of_injective _ ht, Finset.card_univ]
      rfl
    have hB : B.card = 2 := by
      change (Finset.univ \ S).card = 2
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV, hS]
    have hmem (i : Fin 5) : t i ∈ S :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hout {z : V} (hz : z ∈ B) (i : Fin 5) : z ≠ t i := by
      intro e
      exact (Finset.mem_sdiff.mp hz).2 (e.symm ▸ hmem i)
    have hne (i j : Fin 5) (h : i ≠ j) : t i ≠ t j := fun e => h (ht e)
    have hno (i j : Fin 5) (h : ¬ (i + 1 = j ∨ j + 1 = i)) :
        ¬ F.Adj (t i) (t j) := fun e => h ((he i j).mp e)
    have hsep {z : V} (hz : z ∈ B) (i : Fin 5) : ¬ F.Adj (t i) z := by
      intro e
      have h₁ : F.Adj (t i) (t (i + 1)) := (he _ _).mpr (Or.inl rfl)
      have h₂ : F.Adj (t i) (t (i - 1)) :=
        (he _ _).mpr (Or.inr (by fin_cases i <;> decide))
      have hd : t (i + 1) ≠ t (i - 1) := hne _ _ (by fin_cases i <;> decide)
      have hsub : ({t (i + 1), t (i - 1), z} : Finset V) ⊆
          Finset.univ.filter (fun y => F.Adj (t i) y) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy | hy
        · rw [hy]; exact h₁
        · rw [hy]; exact h₂
        · rw [hy]; exact e
      have hc := Finset.card_le_card hsub
      rw [hthree _ _ _ hd (hout hz _).symm (hout hz _).symm] at hc
      have hdg := hdeg (t i)
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have herase : (B.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu, hB]
    obtain ⟨w, hw'⟩ := Finset.card_pos.mp (show 0 < (B.erase u).card by omega)
    obtain ⟨hwu, hw⟩ := Finset.mem_erase.mp hw'
    let A : Finset V := {u, t 0, t 2}
    have hAc : A.card = 3 :=
      hthree _ _ _ (hout hu 0) (hout hu 2) (hne 0 2 (by decide))
    have hAi : Indep A := by
      apply hiins _ _ (hipair _ _ (hno 0 2 (by decide)))
      intro x hx e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hsep hu 0 (hx ▸ e.symm)
      · exact hsep hu 2 (hx ▸ e.symm)
    have hwA : w ∉ A := by simp [A, hwu, hout hw]
    have huw : F.Adj u w := by
      by_contra hn
      have hi : Indep (insert w A) := by
        apply hiins _ _ hAi
        intro x hx e
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx
        · rw [hx] at e
          exact hn e.symm
        · rw [hx] at e
          exact hsep hw 0 e.symm
        · rw [hx] at e
          exact hsep hw 2 e.symm
      have hc := hind _ hi
      rw [hins _ _ hwA, hAc] at hc
      omega
    have h1A : t 1 ∉ A := by
      simp [A, (hout hu 1).symm, hne 1 0 (by decide), hne 1 2 (by decide)]
    refine ⟨A, hAc, hAi, t 1, w, h1A, hwA, (hout hw 1).symm, hsep hw 1, ?_⟩
    intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha
    · rw [ha]
      exact Or.inl (fun e => hsep hu 1 e.symm)
    · rw [ha]
      exact Or.inr (hsep hw 0)
    · rw [ha]
      exact Or.inr (hsep hw 2)
  · obtain ⟨t, ht, he⟩ := h7
    have hne (i j : Fin 7) (h : i ≠ j) : t i ≠ t j := fun e => h (ht e)
    have hno (i j : Fin 7) (h : ¬ (i + 1 = j ∨ j + 1 = i)) :
        ¬ F.Adj (t i) (t j) := fun e => h ((he i j).mp e)
    let A : Finset V := {t 0, t 2, t 4}
    have hAc : A.card = 3 :=
      hthree _ _ _ (hne 0 2 (by decide)) (hne 0 4 (by decide)) (hne 2 4 (by decide))
    have hAi : Indep A := by
      apply hiins _ _ (hipair _ _ (hno 2 4 (by decide)))
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact hno 0 2 (by decide)
      · rw [hx]; exact hno 0 4 (by decide)
    have h1A : t 1 ∉ A := by
      simp [A, hne 1 0 (by decide), hne 1 2 (by decide), hne 1 4 (by decide)]
    have h5A : t 5 ∉ A := by
      simp [A, hne 5 0 (by decide), hne 5 2 (by decide), hne 5 4 (by decide)]
    refine ⟨A, hAc, hAi, t 1, t 5, h1A, h5A, hne 1 5 (by decide), hno 1 5 (by decide), ?_⟩
    intro a ha
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha
    · rw [ha]; exact Or.inr (hno 0 5 (by decide))
    · rw [ha]; exact Or.inr (hno 2 5 (by decide))
    · rw [ha]; exact Or.inl (hno 4 1 (by decide))
private theorem model_of_clique_bags
    {V : Type} [Fintype V] (H : SimpleGraph V) (B : Fin 4 → Set V)
    (hne : ∀ i, (B i).Nonempty)
    (hcl : ∀ i x y, B i x → B i y → x ≠ y → H.Adj x y)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hjoin : ∀ i j, i ≠ j →
      ∃ x, B i x ∧ ∃ y, B j y ∧ H.Adj x y) :
    ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) H, M.bag = B := by
  classical
  have huniq {i j : Fin 4} {x : V} (hx : B i x) (hy : B j x) : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (hdis i j hij) hx hy
  have hwithin (i : Fin 4) (x y : V) (hx : B i x) (hy : B i y) :
      Within H (B i) x y := by
    by_cases e : x = y
    · rw [← e]
      exact .refl hx
    · exact .step (.refl hx) (hcl i x y hx hy e) hy
  have hwalk (i : Fin 4) (x y : V) (hx : B i x) (hy : B i y) :
      ∃ p : H.Walk x y, ∀ z ∈ p.support, B i z := by
    by_cases e : x = y
    · subst y
      refine ⟨.nil, ?_⟩
      intro z hz
      have he : z = x := by simpa using hz
      simpa only [he] using hx
    · refine ⟨.cons (hcl i x y hx hy e) .nil, ?_⟩
      intro z hz
      have he : z = x ∨ z = y := by simpa using hz
      rcases he with he | he
      · simpa only [he] using hx
      · simpa only [he] using hy
  have hpre (i : Fin 4) : (H.induce (B i)).Preconnected := by
    intro x y
    by_cases e : x = y
    · subst y
      exact ⟨.nil⟩
    · have ea : (H.induce (B i)).Adj x y :=
        hcl i x.val y.val x.property y.property (fun he => e (Subtype.ext he))
      exact ⟨.cons ea .nil⟩
  have hconn (i : Fin 4) : (H.induce (B i)).Connected := by
    obtain ⟨x, hx⟩ := hne i
    let x₀ : ↥(B i) := ⟨x, hx⟩
    have hn : Nonempty ↥(B i) := ⟨x₀⟩
    first
    | exact ⟨hpre i, hn⟩
    | exact ⟨hn, hpre i⟩
    | unfold SimpleGraph.Connected
      first
      | exact ⟨hpre i, hn⟩
      | exact ⟨hn, hpre i⟩
      | exact ⟨x₀, hpre i x₀⟩
    | exact?
  have hjoin' (i j : Fin 4) (hij : i ≠ j) :
      ∃ x y, B i x ∧ B j y ∧ H.Adj x y := by
    obtain ⟨x, hx, y, hy, e⟩ := hjoin i j hij
    exact ⟨x, y, hx, hy, e⟩
  refine ⟨?_, ?_⟩
  · constructor
    case bag => exact B
    all_goals
      first
      | exact hne
      | exact hdis
      | exact hwithin
      | exact hwalk
      | exact hpre
      | exact hconn
      | exact hjoin
      | exact hjoin'
      | intros; solve_by_elim [huniq, hwithin, hwalk, hpre, hconn, hjoin, hjoin']
      | intro i j hij
        first
        | exact hjoin i j (by simpa using hij)
        | exact hjoin' i j (by simpa using hij)
  · rfl
private theorem model_from_representatives
    {V : Type} [Fintype V] (H : SimpleGraph V) (R : Finset V)
    (f : Fin 4 → V) (w : V) (hf : Function.Injective f)
    (hR : ∀ i, f i ∈ R) (hw : w ∈ R)
    (hwf : ∀ i, w = f i → i = 3)
    (hpair : f 3 ≠ w → H.Adj (f 3) w)
    (hlink : ∀ i j, i ≠ j → i ≠ 3 →
      H.Adj (f i) (f j) ∨ j = 3 ∧ H.Adj (f i) w) :
    ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) H, ∀ i x, M.bag i x → x ∈ R := by
  classical
  let B (i : Fin 4) : Set V := {x | x = f i ∨ i = 3 ∧ x = w}
  have hne (i : Fin 4) : (B i).Nonempty := ⟨f i, Or.inl rfl⟩
  have hcl (i : Fin 4) (x y : V) (hx : B i x) (hy : B i y)
      (hxy : x ≠ y) : H.Adj x y := by
    rcases hx with hx | ⟨hi, hx⟩ <;> rcases hy with hy | ⟨hj, hy⟩
    · exact False.elim (hxy (hx.trans hy.symm))
    · rw [hx, hy, hj] at hxy ⊢
      exact hpair hxy
    · rw [hx, hy, hi] at hxy ⊢
      exact (hpair hxy.symm).symm
    · exact False.elim (hxy (hx.trans hy.symm))
  have hd (i j : Fin 4) (hij : i ≠ j) : Disjoint (B i) (B j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | ⟨hi, hx⟩ <;> rcases hy with hy | ⟨hj, hy⟩
    · exact hij (hf (hx.symm.trans hy))
    · exact hij ((hwf i (hy.symm.trans hx)).trans hj.symm)
    · exact hij (hi.trans (hwf j (hx.symm.trans hy)).symm)
    · exact hij (hi.trans hj.symm)
  have hj (i j : Fin 4) (hij : i ≠ j) :
      ∃ x, B i x ∧ ∃ y, B j y ∧ H.Adj x y := by
    by_cases hi : i = 3
    · have hj : j ≠ 3 := fun e => hij (hi.trans e.symm)
      rcases hlink j i hij.symm hj with e | ⟨_, e⟩
      · exact ⟨f i, Or.inl rfl, f j, Or.inl rfl, e.symm⟩
      · exact ⟨w, Or.inr ⟨hi, rfl⟩, f j, Or.inl rfl, e.symm⟩
    · rcases hlink i j hij hi with e | ⟨hj, e⟩
      · exact ⟨f i, Or.inl rfl, f j, Or.inl rfl, e⟩
      · exact ⟨f i, Or.inl rfl, w, Or.inr ⟨hj, rfl⟩, e⟩
  obtain ⟨M, hM⟩ := model_of_clique_bags H B hne hcl hd hj
  refine ⟨M, ?_⟩
  intro i x hx
  rw [hM] at hx
  rcases hx with e | ⟨_, e⟩
  · rw [e]; exact hR i
  · rw [e]; exact hw

theorem small_four_minor_or_complement_square : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∃ R ⊆ T, R.card ≤ 5 ∧ ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, ∀ i x, M.bag i x → x ∈ R) ∨ (∃ a b c d : Fin G.n, [a,b,c,d].Nodup ∧ ({a,b,c,d} : Finset (Fin G.n)) ⊆ T ∧ G.graphᶜ.Adj a b ∧ G.graphᶜ.Adj b c ∧ G.graphᶜ.Adj c d ∧ G.graphᶜ.Adj d a) := by
  classical
  intro G T hT hI
  by_cases hs : ∃ a b c d : Fin G.n, [a, b, c, d].Nodup ∧
      ({a, b, c, d} : Finset (Fin G.n)) ⊆ T ∧
      G.graphᶜ.Adj a b ∧ G.graphᶜ.Adj b c ∧ G.graphᶜ.Adj c d ∧ G.graphᶜ.Adj d a
  · exact Or.inr hs
  left
  by_contra hm
  let F : SimpleGraph ↥T := (G.graphᶜ).induce (↑T : Set (Fin G.n))
  have hV : Fintype.card ↥T = 7 := by simpa using hT
  have hval (x y : ↥T) : x.val = y.val ↔ x = y :=
    ⟨Subtype.ext, congrArg Subtype.val⟩
  have hF (x y : ↥T) : F.Adj x y ↔ x.val ≠ y.val ∧ ¬ G.graph.Adj x.val y.val := by
    change G.graphᶜ.Adj x.val y.val ↔ _
    rfl
  have hg (x y : ↥T) (hne : x ≠ y) (hn : ¬ F.Adj x y) :
      G.graph.Adj x.val y.val := by
    by_contra e
    exact hn ((hF x y).mpr ⟨fun eq => hne ((hval x y).mp eq), e⟩)
  have hins {V : Type} [DecidableEq V] (S : Finset V) (x : V) (hx : x ∉ S) :
      (insert x S).card = S.card + 1 := by
    first
    | exact Finset.card_insert_of_notMem hx
    | exact Finset.card_insert_of_not_mem hx
  have hloop (x : Fin G.n) : ¬ G.graph.Adj x x := by
    obtain ⟨h⟩ := G.graph.loopless
    first | exact h x | exact h
  have htri (a b c : ↥T) (hab : F.Adj a b) (hbc : F.Adj b c) :
      ¬ F.Adj c a := by
    intro hca
    obtain ⟨hab', nab⟩ := (hF a b).mp hab
    obtain ⟨hbc', nbc⟩ := (hF b c).mp hbc
    obtain ⟨hca', nca⟩ := (hF c a).mp hca
    let S : Finset (Fin G.n) := {a.val, b.val, c.val}
    have ht : S ⊆ T := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact a.property
      · rw [hx]; exact b.property
      · rw [hx]; exact c.property
    have hi : G.graph.IsIndepSet (↑S : Set (Fin G.n)) := by
      apply PaperFour.TriangleFreeFour.indep_of_no_adj
      intro x hx y hy
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
      all_goals first | exact hloop _ | exact nab | exact nbc | exact nca |
        exact fun e => nab e.symm | exact fun e => nbc e.symm | exact fun e => nca e.symm
    have ha : a.val ∉ ({b.val, c.val} : Finset (Fin G.n)) := by
      simp [hab', hca'.symm]
    have hb : b.val ∉ ({c.val} : Finset (Fin G.n)) := by simpa using hbc'
    have hc := hI S ht hi
    change ({a.val, b.val, c.val} : Finset (Fin G.n)).card ≤ 2 at hc
    rw [hins _ _ ha, hins _ _ hb, Finset.card_singleton] at hc
    omega
  have hsq (a b c d : ↥T) (hn : [a, b, c, d].Nodup)
      (hab : F.Adj a b) (hbc : F.Adj b c) (hcd : F.Adj c d) (hda : F.Adj d a) : False := by
    have hnil {α : Type} : ([] : List α).Nodup := by simp
    have hn' : [a.val, b.val, c.val, d.val].Nodup := by
      simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, hnil, hval] using hn
    apply hs
    refine ⟨a.val, b.val, c.val, d.val, hn', ?_, hab, hbc, hcd, hda⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx
    · rw [hx]; exact a.property
    · rw [hx]; exact b.property
    · rw [hx]; exact c.property
    · rw [hx]; exact d.property
  have hind (S : Finset ↥T) (hi : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) : S.card ≤ 3 := by
    by_contra hn
    have hc : 4 ≤ S.card := by omega
    have hc' : 4 ≤ Fintype.card ↥S := by simpa using hc
    let e := Fintype.equivFin ↥S
    let p (i : Fin 4) : ↥S := e.symm ⟨i.val, lt_of_lt_of_le i.isLt hc'⟩
    have hp : Function.Injective p := by
      intro i j hij
      exact Fin.ext (congrArg (fun k : Fin (Fintype.card ↥S) => k.val) (e.symm.injective hij))
    let f (i : Fin 4) : Fin G.n := (p i).val.val
    have hf : Function.Injective f := by
      intro i j hij
      exact hp (Subtype.ext (Subtype.ext hij))
    let R : Finset (Fin G.n) := Finset.univ.image f
    have hr (i : Fin 4) : f i ∈ R := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have ht : R ⊆ T := by
      intro x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      rw [← hi]
      exact (p i).val.property
    have hRc : R.card ≤ 5 := by
      calc
        R.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
        _ ≤ 5 := by simp
    have hlink (i j : Fin 4) (hij : i ≠ j) : G.graph.Adj (f i) (f j) :=
      hg (p i).val (p j).val (fun eq => hij (hp (Subtype.ext eq)))
        (hi _ (p i).property _ (p j).property)
    exact hm ⟨R, ht, hRc, model_from_representatives G.graph R f (f 3) hf hr (hr 3)
      (fun i eq => (hf eq).symm) (fun hn => (hn rfl).elim)
      (fun i j hij _ => Or.inl (hlink i j hij))⟩
  let N (v : ↥T) : Finset ↥T := Finset.univ.filter (fun x => F.Adj v x)
  have hN (v : ↥T) (d : DecidablePred (fun x => F.Adj v x)) :
      @Finset.filter _ (fun x => F.Adj v x) d Finset.univ = N v := by
    ext x
    simp [N]
  have hd (v : ↥T) : (N v).card ≤ 3 := by
    apply hind
    intro a ha b hb e
    have hva : F.Adj v a := (Finset.mem_filter.mp ha).2
    have hvb : F.Adj v b := (Finset.mem_filter.mp hb).2
    exact htri v a b hva e hvb.symm
  have hc : ∃ A : Finset ↥T, A.card = 3 ∧
      (∀ a ∈ A, ∀ a' ∈ A, ¬ F.Adj a a') ∧
      ∃ b c : ↥T, b ∉ A ∧ c ∉ A ∧ b ≠ c ∧ ¬ F.Adj b c ∧
        ∀ a ∈ A, ¬ F.Adj a b ∨ ¬ F.Adj a c := by
    by_cases he : ∃ v : ↥T, (N v).card = 3
    · obtain ⟨v, hv⟩ := he
      apply complement_degree_three_configuration F hV htri hind hsq v
      rw [hN v]
      exact hv
    · apply complement_degree_two_configuration F hV htri hind
      intro v
      rw [hN v]
      have hle := hd v
      have hne : (N v).card ≠ 3 := fun eq => he ⟨v, eq⟩
      omega
  obtain ⟨A, hAc, hAi, b, c, hb, hc, hbc, habc, hjoin⟩ := hc
  have hAc' : Fintype.card ↥A = 3 := by simpa using hAc
  let e := Fintype.equivFin ↥A
  let p (i : Fin 4) (hi : i ≠ 3) : ↥A := e.symm ⟨i.val, by
    rw [hAc']
    have hne : i.val ≠ 3 := fun eq => hi (Fin.ext eq)
    have hlt := i.isLt
    omega⟩
  let f (i : Fin 4) : ↥T := if hi : i = 3 then b else (p i hi).val
  have hf3 : f 3 = b := by simp [f]
  have hfA (i : Fin 4) (hi : i ≠ 3) : f i ∈ A := by
    simpa only [f, dite_eq_right hi] using (p i hi).property
  have hf : Function.Injective f := by
    intro i j eq
    by_cases hi : i = 3 <;> by_cases hj : j = 3
    · exact hi.trans hj.symm
    · exact (hb (by rw [← hf3, ← hi, eq]; exact hfA j hj)).elim
    · exact (hb (by rw [← hf3, ← hj, ← eq]; exact hfA i hi)).elim
    · simp only [f, dite_eq_right hi, dite_eq_right hj] at eq
      exact Fin.ext (congrArg (fun k : Fin (Fintype.card ↥A) => k.val)
        (e.symm.injective (Subtype.ext eq)))
  let S : Finset ↥T := insert b (insert c A)
  let R : Finset (Fin G.n) := S.image Subtype.val
  have hRsub : R ⊆ T := by
    intro x hx
    obtain ⟨y, _, e⟩ := Finset.mem_image.mp hx
    rw [← e]
    exact y.property
  have hRcard : R.card ≤ 5 := by
    have hn : b ∉ insert c A := by simp [hbc, hb]
    calc
      R.card ≤ S.card := Finset.card_image_le
      _ = 5 := by
        change (insert b (insert c A)).card = 5
        rw [hins _ _ hn, hins _ _ hc, hAc]
  have hfR (i : Fin 4) : (f i).val ∈ R := by
    apply Finset.mem_image.mpr
    refine ⟨f i, ?_, rfl⟩
    by_cases hi : i = 3
    · simp [hi, hf3, S]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfA i hi))
  have hcR : c.val ∈ R := Finset.mem_image.mpr ⟨c, by simp [S], rfl⟩
  have hf' : Function.Injective (fun i => (f i).val) := by
    intro i j eq
    exact hf ((hval (f i) (f j)).mp eq)
  refine hm ⟨R, hRsub, hRcard, model_from_representatives G.graph R
    (fun i => (f i).val) c.val hf' hfR hcR ?_ ?_ ?_⟩
  · intro i eq
    by_contra hi
    exact hc (by rw [show c = f i from Subtype.ext eq]; exact hfA i hi)
  · intro _
    rw [hf3]
    exact hg b c hbc habc
  · intro i j hij hi
    have ha := hfA i hi
    by_cases hj : j = 3
    · rw [hj, hf3]
      rcases hjoin _ ha with h | h
      · exact Or.inl (hg (f i) b (fun eq => hb (eq ▸ ha)) h)
      · exact Or.inr ⟨rfl, hg (f i) c (fun eq => hc (eq ▸ ha)) h⟩
    · exact Or.inl (hg (f i) (f j) (fun eq => hij (hf eq)) (hAi _ ha _ (hfA j hj)))

end PaperFour.SmallFourMinorOrComplementSquare

#print axioms PaperFour.SmallFourMinorOrComplementSquare.small_four_minor_or_complement_square
