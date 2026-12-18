import PaperFour.IntersectingRootedUseProfiles
import PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix
import PaperFour.SwitchOne

namespace PaperFour.IntersectingRootedExactTagOwnership
open C21 C21.Graph Finset
open scoped Classical
private theorem normalizeThree (a b c : Fin 6) (hba : b ≠ a) (hca : c ≠ a)
    (hcb : c ≠ b) :
    ∃ e : Equiv.Perm (Fin 6), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let e₀ := Equiv.swap a (0 : Fin 6)
  have ha₀ : e₀ a = 0 := Equiv.swap_apply_left _ _
  have hb₀ : e₀ b ≠ 0 := fun h => hba (e₀.injective (h.trans ha₀.symm))
  let e₁ := Equiv.swap (e₀ b) (1 : Fin 6)
  have h₁0 : e₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hb₀.symm (by decide)
  have ha₁ : e₁ (e₀ a) = 0 := by rw [ha₀, h₁0]
  have hb₁ : e₁ (e₀ b) = 1 := Equiv.swap_apply_left _ _
  have hc₀ : e₁ (e₀ c) ≠ 0 :=
    fun h => hca (e₀.injective (e₁.injective (h.trans ha₁.symm)))
  have hc₁ : e₁ (e₀ c) ≠ 1 :=
    fun h => hcb (e₀.injective (e₁.injective (h.trans hb₁.symm)))
  let e₂ := Equiv.swap (e₁ (e₀ c)) (2 : Fin 6)
  have h₂0 : e₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hc₀.symm (by decide)
  have h₂1 : e₂ 1 = 1 := Equiv.swap_apply_of_ne_of_ne hc₁.symm (by decide)
  refine ⟨(e₀.trans e₁).trans e₂, ?_, ?_, ?_⟩
  · change e₂ (e₁ (e₀ a)) = 0
    rw [ha₁, h₂0]
  · change e₂ (e₁ (e₀ b)) = 1
    rw [hb₁, h₂1]
  · exact Equiv.swap_apply_left _ _

theorem intersecting_rooted_exact_tag_ownership : ∀ (G : Graph) (A B T D H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n)), let conn := fun (X : Finset (Fin G.n)) => ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun w => w ∈ X) x y; let hit := fun (X Y : Finset (Fin G.n)) => ∃ x ∈ X, ∃ y ∈ Y, G.graph.Adj x y; let stable := fun (X : Finset (Fin G.n)) => G.graph.IsIndepSet (↑X : Set (Fin G.n)); SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → A.Nonempty → T.card = 7 → D ⊆ T → H.Nonempty → L.Nonempty → H ⊆ B → L ⊆ B → Disjoint H L → conn H → conn L → hit H L → (∀ x ∈ T, x ∈ M x ∧ M x ⊆ insert x B ∧ conn (M x) ∧ Disjoint (M x) H ∧ Disjoint (M x) L ∧ (hit (M x) H ∨ hit (M x) L)) → (∀ x ∈ D, hit (M x) H ∧ hit (M x) L) → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (M x) (M y)) → (∀ X ⊆ T, stable X → X.card ≤ 3) → (∀ X ⊆ T, ∀ Y ⊆ T, X.card = 3 → Y.card = 3 → stable X → stable Y → ¬ Disjoint X Y) → ∃ tag : Fin G.n → Bool, ∀ X Y : Finset (Fin G.n), X ⊆ T → Y ⊆ T → X.card = 3 → Y.card = 2 → Disjoint X Y → stable X → stable Y → (∃ e : Bool, (∀ x ∈ X \ D, tag x = e) ∧ (∀ y ∈ Y \ D, tag y = !e)) → ∃ f : Fin G.n → Fin 6, (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)) := by
  classical
  intro G A B T D H L M conn hit stable hcrit hk hsep hcomp hA hTc hD
    hH hL hHB hLB hHL hcH hcL heHL hM hDM hMM hmax hinter
  obtain ⟨tag, htag⟩ :=
    PaperFour.IntersectingRootedUseProfiles.intersecting_rooted_use_profiles
      G A B T D H L M hcrit hsep hcomp hD hH hL hHB hLB hHL hcH hcL
        heHL hM hDM hMM hmax hinter
  refine ⟨tag, ?_⟩
  intro X Y hXT hYT hXc hYc hXY hXs hYs htags
  let Q := T \ (X ∪ Y)
  have hQmem (w : Fin G.n) : w ∈ Q ↔ w ∈ T ∧ w ∉ X ∪ Y :=
    Finset.mem_sdiff
  have hXYT : X ∪ Y ⊆ T := Finset.union_subset hXT hYT
  have hQc : Q.card = 2 := by
    have h₁ : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hXY
    have h₂ : Q.card = T.card - (X ∪ Y).card := Finset.card_sdiff_of_subset hXYT
    omega
  have hsplit : T = X ∪ Y ∪ Q := by
    apply Finset.ext
    intro w
    constructor
    · intro hw
      by_cases h : w ∈ X ∪ Y
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr ((hQmem w).2 ⟨hw, h⟩))
    · intro hw
      rcases Finset.mem_union.mp hw with h | h
      · exact hXYT h
      · exact ((hQmem w).1 h).1
  have hXrest : Disjoint X (Y ∪ Q) := by
    apply Finset.disjoint_left.mpr
    intro w hw hwrest
    rcases Finset.mem_union.mp hwrest with hy | hq
    · exact Finset.disjoint_left.mp hXY hw hy
    · exact ((hQmem w).1 hq).2 (Finset.mem_union.mpr (Or.inl hw))
  have hYQ : Disjoint Y Q := by
    apply Finset.disjoint_left.mpr
    intro w hw hq
    exact ((hQmem w).1 hq).2 (Finset.mem_union.mpr (Or.inr hw))
  rcases htag X Y Q hsplit hXc hYc hQc hXrest hYQ hXs hYs htags with
    htwo | ⟨_, hthree⟩
  · obtain ⟨f, hf, hown⟩ := htwo
    refine ⟨f, hf, ?_⟩
    intro a ha b hb
    by_cases hab : a = b
    · subst b
      simp
    simp only [hab, false_or]
    rw [hown a ha b hb hab]
    constructor
    · rintro ⟨S, hS, haS, hbS⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with hS | hS
      · subst S
        exact Or.inl ⟨haS, hbS⟩
      · subst S
        exact Or.inr ⟨haS, hbS⟩
    · rintro (h | h)
      · exact ⟨X, by simp, h.1, h.2⟩
      · exact ⟨Y, by simp, h.1, h.2⟩
  · obtain ⟨f₀, hf₀, hown⟩ := hthree
    have hclass : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
        (f₀ a = f₀ b ↔
          (a ∈ X ∧ b ∈ X) ∨ (a ∈ Y ∧ b ∈ Y) ∨ (a ∈ Q ∧ b ∈ Q)) := by
      intro a ha b hb hab
      rw [hown a ha b hb hab]
      constructor
      · rintro ⟨S, hS, haS, hbS⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rcases hS with hS | hS | hS
        · subst S
          exact Or.inl ⟨haS, hbS⟩
        · subst S
          exact Or.inr (Or.inl ⟨haS, hbS⟩)
        · subst S
          exact Or.inr (Or.inr ⟨haS, hbS⟩)
      · rintro (h | h | h)
        · exact ⟨X, by simp, h.1, h.2⟩
        · exact ⟨Y, by simp, h.1, h.2⟩
        · exact ⟨Q, by simp, h.1, h.2⟩
    have hsame (a b : Fin G.n) (ha : a ∈ T) (hb : b ∈ T)
        (h : (a ∈ X ∧ b ∈ X) ∨ (a ∈ Y ∧ b ∈ Y) ∨ (a ∈ Q ∧ b ∈ Q)) :
        f₀ a = f₀ b := by
      by_cases hab : a = b
      · rw [hab]
      · exact (hclass a ha b hb hab).2 h
    obtain ⟨p, q, hpq, hYpair⟩ := Finset.card_eq_two.mp hYc
    obtain ⟨z, t, hzt, hQpair⟩ := Finset.card_eq_two.mp hQc
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    have hp : p ∈ Y := by simp [hYpair]
    have hq : q ∈ Y := by simp [hYpair]
    have hz : z ∈ Q := by simp [hQpair]
    have ht : t ∈ Q := by simp [hQpair]
    have hQT : Q ⊆ T := fun _ hw => ((hQmem _).1 hw).1
    have hpX : p ∉ X := fun h => Finset.disjoint_left.mp hXY h hp
    have huY : u ∉ Y := Finset.disjoint_left.mp hXY hu
    have hpQ : p ∉ Q := Finset.disjoint_left.mp hYQ hp
    have hzX : z ∉ X :=
      fun h => Finset.disjoint_left.mp hXrest h (Finset.mem_union.mpr (Or.inr hz))
    have hzY : z ∉ Y := fun h => Finset.disjoint_left.mp hYQ h hz
    have hpu : f₀ p ≠ f₀ u := by
      have hne : p ≠ u := fun h => hpX (h.symm ▸ hu)
      intro h
      have hc := (hclass p (hYT hp) u (hXT hu) hne).1 h
      simp [hpX, huY, hpQ] at hc
    have hzu : f₀ z ≠ f₀ u := by
      have hne : z ≠ u := fun h => hzX (h.symm ▸ hu)
      have huQ : u ∉ Q :=
        fun h => Finset.disjoint_left.mp hXrest hu (Finset.mem_union.mpr (Or.inr h))
      intro h
      have hc := (hclass z (hQT hz) u (hXT hu) hne).1 h
      simp [hzX, hzY, huQ] at hc
    have hzp : f₀ z ≠ f₀ p := by
      have hne : z ≠ p := fun h => hzY (h.symm ▸ hp)
      intro h
      have hc := (hclass z (hQT hz) p (hYT hp) hne).1 h
      simp [hzX, hzY, hpQ] at hc
    obtain ⟨e, heu, hep, hez⟩ := normalizeThree (f₀ u) (f₀ p) (f₀ z) hpu hzu hzp
    let f : Fin G.n → Fin 6 := fun w => e (f₀ w)
    have hf : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → f a ≠ f b :=
      fun a ha b hb hab h => hf₀ a ha b hb hab (e.injective h)
    have hfX : ∀ w ∈ X, f w = 0 := by
      intro w hw
      exact (congrArg e (hsame w u (hXT hw) (hXT hu) (Or.inl ⟨hw, hu⟩))).trans heu
    have hfY : ∀ w ∈ Y, f w = 1 := by
      intro w hw
      exact (congrArg e
        (hsame w p (hYT hw) (hYT hp) (Or.inr (Or.inl ⟨hw, hp⟩)))).trans hep
    have hfQ : ∀ w ∈ Q, f w = 2 := by
      intro w hw
      exact (congrArg e
        (hsame w z (hQT hw) (hQT hz) (Or.inr (Or.inr ⟨hw, hz⟩)))).trans hez
    have hparts (w : Fin G.n) (hw : w ∈ T) : w ∈ X ∨ w ∈ Y ∨ w ∈ Q := by
      simpa only [hsplit, Finset.mem_union, or_assoc] using hw
    have hW : ({p, q, z, t} : Finset (Fin G.n)) = Y ∪ Q := by
      apply Finset.ext
      intro w
      rw [Finset.mem_union, hYpair, hQpair]
      simp only [Finset.mem_insert, Finset.mem_singleton, or_assoc]
    have hsplitW : T = X ∪ ({p, q, z, t} : Finset (Fin G.n)) := by
      rw [hW, ← Finset.union_assoc]
      exact hsplit
    have hXW : Disjoint X ({p, q, z, t} : Finset (Fin G.n)) := by
      rw [hW]
      exact hXrest
    have hnoTriple : ∀ I ⊆ ({p, q, z, t} : Finset (Fin G.n)),
        I.card = 3 → ¬ stable I := by
      intro I hI hIc hIs
      have hIT : I ⊆ T := fun w hw => hsplitW.symm ▸ Finset.mem_union.mpr (Or.inr (hI hw))
      apply hinter X hXT I hIT hXc hIc hXs hIs
      exact Finset.disjoint_left.mpr (fun _ hw hwI => Finset.disjoint_left.mp hXW hw (hI hwI))
    have hnodup : [p, q, z, t].Nodup := by
      have across (a b : Fin G.n) (ha : a ∈ Y) (hb : b ∈ Q) : a ≠ b :=
        fun h => Finset.disjoint_left.mp hYQ ha (h.symm ▸ hb)
      simp [hpq, hzt, across p z hp hz, across p t hp ht,
        across q z hq hz, across q t hq ht]
    obtain ⟨b, hb⟩ := hH
    obtain ⟨i, hi, hlink⟩ :=
      PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix.isolated_two_pair_designated_spare_critical_six
        G T A B X p q z t f hcrit hk hsep hcomp hA ⟨b, hHB hb⟩ hnodup hsplitW
          hXW hXc hmax hnoTriple hf hfX (hfY p hp) (hfY q hq) (hfQ z hz) (hfQ t ht)
    have hi0 : i ≠ 0 := fun h =>
      (by decide : (0 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))) (h ▸ hi)
    have hi1 : i ≠ 1 := fun h =>
      (by decide : (1 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))) (h ▸ hi)
    have hi2 : i ≠ 2 := fun h =>
      (by decide : (2 : Fin 6) ∉ ({3, 4, 5} : Finset (Fin 6))) (h ▸ hi)
    have hnoi (w : Fin G.n) (hw : w ∈ T) : f w ≠ i := by
      rcases hparts w hw with hx | hy | hq'
      · rw [hfX w hx]
        exact hi0.symm
      · rw [hfY w hy]
        exact hi1.symm
      · rw [hfQ w hq']
        exact hi2.symm
    have hQonly (w : Fin G.n) (hw : w ∈ Q) (hwz : w ≠ z) : w = t := by
      simpa only [hQpair, Finset.mem_insert, Finset.mem_singleton, hwz, false_or] using hw
    have hzD : z ∈ A ∪ T := Finset.mem_union.mpr (Or.inr (hQT hz))
    have hsplitColour : ∃ g : Fin G.n → Fin 6,
        (∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → g a ≠ g b) ∧
        g z = i ∧ ∀ w ∈ T, w ≠ z → g w = f w := by
      by_cases hv : ∃ v ∈ A ∪ T, f v = i
      · obtain ⟨v, hv, hvi⟩ := hv
        have hzv : f z ≠ f v := by
          rw [hfQ z hz, hvi]
          exact hi2.symm
        obtain ⟨g, hg, hmove, hstay⟩ :=
          PaperFour.SwitchOne.switch_one G (A ∪ T) f z v hzD hv hzv hf
        refine ⟨g, hg, ?_, ?_⟩
        · rw [hmove z hzD (Within.refl ⟨hzD, Or.inl rfl⟩), Equiv.swap_apply_left, hvi]
        · intro w hw hwz
          apply hstay w (Finset.mem_union.mpr (Or.inr hw))
          intro hpath
          have hwcol : f w = f z ∨ f w = f v := hpath.finish.2
          rw [hfQ z hz, hvi] at hwcol
          rcases hwcol with hw2 | hwi
          · have hwQ : w ∈ Q := by
              rcases hparts w hw with hx | hy | hq'
              · rw [hfX w hx] at hw2
                exact ((by decide : (0 : Fin 6) ≠ 2) hw2).elim
              · rw [hfY w hy] at hw2
                exact ((by decide : (1 : Fin 6) ≠ 2) hw2).elim
              · exact hq'
            have hwt := hQonly w hwQ hwz
            apply hlink
            simpa only [hwt, hfQ z hz, hvi] using hpath
          · exact hnoi w hw hwi
      · let g : Fin G.n → Fin 6 := fun w => if w = z then i else f w
        have hnone (w : Fin G.n) (hw : w ∈ A ∪ T) : f w ≠ i :=
          fun h => hv ⟨w, hw, h⟩
        refine ⟨g, ?_, by simp [g], ?_⟩
        · intro a ha b hb hab
          by_cases haz : a = z
          · have hbz : b ≠ z :=
              fun h => hf a ha b hb hab (by rw [haz, h])
            simpa [g, haz, hbz] using (hnone b hb).symm
          · by_cases hbz : b = z
            · simpa [g, haz, hbz] using hnone a ha
            · simpa [g, haz, hbz] using hf a ha b hb hab
        · intro w _ hwz
          simp [g, hwz]
    obtain ⟨g, hg, hgz, hgstay⟩ := hsplitColour
    refine ⟨g, hg, ?_⟩
    intro a ha b hb
    by_cases hab : a = b
    · subst b
      simp
    by_cases haz : a = z
    · subst a
      have hbz : b ≠ z := fun h => hab h.symm
      rw [hgz, hgstay b hb hbz]
      simp [hab, hzX, hzY, (hnoi b hb).symm]
    by_cases hbz : b = z
    · subst b
      rw [hgstay a ha haz, hgz]
      simp [haz, hzX, hzY, hnoi a ha]
    have hnQ : ¬ (a ∈ Q ∧ b ∈ Q) := by
      intro h
      exact hab ((hQonly a h.1 haz).trans (hQonly b h.2 hbz).symm)
    have heq : f a = f b ↔ f₀ a = f₀ b :=
      ⟨fun h => e.injective h, fun h => congrArg e h⟩
    rw [hgstay a ha haz, hgstay b hb hbz, heq, hclass a ha b hb hab]
    simp [hab, hnQ]

end PaperFour.IntersectingRootedExactTagOwnership

#print axioms PaperFour.IntersectingRootedExactTagOwnership.intersecting_rooted_exact_tag_ownership
