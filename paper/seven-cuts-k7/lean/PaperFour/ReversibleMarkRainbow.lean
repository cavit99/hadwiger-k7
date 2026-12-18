import PaperFour.Palette
import PaperFour.PaletteAssign
import PaperFour.PaletteFinish

namespace PaperFour.ReversibleMarkRainbow
open C21 C21.Graph Finset
open scoped Classical
private theorem rainbow_swap_preserves (P : Fin 6 → Prop) {a b : Fin 6}
    (ha : P a) (hb : P b) (x : Fin 6) (hx : P x) :
    P (Equiv.swap a b x) := by
  by_cases hxa : x = a
  · simpa [hxa] using hb
  by_cases hxb : x = b
  · simpa [hxb] using ha
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  exact hx

private theorem rainbow_extend {X : Type*} (P : Fin 6 → Prop)
    (c t : X → Fin 6) (S : Finset X) (hS : S.card ≤ 2)
    (hc : ∀ x ∈ S, P (c x)) (ht : ∀ x ∈ S, P (t x))
    (hic : Set.InjOn c (↑S : Set X)) (hit : Set.InjOn t (↑S : Set X)) :
    ∃ e : Fin 6 ≃ Fin 6, (∀ a, P a → P (e a)) ∧ ∀ x ∈ S, e (c x) = t x := by
  classical
  have hs : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hs with hs | hs | hs
  · have he := Finset.card_eq_zero.mp hs
    refine ⟨Equiv.refl _, fun _ h => h, ?_⟩
    intro x hx
    simp [he] at hx
  · obtain ⟨a, he⟩ := Finset.card_eq_one.mp hs
    have ha : a ∈ S := by simp [he]
    refine ⟨Equiv.swap (c a) (t a), rainbow_swap_preserves P (hc a ha) (ht a ha), ?_⟩
    intro x hx
    have hxa : x = a := by simpa [he] using hx
    simp [hxa]
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hs
    have ha : a ∈ S := by simp [he]
    have hb : b ∈ S := by simp [he]
    let s := Equiv.swap (c a) (t a)
    let r := Equiv.swap (s (c b)) (t b)
    have hsa : s (c a) = t a := by simp [s]
    have hsb : s (c b) ≠ t a := by
      intro h
      exact hab (hic ha hb (s.injective (hsa.trans h.symm)))
    have htab : t a ≠ t b := fun h => hab (hit ha hb h)
    have hsp := rainbow_swap_preserves P (hc a ha) (ht a ha)
    have hrp := rainbow_swap_preserves P (hsp (c b) (hc b hb)) (ht b hb)
    refine ⟨s.trans r, fun x hx => hrp _ (hsp x hx), ?_⟩
    intro x hx
    have hxab : x = a ∨ x = b := by simpa [he] using hx
    change r (s (c x)) = t x
    rcases hxab with hxa | hxb
    · rw [hxa, hsa]
      exact Equiv.swap_apply_of_ne_of_ne hsb.symm htab
    · simp [hxb, r]

private theorem rainbow_recolour (G : Graph) (D : Finset (Fin G.n))
    (c : Fin G.n → Fin 6) (P : Fin 6 → Prop) (e : Fin G.n → (Fin 6 ≃ Fin 6))
    (hc : ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → c u ≠ c v)
    (he : ∀ x a, P a → P (e x a))
    (hcompat : ∀ x y, Within G.graph (fun z => z ∈ D ∧ P (c z)) x y → e x = e y) :
    ∃ d : Fin G.n → Fin 6,
      (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → d u ≠ d v) ∧
      (∀ z, P (c z) → d z = e z (c z)) ∧
      (∀ z, ¬ P (c z) → d z = c z) ∧
      (∀ z, P (d z) ↔ P (c z)) := by
  classical
  let d : Fin G.n → Fin 6 := fun z => if P (c z) then e z (c z) else c z
  have hyes : ∀ z, P (c z) → d z = e z (c z) := fun z hz => if_pos hz
  have hno : ∀ z, ¬ P (c z) → d z = c z := fun z hz => if_neg hz
  have hpal : ∀ z, P (d z) ↔ P (c z) := by
    intro z
    by_cases hz : P (c z)
    · exact ⟨fun _ => hz, fun h => (hyes z hz).symm ▸ he z _ h⟩
    · rw [hno z hz]
  refine ⟨d, ?_, hyes, hno, hpal⟩
  intro x hx y hy hadj heq
  by_cases px : P (c x)
  · have py : P (c y) := (hpal y).mp (heq ▸ (hpal x).mpr px)
    have hxy : Within G.graph (fun z => z ∈ D ∧ P (c z)) x y :=
      .step (.refl ⟨hx, px⟩) hadj ⟨hy, py⟩
    rw [hyes x px, hyes y py, hcompat x y hxy] at heq
    exact hc x hx y hy hadj ((e y).injective heq)
  · have py : ¬ P (c y) := fun h => px ((hpal x).mp (heq.symm ▸ (hpal y).mpr h))
    exact hc x hx y hy hadj ((hno x px).symm.trans (heq.trans (hno y py)))

theorem reversible_mark_rainbow : ∀ (G : Graph) (A T U V R L : Finset (Fin G.n)) (y : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; T = U ∪ V ∪ {y} → U.card = 3 → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → f u ≠ f v) → (∀ z ∈ D, (f z = 0 ↔ g z = 0) ∧ (f z = 5 ↔ g z = 5)) → R ∪ L ⊆ D → (∀ z ∈ R ∪ L, g z ≠ 0 ∧ g z ≠ 5) → (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun z => z ∈ D ∧ z ∉ R ∪ L) u v) → (∀ u ∈ U, (U.filter (fun v => Within G.graph (fun z => z ∈ D ∧ (f z = 0 ∨ f z = 4 ∨ f z = 5)) u v)).card ≤ 2) → ∃ h : Fin G.n → Fin 6, (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → h u ≠ h v) ∧ (∀ z ∈ D, f z ≠ 0 → f z ≠ 4 → f z ≠ 5 → h z = f z) ∧ Set.InjOn h (↑(T \ V) : Set (Fin G.n)) := by
  classical
  intro G A T U V R L y f g
  dsimp only
  intro hT hU hfU _hfV hfy hf hagree _hRL hmarks hsep hcap
  let D := A ∪ T
  let P : Fin 6 → Prop := fun a => a = 0 ∨ a = 5
  let Q : Fin 6 → Prop := fun a => a = 0 ∨ a = 4 ∨ a = 5
  let Small := Within G.graph (fun z => z ∈ D ∧ P (f z))
  let Big := Within G.graph (fun z => z ∈ D ∧ Q (f z))
  let C : Fin G.n → Finset (Fin G.n) := fun x => U.filter (Big x)
  have hUD : ∀ u ∈ U, u ∈ D := by
    intro u hu
    simp [D, hT, hu]
  have hPQ : ∀ a, P a → Q a := by
    intro a ha
    exact ha.elim Or.inl (fun h => Or.inr (Or.inr h))
  have hsmall : ∀ u ∈ U, ∀ v ∈ U, Small u v → u = v := by
    intro u hu v hv huv
    by_contra hne
    apply hsep u hu v hv hne
    refine Within.mono (fun z hz => ⟨hz.1, ?_⟩) huv
    intro hm
    rcases hz.2 with h0 | h5
    · exact (hmarks z hm).1 ((hagree z hz.1).1.mp h0)
    · exact (hmarks z hm).2 ((hagree z hz.1).2.mp h5)
  let mark : Fin G.n → Prop := fun x => ∃ u ∈ U, Small x u ∧ ∃ v ∈ U, v < u ∧ Big u v
  have hmarkEq : ∀ x z, Small x z → (mark x ↔ mark z) := by
    intro x z hxz
    constructor
    · rintro ⟨u, hu, hxu, v, hv, hvu, huv⟩
      exact ⟨u, hu, Within.trans (Within.reverse hxz) hxu, v, hv, hvu, huv⟩
    · rintro ⟨u, hu, hzu, v, hv, hvu, huv⟩
      exact ⟨u, hu, Within.trans hxz hzu, v, hv, hvu, huv⟩
  have hmarkU : ∀ u ∈ U, mark u ↔ ∃ v ∈ U, v < u ∧ Big u v := by
    intro u hu
    constructor
    · rintro ⟨w, hw, huw, v, hv, hvw, hwv⟩
      have heq := hsmall u hu w hw huw
      rw [← heq] at hvw hwv
      exact ⟨v, hv, hvw, hwv⟩
    · rintro ⟨v, hv, hvu, huv⟩
      exact ⟨u, hu, Within.refl ⟨hUD u hu, Or.inl (hfU u hu)⟩, v, hv, hvu, huv⟩
  let e₁ : Fin G.n → (Fin 6 ≃ Fin 6) := fun x =>
    if mark x then Equiv.swap 0 5 else Equiv.refl _
  have he₁ : ∀ x a, P a → P (e₁ x a) := by
    intro x a ha
    by_cases hx : mark x
    · simp only [e₁, if_pos hx]
      exact rainbow_swap_preserves P (Or.inl rfl) (Or.inr rfl) a ha
    · simpa [e₁, hx] using ha
  have he₁eq : ∀ x z, Small x z → e₁ x = e₁ z := by
    intro x z hxz
    by_cases hx : mark x
    · have hz := (hmarkEq x z hxz).mp hx
      simp [e₁, hx, hz]
    · have hz : ¬ mark z := fun h => hx ((hmarkEq x z hxz).mpr h)
      simp [e₁, hx, hz]
  obtain ⟨c, hc, hcP, hcN, hcPal⟩ := rainbow_recolour G D f P e₁ hf he₁ he₁eq
  have hcQ : ∀ z, Q (c z) ↔ Q (f z) := by
    intro z
    by_cases hz : P (f z)
    · exact ⟨fun _ => hPQ _ hz, fun _ => hPQ _ ((hcPal z).mpr hz)⟩
    · rw [hcN z hz]
  have hcU : ∀ u ∈ U, c u = if mark u then 5 else 0 := by
    intro u hu
    rw [hcP u (Or.inl (hfU u hu)), hfU u hu]
    by_cases hm : mark u <;> simp [e₁, hm]
  have hCmem : ∀ x a, a ∈ C x ↔ a ∈ U ∧ Big x a := by
    intro x a
    exact Finset.mem_filter
  have hlocal : ∀ u ∈ U, ∀ v ∈ U, Big u v → u < v → c u ≠ c v := by
    intro u hu v hv huv hlt
    have hmv := (hmarkU v hv).mpr ⟨u, hu, hlt, Within.reverse huv⟩
    have hmu : ¬ mark u := by
      intro hm
      obtain ⟨w, hw, hwu, huw⟩ := (hmarkU u hu).mp hm
      have hsub : ({u, v, w} : Finset (Fin G.n)) ⊆ C u := by
        intro x hx
        have hxs : x = u ∨ x = v ∨ x = w := by simpa using hx
        rcases hxs with hxu | hxv | hxw
        · rw [hxu]
          exact (hCmem u u).mpr ⟨hu, Within.refl ⟨hUD u hu, Or.inl (hfU u hu)⟩⟩
        · rw [hxv]
          exact (hCmem u v).mpr ⟨hv, huv⟩
        · rw [hxw]
          exact (hCmem u w).mpr ⟨hw, huw⟩
      have hn : u ∉ ({v, w} : Finset (Fin G.n)) := by
        simp [ne_of_lt hlt, ne_of_gt hwu]
      have hn' : v ∉ ({w} : Finset (Fin G.n)) := by
        simp [ne_of_gt (lt_trans hwu hlt)]
      have hthree : ({u, v, w} : Finset (Fin G.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hn',
          Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      have hcu : (C u).card ≤ 2 := hcap u hu
      omega
    rw [hcU u hu, hcU v hv, if_neg hmu, if_pos hmv]
    decide
  have hcInj : ∀ x, Set.InjOn c (↑(C x) : Set (Fin G.n)) := by
    intro x u hu v hv heq
    obtain ⟨huU, hxu⟩ := (hCmem x u).mp hu
    obtain ⟨hvU, hxv⟩ := (hCmem x v).mp hv
    have huv : Big u v := Within.trans (Within.reverse hxu) hxv
    rcases lt_trichotomy u v with hlt | he | hgt
    · exact (hlocal u huU v hvU huv hlt heq).elim
    · exact he
    · exact (hlocal v hvU u huU (Within.reverse huv) hgt heq.symm).elim
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hUne
  have hEr : (U.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, hU]
  obtain ⟨b, d, hbd, hEr'⟩ := Finset.card_eq_two.mp hEr
  have hb : b ∈ U.erase a := by simp [hEr']
  have hd : d ∈ U.erase a := by simp [hEr']
  have hclass : ∀ x ∈ U, x = a ∨ x = b ∨ x = d := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · have hxe : x ∈ U.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      exact Or.inr (by simpa [hEr'] using hxe)
  let t : Fin G.n → Fin 6 := fun x => if x = a then 0 else if x = b then 4 else 5
  have hta : t a = 0 := by simp [t]
  have htb : t b = 4 := by simp [t, (Finset.mem_erase.mp hb).1]
  have htd : t d = 5 := by simp [t, (Finset.mem_erase.mp hd).1, hbd.symm]
  have htQ : ∀ x ∈ U, Q (t x) := by
    intro x hx
    rcases hclass x hx with hxa | hxb | hxd
    · rw [hxa]
      exact Or.inl hta
    · rw [hxb]
      exact Or.inr (Or.inl htb)
    · rw [hxd]
      exact Or.inr (Or.inr htd)
  have htInj : Set.InjOn t (↑U : Set (Fin G.n)) := by
    intro x hx z hz heq
    rcases hclass x hx with hx' | hx' | hx' <;>
      rcases hclass z hz with hz' | hz' | hz' <;>
      rw [hx', hz'] at heq ⊢
    all_goals
      first
      | rfl
      | exfalso
        simp only [hta, htb, htd] at heq
        revert heq
        decide
  have hchoose : ∀ S : Finset (Fin G.n), ∃ e : Fin 6 ≃ Fin 6,
      (∀ k, Q k → Q (e k)) ∧ ((∃ x, S = C x) → ∀ u ∈ S, e (c u) = t u) := by
    intro S
    by_cases hs : ∃ x, S = C x
    · obtain ⟨x, hS⟩ := hs
      subst S
      by_cases hne : (C x).Nonempty
      · obtain ⟨a, hax⟩ := hne
        have hCa : ∀ u, u ∈ C a ↔ u ∈ C x := by
          intro u
          simp only [hCmem]
          have hxa := ((hCmem x a).mp hax).2
          exact and_congr_right (fun _ =>
            ⟨fun h => Within.trans hxa h, fun h => Within.trans (Within.reverse hxa) h⟩)
        have heq : C a = C x := Finset.ext hCa
        have hcx : (C x).card ≤ 2 := by
          rw [← heq]
          exact hcap a ((hCmem x a).mp hax).1
        obtain ⟨e, hep, het⟩ := rainbow_extend Q c t (C x) hcx
          (fun u hu => (hcQ u).mpr (Or.inl (hfU u ((hCmem x u).mp hu).1)))
          (fun u hu => htQ u ((hCmem x u).mp hu).1)
          (hcInj x)
          (fun _ hu _ hv he => htInj ((hCmem x _).mp hu).1 ((hCmem x _).mp hv).1 he)
        exact ⟨e, hep, fun _ => het⟩
      · exact ⟨Equiv.refl _, fun _ hk => hk, fun _ u hu => (hne ⟨u, hu⟩).elim⟩
    · exact ⟨Equiv.refl _, fun _ hk => hk, fun h => (hs h).elim⟩
  let e₂ : Fin G.n → (Fin 6 ≃ Fin 6) := fun x => Classical.choose (hchoose (C x))
  have he₂p : ∀ x k, Q k → Q (e₂ x k) :=
    fun x => (Classical.choose_spec (hchoose (C x))).1
  have he₂eq : ∀ x z, Within G.graph (fun v => v ∈ D ∧ Q (c v)) x z → e₂ x = e₂ z := by
    intro x z hxz
    have hbig : Big x z := Within.mono (fun v hv => ⟨hv.1, (hcQ v).mp hv.2⟩) hxz
    have heq : C x = C z := by
      ext u
      simp only [hCmem]
      exact and_congr_right (fun _ =>
        ⟨fun h => Within.trans (Within.reverse hbig) h, fun h => Within.trans hbig h⟩)
    exact congrArg (fun S => Classical.choose (hchoose S)) heq
  obtain ⟨h, hh, hhQ, hhN, _⟩ := rainbow_recolour G D c Q e₂ hc he₂p he₂eq
  have hhU : ∀ u ∈ U, h u = t u := by
    intro u hu
    have hqu : Q (f u) := Or.inl (hfU u hu)
    have hmem : u ∈ C u := (hCmem u u).mpr ⟨hu, Within.refl ⟨hUD u hu, hqu⟩⟩
    exact (hhQ u ((hcQ u).mpr hqu)).trans
      ((Classical.choose_spec (hchoose (C u))).2 ⟨u, rfl⟩ u hmem)
  have hfixed : ∀ z ∈ D, f z ≠ 0 → f z ≠ 4 → f z ≠ 5 → h z = f z := by
    intro z _ hz0 hz4 hz5
    have hz : ¬ Q (f z) := fun hq => hq.elim hz0 (fun hq' => hq'.elim hz4 hz5)
    exact (hhN z (fun hq => hz ((hcQ z).mp hq))).trans (hcN z (fun hp => hz (hPQ _ hp)))
  have hy : h y = 2 := by
    rw [hfixed y (by simp [D, hT]) (by rw [hfy]; decide)
      (by rw [hfy]; decide) (by rw [hfy]; decide), hfy]
  have hnot2 : ¬ Q (2 : Fin 6) := by
    change ¬ ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 4 ∨ (2 : Fin 6) = 5)
    decide
  have hTU : ∀ x ∈ T \ V, x ∈ U ∨ x = y := by
    intro x hx
    obtain ⟨hxT, hxV⟩ := Finset.mem_sdiff.mp hx
    have hxu : x = y ∨ x ∈ U := by
      simpa [hT, hxV, or_assoc] using hxT
    exact hxu.elim Or.inr Or.inl
  refine ⟨h, hh, hfixed, ?_⟩
  intro x hx z hz heq
  rcases hTU x hx with hxU | hxy <;> rcases hTU z hz with hzU | hzy
  · exact htInj hxU hzU ((hhU x hxU).symm.trans (heq.trans (hhU z hzU)))
  · rw [hhU x hxU, hzy, hy] at heq
    exact (hnot2 (heq ▸ htQ x hxU)).elim
  · rw [hxy, hy, hhU z hzU] at heq
    exact (hnot2 (heq.symm ▸ htQ z hzU)).elim
  · exact hxy.trans hzy.symm

end PaperFour.ReversibleMarkRainbow

#print axioms PaperFour.ReversibleMarkRainbow.reversible_mark_rainbow
