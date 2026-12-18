import PaperFour.IntervalSwap
import PaperFour.IntervalPerm

namespace PaperFour.IntervalProtectedPaletteAssembly
open C21 C21.Graph Finset
open scoped Classical
theorem interval_protected_palette_assembly : ∀ (G : Graph) (D Q Q₀ F : Finset (Fin G.n)) (S C : Fin 3 → Finset (Fin G.n)) (f : Fin G.n → Fin 6) (a b c : Fin 6) (ξ : Fin 3 → Fin 6), let J : Finset (Fin 6) := {a,b,c}; let R := D \ (Q ∪ F ∪ (univ : Finset (Fin 3)).biUnion S); let K := fun x => R.filter (fun y => Within G.graph (fun w => w ∈ R) x y); [a,b,c].Nodup → Q ∪ Q₀ ∪ F ⊆ D → (∀ x ∈ Q ∪ F, f x ∉ J) → (∀ x ∈ Q₀, f x ≠ b ∧ f x ≠ c) → (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) → (∀ i, S i ⊆ C i ∧ C i ⊆ D \ Q₀ ∧ (∀ x ∈ S i, x ∉ Q ∪ F ∧ (f x ∈ J → f x = c)) ∧ ∀ x ∈ C i, ∀ y ∈ D \ Q₀, G.graph.Adj x y → y ∈ C i) → (∀ i j, i ≠ j → Disjoint (C i) (C j)) → Function.Injective ξ → (∀ i, ξ i ∈ J) → (∀ x ∈ R, ((univ : Finset (Fin 3)).filter (fun i => ∃ y ∈ S i, ∃ z ∈ K x, G.graph.Adj y z)).card ≤ 2) → ∃ d : Fin G.n → Fin 6, (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) ∧ (∀ x ∈ D, ∀ h : Fin 6, h ∉ J → (d x = h ↔ f x = h)) ∧ ∀ i, ∀ x ∈ S i, f x = c → d x = ξ i := by
  classical
  intro G D Q Q₀ F S C f a b c ξ J R K hnod _hsub hfixed hQ₀ hf hS hdis hξinj hξ hbound
  have hab : a ≠ b := by
    intro h
    exact (List.nodup_cons.mp hnod).1 (by simp [h])
  have hac : a ≠ c := by
    intro h
    exact (List.nodup_cons.mp hnod).1 (by simp [h])
  have hbc : b ≠ c := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnod).2).1 (by simp [h])
  have haJ : a ∈ J := by simp [J]
  have hbJ : b ∈ J := by simp [J]
  have hcJ : c ∈ J := by simp [J]
  have hneq : ∀ {h t : Fin 6}, h ∉ J → t ∈ J → h ≠ t := by
    intro h t hh ht he
    exact hh (by simpa only [he] using ht)
  let I (A : Finset (Fin G.n)) : Finset (Fin 3) :=
    univ.filter (fun i => ∃ y ∈ S i, ∃ z ∈ A, G.graph.Adj y z)
  let Proper (p : Fin G.n → Fin 6) : Prop :=
    ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → p x ≠ p y
  let Keep (p : Fin G.n → Fin 6) : Prop :=
    ∀ x h, h ∉ J → (p x = h ↔ f x = h)
  let Fits (A : Finset (Fin G.n)) (p : Fin G.n → Fin 6) : Prop :=
    ∀ i ∈ I A, ∀ x ∈ S i, f x = c → p x = ξ i
  have hchoose : ∀ A, (I A).card ≤ 2 →
      ∃ p, Proper p ∧ Keep p ∧ Fits A p := by
    intro A hA
    by_cases hI : (I A).Nonempty
    · obtain ⟨i, hi⟩ := hI
      have hpair : ∃ j : Fin 3, i ≠ j ∧ ∀ k ∈ I A, k = i ∨ k = j := by
        by_cases hJ : ∃ j ∈ I A, i ≠ j
        · obtain ⟨j, hj, hij⟩ := hJ
          refine ⟨j, hij, ?_⟩
          intro k hk
          by_contra hn
          have hki : k ≠ i := fun h => hn (Or.inl h)
          have hkj : k ≠ j := fun h => hn (Or.inr h)
          have htri : ({k, i, j} : Finset (Fin 3)) ⊆ I A := by
            intro l hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with h | h | h
            · simpa only [h] using hk
            · simpa only [h] using hi
            · simpa only [h] using hj
          have hthree : ({k, i, j} : Finset (Fin 3)).card = 3 := by
            simp [Finset.card_insert_of_notMem, hki, hkj, hij]
          have hle := Finset.card_le_card htri
          rw [hthree] at hle
          omega
        · have hex : ∃ j : Fin 3, i ≠ j := by
            by_cases h : i = 0
            · exact ⟨1, by simpa only [h] using (by decide : (0 : Fin 3) ≠ 1)⟩
            · exact ⟨0, h⟩
          obtain ⟨j, hij⟩ := hex
          refine ⟨j, hij, ?_⟩
          intro k hk
          apply Or.inl
          by_contra hki
          exact hJ ⟨k, hk, Ne.symm hki⟩
      obtain ⟨j, hij, hall⟩ := hpair
      obtain ⟨p, hp, hpOn, hpOff, _⟩ :=
        PaperFour.IntervalSwap.interval_swap G D (C i) Q₀ f b c
          (hS i).2.1 (hS i).2.2.2 hQ₀ hf
      obtain ⟨e, heb, hec, hefix⟩ :=
        PaperFour.IntervalPerm.interval_perm a b c (ξ i) (ξ j) hab hac hbc
          (hξ i) (hξ j) (fun h => hij (hξinj h))
      refine ⟨fun x => e (p x), ?_, ?_, ?_⟩
      · intro x hx y hy hxy he
        exact hp x hx y hy hxy (e.injective he)
      · intro x h hh
        have heh : e h = h := hefix h (hneq hh haJ) (hneq hh hbJ) (hneq hh hcJ)
        have hph : p x = h ↔ f x = h := by
          by_cases hx : x ∈ C i
          · have hswap : (Equiv.swap b c) h = h :=
              Equiv.swap_apply_of_ne_of_ne (hneq hh hbJ) (hneq hh hcJ)
            rw [hpOn x hx]
            constructor
            · intro he
              exact (Equiv.swap b c).injective (he.trans hswap.symm)
            · intro he
              exact (congrArg (fun t => (Equiv.swap b c) t) he).trans hswap
          · rw [hpOff x hx]
        constructor
        · intro he
          exact hph.mp (e.injective (he.trans heh.symm))
        · intro he
          exact (congrArg (fun t => e t) (hph.mpr he)).trans heh
      · intro k hk x hx hxc
        change e (p x) = ξ k
        rcases hall k hk with hki | hkj
        · have hxi : x ∈ S i := by simpa only [hki] using hx
          rw [hpOn x ((hS i).1 hxi), hxc, Equiv.swap_apply_right, heb, hki]
        · have hxj : x ∈ S j := by simpa only [hkj] using hx
          have hxnot : x ∉ C i := by
            intro hxi
            exact Finset.disjoint_left.mp (hdis i j hij) hxi ((hS j).1 hxj)
          rw [hpOff x hxnot, hxc, hec, hkj]
    · refine ⟨f, hf, ?_, ?_⟩
      · intro x h hh
        rfl
      · intro i hi
        exact (hI ⟨i, hi⟩).elim
  let g (A : Finset (Fin G.n)) : Fin G.n → Fin 6 :=
    if h : (I A).card ≤ 2 then Classical.choose (hchoose A h) else f
  have hg : ∀ A, (I A).card ≤ 2 → Proper (g A) ∧ Keep (g A) ∧ Fits A (g A) := by
    intro A h
    simpa only [g, dif_pos h] using Classical.choose_spec (hchoose A h)
  have hlocal (x : Fin G.n) (hx : x ∈ R) :
      Proper (g (K x)) ∧ Keep (g (K x)) ∧ Fits (K x) (g (K x)) :=
    hg (K x) (hbound x hx)
  have hK {x y : Fin G.n} (hx : x ∈ R) (hy : y ∈ R)
      (hxy : G.graph.Adj x y) : K x = K y := by
    have p : Within G.graph (fun w => w ∈ R) x y := .step (.refl hx) hxy hy
    ext z
    simp only [K, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hxz⟩
      exact ⟨hz, p.reverse.trans hxz⟩
    · rintro ⟨hz, hyz⟩
      exact ⟨hz, p.trans hyz⟩
  have hself (x : Fin G.n) (hx : x ∈ R) : x ∈ K x :=
    Finset.mem_filter.mpr ⟨hx, .refl hx⟩
  have houtside {i x} (hx : x ∈ S i) : x ∉ R := by
    intro hxR
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)))
  have hunique {i j x} (hi : x ∈ S i) (hj : x ∈ S j) : i = j := by
    by_contra h
    exact Finset.disjoint_left.mp (hdis i j h) ((hS i).1 hi) ((hS j).1 hj)
  have hcover (x : Fin G.n) (hx : x ∈ D) (hxR : x ∉ R) (hxJ : f x ∈ J) :
      ∃ i, x ∈ S i := by
    have hmem : x ∈ Q ∪ F ∪ (univ : Finset (Fin 3)).biUnion S := by
      by_contra hn
      exact hxR (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
    rcases Finset.mem_union.mp hmem with hq | hs
    · exact (hfixed x hq hxJ).elim
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
      exact ⟨i, hi⟩
  let d (x : Fin G.n) : Fin 6 :=
    if x ∈ R then g (K x) x
    else if h : ∃ i, x ∈ S i ∧ f x = c then ξ (Classical.choose h) else f x
  have hdR (x : Fin G.n) (hx : x ∈ R) : d x = g (K x) x := by
    simp only [d, if_pos hx]
  have hdS : ∀ i, ∀ x ∈ S i, f x = c → d x = ξ i := by
    intro i x hx hxc
    have h : ∃ j, x ∈ S j ∧ f x = c := ⟨i, hx, hxc⟩
    have he := hunique (Classical.choose_spec h).1 hx
    simpa only [d, if_neg (houtside hx), dif_pos h] using congrArg ξ he
  have hdKeep : Keep d := by
    intro x h hh
    by_cases hx : x ∈ R
    · rw [hdR x hx]
      exact (hlocal x hx).2.1 x h hh
    · by_cases hs : ∃ i, x ∈ S i ∧ f x = c
      · have hdx : d x ∈ J := by
          simpa only [d, if_neg hx, dif_pos hs] using hξ (Classical.choose hs)
        have hfx : f x ∈ J := by
          rw [(Classical.choose_spec hs).2]
          exact hcJ
        constructor
        · intro he
          exact (hh (he ▸ hdx)).elim
        · intro he
          exact (hh (he ▸ hfx)).elim
      · simp only [d, if_neg hx, dif_neg hs]
  have hcross (x : Fin G.n) (hx : x ∈ R) (y : Fin G.n) (hy : y ∈ D)
      (hyR : y ∉ R) (hyJ : f y ∈ J) (hxy : G.graph.Adj x y) : d x ≠ d y := by
    obtain ⟨i, hi⟩ := hcover y hy hyR hyJ
    have hyc := ((hS i).2.2.1 y hi).2 hyJ
    have hiI : i ∈ I (K x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hi, x, hself x hx, hxy.symm⟩
    have hdy : d y = g (K x) y :=
      (hdS i y hi hyc).trans ((hlocal x hx).2.2 i hiI y hi hyc).symm
    rw [hdR x hx, hdy]
    exact (hlocal x hx).1 x (Finset.mem_sdiff.mp hx).1 y hy hxy
  refine ⟨d, ?_, fun x _ h hh => hdKeep x h hh, hdS⟩
  intro x hx y hy hxy he
  have hne := hf x hx y hy hxy
  by_cases hxJ : f x ∈ J
  · by_cases hyJ : f y ∈ J
    · by_cases hxR : x ∈ R
      · by_cases hyR : y ∈ R
        · rw [hdR x hxR, hdR y hyR, ← hK hxR hyR hxy] at he
          exact (hlocal x hxR).1 x hx y hy hxy he
        · exact hcross x hxR y hy hyR hyJ hxy he
      · by_cases hyR : y ∈ R
        · exact hcross y hyR x hx hxR hxJ hxy.symm he.symm
        · obtain ⟨i, hi⟩ := hcover x hx hxR hxJ
          obtain ⟨j, hj⟩ := hcover y hy hyR hyJ
          exact hne (((hS i).2.2.1 x hi).2 hxJ |>.trans
            (((hS j).2.2.1 y hj).2 hyJ).symm)
    · have hdy := (hdKeep y (f y) hyJ).mpr rfl
      exact hne ((hdKeep x (f y) hyJ).mp (he.trans hdy))
  · have hdx := (hdKeep x (f x) hxJ).mpr rfl
    exact hne ((hdKeep y (f x) hxJ).mp (he.symm.trans hdx)).symm

end PaperFour.IntervalProtectedPaletteAssembly

#print axioms PaperFour.IntervalProtectedPaletteAssembly.interval_protected_palette_assembly
