import PaperFour.IntervalSide
import PaperFour.ReachBlock
import PaperFour.Palette

namespace PaperFour.StableSeparatorGatePaint
open C21 C21.Graph Finset
open scoped Classical
private theorem stableGate_swapOn (G : Graph) (S : Finset (Fin G.n))
    (c : Fin G.n → Fin 6) (i j : Fin 6) (P : Fin G.n → Prop)
    (hc : ∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → c x ≠ c y)
    (hcross : ∀ x ∈ S, ∀ y ∈ S, P x → ¬ P y →
      G.graph.Adj x y → c y ≠ i ∧ c y ≠ j) :
    ∃ d : Fin G.n → Fin 6,
      (∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x, P x → d x = (Equiv.swap i j) (c x)) ∧
      (∀ x, ¬ P x → d x = c x) := by
  classical
  let d (x : Fin G.n) := if P x then (Equiv.swap i j) (c x) else c x
  have hin (x) (hx : P x) : d x = (Equiv.swap i j) (c x) := if_pos hx
  have hout (x) (hx : ¬ P x) : d x = c x := if_neg hx
  have hmix (x) (hx : x ∈ S) (y) (hy : y ∈ S)
      (hp : P x) (hn : ¬ P y) (hxy : G.graph.Adj x y) :
      (Equiv.swap i j) (c x) ≠ c y := by
    obtain ⟨hi, hj⟩ := hcross x hx y hy hp hn hxy
    have hkeep : (Equiv.swap i j) (c y) = c y :=
      Equiv.swap_apply_of_ne_of_ne hi hj
    intro he
    exact hc x hx y hy hxy ((Equiv.swap i j).injective (he.trans hkeep.symm))
  refine ⟨d, ?_, hin, hout⟩
  intro x hx y hy hxy
  by_cases hp : P x
  · by_cases hq : P y
    · rw [hin x hp, hin y hq]
      exact fun he => hc x hx y hy hxy ((Equiv.swap i j).injective he)
    · rw [hin x hp, hout y hq]
      exact hmix x hx y hy hp hq hxy
  · by_cases hq : P y
    · rw [hout x hp, hin y hq]
      exact (hmix y hy x hx hq hp hxy.symm).symm
    · rw [hout x hp, hout y hq]
      exact hc x hx y hy hxy

private theorem stableGate_normalize (a b : Fin 6) :
    ∃ e : Equiv (Fin 6) (Fin 6),
      e 1 = 1 ∧ e 2 = 2 ∧ e 3 = 3 ∧ e a ≠ 4 ∧ e b ≠ 4 := by
  by_cases h : a = 4 ∨ b = 4
  · have hfree : ∀ a b : Fin 6, a = 4 ∨ b = 4 →
        ∃ r : Fin 6, (r = 0 ∨ r = 5) ∧ a ≠ r ∧ b ≠ r := by decide
    obtain ⟨r, hr, har, hbr⟩ := hfree a b h
    have hdistinct : ∀ r j : Fin 6, (r = 0 ∨ r = 5) →
        (j = 1 ∨ j = 2 ∨ j = 3) → j ≠ 4 ∧ j ≠ r := by decide
    have hfix (j : Fin 6) (hj : j = 1 ∨ j = 2 ∨ j = 3) :
        (Equiv.swap 4 r) j = j := by
      obtain ⟨h₁, h₂⟩ := hdistinct r j hr hj
      exact Equiv.swap_apply_of_ne_of_ne h₁ h₂
    have havoid (v : Fin 6) (hv : v ≠ r) : (Equiv.swap 4 r) v ≠ 4 := by
      intro he
      apply hv
      apply (Equiv.swap 4 r).injective
      exact he.trans (Equiv.swap_apply_right (4 : Fin 6) r).symm
    exact ⟨Equiv.swap 4 r, hfix 1 (Or.inl rfl), hfix 2 (Or.inr (Or.inl rfl)),
      hfix 3 (Or.inr (Or.inr rfl)), havoid a har, havoid b hbr⟩
  · exact ⟨Equiv.refl _, rfl, rfl, rfl, fun ha => h (Or.inl ha),
      fun hb => h (Or.inr hb)⟩

theorem stable_separator_gate_paint : ∀ (G : Graph) (A T R L D E : Finset (Fin G.n)) (p q z t w : Fin G.n) (f g : Fin G.n → Fin 6), let U := T \ ({p,q,z,t} : Finset (Fin G.n)); let proper := fun (d : Fin G.n → Fin 6) => ∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → d x ≠ d y; let fixed := fun (d : Fin G.n → Fin 6) => d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = 3; let touch := fun (X Y : Finset (Fin G.n)) => ∃ x ∈ X, ∃ y ∈ Y, G.graph.Adj x y; ({p,q,z,t} : Finset (Fin G.n)) ⊆ T → R ⊆ A ∪ T → L ⊆ A ∪ T → R ∩ T = {p,q} → L ∩ T = {z,t} → G.Separated D E → D ∪ E ⊆ (A ∪ T) \ (R ∪ L) → U ⊆ D ∪ E → proper f → fixed f → fixed g → (∀ x ∈ U, f x = 0) → (∀ x ∈ R, f x = 1 ∨ f x = 4) → (∀ x ∈ L, f x = 2 ∨ f x = 3) → w ∈ L → f w = 2 → (∀ x ∈ insert z E, ∀ y ∈ insert t D, ¬ Within G.graph (fun a => a ∈ (A ∪ T) \ R ∧ a ≠ w) x y) → (∀ X : Finset (Fin G.n), (X = D ∨ X = E) → (∀ x ∈ X, ∀ y ∈ A ∪ T, y ∉ X → G.graph.Adj x y → y ∈ R ∪ L) ∧ (∀ u ∈ X ∩ U, (∀ v ∈ X ∩ U, g u = g v) ∧ (g u = 1 → ¬ touch X R) ∧ (g u = 2 → ¬ touch X (L.erase t)))) → (∀ u ∈ D ∩ U, g u ≠ 3) → ∃ d : Fin G.n → Fin 6, proper d ∧ ∀ x ∈ T, ∀ y ∈ T, (d x = d y ↔ g x = g y) := by
  classical
  intro G A T R L D E p q z t w f g U proper fixed touch
  intro _ _ _ hRT hLT hsep hloc hU hf hff hfg hfU hfR hfL hw hfw hgate hblocks hD3
  let S := A ∪ T
  obtain ⟨hfp, hfq, hfz, hft⟩ := hff
  obtain ⟨hgp, hgq, hgz, hgt⟩ := hfg
  have hpR : p ∈ R :=
    (Finset.mem_inter.mp (show p ∈ R ∩ T by rw [hRT] <;> simp)).1
  have hqR : q ∈ R :=
    (Finset.mem_inter.mp (show q ∈ R ∩ T by rw [hRT] <;> simp)).1
  have hzL : z ∈ L :=
    (Finset.mem_inter.mp (show z ∈ L ∩ T by rw [hLT] <;> simp)).1
  have htL : t ∈ L :=
    (Finset.mem_inter.mp (show t ∈ L ∩ T by rw [hLT] <;> simp)).1
  have hdis (x : Fin G.n) (hxD : x ∈ D) (hxE : x ∈ E) : False :=
    Finset.disjoint_left.mp hsep.1 hxD hxE
  have hwhere (X : Finset (Fin G.n)) (hX : X = D ∨ X = E)
      (x : Fin G.n) (hx : x ∈ X) : x ∈ S ∧ x ∉ R ∧ x ∉ L := by
    have hx' : x ∈ D ∪ E := by
      rcases hX with hD | hE
      · rw [hD] at hx
        exact Finset.mem_union.mpr (Or.inl hx)
      · rw [hE] at hx
        exact Finset.mem_union.mpr (Or.inr hx)
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp (hloc hx')
    exact ⟨hs, fun hr => hn (Finset.mem_union.mpr (Or.inl hr)),
      fun hl => hn (Finset.mem_union.mpr (Or.inr hl))⟩
  obtain ⟨a, ha, ha3⟩ : ∃ a : Fin 6, (∀ u ∈ D ∩ U, g u = a) ∧ a ≠ 3 := by
    by_cases h : (D ∩ U).Nonempty
    · obtain ⟨u, hu⟩ := h
      exact ⟨g u, fun v hv => (((hblocks D (Or.inl rfl)).2 u hu).1 v hv).symm,
        hD3 u hu⟩
    · exact ⟨0, fun u hu => (h ⟨u, hu⟩).elim, by decide⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 6, ∀ u ∈ E ∩ U, g u = b := by
    by_cases h : (E ∩ U).Nonempty
    · obtain ⟨u, hu⟩ := h
      exact ⟨g u, fun v hv => (((hblocks E (Or.inr rfl)).2 u hu).1 v hv).symm⟩
    · exact ⟨0, fun u hu => (h ⟨u, hu⟩).elim⟩
  obtain ⟨e, he1, he2, he3, hea4, heb4⟩ := stableGate_normalize a b
  have paint (X : Finset (Fin G.n)) (hX : X = D ∨ X = E) (v : Fin 6)
      (hv : ∀ u ∈ X ∩ U, g u = v) (hv3 : e v ≠ 3) (hv4 : e v ≠ 4)
      (c : Fin G.n → Fin 6) (hc : proper c)
      (hcR : ∀ x ∈ R, c x = f x) (hcL : ∀ x ∈ L, c x = f x)
      (hc0 : ∀ x ∈ X ∩ U, c x = 0) :
      ∃ d : Fin G.n → Fin 6, proper d ∧ (∀ x ∉ X, d x = c x) ∧
        ∀ x ∈ X ∩ U, d x = e v := by
    by_cases h : (X ∩ U).Nonempty
    · obtain ⟨u, hu⟩ := h
      have hmissR (hi : e v = 1) : ¬ touch X R :=
        ((hblocks X hX).2 u hu).2.1
          (e.injective ((congrArg e (hv u hu)).trans (hi.trans he1.symm)))
      have hmissL (hi : e v = 2) : ¬ touch X (L.erase t) :=
        ((hblocks X hX).2 u hu).2.2
          (e.injective ((congrArg e (hv u hu)).trans (hi.trans he2.symm)))
      have hcross : ∀ x ∈ S, ∀ y ∈ S, x ∈ X → y ∉ X →
          G.graph.Adj x y → c y ≠ 0 ∧ c y ≠ e v := by
        intro x hx y hy hxX hyX hxy
        rcases Finset.mem_union.mp ((hblocks X hX).1 x hxX y hy hyX hxy) with hyR | hyL
        · rcases hfR y hyR with h1 | h4
          · rw [(hcR y hyR).trans h1]
            exact ⟨by decide, fun he => hmissR he.symm ⟨x, hxX, y, hyR, hxy⟩⟩
          · rw [(hcR y hyR).trans h4]
            exact ⟨by decide, hv4.symm⟩
        · rcases hfL y hyL with h2 | h3
          · have hyt : y ≠ t := by
              intro he
              exact (by decide : (2 : Fin 6) ≠ 3)
                (h2.symm.trans ((congrArg f he).trans hft))
            rw [(hcL y hyL).trans h2]
            exact ⟨by decide, fun he => hmissL he.symm
              ⟨x, hxX, y, Finset.mem_erase.mpr ⟨hyt, hyL⟩, hxy⟩⟩
          · rw [(hcL y hyL).trans h3]
            exact ⟨by decide, hv3.symm⟩
      obtain ⟨d, hd, hin, hout⟩ :=
        stableGate_swapOn G S c 0 (e v) (fun x => x ∈ X) hc hcross
      refine ⟨d, hd, hout, ?_⟩
      intro x hx
      simpa only [hc0 x hx, Equiv.swap_apply_left] using hin x (Finset.mem_inter.mp hx).1
    · exact ⟨c, hc, fun _ _ => rfl, fun x hx => (h ⟨x, hx⟩).elim⟩
  have hea3 : e a ≠ 3 := fun h => ha3 (e.injective (h.trans he3.symm))
  obtain ⟨c, hc, hcOff, hcD⟩ :=
    paint D (Or.inl rfl) a ha hea3 hea4 f hf
      (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx => hfU x (Finset.mem_inter.mp hx).2)
  have hcR (x) (hx : x ∈ R) : c x = f x :=
    hcOff x (fun hd => (hwhere D (Or.inl rfl) x hd).2.1 hx)
  have hcL (x) (hx : x ∈ L) : c x = f x :=
    hcOff x (fun hd => (hwhere D (Or.inl rfl) x hd).2.2 hx)
  have hcE (x) (hx : x ∈ E ∩ U) : c x = 0 :=
    (hcOff x (fun hd => hdis x hd (Finset.mem_inter.mp hx).1)).trans
      (hfU x (Finset.mem_inter.mp hx).2)
  have hcp := (hcR p hpR).trans hfp
  have hcq := (hcR q hqR).trans hfq
  have hcz := (hcL z hzL).trans hfz
  have hct := (hcL t htL).trans hft
  obtain ⟨d, hd, hdf, hdD, hdE⟩ :
      ∃ d : Fin G.n → Fin 6, proper d ∧ fixed d ∧
        (∀ x ∈ D ∩ U, d x = e a) ∧ (∀ x ∈ E ∩ U, d x = e b) := by
    by_cases hb3 : e b = 3
    · let Q (x : Fin G.n) := x ∈ S \ R ∧ x ≠ w
      let P (x : Fin G.n) := Q x ∧ (c x = 0 ∨ c x = 3)
      let B (x : Fin G.n) := ∃ a ∈ E, Within G.graph P a x
      have hBP (x) (hx : B x) : P x := by
        obtain ⟨a, ha, hax⟩ := hx
        cases hax <;> assumption
      have havoid (x) (hx : x ∈ insert t D) : ¬ B x := by
        rintro ⟨a, ha, hax⟩
        exact hgate a (Finset.mem_insert_of_mem ha) x hx
          (Within.mono (fun v (hv : P v) => hv.1) hax)
      have hcross : ∀ x ∈ S, ∀ y ∈ S, B x → ¬ B y →
          G.graph.Adj x y → c y ≠ 0 ∧ c y ≠ 3 := by
        intro x hx y hy hBx hBy hxy
        have hno (hcol : c y = 0 ∨ c y = 3) : False := by
          have hyR : y ∉ R := by
            intro hr
            have hdiff : ∀ j : Fin 6, (j = 1 ∨ j = 4) → ¬ (j = 0 ∨ j = 3) := by
              decide
            exact hdiff (f y) (hfR y hr) (by simpa only [hcR y hr] using hcol)
          have hyw : y ≠ w := by
            intro he
            have hy2 := (congrArg c he).trans ((hcL w hw).trans hfw)
            exact (by decide : ¬ ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 3))
              (by simpa only [hy2] using hcol)
          have hyP : P y := ⟨⟨Finset.mem_sdiff.mpr ⟨hy, hyR⟩, hyw⟩, hcol⟩
          obtain ⟨a, ha, hax⟩ := hBx
          exact hBy ⟨a, ha, Within.step hax hxy hyP⟩
        exact ⟨fun he => hno (Or.inl he), fun he => hno (Or.inr he)⟩
      obtain ⟨d, hd, hin, hout⟩ := stableGate_swapOn G S c 0 3 B hc hcross
      have hoffR (x) (hx : x ∈ R) : ¬ B x :=
        fun h => (Finset.mem_sdiff.mp (hBP x h).1.1).2 hx
      have hoffz : ¬ B z := by
        intro h
        have hcol := (hBP z h).2
        exact (by decide : ¬ ((2 : Fin 6) = 0 ∨ (2 : Fin 6) = 3))
          (by simpa only [hcz] using hcol)
      refine ⟨d, hd, ⟨(hout p (hoffR p hpR)).trans hcp,
        (hout q (hoffR q hqR)).trans hcq, (hout z hoffz).trans hcz,
        (hout t (havoid t (by simp))).trans hct⟩, ?_, ?_⟩
      · intro x hx
        exact (hout x (havoid x (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1))).trans
          (hcD x hx)
      · intro x hx
        have hxE := (Finset.mem_inter.mp hx).1
        obtain ⟨hS, hR, hL⟩ := hwhere E (Or.inr rfl) x hxE
        have hxP : P x :=
          ⟨⟨Finset.mem_sdiff.mpr ⟨hS, hR⟩, fun he => hL (he.symm ▸ hw)⟩,
            Or.inl (hcE x hx)⟩
        simpa only [hcE x hx, Equiv.swap_apply_left, hb3] using
          hin x (show B x from ⟨x, hxE, Within.refl hxP⟩)
    · obtain ⟨d, hd, hout, hdE⟩ := paint E (Or.inr rfl) b hb hb3 heb4 c hc hcR hcL hcE
      have houtR (x) (hx : x ∈ R) : d x = c x :=
        hout x (fun he => (hwhere E (Or.inr rfl) x he).2.1 hx)
      have houtL (x) (hx : x ∈ L) : d x = c x :=
        hout x (fun he => (hwhere E (Or.inr rfl) x he).2.2 hx)
      exact ⟨d, hd, ⟨(houtR p hpR).trans hcp, (houtR q hqR).trans hcq,
        (houtL z hzL).trans hcz, (houtL t htL).trans hct⟩,
        fun x hx => (hout x (fun he => hdis x (Finset.mem_inter.mp hx).1 he)).trans
          (hcD x hx), hdE⟩
  obtain ⟨hdp, hdq, hdz, hdt⟩ := hdf
  have hagree (x) (hx : x ∈ T) : d x = e (g x) := by
    by_cases hxU : x ∈ U
    · rcases Finset.mem_union.mp (hU hxU) with hxD | hxE
      · have hi := Finset.mem_inter.mpr ⟨hxD, hxU⟩
        exact (hdD x hi).trans (congrArg e (ha x hi)).symm
      · have hi := Finset.mem_inter.mpr ⟨hxE, hxU⟩
        exact (hdE x hi).trans (congrArg e (hb x hi)).symm
    · have hx4 : x ∈ ({p,q,z,t} : Finset (Fin G.n)) := by
        by_contra hn
        exact hxU (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
      rcases hx4 with he | he | he | he
      · rw [he, hdp, hgp, he1]
      · rw [he, hdq, hgq, he1]
      · rw [he, hdz, hgz, he2]
      · rw [he, hdt, hgt, he3]
  refine ⟨d, hd, ?_⟩
  intro x hx y hy
  rw [hagree x hx, hagree y hy]
  constructor
  · intro h
    exact e.injective h
  · intro h
    exact congrArg (fun i : Fin 6 => e i) h

end PaperFour.StableSeparatorGatePaint

#print axioms PaperFour.StableSeparatorGatePaint.stable_separator_gate_paint
