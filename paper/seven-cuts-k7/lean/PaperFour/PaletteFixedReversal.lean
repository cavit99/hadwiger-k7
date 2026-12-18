import PaperFour.MonoStart
import PaperFour.MonoImpossible
import PaperFour.NoMonochrome
import PaperFour.SideReverse

namespace PaperFour.PaletteFixedReversal
open C21 C21.Graph Finset
open scoped Classical
private theorem pfr_third {V : Type*} [DecidableEq V] {W : Finset V} {x y : V}
    (hW : W.card = 3) (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    ∃ z ∈ W, x ≠ z ∧ y ≠ z ∧ W = {x, y, z} := by
  have hy' : y ∈ W.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have hcard : ((W.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx, hW]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have hm : z ∈ (W.erase x).erase y := by rw [hz]; simp
  have hzy := (Finset.mem_erase.mp hm).1
  have hzx := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
  refine ⟨z, (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2,
    hzx.symm, hzy.symm, ?_⟩
  ext v
  by_cases h₁ : v = x
  · subst v
    simp [hx]
  by_cases h₂ : v = y
  · subst v
    simp [hy]
  have hv : v ∈ (W.erase x).erase y ↔ v ∈ W := by simp [h₁, h₂]
  rw [hz] at hv
  simpa [h₁, h₂] using hv.symm

private theorem pfr_lift {V : Type*} {G : SimpleGraph V} {P Q : V → Prop}
    {o x y : V} (h : Within G P o x) (p : Within G Q x y)
    (hQP : ∀ v, Q v → P v) :
    Within G (fun v => Within G P o v ∧ Q v) x y := by
  induction p with
  | refl hx => exact .refl ⟨h, hx⟩
  | step p e hz ih =>
      exact .step ih e ⟨h.trans ((p.step e hz).mono hQP), hz⟩

private theorem pfr_not_all (G : Graph) (q : ℕ) (A B U W : Finset (Fin G.n))
    (c : Fin G.n → Fin q) (s i j : Fin q)
    (hcrit : SevenColour.CriticalAt q G) (hsep : G.Separated A B)
    (hparts : ∀ v, v ∈ U ∪ W ↔ v ∉ A ∧ v ∉ B)
    (hc : ∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y)
    (hsize : U.card + 2 ≤ q) (hsi : s ≠ i) (hsj : s ≠ j)
    (hW : W.card = 3) (hU : ∀ v ∈ U, c v = s) (hi : ∀ v ∈ W, c v = i) :
    ¬ ∀ x ∈ W, ∀ y ∈ W,
      Within G.graph (fun v => v ∉ B ∧ (c v = i ∨ c v = j)) x y := by
  classical
  intro hall
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  let P : Fin G.n → Prop := fun v => Within G.graph (fun w => w ∉ B) o v
  let A' := A.filter P
  let B' := Finset.univ.filter (fun v => ¬ P v)
  let U' := U.filter P
  have ha : ∀ v, v ∈ A' ↔ v ∈ A ∧ P v := by intro v; simp [A']
  have hb : ∀ v, v ∉ B' ↔ P v := by intro v; simp [B']
  have hu : ∀ v, v ∈ U' ↔ v ∈ U ∧ P v := by intro v; simp [U']
  have hw : ∀ v ∈ W, P v :=
    fun v hv => (hall o ho v hv).mono (fun _ h => h.1)
  have hsep' : G.Separated A' B' := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro v hv ht
      exact ((hb v).2 ((ha v).1 hv).2) ht
    · intro x hx y hy e
      by_cases hyB : y ∈ B
      · exact hsep.2 x ((ha x).1 hx).1 y hyB e
      · have px : P x := ((ha x).1 hx).2
        exact ((hb y).2 (px.step e hyB)) hy
  have hparts' : ∀ v, v ∈ U' ∪ W ↔ v ∉ A' ∧ v ∉ B' := by
    intro v
    constructor
    · intro hv
      have h : v ∈ U ∪ W ∧ P v := by
        rcases Finset.mem_union.mp hv with h | h
        · exact ⟨Finset.mem_union.mpr (Or.inl ((hu v).1 h).1), ((hu v).1 h).2⟩
        · exact ⟨Finset.mem_union.mpr (Or.inr h), hw v h⟩
      exact ⟨fun h' => ((hparts v).1 h.1).1 ((ha v).1 h').1, (hb v).2 h.2⟩
    · rintro ⟨hvA, hvB⟩
      have p : P v := (hb v).1 hvB
      have h : v ∈ U ∪ W :=
        (hparts v).2 ⟨fun h' => hvA ((ha v).2 ⟨h', p⟩), p.finish⟩
      rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union.mpr (Or.inl ((hu v).2 ⟨h, p⟩))
      · exact Finset.mem_union.mpr (Or.inr h)
  have hc' : ∀ x ∉ B', ∀ y ∉ B', G.graph.Adj x y → c x ≠ c y := by
    intro x hx y hy e
    exact hc x ((hb x).1 hx).finish y ((hb y).1 hy).finish e
  have hconn : ∀ x ∉ B', ∀ y ∉ B', Within G.graph (fun v => v ∉ B') x y := by
    intro x hx y hy
    have px : P x := (hb x).1 hx
    have py : P y := (hb y).1 hy
    exact (pfr_lift px (px.reverse.trans py) (fun _ h => h)).mono
      (fun v h => (hb v).2 h.1)
  have hle : U'.card ≤ U.card := Finset.card_le_card (by
    intro v hv
    exact ((hu v).1 hv).1)
  apply MonoImpossible.mono_impossible G q A' B' U' W c s i j
    hcrit hsep' hparts' hc' (by omega) hsi hsj hW
    (fun v hv => hU v ((hu v).1 hv).1) hi hconn
  intro x hx y hy
  exact (pfr_lift (hw x hx) (hall x hx y hy) (fun _ h => h.1)).mono
    (fun v h => ⟨(hb v).2 h.1, h.2.2⟩)

theorem palette_fixed_reversal : ∀ (G : Graph) (q : ℕ) (A B T U W : Finset (Fin G.n)), let good := fun (D : Finset (Fin G.n)) (f : Fin G.n → Fin q) => ∀ x ∉ D, ∀ y ∉ D, G.graph.Adj x y → f x ≠ f y; let exact := fun (f : Fin G.n → Fin q) (s : Fin q) => ∀ x ∈ T, f x = s ↔ x ∈ U; let mono := ∃ (f : Fin G.n → Fin q) (s : Fin q), good B f ∧ exact f s ∧ (∀ x ∈ W, ∀ y ∈ W, f x = f y); 6 ≤ q → SevenColour.CriticalAt q G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → U ∪ W = T → Disjoint U W → W.card = 3 → U.card + 2 ≤ q → (∃ (f : Fin G.n → Fin q) (s : Fin q), good B f ∧ exact f s) → (∀ (f : Fin G.n → Fin q) (s : Fin q), good B f → exact f s → ¬ Set.InjOn f (↑W : Set (Fin G.n))) → ∃ (x y z : Fin G.n) (a b s : Fin q) (f : Fin G.n → Fin q), [x,y,z].Nodup ∧ W = {x,y,z} ∧ [a,b,s].Nodup ∧ good B f ∧ exact f s ∧ f x = a ∧ f y = a ∧ f z = b ∧ (mono → ∃ J : Finset (Fin G.n), z ∈ J ∧ x ∉ J ∧ y ∉ J ∧ (∀ v ∈ J, v ∉ B ∧ (f v = a ∨ f v = b)) ∧ ∀ v ∈ J, ∀ w ∉ B, G.graph.Adj v w → (f w = a ∨ f w = b) → w ∈ J) := by
  classical
  intro G q A B T U W good exactU mono hq hcrit _hA _hB hsep hT hUT hUW hW hsize hex hninj
  have hWT : W ⊆ T := by
    intro v hv
    rw [← hUT]
    exact Finset.mem_union.mpr (Or.inr hv)
  have hWs (c : Fin G.n → Fin q) (s : Fin q) (hs : exactU c s) :
      ∀ v ∈ W, c v ≠ s := by
    intro v hv he
    exact Finset.disjoint_left.mp hUW ((hs v (hWT hv)).1 he) hv
  by_cases hm : mono
  · obtain ⟨c, s, hc, hs, hmono⟩ := hm
    obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    let i := c o
    have hi : ∀ v ∈ W, c v = i := fun v hv => hmono v hv o ho
    have his : i ≠ s := hWs c s hs o ho
    let p₀ : Fin q := ⟨0, by omega⟩
    let p₁ : Fin q := ⟨1, by omega⟩
    let p₂ : Fin q := ⟨2, by omega⟩
    have h01 : p₀ ≠ p₁ := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
    have h02 : p₀ ≠ p₂ := fun h => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val h)
    have h12 : p₁ ≠ p₂ := fun h => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val h)
    obtain ⟨j, hji, hjs⟩ : ∃ j : Fin q, j ≠ i ∧ j ≠ s := by
      by_cases h₀ : p₀ = i
      · by_cases h₁ : p₁ = s
        · exact ⟨p₂, fun h => h02 (h₀.trans h.symm), fun h => h12 (h₁.trans h.symm)⟩
        · exact ⟨p₁, fun h => h01 (h₀.trans h.symm), h₁⟩
      · by_cases h₀' : p₀ = s
        · by_cases h₁ : p₁ = i
          · exact ⟨p₂, fun h => h12 (h₁.trans h.symm), fun h => h02 (h₀'.trans h.symm)⟩
          · exact ⟨p₁, h₁, fun h => h01 (h₀'.trans h.symm)⟩
        · exact ⟨p₀, h₀, h₀'⟩
    have hp : ∀ v, v ∈ U ∪ W ↔ v ∉ A ∧ v ∉ B := by
      intro v
      simpa only [hUT] using hT v
    have hcu : ∀ v ∈ U, c v = s := by
      intro v hv
      exact (hs v (by rw [← hUT]; exact Finset.mem_union.mpr (Or.inl hv))).2 hv
    let Q : Fin G.n → Prop := fun v => v ∉ B ∧ (c v = i ∨ c v = j)
    let R := Within G.graph Q
    have hnot : ¬ ∀ x ∈ W, ∀ y ∈ W, R x y :=
      pfr_not_all G q A B U W c s i j hcrit hsep hp hc hsize his.symm hjs.symm hW hcu hi
    obtain ⟨u, hu, v, hv, hn⟩ : ∃ u ∈ W, ∃ v ∈ W, ¬ R u v := by
      by_contra h
      apply hnot
      intro u hu v hv
      by_contra hn
      exact h ⟨u, hu, v, hv, hn⟩
    have hQ : ∀ v ∈ W, Q v := fun v hv => ⟨((hT v).1 (hWT hv)).2, Or.inl (hi v hv)⟩
    have huv : u ≠ v := by
      intro he
      apply hn
      rw [← he]
      exact Within.refl (hQ u hu)
    obtain ⟨t, ht, hut, hvt, hset⟩ := pfr_third hW hu hv huv
    obtain ⟨x, y, z, hnd, hset', hx, hy, hz, hzx, hzy⟩ :
        ∃ x y z, [x,y,z].Nodup ∧ W = {x,y,z} ∧
          x ∈ W ∧ y ∈ W ∧ z ∈ W ∧ ¬ R z x ∧ ¬ R z y := by
      by_cases h : R u t
      · refine ⟨u, t, v, ?_, ?_, hu, ht, hv, fun e => hn e.reverse, ?_⟩
        · simp [List.nodup_cons, huv, hut, hvt.symm]
        · rw [hset]
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        · exact fun e => hn (h.trans e.reverse)
      · refine ⟨v, t, u, ?_, ?_, hv, ht, hu, hn, h⟩
        · simp [List.nodup_cons, huv.symm, hut.symm, hvt]
        · rw [hset]
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
    let J : Finset (Fin G.n) := Finset.univ.filter (R z)
    have hJ : ∀ w, w ∈ J ↔ R z w := by intro w; simp [J]
    have hzJ : z ∈ J := (hJ z).2 (Within.refl (hQ z hz))
    have hxJ : x ∉ J := fun h => hzx ((hJ x).1 h)
    have hyJ : y ∉ J := fun h => hzy ((hJ y).1 h)
    have hJQ : ∀ w ∈ J, Q w := fun w hw => ((hJ w).1 hw).finish
    have hclose : ∀ v ∈ J, ∀ w, G.graph.Adj v w → Q w → w ∈ J :=
      fun v hv w e hw => (hJ w).2 (((hJ v).1 hv).step e hw)
    let f : Fin G.n → Fin q := fun w => if w ∈ J then Equiv.swap i j (c w) else c w
    have hcolors : ∀ w, (f w = i ∨ f w = j) ↔ (c w = i ∨ c w = j) := by
      intro w
      by_cases hw : w ∈ J
      · rcases (hJQ w hw).2 with h | h <;>
          simp [f, hw, h, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · simp [f, hw]
    have hf : good B f := by
      intro v hv w hw e
      by_cases hvJ : v ∈ J
      · by_cases hwJ : w ∈ J
        · simp only [f, if_pos hvJ, if_pos hwJ]
          exact fun h => hc v hv w hw e ((Equiv.swap i j).injective h)
        · intro h
          apply hwJ
          apply hclose v hvJ w e
          exact ⟨hw, (hcolors w).1 (h ▸ (hcolors v).2 (hJQ v hvJ).2)⟩
      · by_cases hwJ : w ∈ J
        · intro h
          apply hvJ
          apply hclose w hwJ v e.symm
          exact ⟨hv, (hcolors v).1 (h.symm ▸ (hcolors w).2 (hJQ w hwJ).2)⟩
        · simpa [f, hvJ, hwJ] using hc v hv w hw e
    have hfU : exactU f s := by
      intro w hw
      rw [← hs w hw]
      by_cases hwJ : w ∈ J
      · have hc' := (hJQ w hwJ).2
        have hf' := (hcolors w).2 hc'
        have hne : ∀ a : Fin q, (a = i ∨ a = j) → a ≠ s := by
          intro a ha
          rcases ha with h | h
          · rw [h]; exact his
          · rw [h]; exact hjs
        exact iff_of_false (hne _ hf') (hne _ hc')
      · simp [f, hwJ]
    refine ⟨x, y, z, i, j, s, f, hnd, hset', ?_, hf, hfU, ?_, ?_, ?_, ?_⟩
    · simp [List.nodup_cons, hji.symm, his, hjs]
    · simp [f, hxJ, hi x hx]
    · simp [f, hyJ, hi y hy]
    · simp [f, hzJ, hi z hz, Equiv.swap_apply_left]
    · intro _
      refine ⟨J, hzJ, hxJ, hyJ, ?_, ?_⟩
      · intro v hv
        exact ⟨(hJQ v hv).1, (hcolors v).2 (hJQ v hv).2⟩
      · intro v hv w hw e h
        exact hclose v hv w e ⟨hw, (hcolors w).1 h⟩
  · obtain ⟨f, s, hf, hs⟩ := hex
    obtain ⟨x, hx, y, hy, he, hxy⟩ :
        ∃ x ∈ W, ∃ y ∈ W, f x = f y ∧ x ≠ y := by
      by_contra h
      apply hninj f s hf hs
      intro x hx y hy he
      by_contra hxy
      exact h ⟨x, hx, y, hy, he, hxy⟩
    obtain ⟨z, hz, hxz, hyz, hset⟩ := pfr_third hW hx hy hxy
    have hab : f x ≠ f z := by
      intro h
      apply hm
      have hconst : ∀ v ∈ W, f v = f x := by
        intro v hv
        rw [hset] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hv | hv | hv
        · exact congrArg f hv
        · exact (congrArg f hv).trans he.symm
        · exact (congrArg f hv).trans h.symm
      exact ⟨f, s, hf, hs, fun v hv w hw => (hconst v hv).trans (hconst w hw).symm⟩
    refine ⟨x, y, z, f x, f z, s, f, ?_, hset, ?_, hf, hs, rfl, he.symm, rfl,
      fun h => (hm h).elim⟩
    · simp [List.nodup_cons, hxy, hxz, hyz]
    · simp [List.nodup_cons, hab, hWs f s hs x hx, hWs f s hs z hz]

end PaperFour.PaletteFixedReversal

#print axioms PaperFour.PaletteFixedReversal.palette_fixed_reversal
