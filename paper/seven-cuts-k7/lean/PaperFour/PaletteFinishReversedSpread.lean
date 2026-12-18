import PaperFour.SideReverse
import PaperFour.PaletteFinish

namespace PaperFour.PaletteFinishReversedSpread
open C21 C21.Graph Finset
open scoped Classical
theorem palette_finish_reversed_spread : ∀ (G : Graph) (q : ℕ) (A B U J : Finset (Fin G.n)) (x y z : Fin G.n) (a b : Fin q) (f d g : Fin G.n → Fin q), let good := fun (D : Finset (Fin G.n)) (c : Fin G.n → Fin q) => ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v → c u ≠ c v; let W : Finset (Fin G.n) := {x,y,z}; SevenColour.CriticalAt q G → G.Separated A B → (∀ v, v ∈ U ∪ W ↔ v ∉ A ∧ v ∉ B) → a ≠ b → f x = a → f y = a → f z = b → good B d → good A g → (∀ v ∉ B, (d v = a ↔ f v = a) ∧ (d v = b ↔ f v = b)) → Set.InjOn d (↑U : Set (Fin G.n)) → Set.InjOn g (↑U : Set (Fin G.n)) → (∀ u ∈ U, d u ≠ a ∧ d u ≠ b) → (∀ u ∈ U, ∀ w ∈ W, g u ≠ g w) → g x = g y → g x = g z → z ∈ J → x ∉ J → y ∉ J → (∀ v ∈ J, v ∉ B ∧ (f v = a ∨ f v = b)) → (∀ v ∈ J, ∀ w ∉ B, G.graph.Adj v w → (f w = a ∨ f w = b) → w ∈ J) → False := by
  classical
  intro G q A B U J x y z a b f d g good W hcrit hsep hcover _hab
    hfx hfy hfz hd hg hfib hinjd hinjg hdU hgUW hgxy hgxz hzJ hxJ hyJ hJ hclose
  have hJd (v : Fin G.n) (hv : v ∈ J) : d v = a ∨ d v = b := by
    obtain ⟨hvB, hvf⟩ := hJ v hv
    rcases hvf with ha | hb
    · exact Or.inl ((hfib v hvB).1.mpr ha)
    · exact Or.inr ((hfib v hvB).2.mpr hb)
  have hclosed (v : Fin G.n) (hv : v ∈ J) (w : Fin G.n) (hwB : w ∉ B)
      (hvw : G.graph.Adj v w) (hw : d w = a ∨ d w = b) : w ∈ J := by
    apply hclose v hv w hwB hvw
    rcases hw with ha | hb
    · exact Or.inl ((hfib w hwB).1.mp ha)
    · exact Or.inr ((hfib w hwB).2.mp hb)
  let e : Fin G.n → Fin q := fun v =>
    if v ∈ J then Equiv.swap a b (d v) else d v
  have he_in (v : Fin G.n) (hv : v ∈ J) : e v = Equiv.swap a b (d v) :=
    if_pos hv
  have he_out (v : Fin G.n) (hv : v ∉ J) : e v = d v := if_neg hv
  have he_palette (v : Fin G.n) (hv : v ∈ J) : e v = a ∨ e v = b := by
    rcases hJd v hv with ha | hb
    · exact Or.inr (by rw [he_in v hv, ha, Equiv.swap_apply_left])
    · exact Or.inl (by rw [he_in v hv, hb, Equiv.swap_apply_right])
  have he_cross (u v : Fin G.n) (hu : u ∈ J) (hvB : v ∉ B)
      (huv : G.graph.Adj u v) (hv : v ∉ J) : e u ≠ e v := by
    intro heq
    apply hv
    apply hclosed u hu v hvB huv
    rw [← he_out v hv, ← heq]
    exact he_palette u hu
  have hegood : good B e := by
    intro u huB v hvB huv
    by_cases hu : u ∈ J
    · by_cases hv : v ∈ J
      · rw [he_in u hu, he_in v hv]
        intro heq
        exact hd u huB v hvB huv ((Equiv.swap a b).injective heq)
      · exact he_cross u v hu hvB huv hv
    · by_cases hv : v ∈ J
      · exact (he_cross v u hv huB huv.symm hu).symm
      · rw [he_out u hu, he_out v hv]
        exact hd u huB v hvB huv
  have heU (u : Fin G.n) (hu : u ∈ U) : e u = d u := by
    apply he_out u
    intro huJ
    rcases hJd u huJ with ha | hb
    · exact (hdU u hu).1 ha
    · exact (hdU u hu).2 hb
  have hinje : Set.InjOn e (↑U : Set (Fin G.n)) := by
    intro u hu v hv heq
    apply hinjd hu hv
    simpa only [heU u hu, heU v hv] using heq
  have hWB (v : Fin G.n) (hv : v ∈ W) : v ∉ B :=
    ((hcover v).mp (Finset.mem_union.mpr (Or.inr hv))).2
  have hdx : d x = a := (hfib x (hWB x (by simp [W]))).1.mpr hfx
  have hdy : d y = a := (hfib y (hWB y (by simp [W]))).1.mpr hfy
  have hdz : d z = b := (hfib z (hJ z hzJ).1).2.mpr hfz
  have hex : e x = a := (he_out x hxJ).trans hdx
  have hey : e y = a := (he_out y hyJ).trans hdy
  have hez : e z = a := by rw [he_in z hzJ, hdz, Equiv.swap_apply_right]
  have hW (v : Fin G.n) (hv : v ∈ W) : e v = a ∧ g v = g x := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hx | hy | hz
    · exact ⟨(congrArg e hx).trans hex, congrArg g hx⟩
    · exact ⟨(congrArg e hy).trans hey, (congrArg g hy).trans hgxy.symm⟩
    · exact ⟨(congrArg e hz).trans hez, (congrArg g hz).trans hgxz.symm⟩
  apply PaletteFinish.palette_finish G q A B U W e g hcrit hsep hcover
    hegood hg hinje hinjg
  · intro u hu w hw
    refine ⟨?_, hgUW u hu w hw⟩
    rw [heU u hu, (hW w hw).1]
    exact (hdU u hu).1
  · intro u hu v hv
    exact ⟨fun _ => (hW u hu).2.trans (hW v hv).2.symm,
      fun _ => (hW u hu).1.trans (hW v hv).1.symm⟩

end PaperFour.PaletteFinishReversedSpread

#print axioms PaperFour.PaletteFinishReversedSpread.palette_finish_reversed_spread
