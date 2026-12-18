import PaperFour

namespace PaperFour.PairForce
open C21 C21.Graph Finset
open scoped Classical
theorem force_two_path : ∀ (G : Graph) (B W : Finset (Fin G.n)) (x y : Fin G.n) (f : Fin G.n → Fin 6) (i h : Fin 6),
    x ∈ W → y ∈ W → x ≠ y → Disjoint W B → f x = i → f y = i → h ∉ W.image f →
    (∀ a ∈ W, ∀ b ∈ W, a ≠ b → f a = f b → (a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    (∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → f a ≠ f b) →
    (∀ d : Fin G.n → Fin 6, (∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → d a ≠ d b) →
      (∀ a, f a ≠ i → f a ≠ h → d a = f a) → ¬ Set.InjOn d (↑W : Set (Fin G.n))) →
    Within G.graph (fun z => z ∉ B ∧ (f z = i ∨ f z = h)) x y := by
  intro G B W x y f i h hxW hyW hxy hWB hfx hfy hhim huniq hproper hrain
  let Q : Set (Fin G.n) := {z | z ∉ B ∧ (f z = i ∨ f z = h)}
  have hxB : x ∉ B := (Finset.disjoint_left.mp hWB) hxW
  have hyB : y ∉ B := (Finset.disjoint_left.mp hWB) hyW
  have hxQ : x ∈ Q := ⟨hxB, Or.inl hfx⟩
  have hyQ : y ∈ Q := ⟨hyB, Or.inl hfy⟩
  obtain ⟨D, hxD, hDsub, hconn, hclosed⟩ :=
    Paper2.ExtMader.closed_component_on (G := G.graph) Q hxQ
  by_cases hyD : y ∈ D
  · obtain ⟨p⟩ :=
      hconn.preconnected (⟨x, hxD⟩ : {z // z ∈ D}) (⟨y, hyD⟩ : {z // z ∈ D})
    exact C21.Within.trans
      (C21.Within.mono (fun z hz => show z ∉ B ∧ (f z = i ∨ f z = h) from hDsub hz)
        (C21.within_of_induced_walk p))
      (C21.Within.refl hyQ)
  · let d : Fin G.n → Fin 6 := fun z => if z ∈ D then Equiv.swap i h (f z) else f z
    have hno_h : ∀ w ∈ W, f w ≠ h := by
      intro w hw hfw
      exact hhim (Finset.mem_image.mpr ⟨w, hw, hfw⟩)
    have hdproper : ∀ a ∉ B, ∀ b ∉ B, G.graph.Adj a b → d a ≠ d b := by
      intro a haB b hbB hab
      by_cases haD : a ∈ D
      · by_cases hbD : b ∈ D
        · have hfa : f a ≠ f b := hproper a haB b hbB hab
          have hda : d a = Equiv.swap i h (f a) := ite_eq_left haD
          have hdb : d b = Equiv.swap i h (f b) := ite_eq_left hbD
          rw [hda, hdb]
          exact (Equiv.injective (Equiv.swap i h)).ne hfa
        · have hda : d a = Equiv.swap i h (f a) := ite_eq_left haD
          have hdb : d b = f b := ite_eq_right hbD
          have hbQ : b ∉ Q := by
            intro hbQ
            exact hbD (hclosed haD hbQ hab)
          have hfbi : f b ≠ i := by
            intro hfi
            exact hbQ ⟨hbB, Or.inl hfi⟩
          have hfbh : f b ≠ h := by
            intro hfh
            exact hbQ ⟨hbB, Or.inr hfh⟩
          rw [hda, hdb]
          rcases (hDsub haD).2 with hfi | hfh
          · rw [hfi, Equiv.swap_apply_left]
            exact Ne.symm hfbh
          · rw [hfh, Equiv.swap_apply_right]
            exact Ne.symm hfbi
      · by_cases hbD : b ∈ D
        · have hda : d a = f a := ite_eq_right haD
          have hdb : d b = Equiv.swap i h (f b) := ite_eq_left hbD
          have haQ : a ∉ Q := by
            intro haQ
            exact haD (hclosed hbD haQ hab.symm)
          have hfai : f a ≠ i := by
            intro hfi
            exact haQ ⟨haB, Or.inl hfi⟩
          have hfah : f a ≠ h := by
            intro hfh
            exact haQ ⟨haB, Or.inr hfh⟩
          rw [hda, hdb]
          rcases (hDsub hbD).2 with hfi | hfh
          · rw [hfi, Equiv.swap_apply_left]
            exact hfah
          · rw [hfh, Equiv.swap_apply_right]
            exact hfai
        · have hda : d a = f a := ite_eq_right haD
          have hdb : d b = f b := ite_eq_right hbD
          rw [hda, hdb]
          exact hproper a haB b hbB hab
    have hdagree : ∀ a, f a ≠ i → f a ≠ h → d a = f a := by
      intro a hni hnh
      have haD : a ∉ D := by
        intro haD
        rcases (hDsub haD).2 with hfi | hfh
        · exact hni hfi
        · exact hnh hfh
      exact ite_eq_right haD
    have w_not_D : ∀ w ∈ W, w ≠ x → w ∉ D := by
      intro w hw hwx hwD
      rcases (hDsub hwD).2 with hfi | hfh
      · have hp := huniq w hw x hxW hwx (hfi.trans hfx.symm)
        rcases hp with ⟨hwx', _⟩ | ⟨hwy, _⟩
        · exact hwx hwx'
        · exact hyD (hwy ▸ hwD)
      · exact hno_h w hw hfh
    have hdxv : d x = h := by
      have h1 : d x = Equiv.swap i h (f x) := ite_eq_left hxD
      have h3 : Equiv.swap i h i = h := by rw [Equiv.swap_apply_left]
      exact (h1.trans (congrArg (⇑(Equiv.swap i h)) hfx)).trans h3
    have hinj : Set.InjOn d (↑W : Set (Fin G.n)) := by
      rintro a ha b hb heq
      by_cases hax : a = x
      · by_cases hbx : b = x
        · exact hax.trans hbx.symm
        · have hdb : d b = f b := ite_eq_right (w_not_D b hb hbx)
          exact absurd (hdb.symm.trans ((hax ▸ heq).symm.trans hdxv)) (hno_h b hb)
      · by_cases hbx : b = x
        · have hda : d a = f a := ite_eq_right (w_not_D a ha hax)
          exact absurd (hda.symm.trans ((hbx ▸ heq).trans hdxv)) (hno_h a ha)
        · have hda : d a = f a := ite_eq_right (w_not_D a ha hax)
          have hdb : d b = f b := ite_eq_right (w_not_D b hb hbx)
          have hfab : f a = f b := hda.symm.trans (heq.trans hdb)
          by_cases hab : a = b
          · exact hab
          · rcases huniq a ha b hb hab hfab with ⟨hax', _⟩ | ⟨_, hbx'⟩
            · exact absurd hax' hax
            · exact absurd hbx' hbx
    exact absurd hinj (hrain d hdproper hdagree)

end PaperFour.PairForce

#print axioms PaperFour.PairForce.force_two_path
