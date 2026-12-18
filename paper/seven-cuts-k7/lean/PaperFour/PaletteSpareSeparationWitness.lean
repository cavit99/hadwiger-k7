import PaperFour.PaletteCanonicalSpareQuotient
import PaperFour.PaletteExcludeLowExposure
import PaperFour.PaletteSeparation
import PaperFour.EqualCross

namespace PaperFour.PaletteSpareSeparationWitness
open C21 C21.Graph Finset
open scoped Classical
theorem palette_spare_separation_witness : ∀ (G : Graph) (q : ℕ) (A B T U C R : Finset (Fin G.n)) (x y z : Fin G.n) (a b s h : Fin q) (f : Fin G.n → Fin q), let good := fun (D : Finset (Fin G.n)) (d : Fin G.n → Fin q) => ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v → d u ≠ d v; 6 ≤ q → SevenColour.CriticalAt q G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ {x,y,z} → Disjoint U {x,y,z} → [x,y,z].Nodup → [a,b,s,h].Nodup → U.card + 2 ≤ q → good B f → (∀ u ∈ U, f u = s) → f x = a → f y = a → f z = b → (∀ v, v ∈ C ↔ Within G.graph (fun w => w ∉ B ∧ (f w = a ∨ f w = h)) x v) → (∀ v, v ∈ R ↔ Within G.graph (fun w => w ∉ B ∧ w ∉ C ∧ (f w = b ∨ f w = h)) z v) → (∀ (d : Fin G.n → Fin q) (i : Fin q), good B d → (∀ v ∈ T, d v = i ↔ v ∈ U) → ¬ Set.InjOn d (↑({x,y,z} : Finset (Fin G.n)) : Set (Fin G.n))) → U.card + 2 = q ∧ (∀ v ∈ C ∪ R, f v = a ∨ f v = b ∨ f v = h) ∧ (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∉ B ∧ w ∉ C ∪ R) u v) ∧ ∃ g : Fin G.n → Fin q, good A g ∧ Set.InjOn g (↑U : Set (Fin G.n)) ∧ (∀ u ∈ U, ∀ v ∈ ({x,y,z} : Finset (Fin G.n)), g u ≠ g v) ∧ g x = g y ∧ (g x = g z → ∃ d : Fin G.n → Fin q, good B d ∧ (∀ v ∈ T, d v = s ↔ v ∈ U) ∧ d x = d y ∧ d x = d z) := by
  classical
  intro G q A B T U C R x y z a b s h f good hq hcrit hA hB hsep
    hT hTU hdis hxyz habsh hbound hf hU hx hy hz hC hR hforce
  obtain ⟨hCT, hRT, hOff, g, hg, hgC, hgR, hgOff, hgCross⟩ :=
    PaperFour.PaletteCanonicalSpareQuotient.palette_canonical_spare_quotient
      G q A B T U C R x y z a b s h f hcrit hA hB hsep hT hTU hdis
      hxyz habsh hf hU hx hy hz hC hR hforce
  have hlarge : q - 3 < (U.image g \ {g x, g z}).card :=
    PaperFour.PaletteExcludeLowExposure.palette_exclude_low_exposure
      G q A B T U C R x y z a b s h f g hq hcrit hsep hT hTU hdis
      hxyz habsh hf hg hU hx hy hz hC hR hCT hRT hOff hgC hgR hgOff hgCross
  have hsub : U.image g \ {g x, g z} ⊆ U.image g := by
    intro i hi
    exact (Finset.mem_sdiff.mp hi).1
  have hsmall : (U.image g \ {g x, g z}).card ≤ (U.image g).card :=
    Finset.card_le_card hsub
  have himage : (U.image g).card ≤ U.card := Finset.card_image_le
  have hcard : U.card + 2 = q := by omega
  have hcardImage : (U.image g).card = U.card := by omega
  have hinj : Set.InjOn g (↑U : Set (Fin G.n)) := by
    exact Finset.card_image_iff.mp hcardImage
  have hfull : U.image g \ {g x, g z} = U.image g :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have havoid (u : Fin G.n) (hu : u ∈ U) : g u ≠ g x ∧ g u ≠ g z := by
    have hi : g u ∈ U.image g := Finset.mem_image.mpr ⟨u, hu, rfl⟩
    rw [← hfull] at hi
    have hn := (Finset.mem_sdiff.mp hi).2
    exact ⟨fun e => hn (by simp [e]), fun e => hn (by simp [e])⟩
  have hxC : x ∈ C := by
    have hm : x ∈ C ∩ T := by rw [hCT] <;> simp
    exact (Finset.mem_inter.mp hm).1
  have hyC : y ∈ C := by
    have hm : y ∈ C ∩ T := by rw [hCT] <;> simp
    exact (Finset.mem_inter.mp hm).1
  have hzR : z ∈ R := by
    have hm : z ∈ R ∩ T := by rw [hRT] <;> simp
    exact (Finset.mem_inter.mp hm).1
  have hxy : g x = g y := (hgC y hyC).symm
  have hRC (v : Fin G.n) (hv : v ∈ R) : v ∉ C :=
    ((hR v).mp hv).finish.2.1
  refine ⟨hcard, ?_, ?_, g, hg, hinj, ?_, hxy, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hc | hr
    · rcases ((hC v).mp hc).finish.2 with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inr he)
    · exact Or.inr (((hR v).mp hr).finish.2.2)
  · intro u hu v hv huv p
    have p' : Within G.graph (fun w => w ∉ B ∧ w ∉ C ∧ w ∉ R) u v :=
      Within.mono (fun w hw =>
        ⟨hw.1, fun hc => hw.2 (Finset.mem_union.mpr (Or.inl hc)),
          fun hr => hw.2 (Finset.mem_union.mpr (Or.inr hr))⟩) p
    exact huv (hinj hu hv (hgOff u hu v p'))
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv
    · rw [hv]
      exact (havoid u hu).1
    · rw [hv, ← hxy]
      exact (havoid u hu).1
    · rw [hv]
      exact (havoid u hu).2
  · intro heq
    have hnoCR {u v : Fin G.n} (hu : u ∈ C) (hv : v ∈ R) :
        ¬ G.graph.Adj u v := by
      intro e
      exact (hgCross u v (Or.inl ⟨hu, Or.inl hv⟩) e)
        ((hgC u hu).trans (heq.trans (hgR v hv).symm))
    have hswitch (D : Finset (Fin G.n)) (c : Fin G.n → Fin q) (i j : Fin q)
        (hc : good B c)
        (hclosed : ∀ u ∈ D, ∀ v ∉ B, v ∉ D →
          G.graph.Adj u v → c v ≠ i ∧ c v ≠ j) :
        good B (fun v => if v ∈ D then Equiv.swap i j (c v) else c v) := by
      intro u hu v hv e
      by_cases huD : u ∈ D <;> by_cases hvD : v ∈ D
      · simp only [if_pos huD, if_pos hvD]
        exact fun he => hc u hu v hv e ((Equiv.swap i j).injective he)
      · simp only [if_pos huD, if_neg hvD]
        have hn := hclosed u huD v hv hvD e
        have hfix : Equiv.swap i j (c v) = c v :=
          Equiv.swap_apply_of_ne_of_ne hn.1 hn.2
        intro he
        exact hc u hu v hv e ((Equiv.swap i j).injective (he.trans hfix.symm))
      · simp only [if_neg huD, if_pos hvD]
        have hn := hclosed v hvD u hu huD e.symm
        have hfix : Equiv.swap i j (c u) = c u :=
          Equiv.swap_apply_of_ne_of_ne hn.1 hn.2
        intro he
        exact hc u hu v hv e ((Equiv.swap i j).injective (hfix.trans he))
      · simpa only [if_neg huD, if_neg hvD] using hc u hu v hv e
    let c : Fin G.n → Fin q := fun v => if v ∈ C then Equiv.swap a h (f v) else f v
    have hc : good B c := by
      refine hswitch C f a h hf ?_
      intro u hu v hv hvC e
      have hn : ¬ (f v = a ∨ f v = h) := by
        intro hp
        exact hvC ((hC v).mpr (Within.step ((hC u).mp hu) e ⟨hv, hp⟩))
      exact ⟨fun hi => hn (Or.inl hi), fun hj => hn (Or.inr hj)⟩
    let d : Fin G.n → Fin q := fun v => if v ∈ R then Equiv.swap b h (c v) else c v
    have hd : good B d := by
      refine hswitch R c b h hc ?_
      intro u hu v hv hvR e
      have hvC : v ∉ C := fun hvC => hnoCR hvC hu e.symm
      have hcv : c v = f v := by simp [c, hvC]
      rw [hcv]
      have hn : ¬ (f v = b ∨ f v = h) := by
        intro hp
        exact hvR ((hR v).mpr (Within.step ((hR u).mp hu) e ⟨hv, hvC, hp⟩))
      exact ⟨fun hi => hn (Or.inl hi), fun hj => hn (Or.inr hj)⟩
    have hdU (u : Fin G.n) (hu : u ∈ U) : d u = s := by
      obtain ⟨_, huC, huR⟩ := hOff u hu
      simp [d, c, huR, huC, hU u hu]
    have hdx : d x = h := by
      have hxR : x ∉ R := fun hr => hRC x hr hxC
      simp [d, c, hxR, hxC, hx, Equiv.swap_apply_left]
    have hdy : d y = h := by
      have hyR : y ∉ R := fun hr => hRC y hr hyC
      simp [d, c, hyR, hyC, hy, Equiv.swap_apply_left]
    have hdz : d z = h := by
      have hzC : z ∉ C := hRC z hzR
      simp [d, c, hzR, hzC, hz, Equiv.swap_apply_left]
    have hsh : s ≠ h := by
      intro he
      have hn := habsh
      rw [he] at hn
      simp [List.nodup_cons] at hn
    refine ⟨d, hd, ?_, hdx.trans hdy.symm, hdx.trans hdz.symm⟩
    intro v hv
    constructor
    · intro hvs
      rw [hTU] at hv
      rcases Finset.mem_union.mp hv with hu | ht
      · exact hu
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with ht | ht | ht
        · rw [ht, hdx] at hvs
          exact (hsh hvs.symm).elim
        · rw [ht, hdy] at hvs
          exact (hsh hvs.symm).elim
        · rw [ht, hdz] at hvs
          exact (hsh hvs.symm).elim
    · exact hdU v

end PaperFour.PaletteSpareSeparationWitness

#print axioms PaperFour.PaletteSpareSeparationWitness.palette_spare_separation_witness
