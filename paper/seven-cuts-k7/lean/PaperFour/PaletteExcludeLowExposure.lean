import PaperFour.DistinctRename
import PaperFour.EqualRename
import PaperFour.SpareRestore
import PaperFour.ResidualGlue
import PaperFour.Glue

namespace PaperFour.PaletteExcludeLowExposure
open C21 C21.Graph Finset
open scoped Classical
theorem palette_exclude_low_exposure : ∀ (G : Graph) (q : ℕ) (A B T U C R : Finset (Fin G.n)) (x y z : Fin G.n) (a b s h : Fin q) (f g : Fin G.n → Fin q), let good := fun (D : Finset (Fin G.n)) (d : Fin G.n → Fin q) => ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v → d u ≠ d v; let off := fun v => v ∉ B ∧ v ∉ C ∧ v ∉ R; 6 ≤ q → SevenColour.CriticalAt q G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ {x,y,z} → Disjoint U {x,y,z} → [x,y,z].Nodup → [a,b,s,h].Nodup → good B f → good A g → (∀ u ∈ U, f u = s) → f x = a → f y = a → f z = b → (∀ v, v ∈ C ↔ Within G.graph (fun w => w ∉ B ∧ (f w = a ∨ f w = h)) x v) → (∀ v, v ∈ R ↔ Within G.graph (fun w => w ∉ B ∧ w ∉ C ∧ (f w = b ∨ f w = h)) z v) → C ∩ T = {x,y} → R ∩ T = {z} → (∀ u ∈ U, off u) → (∀ v ∈ C, g v = g x) → (∀ v ∈ R, g v = g z) → (∀ u ∈ U, ∀ v, Within G.graph off u v → g u = g v) → (∀ u v, (u ∈ C ∧ (v ∈ R ∨ off v) ∨ u ∈ R ∧ off v) → G.graph.Adj u v → g u ≠ g v) → q - 3 < ((U.image g) \ {g x,g z}).card := by
  classical
  intro G q A B T U C R x y z a b s h f g
  dsimp only
  intro hq hcrit hsep hT hTU _ _ hcols hf hg hfU hfx hfy hfz hC hR hCT hRT
    hUoff hgC hgR hwalk hcross
  by_contra hlow
  have hsmall : ((U.image g) \ {g x,g z}).card ≤ q - 3 := le_of_not_gt hlow
  have hcolors : a ≠ b ∧ a ≠ s ∧ a ≠ h ∧ b ≠ s ∧ b ≠ h ∧ s ≠ h := by
    simpa [List.nodup_cons, not_or, and_assoc] using hcols
  obtain ⟨hab, has, hah, hbs, hbh, hsh⟩ := hcolors
  let good (D : Finset (Fin G.n)) (d : Fin G.n → Fin q) :=
    ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v → d u ≠ d v
  let off (v : Fin G.n) := v ∉ B ∧ v ∉ C ∧ v ∉ R
  let W : Finset (Fin G.n) := {x,y,z}
  have hxC : x ∈ C := (mem_inter.mp (show x ∈ C ∩ T by rw [hCT]; simp)).1
  have hyC : y ∈ C := (mem_inter.mp (show y ∈ C ∩ T by rw [hCT]; simp)).1
  have hzR : z ∈ R := (mem_inter.mp (show z ∈ R ∩ T by rw [hRT]; simp)).1
  have hW : W ⊆ C ∪ R := by
    intro v hv
    simp only [W, mem_insert, mem_singleton] at hv
    rcases hv with e | e | e
    · exact mem_union.mpr (Or.inl (e.symm ▸ hxC))
    · exact mem_union.mpr (Or.inl (e.symm ▸ hyC))
    · exact mem_union.mpr (Or.inr (e.symm ▸ hzR))
  have hOnW (c d : Fin G.n → Fin q) (hx : c x = d x) (hy : c y = d y)
      (hz : c z = d z) : ∀ v ∈ W, c v = d v := by
    intro v hv
    simp only [W, mem_insert, mem_singleton] at hv
    rcases hv with e | e | e <;> rw [e] <;> assumption
  have hCf (v) (hv : v ∈ C) : v ∉ B ∧ (f v = a ∨ f v = h) :=
    ((hC v).mp hv).finish
  have hRf (v) (hv : v ∈ R) : v ∉ B ∧ v ∉ C ∧ (f v = b ∨ f v = h) :=
    ((hR v).mp hv).finish
  have hOffRegion (v) (ho : off v) (hv : v ∈ C ∪ R) : False :=
    (mem_union.mp hv).elim ho.2.1 ho.2.2
  have hUdis : Disjoint U (C ∪ R) := by
    apply Finset.disjoint_left.mpr
    intro v hvU hvCR
    exact hOffRegion v (hUoff v hvU) hvCR
  have hgAcrossB (u v : Fin G.n) (hv : v ∈ B) (e : G.graph.Adj u v) :
      g u ≠ g v :=
    hg u (fun hu => hsep.2 u hu v hv e) v
      (fun hvA => Finset.disjoint_left.mp hsep.1 hvA hv) e
  have hGC : ∀ u ∈ C, ∀ v ∉ C, G.graph.Adj u v → g u ≠ g v := by
    intro u hu v hv e
    by_cases hvB : v ∈ B
    · exact hgAcrossB u v hvB e
    by_cases hvR : v ∈ R
    · exact hcross u v (Or.inl ⟨hu, Or.inl hvR⟩) e
    · exact hcross u v (Or.inl ⟨hu, Or.inr ⟨hvB, hv, hvR⟩⟩) e
  have hGR : ∀ u ∈ R, ∀ v ∉ R, G.graph.Adj u v → g u ≠ g v := by
    intro u hu v hv e
    by_cases hvB : v ∈ B
    · exact hgAcrossB u v hvB e
    by_cases hvC : v ∈ C
    · exact (hGC v hvC u (hRf u hu).2.1 e.symm).symm
    · exact hcross u v (Or.inr ⟨hu, hvB, hvC, hv⟩) e
  let E (v : Fin G.n) := ∃ u ∈ U, Within G.graph off u v
  let bad (v : Fin G.n) := off v ∧ ¬ E v
  let D := B ∪ (Finset.univ.filter bad)
  have hEstep {u v : Fin G.n} (hu : E u) (e : G.graph.Adj u v) (hv : off v) :
      E v := by
    obtain ⟨w, hw, p⟩ := hu
    exact ⟨w, hw, p.step e hv⟩
  have hbadA (v) (hv : bad v) : v ∈ A := by
    by_contra hvA
    have ht := (hT v).mpr ⟨hvA, hv.1.1⟩
    rw [hTU] at ht
    rcases mem_union.mp ht with hu | hw
    · exact hv.2 ⟨v, hu, .refl hv.1⟩
    · exact hOffRegion v hv.1 (hW hw)
  have hnotD (v) (hvB : v ∉ B) (hv : ¬ bad v) : v ∉ D := by
    simp [D, hvB, hv]
  have hgPart : ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v →
      (u ∈ C ↔ v ∈ C) → (u ∈ R ↔ v ∈ R) → g u = g v := by
    intro u hu v hv e ec er
    by_cases huC : u ∈ C
    · exact (hgC u huC).trans (hgC v (ec.mp huC)).symm
    by_cases huR : u ∈ R
    · exact (hgR u huR).trans (hgR v (er.mp huR)).symm
    have huO : off u := ⟨fun hb => hu (mem_union.mpr (Or.inl hb)), huC, huR⟩
    have hvO : off v :=
      ⟨fun hb => hv (mem_union.mpr (Or.inl hb)), fun hc => huC (ec.mpr hc),
        fun hr => huR (er.mpr hr)⟩
    have huE : E u := by
      by_contra hn
      exact hu (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, huO, hn⟩)))
    obtain ⟨w, hw, p⟩ := huE
    exact (hwalk w hw u p).symm.trans (hwalk w hw v (p.step e hvO))
  have hgConst : ∀ u ∈ C, ∀ v ∈ C, g u = g v :=
    fun u hu v hv => (hgC u hu).trans (hgC v hv).symm
  have restore (c d : Fin G.n → Fin q) (m : Fin q) (hm : m ∉ U.image d)
      (hc : good B c) (hd : good A d)
      (hdPart : ∀ u ∉ D, ∀ v ∉ D, G.graph.Adj u v →
        (u ∈ C ↔ v ∈ C) → (u ∈ R ↔ v ∈ R) → d u = d v)
      (hdC : ∀ u ∈ C, ∀ v ∉ C, G.graph.Adj u v → d u ≠ d v)
      (hdR : ∀ u ∈ R, ∀ v ∉ R, G.graph.Adj u v → d u ≠ d v)
      (hcU : ∀ u ∈ U, c u = s) (hcW : ∀ v ∈ W, c v = d v)
      (hcRegion : ∀ v ∈ C ∪ R, s ≠ c v ∧ (c v = d v ∨ c v ∉ U.image d)) :
      False := by
    let p (v : Fin G.n) := if bad v then m else d v
    have hpU (u) (hu : u ∈ U) : p u = d u :=
      if_neg (fun hb => hb.2 ⟨u, hu, .refl (hUoff u hu)⟩)
    have himage : U.image p = U.image d := by
      ext i
      simp only [mem_image]
      constructor
      · rintro ⟨u, hu, he⟩
        exact ⟨u, hu, (hpU u hu).symm.trans he⟩
      · rintro ⟨u, hu, he⟩
        exact ⟨u, hu, (hpU u hu).trans he⟩
    have hp : good A p := by
      intro u hu v hv e
      simpa [p, show ¬ bad u from fun hb => hu (hbadA u hb),
        show ¬ bad v from fun hb => hv (hbadA v hb)] using hd u hu v hv e
    refine PaperFour.SpareRestore.spare_restore G q A B U W C R c p s
      hcrit hsep ?_ hc hp hUdis hW hcU ?_ ?_ ?_
    · intro v
      change v ∈ U ∪ {x,y,z} ↔ v ∉ A ∧ v ∉ B
      rw [← hTU]
      exact hT v
    · intro v hv
      have hn : ¬ bad v := fun hb => hOffRegion v hb.1 (hW hv)
      simpa [p, hn] using hcW v hv
    · intro u hu v hv e ec er
      have hbuv : bad u ↔ bad v := by
        constructor
        · intro hb
          exact ⟨⟨hv, fun hvC => hb.1.2.1 (ec.mpr hvC),
            fun hvR => hb.1.2.2 (er.mpr hvR)⟩,
            fun hvE => hb.2 (hEstep hvE e.symm hb.1)⟩
        · intro hb
          exact ⟨⟨hu, fun huC => hb.1.2.1 (ec.mp huC),
            fun huR => hb.1.2.2 (er.mp huR)⟩,
            fun huE => hb.2 (hEstep huE e hb.1)⟩
      by_cases hb : bad u
      · simp [p, hb, hbuv.mp hb]
      · have hb' : ¬ bad v := fun hb' => hb (hbuv.mpr hb')
        simpa [p, hb, hb'] using hdPart u (hnotD u hu hb) v (hnotD v hv hb') e ec er
    · intro u hu v hv hvB e
      have huO : off u := by
        simpa [off, not_or] using (Finset.mem_compl.mp hu)
      have hvCR : v ∈ C ∪ R := by
        by_contra hn
        exact hv (Finset.mem_compl.mpr fun hv' => (mem_union.mp hv').elim hvB hn)
      obtain ⟨hs, hval⟩ := hcRegion v hvCR
      refine ⟨hs, ?_⟩
      intro hi he
      have hn : ¬ bad u := by
        intro hb
        exact hm (by simpa [p, hb, himage] using hi)
      have hpu : p u = d u := if_neg hn
      rw [hpu, himage] at hi
      rw [hpu] at he
      rcases hval with hval | hval
      · have hne : d v ≠ d u := (mem_union.mp hvCR).elim
          (fun hvC => hdC v hvC u huO.2.1 e.symm)
          (fun hvR => hdR v hvR u huO.2.2 e.symm)
        exact hne (he.trans hval).symm
      · exact hval (he ▸ hi)
  by_cases heq : g x = g z
  · obtain ⟨d, hdCa, hdRa, hma, hmb, hd, _, hdPart, hdC, hdR⟩ :=
      PaperFour.EqualRename.equal_rename G q A D U C R g (g x) (g z) a b h
        hq hab hah hbh hsmall hgC hgR heq ⟨hg, hgConst, hgPart, hGC, hGR⟩
    have hanti (u) (hu : u ∈ C) (v) (hv : v ∈ R) : ¬ G.graph.Adj u v := by
      intro e
      exact hGC u hu v (hRf v hv).2.1 e
        ((hgC u hu).trans (heq.trans (hgR v hv).symm))
    let c (v : Fin G.n) :=
      if v ∈ C then Equiv.swap a h (f v)
      else if v ∈ R then Equiv.swap b h (f v) else f v
    have hcC (v) (hv : v ∈ C) : c v = Equiv.swap a h (f v) := if_pos hv
    have hcR (v) (hv : v ∈ R) : c v = Equiv.swap b h (f v) := by
      simp [c, (hRf v hv).2.1, hv]
    have hcOff (v) (hv : off v) : c v = f v := by
      simp [c, hv.2.1, hv.2.2]
    have hcCrange (v) (hv : v ∈ C) : c v = h ∨ c v = a := by
      rcases (hCf v hv).2 with he | he
      · exact Or.inl (by rw [hcC v hv, he, Equiv.swap_apply_left])
      · exact Or.inr (by rw [hcC v hv, he, Equiv.swap_apply_right])
    have hcRrange (v) (hv : v ∈ R) : c v = h ∨ c v = b := by
      rcases (hRf v hv).2.2 with he | he
      · exact Or.inl (by rw [hcR v hv, he, Equiv.swap_apply_left])
      · exact Or.inr (by rw [hcR v hv, he, Equiv.swap_apply_right])
    have hcEdge (u v) (hu : u ∉ B) (hv : v ∉ B) (e : G.graph.Adj u v)
        (huCR : u ∈ C ∪ R) : c u ≠ c v := by
      rcases mem_union.mp huCR with huC | huR
      · by_cases hvC : v ∈ C
        · rw [hcC u huC, hcC v hvC]
          exact fun he => hf u hu v hv e ((Equiv.swap a h).injective he)
        by_cases hvR : v ∈ R
        · exact (hanti u huC v hvR e).elim
        intro he
        have hev : f v = c u := (hcOff v ⟨hv, hvC, hvR⟩).symm.trans he.symm
        have hp : f v = a ∨ f v = h :=
          (hcCrange u huC).elim (fun hh => Or.inr (hev.trans hh))
            (fun ha => Or.inl (hev.trans ha))
        exact hvC ((hC v).mpr (((hC u).mp huC).step e ⟨hv, hp⟩))
      · by_cases hvC : v ∈ C
        · exact (hanti v hvC u huR e.symm).elim
        by_cases hvR : v ∈ R
        · rw [hcR u huR, hcR v hvR]
          exact fun he => hf u hu v hv e ((Equiv.swap b h).injective he)
        intro he
        have hev : f v = c u := (hcOff v ⟨hv, hvC, hvR⟩).symm.trans he.symm
        have hp : f v = b ∨ f v = h :=
          (hcRrange u huR).elim (fun hh => Or.inr (hev.trans hh))
            (fun hb => Or.inl (hev.trans hb))
        exact hvR ((hR v).mpr (((hR u).mp huR).step e ⟨hv, hvC, hp⟩))
    have hc : good B c := by
      intro u hu v hv e
      by_cases huCR : u ∈ C ∪ R
      · exact hcEdge u v hu hv e huCR
      by_cases hvCR : v ∈ C ∪ R
      · exact (hcEdge v u hv hu e.symm hvCR).symm
      have ho (w : Fin G.n) (hw : w ∉ B) (hn : w ∉ C ∪ R) : off w :=
        ⟨hw, fun hwC => hn (mem_union.mpr (Or.inl hwC)),
          fun hwR => hn (mem_union.mpr (Or.inr hwR))⟩
      rw [hcOff u (ho u hu huCR), hcOff v (ho v hv hvCR)]
      exact hf u hu v hv e
    refine restore c d a hma hc hd hdPart hdC hdR
      (fun u hu => (hcOff u (hUoff u hu)).trans (hfU u hu)) (hOnW c d ?_ ?_ ?_) ?_
    · rw [hcC x hxC, hfx, Equiv.swap_apply_left, hdCa x hxC]
    · rw [hcC y hyC, hfy, Equiv.swap_apply_left, hdCa y hyC]
    · rw [hcR z hzR, hfz, Equiv.swap_apply_left, hdRa z hzR]
    · intro v hv
      rcases mem_union.mp hv with hvC | hvR
      · rcases hcCrange v hvC with he | he
        · exact ⟨by simpa only [he] using hsh, Or.inl (he.trans (hdCa v hvC).symm)⟩
        · exact ⟨by simpa only [he] using has.symm, Or.inr (by simpa only [he] using hma)⟩
      · rcases hcRrange v hvR with he | he
        · exact ⟨by simpa only [he] using hsh, Or.inl (he.trans (hdRa v hvR).symm)⟩
        · exact ⟨by simpa only [he] using hbs.symm, Or.inr (by simpa only [he] using hmb)⟩
  · obtain ⟨d, hdCa, hdRb, hm, hd, _, hdPart, hdC, hdR⟩ :=
      PaperFour.DistinctRename.distinct_rename G q A D U C R g (g x) (g z) a b h
        hq hab hah hbh hsmall hgC hgR heq ⟨hg, hgConst, hgPart, hGC, hGR⟩
    refine restore f d h hm hf hd hdPart hdC hdR hfU
      (hOnW f d (hfx.trans (hdCa x hxC).symm) (hfy.trans (hdCa y hyC).symm)
        (hfz.trans (hdRb z hzR).symm)) ?_
    intro v hv
    rcases mem_union.mp hv with hvC | hvR
    · rcases (hCf v hvC).2 with he | he
      · exact ⟨by simpa only [he] using has.symm, Or.inl (he.trans (hdCa v hvC).symm)⟩
      · exact ⟨by simpa only [he] using hsh, Or.inr (by simpa only [he] using hm)⟩
    · rcases (hRf v hvR).2.2 with he | he
      · exact ⟨by simpa only [he] using hbs.symm, Or.inl (he.trans (hdRb v hvR).symm)⟩
      · exact ⟨by simpa only [he] using hsh, Or.inr (by simpa only [he] using hm)⟩

end PaperFour.PaletteExcludeLowExposure

#print axioms PaperFour.PaletteExcludeLowExposure.palette_exclude_low_exposure
