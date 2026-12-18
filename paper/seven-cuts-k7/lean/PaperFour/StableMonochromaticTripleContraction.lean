import PaperFour.FixedContract
import PaperFour.Glue
import PaperFour.TripleDominate
import PaperFour.IntervalSwap

namespace PaperFour.StableMonochromaticTripleContraction
open C21 C21.Graph Finset
open scoped Classical
private theorem stableTriple_freshPalette_lt
    (G : Graph) (T A B U V M : Finset (Fin G.n)) (a y : Fin G.n)
    (f g : Fin G.n → Fin 6) (F : Finset (Fin 6))
    (hnc : ¬ G.graph.Colorable 6) (hsep : G.Separated A B)
    (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (hpart : T = U ∪ V ∪ {y}) (hUV : Disjoint U V)
    (hy : y ∉ U ∪ V) (hMT : M ∩ T = V)
    (hf : ∀ x ∈ A ∪ T, ∀ z ∈ A ∪ T, G.graph.Adj x z → f x ≠ f z)
    (hg : ∀ x ∉ A, ∀ z ∉ A, G.graph.Adj x z → g x ≠ g z)
    (hfU : ∀ u ∈ U, f u = 0) (hfV : ∀ v ∈ V, f v = 1)
    (hfy : f y = 2) (hgU : ∀ u ∈ U, g u ≠ g a)
    (hgV : ∀ v ∈ V, g v = g a) (hagy : g a ≠ g y)
    (h0 : 0 ∈ F) (hF : F ⊆ ({0, 3, 4, 5} : Finset (Fin 6)))
    (hM : ∀ x ∈ M, f x ≠ 2 ∧ f x ∉ F)
    (hflat : ∀ x ∈ (A ∪ T) \ insert y M, ∀ z ∈ (A ∪ T) \ insert y M,
      G.graph.Adj x z → g x = g z)
    (hedge : ∀ x ∈ (A ∪ T) \ insert y M, G.graph.Adj x y → g x ≠ g y) :
    F.card < ((U.image g).erase (g y)).card := by
  classical
  let R := (A ∪ T) \ insert y M
  let L := (U.image g).erase (g y)
  by_contra hn
  have hcard : Fintype.card (↑L : Type) ≤ Fintype.card (↑F : Type) := by
    simpa only [Fintype.card_coe] using
      (show L.card ≤ F.card from Nat.le_of_not_gt hn)
  let eL := Fintype.equivFin (↑L : Type)
  let eF := Fintype.equivFin (↑F : Type)
  let e (i : (↑L : Type)) : (↑F : Type) :=
    eF.symm ⟨(eL i).val, lt_of_lt_of_le (eL i).isLt hcard⟩
  have he : Function.Injective e := by
    intro i j hij
    apply eL.injective
    apply Fin.ext
    exact congrArg (fun t : Fin (Fintype.card (↑F : Type)) => t.val)
      (eF.symm.injective hij)
  let k (i : Fin 6) : Fin 6 :=
    if i = g y then 2 else if hi : i ∈ L then (e ⟨i, hi⟩).val else 0
  let p (i : Fin 6) : Fin 6 := if i = g a then 1 else k i
  have hk (i : Fin 6) (hi : i ≠ g y) : k i ∈ F := by
    by_cases h : i ∈ L
    · simpa only [k, if_neg hi, dif_pos h] using (e ⟨i, h⟩).property
    · simp [k, hi, h, h0]
  have hF1 : (1 : Fin 6) ∉ F := fun h =>
    (by decide : (1 : Fin 6) ∉ ({0, 3, 4, 5} : Finset (Fin 6))) (hF h)
  have hF2 : (2 : Fin 6) ∉ F := fun h =>
    (by decide : (2 : Fin 6) ∉ ({0, 3, 4, 5} : Finset (Fin 6))) (hF h)
  have hp1 (i : Fin 6) : p i = 1 ↔ i = g a := by
    by_cases hi : i = g a
    · simp [p, hi]
    · refine ⟨fun h => ?_, fun h => (hi h).elim⟩
      have hh : k i = 1 := by simpa [p, hi] using h
      by_cases hj : i = g y
      · have h21 : (2 : Fin 6) = 1 := by simpa only [k, if_pos hj] using hh
        exact ((by decide : (2 : Fin 6) ≠ 1) h21).elim
      · exact (hF1 (hh ▸ hk i hj)).elim
  have hp2 (i : Fin 6) : p i = 2 ↔ i = g y := by
    by_cases hi : i = g a
    · rw [show p i = 1 from if_pos hi]
      exact ⟨fun h => ((by decide : (1 : Fin 6) ≠ 2) h).elim,
        fun h => (hagy (hi.symm.trans h)).elim⟩
    · by_cases hj : i = g y
      · have hp : p i = 2 := by simp only [p, if_neg hi, k, if_pos hj]
        exact ⟨fun _ => hj, fun _ => hp⟩
      · refine ⟨fun h => ?_, fun h => (hj h).elim⟩
        have hh : k i = 2 := by simpa [p, hi] using h
        exact (hF2 (hh ▸ hk i hj)).elim
  have hL (x : Fin G.n) (hx : x ∈ T) (hxa : g x ≠ g a) (hxy : g x ≠ g y) :
      g x ∈ L := by
    rw [hpart] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hu | hv
      · exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_image.mpr ⟨x, hu, rfl⟩⟩
      · exact (hxa (hgV x hv)).elim
    · exact (hxy (congrArg g (Finset.mem_singleton.mp hx))).elim
  have hpInj (x z : Fin G.n) (hx : x ∈ T) (hz : z ∈ T)
      (h : p (g x) = p (g z)) : g x = g z := by
    by_cases hxa : g x = g a
    · exact hxa.trans ((hp1 _).mp (h.symm.trans ((hp1 _).mpr hxa))).symm
    by_cases hxy : g x = g y
    · exact hxy.trans ((hp2 _).mp (h.symm.trans ((hp2 _).mpr hxy))).symm
    have hza : g z ≠ g a := fun hz' => hxa ((hp1 _).mp (h.trans ((hp1 _).mpr hz')))
    have hzy : g z ≠ g y := fun hz' => hxy ((hp2 _).mp (h.trans ((hp2 _).mpr hz')))
    have hxL := hL x hx hxa hxy
    have hzL := hL z hz hza hzy
    have hh : (e ⟨g x, hxL⟩).val = (e ⟨g z, hzL⟩).val := by
      simpa [p, k, hxa, hza, hxy, hzy, hxL, hzL] using h
    exact congrArg Subtype.val (he (Subtype.ext hh))
  let d (x : Fin G.n) : Fin 6 :=
    if x ∈ R then (Equiv.swap 0 (k (g x))) (f x) else f x
  have hdIn (x : Fin G.n) (hx : x ∈ R) :
      d x = (Equiv.swap 0 (k (g x))) (f x) := by simp [d, hx]
  have hdOut (x : Fin G.n) (hx : x ∉ R) : d x = f x := by simp [d, hx]
  have hcross (x z : Fin G.n) (hx : x ∈ R) (hzD : z ∈ A ∪ T)
      (hz : z ∉ R) (hxz : G.graph.Adj x z) : d x ≠ d z := by
    have hzI : z ∈ insert y M := by
      by_contra h
      exact hz (Finset.mem_sdiff.mpr ⟨hzD, h⟩)
    have hfix : (Equiv.swap 0 (k (g x))) (f z) = f z := by
      apply Equiv.swap_apply_of_ne_of_ne
      · rcases Finset.mem_insert.mp hzI with hzy | hzM
        · rw [hzy, hfy]
          decide
        · intro h
          exact (hM z hzM).2 (h.symm ▸ h0)
      · rcases Finset.mem_insert.mp hzI with hzy | hzM
        · rw [hzy, hfy]
          intro h
          exact hF2 (h.symm ▸ hk _ (hedge x hx (hzy ▸ hxz)))
        · by_cases hxy : g x = g y
          · simpa only [k, if_pos hxy] using (hM z hzM).1
          · intro h
            exact (hM z hzM).2 (h.symm ▸ hk _ hxy)
    rw [hdIn x hx, hdOut z hz]
    intro h
    exact hf x (Finset.mem_sdiff.mp hx).1 z hzD hxz
      ((Equiv.swap 0 (k (g x))).injective (h.trans hfix.symm))
  have hD (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
    by_cases h : x ∈ A
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr ((hT x).mpr ⟨h, hx⟩))
  have hdProper : ∀ x ∉ B, ∀ z ∉ B, G.graph.Adj x z → d x ≠ d z := by
    intro x hxB z hzB hxz
    by_cases hx : x ∈ R
    · by_cases hz : z ∈ R
      · rw [hdIn x hx, hdIn z hz, ← hflat x hx z hz hxz]
        exact fun h => hf x (hD x hxB) z (hD z hzB) hxz
          ((Equiv.swap 0 (k (g x))).injective h)
      · exact hcross x z hx (hD z hzB) hz hxz
    · by_cases hz : z ∈ R
      · exact (hcross z x hz (hD x hxB) hx hxz.symm).symm
      · rw [hdOut x hx, hdOut z hz]
        exact hf x (hD x hxB) z (hD z hzB) hxz
  have hdT (x : Fin G.n) (hxT : x ∈ T) : d x = p (g x) := by
    have hxD : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inr hxT)
    have hx : x ∈ U ∪ V ∪ {y} := hpart ▸ hxT
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hu | hv
      · have hxy : x ≠ y := by
          intro h
          exact hy (Finset.mem_union.mpr (Or.inl (h ▸ hu)))
        have hxM : x ∉ M := by
          intro hm
          have hv' : x ∈ V := hMT ▸ Finset.mem_inter.mpr ⟨hm, hxT⟩
          exact Finset.disjoint_left.mp hUV hu hv'
        have hxR : x ∈ R := Finset.mem_sdiff.mpr
          ⟨hxD, fun h => (Finset.mem_insert.mp h).elim hxy hxM⟩
        rw [hdIn x hxR, hfU x hu, Equiv.swap_apply_left]
        simp [p, hgU x hu]
      · have hm : x ∈ M := by
          have hh : x ∈ M ∩ T := hMT.symm ▸ hv
          exact (Finset.mem_inter.mp hh).1
        rw [hdOut x (fun h => (Finset.mem_sdiff.mp h).2
          (Finset.mem_insert.mpr (Or.inr hm))), hfV x hv]
        exact ((hp1 _).mpr (hgV x hv)).symm
    · have hxy := Finset.mem_singleton.mp hx
      subst x
      rw [hdOut y (fun h => (Finset.mem_sdiff.mp h).2
        (Finset.mem_insert.mpr (Or.inl rfl))), hfy]
      exact ((hp2 _).mpr rfl).symm
  apply hnc
  apply PaperFour.Glue.partition_glue G 6 A B d g hsep hdProper hg
  intro x hxA hxB z hzA hzB
  have hx := (hT x).mpr ⟨hxA, hxB⟩
  have hz := (hT z).mpr ⟨hzA, hzB⟩
  rw [hdT x hx, hdT z hz]
  exact ⟨hpInj x z hx hz, congrArg p⟩
private theorem stableTriple_finish
    (G : Graph) (T A B U V M : Finset (Fin G.n)) (a y : Fin G.n)
    (f g : Fin G.n → Fin 6) (F : Finset (Fin 6))
    (hnc : ¬ G.graph.Colorable 6) (hsep : G.Separated A B)
    (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (hpart : T = U ∪ V ∪ {y}) (hUV : Disjoint U V)
    (hy : y ∉ U ∪ V) (hUcard : U.card = 3) (hVcard : V.card = 3)
    (hα : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hf : ∀ x ∈ A ∪ T, ∀ z ∈ A ∪ T, G.graph.Adj x z → f x ≠ f z)
    (hfU : ∀ u ∈ U, f u = 0) (hfV : ∀ v ∈ V, f v = 1)
    (hfy : f y = 2) (hMT : M ∩ T = V)
    (h0 : 0 ∈ F) (hF : F ⊆ ({0, 3, 4, 5} : Finset (Fin 6)))
    (hFcard : 2 ≤ F.card) (hM : ∀ x ∈ M, f x ≠ 2 ∧ f x ∉ F)
    (hg : ∀ x ∉ A, ∀ z ∉ A, G.graph.Adj x z → g x ≠ g z)
    (hgM : ∀ x ∈ M, g x = g a)
    (hgFront : ∀ x ∈ M, ∀ z ∉ M, G.graph.Adj x z → g x ≠ g z)
    (hflat : ∀ x ∈ (A ∪ T) \ insert y M, ∀ z ∈ (A ∪ T) \ insert y M,
      G.graph.Adj x z → g x = g z)
    (hedge : ∀ x ∈ (A ∪ T) \ insert y M, G.graph.Adj x y → g x ≠ g y) :
    let R := (A ∪ T) \ insert y M
    let C := fun u => R.filter (fun x => Within G.graph (fun w => w ∈ R) u x)
    F.card = 2 ∧ (U.image C).card = 3 ∧
      (∀ x ∈ B ∪ T, ∀ z ∈ B ∪ T, G.graph.Adj x z → g x ≠ g z) ∧
      (∀ v ∈ V, g v = g a) ∧ g y ≠ g a ∧
      Set.InjOn g (↑U : Set (Fin G.n)) ∧
      ∀ u ∈ U, g u ≠ g a ∧ g u ≠ g y := by
  classical
  dsimp only
  have hUT : U ⊆ T := by
    intro x hx
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
  have hVT : V ⊆ T := by
    intro x hx
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  have hyT : y ∈ T := by
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  have hVInd : G.graph.IsIndepSet (↑V : Set (Fin G.n)) := by
    intro x hx z hz _ hxz
    exact hf x (Finset.mem_union.mpr (Or.inr (hVT hx)))
      z (Finset.mem_union.mpr (Or.inr (hVT hz))) hxz
      ((hfV x hx).trans (hfV z hz).symm)
  have hVM : V ⊆ M := by
    intro v hv
    have hv' : v ∈ M ∩ T := hMT.symm ▸ hv
    exact (Finset.mem_inter.mp hv').1
  have hAway (x : Fin G.n) (hx : x ∈ T) (hxV : x ∉ V) : g x ≠ g a := by
    obtain ⟨v, hv, hxv⟩ :=
      PaperFour.TripleDominate.triple_dominates G T hα V hVT hVcard hVInd
        x (Finset.mem_sdiff.mpr ⟨hx, hxV⟩)
    have hxM : x ∉ M := by
      intro hm
      exact hxV (hMT ▸ Finset.mem_inter.mpr ⟨hm, hx⟩)
    intro heq
    exact hgFront v (hVM hv) x hxM hxv.symm ((hgM v (hVM hv)).trans heq.symm)
  have hgU (u : Fin G.n) (hu : u ∈ U) : g u ≠ g a :=
    hAway u (hUT hu) (fun hv => Finset.disjoint_left.mp hUV hu hv)
  have hgy : g y ≠ g a :=
    hAway y hyT (fun hv => hy (Finset.mem_union.mpr (Or.inr hv)))
  have hgV (v : Fin G.n) (hv : v ∈ V) : g v = g a := hgM v (hVM hv)
  have hlt := stableTriple_freshPalette_lt G T A B U V M a y f g F hnc hsep hT
    hpart hUV hy hMT hf hg hfU hfV hfy hgU hgV hgy.symm h0 hF hM hflat hedge
  have hErase : ((U.image g).erase (g y)).card ≤ (U.image g).card := by
    apply Finset.card_le_card
    intro i hi
    exact (Finset.mem_erase.mp hi).2
  have hImage : (U.image g).card ≤ U.card := Finset.card_image_le
  have hFtwo : F.card = 2 := by omega
  have hImageThree : (U.image g).card = 3 := by omega
  have hgyImage : g y ∉ U.image g := by
    intro h
    have hEraseEq := Finset.card_erase_of_mem h
    omega
  have hInj : Set.InjOn g (↑U : Set (Fin G.n)) :=
    Finset.card_image_iff.mp (hImageThree.trans hUcard.symm)
  let R := (A ∪ T) \ insert y M
  let C := fun u => R.filter (fun x => Within G.graph (fun w => w ∈ R) u x)
  have hUR : U ⊆ R := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr (hUT hx)), ?_⟩
    intro hi
    rcases Finset.mem_insert.mp hi with hxy | hm
    · exact hy (Finset.mem_union.mpr (Or.inl (hxy ▸ hx)))
    · have hv : x ∈ V := hMT ▸ Finset.mem_inter.mpr ⟨hm, hUT hx⟩
      exact Finset.disjoint_left.mp hUV hx hv
  have hReach {x z : Fin G.n} (p : Within G.graph (fun w => w ∈ R) x z) :
      g x = g z := by
    induction p with
    | refl => rfl
    | step q e hz ih => exact ih.trans (hflat _ q.finish _ hz e)
  have hCInj : Set.InjOn C (↑U : Set (Fin G.n)) := by
    intro x hx z hz heq
    have hxC : x ∈ C x := Finset.mem_filter.mpr ⟨hUR hx, Within.refl (hUR hx)⟩
    have hxC' : x ∈ C z := heq ▸ hxC
    exact hInj hx hz (hReach (Finset.mem_filter.mp hxC').2).symm
  have hCcard : (U.image C).card = 3 :=
    (Finset.card_image_iff.mpr hCInj).trans hUcard
  have hOutsideA (x : Fin G.n) (hx : x ∈ B ∪ T) : x ∉ A := by
    rcases Finset.mem_union.mp hx with hb | ht
    · exact fun ha => Finset.disjoint_left.mp hsep.1 ha hb
    · exact ((hT x).mp ht).1
  refine ⟨hFtwo, hCcard, ?_, hgV, hgy, hInj, ?_⟩
  · intro x hx z hz hxz
    exact hg x (hOutsideA x hx) z (hOutsideA z hz) hxz
  · intro u hu
    refine ⟨hgU u hu, fun h => hgyImage ?_⟩
    exact Finset.mem_image.mpr ⟨u, hu, h⟩
private theorem stableTriple_contract_of_critical
    (G : Graph) (T A B U V M : Finset (Fin G.n)) (a y : Fin G.n)
    (f : Fin G.n → Fin 6)
    (hcrit : Paper2.MinorMinimalNonSixColourable G.graph)
    (hsep : G.Separated A B) (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (hpart : T = U ∪ V ∪ {y}) (hy : y ∉ U ∪ V)
    (hVcard : V.card = 3) (ha : a ∈ V)
    (hα : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hf : ∀ x ∈ A ∪ T, ∀ z ∈ A ∪ T, G.graph.Adj x z → f x ≠ f z)
    (hfU : ∀ x ∈ U, f x = 0) (hfV : ∀ x ∈ V, f x = 1)
    (hMD : M ⊆ A ∪ T) (hMT : M ∩ T = V)
    (hWithin : ∀ x ∈ M, ∀ z ∈ M, Within G.graph (fun w => w ∈ M) x z)
    (hM0 : ∀ x ∈ M, f x ≠ 0) :
    let R := (A ∪ T) \ insert y M
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∉ A, ∀ z ∉ A, G.graph.Adj x z → g x ≠ g z) ∧
      (∀ x ∈ M, g x = g a) ∧
      (∀ x ∈ M, ∀ z ∉ M, G.graph.Adj x z → g x ≠ g z) ∧
      (∀ x ∈ R, ∀ z ∈ R, G.graph.Adj x z → g x = g z) ∧
      (∀ x ∈ R, G.graph.Adj x y → f x = 0 → g x ≠ g y) := by
  classical
  let X : Set (Fin G.n) := (↑(A ∪ T) : Set (Fin G.n)) \ {y}
  let Y : Set (Fin G.n) := {x | x ∉ A ∨ (x ∈ A ∪ T ∧ f x = 0)}
  let R := (A ∪ T) \ insert y M
  have hVT : V ⊆ T := by
    intro x hx
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  have hyT : y ∈ T := by
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  have hyA : y ∉ A := ((hT y).mp hyT).1
  have hVM (x : Fin G.n) (hx : x ∈ V) : x ∈ M := by
    have hh : x ∈ M ∩ T := hMT.symm ▸ hx
    exact (Finset.mem_inter.mp hh).1
  have haM := hVM a ha
  have hCX : (↑M : Set (Fin G.n)) ⊆ X := by
    intro x hx
    refine ⟨hMD hx, ?_⟩
    intro hxy
    have heq : x = y := hxy
    subst x
    have hv : y ∈ V := hMT ▸ Finset.mem_inter.mpr ⟨hx, hyT⟩
    exact hy (Finset.mem_union.mpr (Or.inr hv))
  have hIndAdj (x z : Fin G.n) (hx : x ∈ M) (hz : z ∈ M)
      (e : G.graph.Adj x z) :
      (SimpleGraph.induce (↑M : Set (Fin G.n)) G.graph).Adj ⟨x, hx⟩ ⟨z, hz⟩ := e
  have hLift {x z : Fin G.n} (p : Within G.graph (fun w => w ∈ M) x z) :
      ∀ (hx : x ∈ M) (hz : z ∈ M),
        (SimpleGraph.induce (↑M : Set (Fin G.n)) G.graph).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
    induction p with
    | refl =>
        intro hx hz
        exact ⟨.nil⟩
    | step q e hw ih =>
        intro hx hz
        obtain ⟨p⟩ := ih hx q.finish
        exact ⟨p.append (.cons (hIndAdj _ _ q.finish hz e) .nil)⟩
  have hpre : (SimpleGraph.induce (↑M : Set (Fin G.n)) G.graph).Preconnected := by
    intro x z
    exact hLift (hWithin x.val x.property z.val z.property) x.property z.property
  have hconn : (SimpleGraph.induce (↑M : Set (Fin G.n)) G.graph).Connected := by
    letI hn : Nonempty (↑(↑M : Set (Fin G.n))) := ⟨⟨a, haM⟩⟩
    first
    | exact hpre
    | exact SimpleGraph.Connected.mk hpre
    | exact SimpleGraph.Connected.mk hpre hn
    | exact ⟨hpre, hn⟩
    | exact ⟨hn, hpre⟩
    | exact ⟨hpre⟩
    | constructor <;> assumption
    | exact?
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ V, b ≠ a := by
    by_contra h
    have hs : V ⊆ ({a} : Finset (Fin G.n)) := by
      intro x hx
      apply Finset.mem_singleton.mpr
      by_contra hxa
      exact h ⟨x, hx, hxa⟩
    have hh := Finset.card_le_card hs
    simp [hVcard] at hh
  have hT_of_D (x : Fin G.n) (hx : x ∈ A ∪ T) (hn : x ∉ A) : x ∈ T := by
    rcases Finset.mem_union.mp hx with h | h
    · exact (hn h).elim
    · exact h
  have hColorM (x : Fin G.n) (hx : x ∈ Y ∩ (↑M : Set (Fin G.n))) :
      f x = 1 := by
    rcases hx with ⟨hxY, hxM⟩
    rcases hxY with hxA | ⟨_, hfx⟩
    · have hxT := hT_of_D x (hMD hxM) hxA
      exact hfV x (hMT ▸ Finset.mem_inter.mpr ⟨hxM, hxT⟩)
    · exact (hM0 x hxM hfx).elim
  have hColorX (x : Fin G.n) (hx : x ∈ Y ∩ (X \ (↑M : Set (Fin G.n)))) :
      f x = 0 := by
    rcases hx with ⟨hxY, ⟨hxD, hxy⟩, hxM⟩
    rcases hxY with hxA | ⟨_, hfx⟩
    · have hxT := hT_of_D x hxD hxA
      rw [hpart] at hxT
      rcases Finset.mem_union.mp hxT with hUV | hs
      · rcases Finset.mem_union.mp hUV with hu | hv
        · exact hfU x hu
        · exact (hxM (hVM x hv)).elim
      · exact (hxy (Finset.mem_singleton.mp hs)).elim
    · exact hfx
  have hIndM : G.graph.IsIndepSet (Y ∩ (↑M : Set (Fin G.n))) := by
    intro x hx z hz _ e
    exact hf x (hMD hx.2) z (hMD hz.2) e ((hColorM x hx).trans (hColorM z hz).symm)
  have hIndX : G.graph.IsIndepSet (Y ∩ (X \ (↑M : Set (Fin G.n)))) := by
    intro x hx z hz _ e
    exact hf x hx.2.1.1 z hz.2.1.1 e ((hColorX x hx).trans (hColorX z hz).symm)
  obtain ⟨g, hgM, hgX, hgFront, hgY⟩ :=
    Paper2.ExtMader.sixColourable_after_component_contractions
      hcrit hCX hconn haM (hVM b hb) (Ne.symm hba) hIndM hIndX
  have hR (x : Fin G.n) (hx : x ∈ R) : x ∈ X \ (↑M : Set (Fin G.n)) := by
    obtain ⟨hxD, hxI⟩ := Finset.mem_sdiff.mp hx
    exact ⟨⟨hxD, fun h => hxI (Finset.mem_insert.mpr (Or.inl h))⟩,
      fun h => hxI (Finset.mem_insert.mpr (Or.inr h))⟩
  have hproper (x : Fin G.n) (hx : x ∉ A) (z : Fin G.n) (hz : z ∉ A)
      (e : G.graph.Adj x z) : g x ≠ g z :=
    hgY x (Or.inl hx) z (Or.inl hz) e
  have hVInd : G.graph.IsIndepSet (↑V : Set (Fin G.n)) := by
    intro x hx z hz _ e
    exact hf x (Finset.mem_union.mpr (Or.inr (hVT hx)))
      z (Finset.mem_union.mpr (Or.inr (hVT hz))) e
      ((hfV x hx).trans (hfV z hz).symm)
  obtain ⟨v, hv, hyv⟩ :=
    PaperFour.TripleDominate.triple_dominates G T hα V hVT hVcard hVInd
      y (Finset.mem_sdiff.mpr ⟨hyT, fun h => hy (Finset.mem_union.mpr (Or.inr h))⟩)
  have hgy : g y ≠ g a := by
    intro h
    exact hproper y hyA v ((hT v).mp (hVT hv)).1 hyv
      (h.trans (hgM v (hVM v hv) a haM).symm)
  refine ⟨g, hproper, fun x hx => hgM x hx a haM, ?_, ?_, ?_⟩
  · intro x hx z hz e
    by_cases hzy : z = y
    · subst z
      exact fun h => hgy (h.symm.trans (hgM x hx a haM))
    by_cases hzD : z ∈ A ∪ T
    · exact hgFront x hx z ⟨⟨hzD, hzy⟩, hz⟩ e
    · have hzA : z ∉ A := fun h => hzD (Finset.mem_union.mpr (Or.inl h))
      have hzB : z ∈ B := by
        by_contra hn
        exact hzD (Finset.mem_union.mpr (Or.inr ((hT z).mpr ⟨hzA, hn⟩)))
      have hxA : x ∉ A := fun h => hsep.2 x h z hzB e
      exact hproper x hxA z hzA e
  · intro x hx z hz e
    exact hgX x (hR x hx) z (hR z hz) e
  · intro x hx e hfx
    exact hgY x (Or.inr ⟨(Finset.mem_sdiff.mp hx).1, hfx⟩) y (Or.inl hyA) e
private theorem stableTriple_glue_prescriptions
    (G : Graph) (T A B U V M : Finset (Fin G.n)) (a y : Fin G.n)
    (f g : Fin G.n → Fin 6) (F : Finset (Fin 6)) (p : Fin 6 → Fin 6)
    (hsep : G.Separated A B) (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (hpart : T = U ∪ V ∪ {y}) (hUV : Disjoint U V)
    (hy : y ∉ U ∪ V) (hMT : M ∩ T = V)
    (hf : ∀ x ∈ A ∪ T, ∀ z ∈ A ∪ T, G.graph.Adj x z → f x ≠ f z)
    (hg : ∀ x ∉ A, ∀ z ∉ A, G.graph.Adj x z → g x ≠ g z)
    (hfU : ∀ u ∈ U, f u = 0) (hfV : ∀ v ∈ V, f v = 1)
    (hfy : f y = 2) (hgU : ∀ u ∈ U, g u ≠ g a)
    (hgV : ∀ v ∈ V, g v = g a) (hagy : g a ≠ g y)
    (h0 : 0 ∈ F) (h2 : (2 : Fin 6) ∉ F)
    (hM : ∀ x ∈ M, f x ≠ 2 ∧ f x ∉ F)
    (hpa : p (g a) = 1) (hpy : p (g y) = 2)
    (hpF : ∀ i, i ≠ g a → i ≠ g y → p i ∈ F)
    (hpInj : Set.InjOn p (↑(T.image g) : Set (Fin 6)))
    (hflat : ∀ x ∈ (A ∪ T) \ insert y M, ∀ z ∈ (A ∪ T) \ insert y M,
      G.graph.Adj x z → g x = g z)
    (hedge : ∀ x ∈ (A ∪ T) \ insert y M, G.graph.Adj x y → f x = 0 → g x ≠ g y) :
    G.graph.Colorable 6 := by
  classical
  let R := (A ∪ T) \ insert y M
  let k (i : Fin 6) : Fin 6 := if i = g a then 0 else p i
  have hky : k (g y) = 2 := by simp [k, hagy.symm, hpy]
  have hkF (i : Fin 6) (hi : i ≠ g y) : k i ∈ F := by
    by_cases h : i = g a
    · simp [k, h, h0]
    · simpa [k, h] using hpF i h hi
  let d (x : Fin G.n) : Fin 6 :=
    if x ∈ R then (Equiv.swap 0 (k (g x))) (f x) else f x
  have hdIn (x : Fin G.n) (hx : x ∈ R) :
      d x = (Equiv.swap 0 (k (g x))) (f x) := by simp [d, hx]
  have hdOut (x : Fin G.n) (hx : x ∉ R) : d x = f x := by simp [d, hx]
  have hD (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
    by_cases ha : x ∈ A
    · exact Finset.mem_union.mpr (Or.inl ha)
    · exact Finset.mem_union.mpr (Or.inr ((hT x).mpr ⟨ha, hx⟩))
  have hcross (x z : Fin G.n) (hx : x ∈ R) (hzD : z ∈ A ∪ T)
      (hz : z ∉ R) (e : G.graph.Adj x z) : d x ≠ d z := by
    have hzI : z ∈ insert y M := by
      by_contra hn
      exact hz (Finset.mem_sdiff.mpr ⟨hzD, hn⟩)
    rw [hdIn x hx, hdOut z hz]
    have hne := hf x (Finset.mem_sdiff.mp hx).1 z hzD e
    by_cases hxy : g x = g y
    · rw [hxy, hky]
      rcases Finset.mem_insert.mp hzI with hzy | hzM
      · subst z
        rw [hfy]
        intro h
        have hx0 : f x = 0 := (Equiv.swap (0 : Fin 6) 2).injective
          (h.trans (Equiv.swap_apply_left (0 : Fin 6) 2).symm)
        exact hedge x hx e hx0 hxy
      · have hfix : (Equiv.swap 0 2) (f z) = f z :=
          Equiv.swap_apply_of_ne_of_ne
            (fun h => (hM z hzM).2 (h.symm ▸ h0)) (hM z hzM).1
        exact fun h => hne ((Equiv.swap 0 2).injective (h.trans hfix.symm))
    · have ht := hkF (g x) hxy
      have hfix : (Equiv.swap 0 (k (g x))) (f z) = f z := by
        apply Equiv.swap_apply_of_ne_of_ne
        · rcases Finset.mem_insert.mp hzI with hzy | hzM
          · rw [hzy, hfy]
            decide
          · exact fun h => (hM z hzM).2 (h.symm ▸ h0)
        · rcases Finset.mem_insert.mp hzI with hzy | hzM
          · rw [hzy, hfy]
            exact fun h => h2 (h.symm ▸ ht)
          · exact fun h => (hM z hzM).2 (h.symm ▸ ht)
      exact fun h => hne ((Equiv.swap 0 (k (g x))).injective (h.trans hfix.symm))
  have hdProper : ∀ x ∉ B, ∀ z ∉ B, G.graph.Adj x z → d x ≠ d z := by
    intro x hxB z hzB e
    by_cases hx : x ∈ R
    · by_cases hz : z ∈ R
      · rw [hdIn x hx, hdIn z hz, ← hflat x hx z hz e]
        exact fun h => hf x (hD x hxB) z (hD z hzB) e
          ((Equiv.swap 0 (k (g x))).injective h)
      · exact hcross x z hx (hD z hzB) hz e
    · by_cases hz : z ∈ R
      · exact (hcross z x hz (hD x hxB) hx e.symm).symm
      · rw [hdOut x hx, hdOut z hz]
        exact hf x (hD x hxB) z (hD z hzB) e
  have hdT (x : Fin G.n) (hxT : x ∈ T) : d x = p (g x) := by
    have hx : x ∈ U ∪ V ∪ {y} := hpart ▸ hxT
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hu | hv
      · have hxR : x ∈ R := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxT), ?_⟩
          intro hi
          rcases Finset.mem_insert.mp hi with hxy | hm
          · exact hy (Finset.mem_union.mpr (Or.inl (hxy ▸ hu)))
          · have hv' : x ∈ V := hMT ▸ Finset.mem_inter.mpr ⟨hm, hxT⟩
            exact Finset.disjoint_left.mp hUV hu hv'
        rw [hdIn x hxR, hfU x hu, Equiv.swap_apply_left]
        simp [k, hgU x hu]
      · have hm : x ∈ M := by
          have hi : x ∈ M ∩ T := hMT.symm ▸ hv
          exact (Finset.mem_inter.mp hi).1
        rw [hdOut x (fun h => (Finset.mem_sdiff.mp h).2
          (Finset.mem_insert.mpr (Or.inr hm))), hfV x hv, hgV x hv, hpa]
    · have hxy := Finset.mem_singleton.mp hx
      subst x
      rw [hdOut y (fun h => (Finset.mem_sdiff.mp h).2
        (Finset.mem_insert.mpr (Or.inl rfl))), hfy, hpy]
  apply PaperFour.Glue.partition_glue G 6 A B d g hsep hdProper hg
  intro x hxA hxB z hzA hzB
  have hx := (hT x).mpr ⟨hxA, hxB⟩
  have hz := (hT z).mpr ⟨hzA, hzB⟩
  rw [hdT x hx, hdT z hz]
  exact ⟨hpInj (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (Finset.mem_image.mpr ⟨z, hz, rfl⟩), congrArg p⟩
theorem stable_monochromatic_triple_contraction : ∀ (G : Graph) (T A B U V M : Finset (Fin G.n)) (a y : Fin G.n) (f : Fin G.n → Fin 6) (F : Finset (Fin 6)), let D := A ∪ T; let proper := fun (E : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ x ∈ E ∪ T, ∀ x' ∈ E ∪ T, G.graph.Adj x x' → g x ≠ g x'; let C := fun u => (D \ insert y M).filter (fun x => Within G.graph (fun w => w ∈ D \ insert y M) u x); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → T = U ∪ V ∪ {y} → Disjoint U V → y ∉ U ∪ V → U.card = 3 → V.card = 3 → a ∈ V → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper A f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → M ⊆ D → M ∩ T = V → (∀ x ∈ M, ∀ x' ∈ M, Within G.graph (fun w => w ∈ M) x x') → 0 ∈ F → F ⊆ ({0,3,4,5} : Finset (Fin 6)) → 2 ≤ F.card → (∀ x ∈ M, f x ≠ 2 ∧ f x ∉ F) → F.card = 2 ∧ (U.image C).card = 3 ∧ ∃ g : Fin G.n → Fin 6, proper B g ∧ (∀ v ∈ V, g v = g a) ∧ g y ≠ g a ∧ Set.InjOn g (↑U : Set (Fin G.n)) ∧ ∀ u ∈ U, g u ≠ g a ∧ g u ≠ g y := by
  classical
  intro G T A B U V M a y f F
  dsimp only
  intro hc hsep hT hpart hUV hy hUcard hVcard ha hα hf hfU hfV hfy hMD hMT
    hWithin h0 hF hFcard hM
  have hcrit : Paper2.MinorMinimalNonSixColourable G.graph := by
    first
    | exact hc
    | apply (C21.Graph.critical_iff_paper2 G).mp
      first
      | exact hc
      | unfold SevenColour.CriticalAt at hc
        unfold C21.Graph.Critical
        exact hc
      | exact?
    | exact?
  have hnc : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hc.1
    | exact?
  obtain ⟨g, hg, hgM, hgFront, hflat, hedge⟩ :=
    stableTriple_contract_of_critical G T A B U V M a y f hcrit hsep hT hpart hy
      hVcard ha hα hf hfU hfV hMD hMT hWithin
      (fun x hx h => (hM x hx).2 (h.symm ▸ h0))
  have hUT : U ⊆ T := by
    intro x hx
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
  have hVT : V ⊆ T := by
    intro x hx
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  have hyT : y ∈ T := by
    rw [hpart]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
  have hVInd : G.graph.IsIndepSet (↑V : Set (Fin G.n)) := by
    intro x hx z hz _ e
    exact hf x (Finset.mem_union.mpr (Or.inr (hVT hx)))
      z (Finset.mem_union.mpr (Or.inr (hVT hz))) e
      ((hfV x hx).trans (hfV z hz).symm)
  have hVM (v : Fin G.n) (hv : v ∈ V) : v ∈ M := by
    have hh : v ∈ M ∩ T := hMT.symm ▸ hv
    exact (Finset.mem_inter.mp hh).1
  have hgV (v : Fin G.n) (hv : v ∈ V) : g v = g a := hgM v (hVM v hv)
  have hAway (x : Fin G.n) (hx : x ∈ T) (hxV : x ∉ V) : g x ≠ g a := by
    obtain ⟨v, hv, e⟩ :=
      PaperFour.TripleDominate.triple_dominates G T hα V hVT hVcard hVInd
        x (Finset.mem_sdiff.mpr ⟨hx, hxV⟩)
    have hxM : x ∉ M := fun hm => hxV (hMT ▸ Finset.mem_inter.mpr ⟨hm, hx⟩)
    intro heq
    exact hgFront v (hVM v hv) x hxM e.symm ((hgV v hv).trans heq.symm)
  have hgU (u : Fin G.n) (hu : u ∈ U) : g u ≠ g a :=
    hAway u (hUT hu) (fun hv => Finset.disjoint_left.mp hUV hu hv)
  have hgy : g y ≠ g a :=
    hAway y hyT (fun hv => hy (Finset.mem_union.mpr (Or.inr hv)))
  have hF1 : (1 : Fin 6) ∉ F := fun h =>
    (by decide : (1 : Fin 6) ∉ ({0, 3, 4, 5} : Finset (Fin 6))) (hF h)
  have hF2 : (2 : Fin 6) ∉ F := fun h =>
    (by decide : (2 : Fin 6) ∉ ({0, 3, 4, 5} : Finset (Fin 6))) (hF h)
  let L := (U.image g).erase (g y)
  have hL (i : Fin 6) (hi : i ∈ T.image g) (hia : i ≠ g a) (hiy : i ≠ g y) :
      i ∈ L := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hi
    rw [hpart] at hx
    rcases Finset.mem_union.mp hx with huv | hy'
    · rcases Finset.mem_union.mp huv with hu | hv
      · exact Finset.mem_erase.mpr ⟨hiy, Finset.mem_image.mpr ⟨x, hu, he⟩⟩
      · exact (hia (he.symm.trans (hgV x hv))).elim
    · exact (hiy (he.symm.trans (congrArg g (Finset.mem_singleton.mp hy')))).elim
  have hlt : F.card < L.card := by
    by_contra hn
    have hcLF : Fintype.card (↑L : Type) ≤ Fintype.card (↑F : Type) := by
      simpa only [Fintype.card_coe] using (Nat.le_of_not_gt hn)
    let eL := Fintype.equivFin (↑L : Type)
    let eF := Fintype.equivFin (↑F : Type)
    let e (i : (↑L : Type)) : (↑F : Type) :=
      eF.symm ⟨(eL i).val, lt_of_lt_of_le (eL i).isLt hcLF⟩
    have he : Function.Injective e := by
      intro i j h
      apply eL.injective
      apply Fin.ext
      exact congrArg (fun z : Fin (Fintype.card (↑F : Type)) => z.val)
        (eF.symm.injective h)
    let p (i : Fin 6) : Fin 6 :=
      if i = g a then 1 else if i = g y then 2 else
        if hi : i ∈ L then (e ⟨i, hi⟩).val else 0
    have hpa : p (g a) = 1 := by simp [p]
    have hpy : p (g y) = 2 := by simp [p, hgy]
    have hpF (i : Fin 6) (hia : i ≠ g a) (hiy : i ≠ g y) : p i ∈ F := by
      by_cases hi : i ∈ L
      · simpa only [p, if_neg hia, if_neg hiy, dif_pos hi] using (e ⟨i, hi⟩).property
      · simp [p, hia, hiy, hi, h0]
    have hpIsA (i : Fin 6) (hi : p i = 1) : i = g a := by
      by_contra hia
      by_cases hiy : i = g y
      · rw [hiy, hpy] at hi
        exact (by decide : (2 : Fin 6) ≠ 1) hi
      · exact hF1 (hi ▸ hpF i hia hiy)
    have hpIsY (i : Fin 6) (hi : p i = 2) : i = g y := by
      by_contra hiy
      by_cases hia : i = g a
      · rw [hia, hpa] at hi
        exact (by decide : (1 : Fin 6) ≠ 2) hi
      · exact hF2 (hi ▸ hpF i hia hiy)
    have hpInj : Set.InjOn p (↑(T.image g) : Set (Fin 6)) := by
      intro i hi j hj h
      by_cases hia : i = g a
      · exact hia.trans (hpIsA j (h.symm.trans ((congrArg p hia).trans hpa))).symm
      by_cases hiy : i = g y
      · exact hiy.trans (hpIsY j (h.symm.trans ((congrArg p hiy).trans hpy))).symm
      have hja : j ≠ g a := fun hja =>
        hia (hpIsA i (h.trans ((congrArg p hja).trans hpa)))
      have hjy : j ≠ g y := fun hjy =>
        hiy (hpIsY i (h.trans ((congrArg p hjy).trans hpy)))
      have hiL := hL i hi hia hiy
      have hjL := hL j hj hja hjy
      have hh : (e ⟨i, hiL⟩).val = (e ⟨j, hjL⟩).val := by
        simpa only [p, if_neg hia, if_neg hiy, if_neg hja, if_neg hjy,
          dif_pos hiL, dif_pos hjL] using h
      exact congrArg Subtype.val (he (Subtype.ext hh))
    exact hnc (stableTriple_glue_prescriptions G T A B U V M a y f g F p
      hsep hT hpart hUV hy hMT hf hg hfU hfV hfy hgU hgV hgy.symm h0 hF2 hM
      hpa hpy hpF hpInj hflat hedge)
  have hErase : L.card ≤ (U.image g).card := by
    apply Finset.card_le_card
    intro i hi
    exact (Finset.mem_erase.mp hi).2
  have hImage : (U.image g).card ≤ U.card := Finset.card_image_le
  have hFtwo : F.card = 2 := by omega
  have hImageThree : (U.image g).card = 3 := by omega
  have hgyImage : g y ∉ U.image g := by
    intro h
    have hEraseEq : L.card = (U.image g).card - 1 := Finset.card_erase_of_mem h
    omega
  have hInj : Set.InjOn g (↑U : Set (Fin G.n)) :=
    Finset.card_image_iff.mp (hImageThree.trans hUcard.symm)
  let R := (A ∪ T) \ insert y M
  let C := fun u => R.filter (fun x => Within G.graph (fun w => w ∈ R) u x)
  have hUR : U ⊆ R := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr (hUT hx)), ?_⟩
    intro hi
    rcases Finset.mem_insert.mp hi with hxy | hm
    · exact hy (Finset.mem_union.mpr (Or.inl (hxy ▸ hx)))
    · have hv : x ∈ V := hMT ▸ Finset.mem_inter.mpr ⟨hm, hUT hx⟩
      exact Finset.disjoint_left.mp hUV hx hv
  have hReach {x z : Fin G.n} (p : Within G.graph (fun w => w ∈ R) x z) :
      g x = g z := by
    induction p with
    | refl => rfl
    | step q e hz ih => exact ih.trans (hflat _ q.finish _ hz e)
  have hCInj : Set.InjOn C (↑U : Set (Fin G.n)) := by
    intro x hx z hz heq
    have hxC : x ∈ C x := Finset.mem_filter.mpr ⟨hUR hx, Within.refl (hUR hx)⟩
    have hxC' : x ∈ C z := heq ▸ hxC
    exact hInj hx hz (hReach (Finset.mem_filter.mp hxC').2).symm
  have hCcard : (U.image C).card = 3 :=
    (Finset.card_image_iff.mpr hCInj).trans hUcard
  have hOutsideA (x : Fin G.n) (hx : x ∈ B ∪ T) : x ∉ A := by
    rcases Finset.mem_union.mp hx with hb | ht
    · exact fun ha' => Finset.disjoint_left.mp hsep.1 ha' hb
    · exact ((hT x).mp ht).1
  refine ⟨hFtwo, hCcard, g, ?_, hgV, hgy, hInj, ?_⟩
  · intro x hx z hz e
    exact hg x (hOutsideA x hx) z (hOutsideA z hz) e
  · intro u hu
    exact ⟨hgU u hu, fun h => hgyImage (Finset.mem_image.mpr ⟨u, hu, h⟩)⟩

end PaperFour.StableMonochromaticTripleContraction

#print axioms PaperFour.StableMonochromaticTripleContraction.stable_monochromatic_triple_contraction
