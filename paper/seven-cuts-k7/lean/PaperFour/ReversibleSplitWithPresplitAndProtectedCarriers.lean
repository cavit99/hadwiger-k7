import PaperFour.ReversibleTripleSplitCriticalSix
import PaperFour.ArrowPresplitPairSupport
import PaperFour.ReachBlock

namespace PaperFour.ReversibleSplitWithPresplitAndProtectedCarriers
open C21 C21.Graph Finset
open scoped Classical
theorem reversible_split_with_presplit_and_protected_carriers : ∀ (G : Graph) (T A B U V : Finset (Fin G.n)) (y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let conn := fun (J : Finset (Fin G.n)) => ∀ a ∈ J, ∀ b ∈ J, Within G.graph (fun w => w ∈ J) a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → T = U ∪ V ∪ {y} → U.card = 3 → V.card = 3 → Disjoint U V → y ∉ U ∪ V → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → (∃ a ∈ V, ¬ ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ (∀ v ∈ V.erase a, g v = 1) ∧ g y = 2 ∧ g a ∈ ({3,4,5} : Finset (Fin 6))) → ∃ (t : Fin G.n) (c g : Fin G.n → Fin 6) (S R : Finset (Fin G.n)), t ∈ V ∧ proper c ∧ proper g ∧ (∀ u ∈ U, c u = 0 ∧ g u = 0) ∧ (∀ v ∈ V, c v = 1) ∧ c y = 2 ∧ g y = 2 ∧ g t = 3 ∧ (∀ v ∈ V.erase t, g v = 1) ∧ (∀ w ∈ D, c w = g w ∨ c w = Equiv.swap (1 : Fin 6) 3 (g w)) ∧ S ⊆ D ∧ S ∩ T = V.erase t ∧ conn S ∧ (∀ w ∈ S, c w = 1 ∨ c w = 3) ∧ R ⊆ D ∧ R ∩ T = V.erase t ∧ conn R ∧ (∀ w ∈ R, g w = 1 ∨ g w = 4) ∧ (∀ a ∈ V.erase t, ∀ b ∈ V.erase t, Within G.graph (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 5)) a b) := by
  classical
  intro G T A B U V y f D proper conn
  intro hcrit hsep hpart hA hT hU hV hUV hy hInd hf hfU hfV hfy hmissing
  obtain ⟨a, ha, hmissing⟩ := hmissing
  rcases PaperFour.ReversibleTripleSplitCriticalSix.reversible_triple_split_critical_six
      G T A B U V y f hcrit hsep hpart hA hT hU hV hUV hy hInd hf hfU hfV hfy with
    hall | hsplit
  · exact (hmissing (hall a ha)).elim
  obtain ⟨t, σ, ht, _, _, _, hc, hg, hUg, hVc, hyc, hyg, htg,
    hkeep, hlinks, hprotect, hundo⟩ := hsplit
  let link (k : Fin G.n → Fin 6) (i j : Fin 6) (x z : Fin G.n) :=
    Within G.graph (fun w => w ∈ D ∧ (k w = i ∨ k w = j)) x z
  let c : Fin G.n → Fin 6 := fun w => σ (f w)
  let g : Fin G.n → Fin 6 := fun w =>
    if link c 1 3 t w then Equiv.swap (1 : Fin 6) 3 (c w) else c w
  have h13 : ∀ x ∈ V.erase t, ∀ z ∈ V.erase t, link c 1 3 x z :=
    hlinks 3 (by simp)
  have h14 : ∀ x ∈ V.erase t, ∀ z ∈ V.erase t, link g 1 4 x z :=
    hprotect 4 (by simp)
  have h15 : ∀ x ∈ V.erase t, ∀ z ∈ V.erase t, link g 1 5 x z :=
    hprotect 5 (by simp)
  have hflip : ∀ w ∈ D, c w = g w ∨ c w = Equiv.swap (1 : Fin 6) 3 (g w) := by
    intro w hw
    have he : c w =
        (if link g 1 3 t w then Equiv.swap (1 : Fin 6) 3 (g w) else g w) :=
      hundo w hw
    by_cases h : link g 1 3 t w
    · exact Or.inr (he.trans (if_pos h))
    · exact Or.inl (he.trans (if_neg h))
  have hpair : (V.erase t).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ht, hV] <;> decide
  obtain ⟨p, hp⟩ := hpair
  have hpV : p ∈ V := (Finset.mem_erase.mp hp).2
  have carrier (P : Fin G.n → Prop) (hpP : P p) :
      ∃ J : Finset (Fin G.n),
        (∀ w, w ∈ J ↔ Within G.graph P p w) ∧
        conn J ∧ (∀ w ∈ J, P w) := by
    obtain ⟨J, hpJ, hJ, hP, _, hclosed⟩ := PaperFour.ReachBlock.reach_block G P p hpP
    have hlocal : ∀ {x z : Fin G.n}, Within G.graph P x z →
        x ∈ J → Within G.graph (fun w => w ∈ J) x z := by
      intro x z h
      induction h with
      | refl _ =>
          intro hx
          exact Within.refl hx
      | step q e hz ih =>
          intro hx
          have q' := ih hx
          exact Within.step q' e (hclosed _ (Within.finish q') _ e hz)
    refine ⟨J, hJ, ?_, hP⟩
    intro x hx z hz
    exact Within.trans (Within.reverse (hlocal ((hJ x).1 hx) hpJ))
      (hlocal ((hJ z).1 hz) hpJ)
  obtain ⟨S, hS, hSconn, hSP⟩ :=
    carrier (fun w => w ∈ D ∧ (c w = 1 ∨ c w = 3))
      (Within.start (B := fun w => w ∈ D ∧ (c w = 1 ∨ c w = 3)) (h13 p hp p hp))
  obtain ⟨R, hR, hRconn, hRP⟩ :=
    carrier (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 4))
      (Within.start (B := fun w => w ∈ D ∧ (g w = 1 ∨ g w = 4)) (h14 p hp p hp))
  have htS : t ∉ S := by
    intro h
    have htp : link c 1 3 t p := Within.reverse ((hS t).1 h)
    have hcp : c p = 1 := hVc p hpV
    have hgp : g p = 3 := by
      simp only [g, if_pos htp, hcp, Equiv.swap_apply_left]
    exact (by decide : (1 : Fin 6) ≠ 3) ((hkeep p hp).symm.trans hgp)
  have htR : t ∉ R := by
    intro h
    have ht3 : g t = 3 := htg
    rcases (hRP t h).2 with h1 | h4
    · exact (by decide : (3 : Fin 6) ≠ 1) (ht3.symm.trans h1)
    · exact (by decide : (3 : Fin 6) ≠ 4) (ht3.symm.trans h4)
  have trace (J : Finset (Fin G.n)) (k : Fin G.n → Fin 6) (i : Fin 6)
      (hkU : ∀ u ∈ U, k u = 0) (hky : k y = 2)
      (h0 : 0 ≠ i) (h2 : 2 ≠ i)
      (hcol : ∀ w ∈ J, k w = 1 ∨ k w = i)
      (htJ : t ∉ J) (hpairJ : ∀ w ∈ V.erase t, w ∈ J) :
      J ∩ T = V.erase t := by
    ext w
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hwJ, hwT⟩
      have hwcases : w ∈ U ∨ w ∈ V ∨ w = y := by
        simpa only [hT, Finset.mem_union, Finset.mem_singleton, or_assoc] using hwT
      rcases hwcases with hwU | hwV | hwy
      · rcases hcol w hwJ with h1 | hi
        · exact ((by decide : (0 : Fin 6) ≠ 1) ((hkU w hwU).symm.trans h1)).elim
        · exact (h0 ((hkU w hwU).symm.trans hi)).elim
      · refine Finset.mem_erase.mpr ⟨?_, hwV⟩
        intro hwt
        apply htJ
        rwa [← hwt]
      · have hkw : k w = 2 := by rw [hwy, hky]
        rcases hcol w hwJ with h1 | hi
        · exact ((by decide : (2 : Fin 6) ≠ 1) (hkw.symm.trans h1)).elim
        · exact (h2 (hkw.symm.trans hi)).elim
    · intro hw
      have hwV := (Finset.mem_erase.mp hw).2
      exact ⟨hpairJ w hw, by simp [hT, hwV]⟩
  have hStrace : S ∩ T = V.erase t :=
    trace S c 3 (fun u hu => (hUg u hu).1) hyc (by decide) (by decide)
      (fun w hw => (hSP w hw).2) htS (fun w hw => (hS w).2 (h13 p hp w hw))
  have hRtrace : R ∩ T = V.erase t :=
    trace R g 4 (fun u hu => (hUg u hu).2) hyg (by decide) (by decide)
      (fun w hw => (hRP w hw).2) htR (fun w hw => (hR w).2 (h14 p hp w hw))
  have hSD : S ⊆ D := fun {_} hw => (hSP _ hw).1
  have hRD : R ⊆ D := fun {_} hw => (hRP _ hw).1
  exact ⟨t, c, g, S, R, ht, hc, hg, hUg, hVc, hyc, hyg, htg, hkeep, hflip,
    hSD, hStrace, hSconn, (fun w hw => (hSP w hw).2),
    hRD, hRtrace, hRconn, (fun w hw => (hRP w hw).2), h15⟩

end PaperFour.ReversibleSplitWithPresplitAndProtectedCarriers

#print axioms PaperFour.ReversibleSplitWithPresplitAndProtectedCarriers.reversible_split_with_presplit_and_protected_carriers
