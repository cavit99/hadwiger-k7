import PaperFour.OrderingOwnedSplitPrescription

namespace PaperFour.OrderingNormalizedOwnedActualSplit
open C21 C21.Graph Finset
open scoped Classical
theorem ordering_normalized_owned_actual_split : ∀ (G : Graph) (T A B U X J K : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let N := D \ (X ∪ J ∪ K); let E := fun (u : Fin G.n) => N.filter (fun (w : Fin G.n) => Within G.graph (fun (v : Fin G.n) => v ∈ N) u w); let proper := fun (S : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ a b : Fin G.n, a ∈ S ∪ T → b ∈ S ∪ T → G.graph.Adj a b → g a ≠ g b; let conn := fun (S : Finset (Fin G.n)) => ∀ a b : Fin G.n, a ∈ S → b ∈ S → Within G.graph (fun (w : Fin G.n) => w ∈ S) a b; let touch := fun (S S' : Finset (Fin G.n)) => ∃ a b : Fin G.n, a ∈ S ∧ b ∈ S' ∧ G.graph.Adj a b; let rev := ∃ e : Fin G.n → Fin 6, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧ ∀ w : Fin G.n, w ∈ D → e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w); SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → proper A f → (∀ u : Fin G.n, u ∈ U → f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → X ∪ J ∪ K ⊆ D → X ∩ T = {p,q} → J ∩ T = {z} → K ∩ T = {t} → Disjoint X (J ∪ K) → Disjoint J K → conn X → conn J → conn K → touch J K → touch {z} {p,q} → (touch {t} {p,q} ∨ rev) → ∃ g : Fin G.n → Fin 6, proper B g ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ (g t = 3 ∨ (g t = 1 ∧ rev)) ∧ (∀ u v : Fin G.n, u ∈ U → v ∈ U → E u = E v → g u = g v) ∧ ∀ u : Fin G.n, u ∈ U → (g u = 1 → ¬ touch (E u) X) ∧ (g u = 2 → ¬ touch (E u) J) ∧ (g u = g t → ¬ touch (E u) K) := by
  classical
  intro G T A B U X J K p q z t f D N E proper conn touch rev
  intro hcrit hA _hB hsep hpart hnodup hT hdisU _hcard hf hfU hfp hfq _hfz _hft
  intro hsub hXT hJT hKT hdisX hdisJK hconnX hconnJ hconnK hJK hseeZ htcase
  have hUD : U ⊆ D := by
    intro a ha
    apply Finset.mem_union_right A
    rw [hT]
    exact Finset.mem_union_left _ ha
  have hpD : p ∈ D := by
    apply Finset.mem_union_right A
    rw [hT]
    simp
  have hqD : q ∈ D := by
    apply Finset.mem_union_right A
    rw [hT]
    simp
  have hstable : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro a ha b hb hne
    have haU : a ∈ U := ha
    have hbU : b ∈ U := hb
    have hnot : ¬ G.graph.Adj a b := by
      intro hab
      exact (hf a b (hUD haU) (hUD hbU) hab) ((hfU a haU).trans (hfU b hbU).symm)
    first
    | exact hnot
    | exact ⟨hne, hnot⟩
  have hnotPQ : ¬ G.graph.Adj p q := by
    intro hpq
    exact (hf p q hpD hqD hpq) (hfp.trans hfq.symm)
  have hX : X ⊆ D := by
    intro a ha
    apply hsub
    simpa only [Finset.union_assoc] using
      (Finset.mem_union_left (J ∪ K) ha : a ∈ X ∪ (J ∪ K))
  have hL : J ∪ K ⊆ D \ X := by
    intro a ha
    apply Finset.mem_sdiff.mpr
    refine ⟨hsub ?_, fun hx => (Finset.disjoint_left.mp hdisX) hx ha⟩
    simpa only [Finset.union_assoc] using
      (Finset.mem_union_right X ha : a ∈ X ∪ (J ∪ K))
  have hLT : (J ∪ K) ∩ T = {z,t} := by
    ext a
    have hj : a ∈ J ∩ T ↔ a ∈ ({z} : Finset (Fin G.n)) := by rw [hJT]
    have hk : a ∈ K ∩ T ↔ a ∈ ({t} : Finset (Fin G.n)) := by rw [hKT]
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hj hk ⊢
    constructor
    · rintro ⟨ha | ha, hat⟩
      · exact Or.inl (hj.mp ⟨ha, hat⟩)
      · exact Or.inr (hk.mp ⟨ha, hat⟩)
    · intro ha
      rcases ha with haz | hat
      · obtain ⟨haj, haT⟩ := hj.mpr haz
        exact ⟨Or.inl haj, haT⟩
      · obtain ⟨hak, haT⟩ := hk.mpr hat
        exact ⟨Or.inr hak, haT⟩
  have hzJ : z ∈ J := by
    have hz : z ∈ J ∩ T := by rw [hJT]; simp
    exact (Finset.mem_inter.mp hz).1
  have htK : t ∈ K := by
    have ht : t ∈ K ∩ T := by rw [hKT]; simp
    exact (Finset.mem_inter.mp ht).1
  have touch_to {S S' : Finset (Fin G.n)} (h : touch S S') :
      ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b := by
    obtain ⟨a, b, ha, hb, hab⟩ := h
    exact ⟨a, ha, b, hb, hab⟩
  have see (w : Fin G.n) (hw : touch {w} {p,q}) :
      G.graph.Adj w p ∨ G.graph.Adj w q := by
    obtain ⟨a, b, ha, hb, hab⟩ := hw
    have haw : a = w := Finset.mem_singleton.mp ha
    have hb' : b = p ∨ b = q := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hb
    rw [haw] at hab
    rcases hb' with hbp | hbq
    · exact Or.inl (hbp ▸ hab)
    · exact Or.inr (hbq ▸ hab)
  obtain ⟨c, hc, hcPQ, hcZP, hcZT, hcTP, hcSame, hcAvoid⟩ :=
    PaperFour.OrderingOwnedSplitPrescription.ordering_owned_split_prescription
      G T A B U X (J ∪ K) J K p q z t hcrit hsep hpart hA hnodup hT hdisU
      hstable hnotPQ hX hL hXT hLT (fun a ha b hb => hconnX a b ha hb)
      rfl hdisJK hzJ htK (fun a ha b hb => hconnJ a b ha hb)
      (fun a ha b hb => hconnK a b ha hb) (touch_to hJK) (see z hseeZ)
  let M := D \ (X ∪ (J ∪ K))
  let C := fun u : Fin G.n =>
    M.filter (fun w => Within G.graph (fun v => v ∈ M) u w)
  have hCE (u : Fin G.n) : C u = E u := by
    simp only [C, M, E, N, Finset.union_assoc]
  have swap_fix (a b x : Fin 6) (ha : x ≠ a) (hb : x ≠ b) :
      Equiv.swap a b x = x := by
    simp [Equiv.swap_apply_def, ha, hb, Ne.symm ha, Ne.symm hb]
  let s := Equiv.swap (c p) (1 : Fin 6)
  have hsp : s (c p) = 1 := by simp [s]
  have hsz : s (c z) ≠ 1 := by
    intro he
    exact hcZP (s.injective (he.trans hsp.symm))
  let r := Equiv.swap (s (c z)) (2 : Fin 6)
  let ρ := s.trans r
  have hρp : ρ (c p) = 1 := by
    change r (s (c p)) = 1
    rw [hsp]
    exact swap_fix _ _ _ (Ne.symm hsz) (by decide)
  have hρz : ρ (c z) = 2 := by
    change r (s (c z)) = 2
    simp [r]
  have hpalette : ∃ σ : Fin 6 ≃ Fin 6, σ (c p) = 1 ∧ σ (c z) = 2 ∧
      (σ (c t) = 3 ∨ (σ (c t) = 1 ∧ rev)) := by
    by_cases he : c t = c p
    · have hr : rev := by
        rcases htcase with hsee | hr
        · exact False.elim (hcTP (see t hsee) he)
        · exact hr
      have htρ : ρ (c t) = 1 := by
        rw [he, hρp]
      exact ⟨ρ, hρp, hρz, Or.inr ⟨htρ, hr⟩⟩
    · have ht1 : ρ (c t) ≠ 1 := by
        intro ht
        exact he (ρ.injective (ht.trans hρp.symm))
      have ht2 : ρ (c t) ≠ 2 := by
        intro ht
        exact hcZT (ρ.injective (hρz.trans ht.symm))
      let τ := Equiv.swap (ρ (c t)) (3 : Fin 6)
      refine ⟨ρ.trans τ, ?_, ?_, Or.inl ?_⟩
      · change τ (ρ (c p)) = 1
        rw [hρp]
        exact swap_fix _ _ _ (Ne.symm ht1) (by decide)
      · change τ (ρ (c z)) = 2
        rw [hρz]
        exact swap_fix _ _ _ (Ne.symm ht2) (by decide)
      · change τ (ρ (c t)) = 3
        simp [τ]
  obtain ⟨σ, hσp, hσz, hσt⟩ := hpalette
  let g : Fin G.n → Fin 6 := fun a => σ (c a)
  refine ⟨g, ?_, hσp, ?_, hσz, hσt, ?_, ?_⟩
  · intro a b ha hb hab he
    exact hc a ha b hb hab (σ.injective he)
  · change σ (c q) = 1
    rw [← hcPQ, hσp]
  · intro u v hu hv huv
    have he : C u = C v := by simpa only [hCE] using huv
    exact congrArg (fun i : Fin 6 => σ i) (hcSame u hu v hv he)
  · intro u hu
    have havoidC :
        (c u = c p → ¬ touch (C u) X) ∧
        (c u = c z → ¬ touch (C u) J) ∧
        (c u = c t → ¬ touch (C u) K) := by
      obtain ⟨hx, hj, hk⟩ := hcAvoid u hu
      exact ⟨fun he h => hx he (touch_to h),
        fun he h => hj he (touch_to h), fun he h => hk he (touch_to h)⟩
    rw [hCE u] at havoidC
    obtain ⟨hx, hj, hk⟩ := havoidC
    refine ⟨?_, ?_, ?_⟩
    · intro he
      exact hx (σ.injective (he.trans hσp.symm))
    · intro he
      exact hj (σ.injective (he.trans hσz.symm))
    · intro he
      exact hk (σ.injective he)

end PaperFour.OrderingNormalizedOwnedActualSplit

#print axioms PaperFour.OrderingNormalizedOwnedActualSplit.ordering_normalized_owned_actual_split
