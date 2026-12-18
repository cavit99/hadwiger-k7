import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.SwitchOne
import PaperFour.TripleDominate
import PaperFour.Glue
import PaperFour.IntervalSwap

namespace PaperFour.UniqueNeighbourOppositePrescription
open C21 C21.Graph Finset
open scoped Classical
private theorem walk_in_filtered_cell (G : Graph) (D : Finset (Fin G.n))
    (P : Fin G.n → Prop) (hD : ∀ v, P v → v ∈ D) {a b : Fin G.n}
    (h : Within G.graph P a b) :
    Within G.graph (fun v => v ∈ D.filter (fun w => Within G.graph P a w)) a b := by
  classical
  induction h with
  | refl ha => exact .refl (mem_filter.mpr ⟨hD _ ha, .refl ha⟩)
  | step h e hv ih => exact .step ih e (mem_filter.mpr ⟨hD _ hv, .step h e hv⟩)

private theorem colour_from_cells (G : Graph) (A B T : Finset (Fin G.n))
    (L : Fin G.n → Finset (Fin G.n))
    (hc : SevenColour.CriticalAt 6 G) (hABT : Disjoint A (B ∪ T))
    (hBT : Disjoint B T) (hA : A.Nonempty)
    (hm : ∀ t ∈ T, t ∈ L t)
    (hs : ∀ t ∈ T, L t ⊆ A ∪ T)
    (hw : ∀ t ∈ T, ∀ a ∈ L t, ∀ b ∈ L t,
      Within G.graph (fun v => v ∈ L t) a b)
    (hi : ∀ t ∈ T, G.graph.IsIndepSet (↑(L t ∩ T) : Set (Fin G.n)))
    (hd : ∀ t ∈ T, ∀ u ∈ T, L t = L u ∨ Disjoint (L t) (L u)) :
    ∃ g : Fin G.n → Fin 6,
      (∀ a ∈ B ∪ T, ∀ b ∈ B ∪ T, G.graph.Adj a b → g a ≠ g b) ∧
      (∀ t ∈ T, ∀ u ∈ T, L t = L u → g t = g u) ∧
      (∀ t ∈ T, ∀ u ∈ T, L t ≠ L u →
        (∃ a ∈ L t, ∃ b ∈ L u, G.graph.Adj a b) → g t ≠ g u) := by
  classical
  let s (E : Finset (Fin G.n)) :=
    if h : ∃ i ∈ T, L i = E then Classical.choose h else Classical.choose hA
  let r (t : Fin G.n) := s (L t)
  let I := T.image r
  have hr (t) (ht : t ∈ T) : r t ∈ T ∧ L (r t) = L t := by
    have he : ∃ i ∈ T, L i = L t := ⟨t, ht, rfl⟩
    simpa only [r, s, dif_pos he] using Classical.choose_spec he
  have hre {t u} (he : L t = L u) : r t = r u := congrArg s he
  have hIT : I ⊆ T := by
    intro i hi'
    obtain ⟨t, ht, he⟩ := mem_image.mp hi'
    exact he ▸ (hr t ht).1
  have hfix : ∀ i ∈ I, r i = i := by
    intro i hi'
    obtain ⟨t, ht, he⟩ := mem_image.mp hi'
    rw [← he]
    exact hre (hr t ht).2
  obtain ⟨g, hg, hge, hgn⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T I r L hc hABT hBT hA hIT (fun t ht => mem_image.mpr ⟨t, ht, rfl⟩)
      hfix
      (by
        intro i hI
        have ht := hIT hI
        refine ⟨hs i ht, ?_, hw i ht, hi i ht⟩
        intro x hx
        constructor
        · intro hxL
          rcases hd x hx i ht with he | hh
          · exact (hre he).trans (hfix i hI)
          · exact False.elim (Finset.disjoint_left.mp hh (hm x hx) hxL)
        · intro he
          rw [← he, (hr x hx).2]
          exact hm x hx)
      (by
        intro i hi' j hj' hn
        rcases hd i (hIT hi') j (hIT hj') with he | hh
        · exact False.elim (hn ((hfix i hi').symm.trans ((hre he).trans (hfix j hj'))))
        · exact hh)
  refine ⟨g, hg, fun t ht u hu he => hge t ht u hu (hre he), ?_⟩
  intro t ht u hu hn he
  apply hgn t ht u hu
  · intro hh
    exact hn ((hr t ht).2.symm.trans (hh ▸ (hr u hu).2))
  · simpa only [(hr t ht).2, (hr u hu).2] using he

theorem unique_neighbour_opposite_prescription : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q x y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W := ({p,q,x,y} : Finset (Fin G.n)); let proper := fun (E : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → g a ≠ g b; let C := D.filter (fun w => Within G.graph (fun a => a ∈ D ∧ (f a = 1 ∨ f a = 3)) p w); let R := (D \ C).filter (fun w => Within G.graph (fun a => a ∈ D \ C ∧ (f a = 2 ∨ f a = 3)) y w); let N := D \ (C ∪ R ∪ {x}); let K := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → A.Nonempty → [p,q,x,y].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper A f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f x = 1 → f y = 2 → G.graph.Adj x y → q ∈ C → (¬ Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3 ∨ f w = 4)) x p) → (∃ a ∈ C, ∃ b ∈ R, G.graph.Adj a b) → (U.image K).card = 3 ∧ ∃ g, proper B g ∧ g p = g q ∧ g y ≠ g p ∧ g y ≠ g x ∧ Set.InjOn g (↑U : Set (Fin G.n)) ∧ Disjoint (U.image g) (W.image g) := by
  classical
  intro G T A B U p q x y f D W proper C R N K
  intro hc hsep hT hA _ hTU _ hUcard _ hf hU hp hq hx hy hxy hqC havoid hCRedge
  have hUT : U ⊆ T := by
    intro v hv
    rw [hTU]
    exact mem_union.mpr (Or.inl hv)
  have hWT : W ⊆ T := by
    intro v hv
    rw [hTU]
    exact mem_union.mpr (Or.inr hv)
  have hpT : p ∈ T := hWT (by simp [W])
  have hqT : q ∈ T := hWT (by simp [W])
  have hxT : x ∈ T := hWT (by simp [W])
  have hyT : y ∈ T := hWT (by simp [W])
  have hTD : T ⊆ D := fun _ ht => mem_union.mpr (Or.inr ht)
  have hsplit {v} (hv : v ∈ T) :
      v ∈ U ∨ v = p ∨ v = q ∨ v = x ∨ v = y := by
    simpa only [hTU, W, mem_union, mem_insert, mem_singleton] using hv
  have hCs : C ⊆ D := fun _ hv => (mem_filter.mp hv).1
  have hRs : R ⊆ D \ C := fun _ hv => (mem_filter.mp hv).1
  have hNs : N ⊆ D := fun _ hv => (mem_sdiff.mp hv).1
  have hKs (u) : K u ⊆ N := fun _ hv => (mem_filter.mp hv).1
  have hCp {v} (hv : v ∈ C) :
      Within G.graph (fun a => a ∈ D ∧ (f a = 1 ∨ f a = 3)) p v :=
    (mem_filter.mp hv).2
  have hRy {v} (hv : v ∈ R) :
      Within G.graph (fun a => a ∈ D \ C ∧ (f a = 2 ∨ f a = 3)) y v :=
    (mem_filter.mp hv).2
  have hCf {v} (hv : v ∈ C) : f v = 1 ∨ f v = 3 := (hCp hv).finish.2
  have hRf {v} (hv : v ∈ R) : f v = 2 ∨ f v = 3 := (hRy hv).finish.2
  have hpC : p ∈ C := mem_filter.mpr ⟨hTD hpT, .refl ⟨hTD hpT, Or.inl hp⟩⟩
  have hxC : x ∉ C := by
    intro hv
    exact havoid (Within.mono
      (fun _ h => ⟨h.1, h.2.imp id Or.inl⟩) (hCp hv).reverse)
  have hyC : y ∉ C := by
    intro hv
    rcases hCf hv with h | h <;> exact (show ¬ _ by decide) (hy.symm.trans h)
  have hyR : y ∈ R :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hTD hyT, hyC⟩,
      .refl ⟨mem_sdiff.mpr ⟨hTD hyT, hyC⟩, Or.inl hy⟩⟩
  have hxR : x ∉ R := by
    intro hv
    rcases hRf hv with h | h <;> exact (show ¬ _ by decide) (hx.symm.trans h)
  have hUC (u) (hu : u ∈ U) : u ∉ C := by
    intro hv
    rcases hCf hv with h | h <;> exact (show ¬ _ by decide) ((hU u hu).symm.trans h)
  have hUR (u) (hu : u ∈ U) : u ∉ R := by
    intro hv
    rcases hRf hv with h | h <;> exact (show ¬ _ by decide) ((hU u hu).symm.trans h)
  have hUx (u) (hu : u ∈ U) : u ≠ x := by
    intro he
    exact (by decide : (0 : Fin 6) ≠ 1)
      ((hU u hu).symm.trans ((congrArg f he).trans hx))
  have hNmem (v : Fin G.n) :
      v ∈ N ↔ v ∈ D ∧ ¬ (v ∈ C ∨ v ∈ R ∨ v = x) := by
    simp only [N, mem_sdiff, mem_union, mem_singleton, or_assoc]
  have hUN (u) (hu : u ∈ U) : u ∈ N := by
    refine (hNmem u).mpr ⟨hTD (hUT hu), ?_⟩
    intro h
    rcases h with h | h | h
    · exact hUC u hu h
    · exact hUR u hu h
    · exact hUx u hu h
  have hCR : Disjoint C R :=
    Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (hRs hb)).2 ha)
  have hCX : Disjoint C ({x} : Finset (Fin G.n)) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    exact hxC (mem_singleton.mp hw ▸ hv)
  have hRX : Disjoint R ({x} : Finset (Fin G.n)) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    exact hxR (mem_singleton.mp hw ▸ hv)
  have hCN : Disjoint C N :=
    Finset.disjoint_left.mpr (fun v hv hn => ((hNmem v).mp hn).2 (Or.inl hv))
  have hRN : Disjoint R N :=
    Finset.disjoint_left.mpr (fun v hv hn => ((hNmem v).mp hn).2 (Or.inr (Or.inl hv)))
  have hXN : Disjoint ({x} : Finset (Fin G.n)) N :=
    Finset.disjoint_left.mpr
      (fun v hv hn => ((hNmem v).mp hn).2 (Or.inr (Or.inr (mem_singleton.mp hv))))
  have hKself {u} (hu : u ∈ N) : u ∈ K u :=
    mem_filter.mpr ⟨hu, .refl hu⟩
  have hKe {u v} (hv : v ∈ K u) : K u = K v := by
    have h : Within G.graph (fun a => a ∈ N) u v := (mem_filter.mp hv).2
    ext w
    simp only [K, mem_filter]
    exact ⟨fun hw => ⟨hw.1, h.reverse.trans hw.2⟩, fun hw => ⟨hw.1, h.trans hw.2⟩⟩
  have hKpair (u v) : K u = K v ∨ Disjoint (K u) (K v) := by
    by_cases he : K u = K v
    · exact Or.inl he
    · exact Or.inr (Finset.disjoint_left.mpr (fun _ ha hb => he ((hKe ha).trans (hKe hb).symm)))
  let L (v : Fin G.n) :=
    if v ∈ C then C else if v ∈ R then R else if v = x then {x} else K v
  have hLp : L p = C := if_pos hpC
  have hLq : L q = C := if_pos hqC
  have hLx : L x = {x} := by simp [L, hxC, hxR]
  have hLy : L y = R := by simp [L, hyC, hyR]
  have hLU (u) (hu : u ∈ U) : L u = K u := by
    simp [L, hUC u hu, hUR u hu, hUx u hu]
  have hshape (t) (ht : t ∈ T) :
      (L t = C ∧ t ∈ C) ∨ (L t = R ∧ t ∈ R) ∨
        (L t = {x} ∧ t = x) ∨ (L t = K t ∧ t ∈ U) := by
    rcases hsplit ht with hu | e | e | e | e
    · exact Or.inr (Or.inr (Or.inr ⟨hLU t hu, hu⟩))
    · subst t
      exact Or.inl ⟨hLp, hpC⟩
    · subst t
      exact Or.inl ⟨hLq, hqC⟩
    · subst t
      exact Or.inr (Or.inr (Or.inl ⟨hLx, rfl⟩))
    · subst t
      exact Or.inr (Or.inl ⟨hLy, hyR⟩)
  have hmem (t) (ht : t ∈ T) : t ∈ L t := by
    rcases hshape t ht with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
    · exact e.symm ▸ h
    · exact e.symm ▸ h
    · rw [e]
      exact mem_singleton.mpr h
    · exact e.symm ▸ hKself (hUN t h)
  have hInd (E : Finset (Fin G.n)) (i : Fin 6)
      (h : ∀ v ∈ E, v ∈ T → f v = i) :
      G.graph.IsIndepSet (↑(E ∩ T) : Set (Fin G.n)) := by
    intro a ha b hb _ e
    have ha' : a ∈ E ∩ T := ha
    have hb' : b ∈ E ∩ T := hb
    obtain ⟨haE, haT⟩ := mem_inter.mp ha'
    obtain ⟨hbE, hbT⟩ := mem_inter.mp hb'
    exact hf a (hTD haT) b (hTD hbT) e ((h a haE haT).trans (h b hbE hbT).symm)
  have hABT : Disjoint A (B ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    rcases mem_union.mp hb with hb | hb
    · exact Finset.disjoint_left.mp hsep.1 ha hb
    · exact ((hT a).mp hb).1 ha
  have hBT : Disjoint B T :=
    Finset.disjoint_left.mpr (fun b hb ht => ((hT b).mp ht).2 hb)
  obtain ⟨g, hg, hge, hgn⟩ := colour_from_cells G A B T L hc hABT hBT hA hmem
    (by
      intro t ht
      rcases hshape t ht with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · exact hCs
      · exact fun _ hv => (mem_sdiff.mp (hRs hv)).1
      · intro v hv
        simpa only [mem_singleton.mp hv] using hTD hxT
      · exact fun _ hv => hNs (hKs t hv))
    (by
      intro t ht
      rcases hshape t ht with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · intro a ha b hb
        have hwalk {v} (hv : v ∈ C) : Within G.graph (fun z => z ∈ C) p v :=
          walk_in_filtered_cell G D (fun z => z ∈ D ∧ (f z = 1 ∨ f z = 3))
            (fun _ h => h.1) (hCp hv)
        exact (hwalk ha).reverse.trans (hwalk hb)
      · intro a ha b hb
        have hwalk {v} (hv : v ∈ R) : Within G.graph (fun z => z ∈ R) y v :=
          walk_in_filtered_cell G (D \ C) (fun z => z ∈ D \ C ∧ (f z = 2 ∨ f z = 3))
            (fun _ h => h.1) (hRy hv)
        exact (hwalk ha).reverse.trans (hwalk hb)
      · intro a ha b hb
        rw [mem_singleton.mp ha, mem_singleton.mp hb]
        exact .refl (mem_singleton_self x)
      · intro a ha b hb
        have hwalk {v} (hv : v ∈ K t) : Within G.graph (fun z => z ∈ K t) t v :=
          walk_in_filtered_cell G N (fun z => z ∈ N) (fun _ h => h) (mem_filter.mp hv).2
        exact (hwalk ha).reverse.trans (hwalk hb))
    (by
      intro t ht
      rcases hshape t ht with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · apply hInd C 1
        intro v hv hvt
        rcases hsplit hvt with hu | he | he | he | he
        · exact False.elim (hUC v hu hv)
        · simpa only [he] using hp
        · simpa only [he] using hq
        · exact False.elim (hxC (he ▸ hv))
        · exact False.elim (hyC (he ▸ hv))
      · apply hInd R 2
        intro v hv hvt
        rcases hsplit hvt with hu | he | he | he | he
        · exact False.elim (hUR v hu hv)
        · exact False.elim (Finset.disjoint_left.mp hCR hpC (he ▸ hv))
        · exact False.elim (Finset.disjoint_left.mp hCR hqC (he ▸ hv))
        · exact False.elim (hxR (he ▸ hv))
        · simpa only [he] using hy
      · exact hInd {x} 1 (fun v hv _ => by simpa only [mem_singleton.mp hv] using hx)
      · apply hInd (K t) 0
        intro v hv hvt
        have hn := hKs t hv
        rcases hsplit hvt with hu | he | he | he | he
        · exact hU v hu
        · exact False.elim (Finset.disjoint_left.mp hCN hpC (he ▸ hn))
        · exact False.elim (Finset.disjoint_left.mp hCN hqC (he ▸ hn))
        · exact False.elim (Finset.disjoint_left.mp hXN (mem_singleton_self x) (he ▸ hn))
        · exact False.elim (Finset.disjoint_left.mp hRN hyR (he ▸ hn)))
    (by
      intro t ht u hu
      rcases hshape t ht with ⟨et, _⟩ | ⟨et, _⟩ | ⟨et, _⟩ | ⟨et, _⟩ <;>
        rcases hshape u hu with ⟨eu, _⟩ | ⟨eu, _⟩ | ⟨eu, _⟩ | ⟨eu, _⟩ <;>
        rw [et, eu]
      all_goals
        first
        | exact Or.inl rfl
        | exact Or.inr hCR
        | exact Or.inr hCR.symm
        | exact Or.inr hCX
        | exact Or.inr hCX.symm
        | exact Or.inr hRX
        | exact Or.inr hRX.symm
        | exact Or.inr (Disjoint.mono_right (hKs u) hCN)
        | exact Or.inr (Disjoint.mono_right (hKs u) hRN)
        | exact Or.inr (Disjoint.mono_right (hKs u) hXN)
        | exact Or.inr ((Disjoint.mono_right (hKs t) hCN).symm)
        | exact Or.inr ((Disjoint.mono_right (hKs t) hRN).symm)
        | exact Or.inr ((Disjoint.mono_right (hKs t) hXN).symm)
        | exact hKpair t u)
  have hgpq := hge p hpT q hqT (hLp.trans hLq.symm)
  have hgyp : g y ≠ g p := by
    apply hgn y hyT p hpT
    · rw [hLy, hLp]
      intro he
      exact Finset.disjoint_left.mp hCR hpC (he.symm ▸ hpC)
    · obtain ⟨a, ha, b, hb, e⟩ := hCRedge
      exact ⟨b, hLy.symm ▸ hb, a, hLp.symm ▸ ha, e.symm⟩
  have hgyx : g y ≠ g x := by
    apply hgn y hyT x hxT
    · rw [hLy, hLx]
      intro he
      exact hxR (he.symm ▸ (mem_singleton_self x))
    · exact ⟨y, hLy.symm ▸ hyR, x, hLx.symm ▸ (mem_singleton_self x), hxy.symm⟩
  have hgood : Set.InjOn g (↑U : Set (Fin G.n)) ∧ Disjoint (U.image g) (W.image g) := by
    by_contra hbad
    let S := U.image g \ W.image g
    have hS : S.card ≤ 2 := by
      by_contra hn
      have hsub : S ⊆ U.image g := fun _ h => (mem_sdiff.mp h).1
      have hle := card_le_card hsub
      have hle' : (U.image g).card ≤ U.card := card_image_le
      have he : (U.image g).card = U.card := by omega
      have hEq : S = U.image g := eq_of_subset_of_card_le hsub (by omega)
      apply hbad
      refine ⟨card_image_iff.mp he, Finset.disjoint_left.mpr ?_⟩
      intro c hu hw
      have hs : c ∈ S := hEq.symm ▸ hu
      exact (mem_sdiff.mp hs).2 hw
    let s : Fin 6 := if h : S.Nonempty then Classical.choose h else 0
    have hlast {a b} (ha : a ∈ S) (hb : b ∈ S) (has : a ≠ s) (hbs : b ≠ s) :
        a = b := by
      by_contra hab
      have hn : S.Nonempty := ⟨a, ha⟩
      have hs : s ∈ S := by simpa only [s, dif_pos hn] using Classical.choose_spec hn
      have hsub : ({a,b,s} : Finset (Fin 6)) ⊆ S := by
        intro c h
        simp only [mem_insert, mem_singleton] at h
        rcases h with e | e | e
        · exact e.symm ▸ ha
        · exact e.symm ▸ hb
        · exact e.symm ▸ hs
      have hle := card_le_card hsub
      have hthree : ({a,b,s} : Finset (Fin 6)).card = 3 := by
        have ha' : a ∉ ({b,s} : Finset (Fin 6)) := by simp [hab, has]
        have hb' : b ∉ ({s} : Finset (Fin 6)) := by simpa only [mem_singleton] using hbs
        rw [card_insert_of_notMem ha', card_insert_of_notMem hb', card_singleton]
      omega
    have hWcolour {c} (h : c ∈ W.image g) : c = g p ∨ c = g y ∨ c = g x := by
      obtain ⟨v, hv, e⟩ := mem_image.mp h
      simp only [W, mem_insert, mem_singleton] at hv
      rcases hv with h | h | h | h
      · exact Or.inl (e.symm.trans (congrArg g h))
      · exact Or.inl (e.symm.trans ((congrArg g h).trans hgpq.symm))
      · exact Or.inr (Or.inr (e.symm.trans (congrArg g h)))
      · exact Or.inr (Or.inl (e.symm.trans (congrArg g h)))
    have hfresh {c} (h : c ∈ T.image g) (hp' : c ≠ g p) (hy' : c ≠ g y)
        (hx' : c ≠ g x) : c ∈ S := by
      have hn : c ∉ W.image g := by
        intro hw
        rcases hWcolour hw with he | he | he
        · exact hp' he
        · exact hy' he
        · exact hx' he
      rw [hTU, image_union] at h
      exact mem_sdiff.mpr ⟨(mem_union.mp h).resolve_right hn, hn⟩
    let δ : Fin 6 := if g p = g x then 1 else 4
    let code (c : Fin 6) :=
      if c = g p then (1 : Fin 6) else if c = g y then 2 else
      if c = g x then 4 else if c = s then 0 else 5
    have hcodep : code (g p) = 1 := by simp [code]
    have hcodey : code (g y) = 2 := by simp [code, hgyp]
    have hcodex : code (g x) = δ := by
      by_cases h : g p = g x
      · rw [show δ = 1 from if_pos h, ← h]
        exact hcodep
      · simp [δ, h, code, Ne.symm h, Ne.symm hgyx]
    have hinv1 (c) (h : code c = 1) : c = g p := by
      dsimp only [code] at h
      split_ifs at h <;> first | assumption | exact False.elim ((show ¬ _ by decide) h)
    have hinv2 (c) (h : code c = 2) : c = g y := by
      dsimp only [code] at h
      split_ifs at h <;> first | assumption | exact False.elim ((show ¬ _ by decide) h)
    have hinvx (c) (h : code c = δ) : c = g x := by
      by_cases he : g p = g x
      · exact (hinv1 c (by simpa only [δ, if_pos he] using h)).trans he
      · simp only [δ, if_neg he, code] at h
        split_ifs at h <;> first | assumption | exact False.elim ((show ¬ _ by decide) h)
    have hno3 (c) : code c ≠ 3 := by
      dsimp only [code]
      split_ifs <;> decide
    have hcodeinj {a b} (ha : a ∈ T.image g) (hb : b ∈ T.image g)
        (he : code a = code b) : a = b := by
      dsimp only [code] at he
      split_ifs at he <;> try (exact False.elim ((show ¬ _ by decide) he))
      all_goals
        first
        | exact (show a = g p by assumption).trans (show b = g p by assumption).symm
        | exact (show a = g y by assumption).trans (show b = g y by assumption).symm
        | exact (show a = g x by assumption).trans (show b = g x by assumption).symm
        | exact (show a = s by assumption).trans (show b = s by assumption).symm
        | exact hlast (hfresh ha (by assumption) (by assumption) (by assumption))
            (hfresh hb (by assumption) (by assumption) (by assumption))
            (by assumption) (by assumption)
    have hF : ∃ F : Fin G.n → Fin 6, proper A F ∧ (∀ u ∈ U, F u = 0) ∧
        (∀ a ∈ C, F a = f a) ∧ (∀ b ∈ R, F b = f b) ∧ F x = δ := by
      by_cases he : g p = g x
      · exact ⟨f, hf, hU, fun _ _ => rfl, fun _ _ => rfl, by simpa only [δ, if_pos he] using hx⟩
      let P := fun v => v ∈ D ∧ (f v = 1 ∨ f v = 4)
      let J := D.filter (fun w => Within G.graph P x w)
      let Q := D.filter (fun w => f w ≠ 1 ∧ f w ≠ 4)
      have hxJ : x ∈ J := mem_filter.mpr ⟨hTD hxT, .refl ⟨hTD hxT, Or.inl hx⟩⟩
      have hJp {v} (hv : v ∈ J) : Within G.graph P x v := (mem_filter.mp hv).2
      have hQ {v} (hv : v ∈ Q) : f v ≠ 1 ∧ f v ≠ 4 := (mem_filter.mp hv).2
      have hJsub : J ⊆ D \ Q := by
        intro v hv
        have hpv : v ∈ D ∧ (f v = 1 ∨ f v = 4) := (hJp hv).finish
        exact mem_sdiff.mpr ⟨hpv.1, fun hqv => hpv.2.elim (hQ hqv).1 (hQ hqv).2⟩
      have hJcl : ∀ a ∈ J, ∀ b ∈ D \ Q, G.graph.Adj a b → b ∈ J := by
        intro a ha b hb e
        obtain ⟨hbD, hbQ⟩ := mem_sdiff.mp hb
        have hbP : P b := by
          refine ⟨hbD, ?_⟩
          by_contra hn
          exact hbQ (mem_filter.mpr ⟨hbD, fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩)
        exact mem_filter.mpr ⟨hbD, (hJp ha).step e hbP⟩
      obtain ⟨F, hFp, hFJ, hFo, hOther⟩ :=
        IntervalSwap.interval_swap G D J Q f 1 4 hJsub hJcl (fun _ h => hQ h) hf
      refine ⟨F, hFp, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [hOther u (by rw [hU u hu]; decide) (by rw [hU u hu]; decide), hU u hu]
      · intro a ha
        apply hFo
        intro haJ
        have hpa : Within G.graph
            (fun v => v ∈ D ∧ (f v = 1 ∨ f v = 3 ∨ f v = 4)) x a :=
          Within.mono (fun _ h => ⟨h.1, h.2.imp id Or.inr⟩) (hJp haJ)
        exact havoid (hpa.trans (Within.mono
          (fun _ h => ⟨h.1, h.2.imp id Or.inl⟩) (hCp ha).reverse))
      · intro b hb
        apply hFo
        intro hbJ
        have hj : f b = 1 ∨ f b = 4 := (hJp hbJ).finish.2
        rcases hRf hb with hr | hr <;> rcases hj with hj | hj <;>
          exact (show ¬ _ by decide) (hr.symm.trans hj)
      · rw [hFJ x hxJ, hx, Equiv.swap_apply_left]
        exact (if_neg he).symm
    obtain ⟨F, hFp, hFU, hFC, hFR, hFx⟩ := hF
    let target (E : Finset (Fin G.n)) :=
      if h : ∃ u ∈ U, K u = E then code (g (Classical.choose h)) else 0
    let d (a : Fin G.n) := if a ∈ N then (Equiv.swap 0 (target (K a))) (F a) else F a
    have htarget (a) (ha : a ∈ N) (b) (hb : b ∈ D) (hbN : b ∉ N)
        (e : G.graph.Adj a b) : F b ≠ 0 ∧ F b ≠ target (K a) := by
      have hb' : b ∈ C ∨ b ∈ R ∨ b = x := by
        by_contra hn
        exact hbN ((hNmem b).mpr ⟨hb, hn⟩)
      have hb0 : F b ≠ 0 := by
        rcases hb' with h | h | h
        · rw [hFC b h]
          rcases hCf h with he | he <;> rw [he] <;> decide
        · rw [hFR b h]
          rcases hRf h with he | he <;> rw [he] <;> decide
        · rw [h, hFx]
          unfold δ
          split_ifs <;> decide
      refine ⟨hb0, ?_⟩
      by_cases h : ∃ u ∈ U, K u = K a
      · have ht : target (K a) = code (g (Classical.choose h)) := dif_pos h
        rw [ht]
        let u := Classical.choose h
        have hu : u ∈ U := (Classical.choose_spec h).1
        have hk : K u = K a := (Classical.choose_spec h).2
        change F b ≠ code (g u)
        have haL : a ∈ L u := by rw [hLU u hu, hk]; exact hKself ha
        have hforbid (t) (htT : t ∈ T) (hbt : b ∈ L t) : g u ≠ g t := by
          apply hgn u (hUT hu) t htT
          · intro he
            apply hbN
            apply hKs u
            rwa [← hLU u hu, he]
          · exact ⟨a, haL, b, hbt, e⟩
        intro he
        rcases hb' with hC | hR | hX
        · have hn := hforbid p hpT (hLp.symm ▸ hC)
          rw [hFC b hC] at he
          rcases hCf hC with h1 | h3
          · exact hn (hinv1 _ (he.symm.trans h1))
          · exact hno3 _ (he.symm.trans h3)
        · have hn := hforbid y hyT (hLy.symm ▸ hR)
          rw [hFR b hR] at he
          rcases hRf hR with h2 | h3
          · exact hn (hinv2 _ (he.symm.trans h2))
          · exact hno3 _ (he.symm.trans h3)
        · have hn := hforbid x hxT (hLx.symm ▸ (mem_singleton.mpr hX))
          rw [hX, hFx] at he
          exact hn (hinvx _ he.symm)
      · simpa only [target, dif_neg h] using hb0
    have hcross (a) (ha : a ∈ N) (b) (hb : b ∈ D) (hbN : b ∉ N)
        (e : G.graph.Adj a b) : d a ≠ d b := by
      obtain ⟨h0, ht⟩ := htarget a ha b hb hbN e
      simp only [d, if_pos ha, if_neg hbN]
      intro he
      apply hFp a (hNs ha) b hb e
      apply (Equiv.swap 0 (target (K a))).injective
      exact he.trans (Equiv.swap_apply_of_ne_of_ne h0 ht).symm
    have hd : proper A d := by
      intro a ha b hb e
      by_cases haN : a ∈ N <;> by_cases hbN : b ∈ N
      · have haa : Within G.graph (fun v => v ∈ N) a a := .refl haN
        have hab : Within G.graph (fun v => v ∈ N) a b := haa.step e hbN
        have hbK : b ∈ K a := mem_filter.mpr ⟨hbN, hab⟩
        have he : K a = K b := hKe hbK
        simp only [d, if_pos haN, if_pos hbN, he]
        exact fun he' => hFp a ha b hb e ((Equiv.swap 0 (target (K b))).injective he')
      · exact hcross a haN b hb hbN e
      · exact (hcross b hbN a ha haN e.symm).symm
      · simpa only [d, if_neg haN, if_neg hbN] using hFp a ha b hb e
    have hdT (a) (ha : a ∈ T) : d a = code (g a) := by
      rcases hsplit ha with hu | he | he | he | he
      · have hn : ∃ u ∈ U, K u = K a := ⟨a, hu, rfl⟩
        have hrep := Classical.choose_spec hn
        have heq := hge (Classical.choose hn) (hUT hrep.1) a ha
          ((hLU _ hrep.1).trans (hrep.2.trans (hLU a hu).symm))
        simp only [d, if_pos (hUN a hu), target, dif_pos hn, hFU a hu, Equiv.swap_apply_left, heq]
      · subst a
        have hn : p ∉ N := fun h => Finset.disjoint_left.mp hCN hpC h
        simp only [d, if_neg hn, hFC p hpC, hp, hcodep]
      · subst a
        have hn : q ∉ N := fun h => Finset.disjoint_left.mp hCN hqC h
        simp only [d, if_neg hn, hFC q hqC, hq, ← hgpq, hcodep]
      · subst a
        have hn : x ∉ N := fun h => Finset.disjoint_left.mp hXN (mem_singleton_self x) h
        simp only [d, if_neg hn, hFx, hcodex]
      · subst a
        have hn : y ∉ N := fun h => Finset.disjoint_left.mp hRN hyR h
        simp only [d, if_neg hn, hFR y hyR, hy, hcodey]
    have hDmem (a) (ha : a ∉ B) : a ∈ D := by
      by_cases haA : a ∈ A
      · exact mem_union.mpr (Or.inl haA)
      · exact hTD ((hT a).mpr ⟨haA, ha⟩)
    have hBmem (a) (ha : a ∉ A) : a ∈ B ∪ T := by
      by_cases haB : a ∈ B
      · exact mem_union.mpr (Or.inl haB)
      · exact mem_union.mpr (Or.inr ((hT a).mpr ⟨ha, haB⟩))
    have hcol := Glue.partition_glue G 6 A B d g hsep
      (fun a ha b hb e => hd a (hDmem a ha) b (hDmem b hb) e)
      (fun a ha b hb e => hg a (hBmem a ha) b (hBmem b hb) e)
      (by
        intro a haA haB b hbA hbB
        have ha := (hT a).mpr ⟨haA, haB⟩
        have hb := (hT b).mpr ⟨hbA, hbB⟩
        rw [hdT a ha, hdT b hb]
        exact ⟨hcodeinj (mem_image.mpr ⟨a, ha, rfl⟩) (mem_image.mpr ⟨b, hb, rfl⟩),
          congrArg code⟩)
    have hncol : ¬ G.graph.Colorable 6 := by
      first
      | exact hc.1
      | exact hc.2
      | exact hc.not_colorable
      | exact hc.notColorable
      | exact hc.notColourable
      | exact hc.not_colourable
      | unfold SevenColour.CriticalAt at hc; tauto
      | exact?
    exact hncol hcol
  have hKi : Set.InjOn K (↑U : Set (Fin G.n)) := by
    intro a ha b hb he
    exact hgood.1 ha hb (hge a (hUT ha) b (hUT hb)
      ((hLU a ha).trans (he.trans (hLU b hb).symm)))
  exact ⟨(card_image_iff.mpr hKi).trans hUcard, g, hg, hgpq, hgyp, hgyx,
    hgood.1, hgood.2⟩

end PaperFour.UniqueNeighbourOppositePrescription

#print axioms PaperFour.UniqueNeighbourOppositePrescription.unique_neighbour_opposite_prescription
