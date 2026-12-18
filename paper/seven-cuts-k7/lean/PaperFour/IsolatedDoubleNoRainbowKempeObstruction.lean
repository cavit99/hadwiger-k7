import PaperFour.SwitchOne

namespace PaperFour.IsolatedDoubleNoRainbowKempeObstruction
open C21 C21.Graph Finset
open scoped Classical
private theorem doubleKempeSwitch (G : Graph) (D : Finset (Fin G.n))
    (f : Fin G.n → Fin 6) (i j : Fin 6) (x : Fin G.n)
    (hf : ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → f u ≠ f v) :
    ∃ g : Fin G.n → Fin 6,
      (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → g u ≠ g v) ∧
      (∀ w, Within G.graph (fun v => v ∈ D ∧ (f v = i ∨ f v = j)) x w →
        g w = Equiv.swap i j (f w)) ∧
      (∀ w, ¬ Within G.graph (fun v => v ∈ D ∧ (f v = i ∨ f v = j)) x w →
        g w = f w) := by
  classical
  let R := fun w => Within G.graph (fun v => v ∈ D ∧ (f v = i ∨ f v = j)) x w
  let g := fun w => if R w then Equiv.swap i j (f w) else f w
  have hon (w) (h : R w) : g w = Equiv.swap i j (f w) := by simp [g, h]
  have hoff (w) (h : ¬ R w) : g w = f w := by simp [g, h]
  have cross {u v} (h : G.graph.Adj u v) (hv : v ∈ D)
      (huR : R u) (hvR : ¬ R v) : g u ≠ g v := by
    intro he
    rw [hon u huR, hoff v hvR] at he
    apply hvR
    apply Within.step huR h
    refine ⟨hv, ?_⟩
    rcases (Within.finish huR).2 with hi | hj
    · rw [hi, Equiv.swap_apply_left] at he
      exact Or.inr he.symm
    · rw [hj, Equiv.swap_apply_right] at he
      exact Or.inl he.symm
  refine ⟨g, ?_, hon, hoff⟩
  intro u hu v hv h
  by_cases huR : R u <;> by_cases hvR : R v
  · rw [hon u huR, hon v hvR]
    exact fun he => hf u hu v hv h ((Equiv.swap i j).injective he)
  · exact cross h hv huR hvR
  · exact Ne.symm (cross h.symm hu hvR huR)
  · rw [hoff u huR, hoff v hvR]
    exact hf u hu v hv h
private theorem doubleKempeNonsplitting (G : Graph) (A T U : Finset (Fin G.n))
    (a b c d : Fin G.n) (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let W := ({a,b,c,d} : Finset (Fin G.n))
    let proper := fun (g : Fin G.n → Fin 6) =>
      ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y
    let link := fun (g : Fin G.n → Fin 6) (i j : Fin 6) (x y : Fin G.n) =>
      Within G.graph (fun w => w ∈ D ∧ (g w = i ∨ g w = j)) x y
    let S := ({3,4,5} : Finset (Fin 6))
    T = U ∪ W → proper f → (∀ u ∈ U, f u = 0) →
    f a = 1 → f b = 1 → f c = 2 → f d = 2 →
    (¬ ∃ g : Fin G.n → Fin 6, proper g ∧
      (∀ u ∈ U, ∀ v ∈ T, g v = g u ↔ v ∈ U) ∧ Set.InjOn g (↑W : Set (Fin G.n))) →
    (∃ k ∈ S, ∀ j ∈ S, j ≠ k → link f 1 j a b) ∨
    (∃ k ∈ S, ∀ j ∈ S, j ≠ k → link f 2 j c d) := by
  classical
  intro D W proper link S hT hf hU ha hb hc hd hno
  have hWD : W ⊆ D := by
    intro w hw
    apply Finset.mem_union.mpr
    right
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr hw)
  have haD : a ∈ D := hWD (by simp [W])
  have hcD : c ∈ D := hWD (by simp [W])
  have keep {F H : Fin G.n → Fin 6} {i j : Fin 6} {x w : Fin G.n}
      (hout : ∀ v, ¬ link F i j x v → H v = F v)
      (hi : F w ≠ i) (hj : F w ≠ j) : H w = F w :=
    hout w (fun h => (Within.finish h).2.elim hi hj)
  let L := S.filter (fun i => ¬ link f 1 i a b)
  let R := S.filter (fun j => ¬ link f 2 j c d)
  have spare (i : Fin 6) (hi : i ∈ S) : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  have hLR : ∀ i ∈ L, ∀ j ∈ R, i = j := by
    intro i hi j hj
    by_contra hij
    have hji : j ≠ i := fun h => hij h.symm
    have hi' : i ∈ S ∧ ¬ link f 1 i a b := Finset.mem_filter.mp hi
    have hj' : j ∈ S ∧ ¬ link f 2 j c d := Finset.mem_filter.mp hj
    obtain ⟨hi0, hi1, hi2⟩ := spare i hi'.1
    obtain ⟨hj0, hj1, hj2⟩ := spare j hj'.1
    obtain ⟨g, hg, gon, goff⟩ := doubleKempeSwitch G D f 1 i a hf
    have ga : g a = i := by
      rw [gon a (Within.refl ⟨haD, Or.inl ha⟩), ha, Equiv.swap_apply_left]
    have gb : g b = 1 := (goff b hi'.2).trans hb
    have gc : g c = 2 :=
      (keep goff (by rw [hc]; decide) (by rw [hc]; exact hi2.symm)).trans hc
    have gd : g d = 2 :=
      (keep goff (by rw [hd]; decide) (by rw [hd]; exact hi2.symm)).trans hd
    have gu (u) (hu : u ∈ U) : g u = 0 :=
      (keep goff (by rw [hU u hu]; decide)
        (by rw [hU u hu]; exact hi0.symm)).trans (hU u hu)
    have hsplit : ¬ link g 2 j c d := by
      intro h
      apply hj'.2
      refine Within.mono ?_ h
      intro w hw
      refine ⟨hw.1, ?_⟩
      have hwc := hw.2
      by_cases hwR : link f 1 i a w
      · rcases (Within.finish hwR).2 with h1 | hiw
        · rw [gon w hwR, h1, Equiv.swap_apply_left] at hwc
          exact (hwc.elim hi2 hij).elim
        · rw [gon w hwR, hiw, Equiv.swap_apply_right] at hwc
          exact (hwc.elim (by decide) hj1.symm).elim
      · rwa [goff w hwR] at hwc
    obtain ⟨e, he, eon, eoff⟩ := doubleKempeSwitch G D g 2 j c hg
    have ea : e a = i :=
      (keep eoff (by rw [ga]; exact hi2) (by rw [ga]; exact hij)).trans ga
    have eb : e b = 1 :=
      (keep eoff (by rw [gb]; decide) (by rw [gb]; exact hj1.symm)).trans gb
    have ec : e c = j := by
      rw [eon c (Within.refl ⟨hcD, Or.inl gc⟩), gc, Equiv.swap_apply_left]
    have ed : e d = 2 := (eoff d hsplit).trans gd
    have eu (u) (hu : u ∈ U) : e u = 0 :=
      (keep eoff (by rw [gu u hu]; decide)
        (by rw [gu u hu]; exact hj0.symm)).trans (gu u hu)
    have ew (w) (hw : w ∈ W) : e w ≠ 0 := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [ea]; exact hi0
      · rw [eb]; decide
      · rw [ec]; exact hj0
      · rw [ed]; decide
    apply hno
    refine ⟨e, he, ?_, ?_⟩
    · intro u hu v hv
      rw [eu u hu]
      constructor
      · intro hv0
        rw [hT] at hv
        exact (Finset.mem_union.mp hv).elim id (fun hw => (ew v hw hv0).elim)
      · exact eu v
    · intro x hx y hy hxy
      change x ∈ W at hx
      change y ∈ W at hy
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx hy
      have h12 : (1 : Fin 6) ≠ 2 := by decide
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [ea, eb, ec, ed, hi1, hi1.symm, hi2, hi2.symm, hj1, hj1.symm,
          hj2, hj2.symm, hij, hji, h12, h12.symm] at hxy <;> rfl
  by_cases hL : L.Nonempty
  · obtain ⟨i, hi⟩ := hL
    refine Or.inr ⟨i, (Finset.mem_filter.mp hi).1, ?_⟩
    intro j hj hji
    by_contra h
    have hjR : j ∈ R := Finset.mem_filter.mpr ⟨hj, h⟩
    exact hji (hLR i hi j hjR).symm
  · refine Or.inl ⟨3, by simp [S], ?_⟩
    intro j hj _
    by_contra h
    exact hL ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩⟩
private theorem doubleKempeSpareRename (P : Fin 6 → Prop)
    (h : ∃ k ∈ ({3,4,5} : Finset (Fin 6)),
      ∀ j ∈ ({3,4,5} : Finset (Fin 6)), j ≠ k → P j) :
    ∃ (E : Equiv (Fin 6) (Fin 6)) (s r : Fin 6),
      E 0 = 0 ∧ E 1 = 1 ∧ E 2 = 2 ∧ E s = 4 ∧ E r = 5 ∧ P s ∧ P r := by
  obtain ⟨k, hk, hP⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact ⟨Equiv.refl _, 4, 5, rfl, rfl, rfl, rfl, rfl,
      hP 4 (by simp) (by decide), hP 5 (by simp) (by decide)⟩
  · exact ⟨Equiv.swap 3 4, 3, 5, by decide, by decide, by decide,
      by decide, by decide, hP 3 (by simp) (by decide), hP 5 (by simp) (by decide)⟩
  · exact ⟨Equiv.swap 3 5, 4, 3, by decide, by decide, by decide,
      by decide, by decide, hP 4 (by simp) (by decide), hP 3 (by simp) (by decide)⟩

private theorem doubleKempeNormalize (G : Graph) (A T U : Finset (Fin G.n))
    (a b c d : Fin G.n) (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let W := ({a,b,c,d} : Finset (Fin G.n))
    let proper := fun (g : Fin G.n → Fin 6) =>
      ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y
    let link := fun (g : Fin G.n → Fin 6) (i j : Fin 6) (x y : Fin G.n) =>
      Within G.graph (fun w => w ∈ D ∧ (g w = i ∨ g w = j)) x y
    [a,b,c,d].Nodup → T = U ∪ W → proper f → (∀ u ∈ U, f u = 0) →
    f a = 1 → f b = 1 → f c = 2 → f d = 2 →
    (¬ ∃ g : Fin G.n → Fin 6, proper g ∧
      (∀ u ∈ U, ∀ v ∈ T, g v = g u ↔ v ∈ U) ∧ Set.InjOn g (↑W : Set (Fin G.n))) →
    ∃ (p q z t : Fin G.n) (F : Fin G.n → Fin 6),
      [p,q,z,t].Nodup ∧ W = {p,q,z,t} ∧ proper F ∧
      (∀ u ∈ U, F u = 0) ∧ F p = 1 ∧ F q = 1 ∧ F z = 2 ∧ F t = 2 ∧
      link F 1 4 p q ∧ link F 1 5 p q := by
  classical
  intro D W proper link hn hT hf hU ha hb hc hd hno
  let ready := fun (p q z t : Fin G.n) (F : Fin G.n → Fin 6) =>
    [p,q,z,t].Nodup ∧ W = {p,q,z,t} ∧ proper F ∧
      (∀ u ∈ U, F u = 0) ∧ F p = 1 ∧ F q = 1 ∧ F z = 2 ∧ F t = 2 ∧
      link F 1 4 p q ∧ link F 1 5 p q
  have pack (p q z t : Fin G.n) (i j s r : Fin 6) (E : Equiv (Fin 6) (Fin 6))
      (hn' : [p,q,z,t].Nodup) (hW : W = {p,q,z,t})
      (hp : f p = i) (hq : f q = i) (hz : f z = j) (ht : f t = j)
      (E0 : E 0 = 0) (Ei : E i = 1) (Ej : E j = 2) (Es : E s = 4) (Er : E r = 5)
      (hs : link f i s p q) (hr : link f i r p q) : ready p q z t (E ∘ f) := by
    refine ⟨hn', hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy e
      exact hf x hx y hy hxy (E.injective e)
    · intro u hu
      change E (f u) = 0
      rw [hU u hu, E0]
    · exact (congrArg E hp).trans Ei
    · exact (congrArg E hq).trans Ei
    · exact (congrArg E hz).trans Ej
    · exact (congrArg E ht).trans Ej
    · refine Within.mono ?_ hs
      intro w hw
      exact ⟨hw.1, hw.2.elim (fun h => Or.inl ((congrArg E h).trans Ei))
        (fun h => Or.inr ((congrArg E h).trans Es))⟩
    · refine Within.mono ?_ hr
      intro w hw
      exact ⟨hw.1, hw.2.elim (fun h => Or.inl ((congrArg E h).trans Ei))
        (fun h => Or.inr ((congrArg E h).trans Er))⟩
  rcases doubleKempeNonsplitting G A T U a b c d f hT hf hU ha hb hc hd hno with h | h
  · obtain ⟨E, s, r, E0, E1, E2, Es, Er, hs, hr⟩ :=
      doubleKempeSpareRename (fun k => link f 1 k a b) h
    exact ⟨a, b, c, d, E ∘ f,
      pack a b c d 1 2 s r E hn rfl ha hb hc hd E0 E1 E2 Es Er hs hr⟩
  · obtain ⟨E, s, r, E0, E1, E2, Es, Er, hs, hr⟩ :=
      doubleKempeSpareRename (fun k => link f 2 k c d) h
    have hna := (List.nodup_cons.mp hn).1
    have hnb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    have hnc := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
    have hab : a ≠ b := fun e => hna (by simp [e])
    have hac : a ≠ c := fun e => hna (by simp [e])
    have had : a ≠ d := fun e => hna (by simp [e])
    have hbc : b ≠ c := fun e => hnb (by simp [e])
    have hbd : b ≠ d := fun e => hnb (by simp [e])
    have hcd : c ≠ d := fun e => (List.nodup_cons.mp hnc).1 (by simp [e])
    have hn' : [c,d,a,b].Nodup := by
      simp [List.nodup_cons, hab, hac.symm, had.symm, hbc.symm, hbd.symm, hcd]
    have hW : W = {c,d,a,b} := by
      ext w
      simp only [W, Finset.mem_insert, Finset.mem_singleton]
      tauto
    let E' := E.trans (Equiv.swap (1 : Fin 6) 2)
    refine ⟨c, d, a, b, E' ∘ f,
      pack c d a b 2 1 s r E' hn' hW hc hd ha hb ?_ ?_ ?_ ?_ ?_ hs hr⟩
    · change Equiv.swap (1 : Fin 6) 2 (E 0) = 0
      rw [E0] <;> decide
    · change Equiv.swap (1 : Fin 6) 2 (E 2) = 1
      rw [E2, Equiv.swap_apply_right]
    · change Equiv.swap (1 : Fin 6) 2 (E 1) = 2
      rw [E1, Equiv.swap_apply_left]
    · change Equiv.swap (1 : Fin 6) 2 (E s) = 4
      rw [Es] <;> decide
    · change Equiv.swap (1 : Fin 6) 2 (E r) = 5
      rw [Er] <;> decide
private theorem doubleKempeNoStableTriple (G : Graph) (W : Finset (Fin G.n))
    (hind : ∀ I ⊆ W, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)))
    {x y r : Fin G.n} (hx : x ∈ W) (hy : y ∈ W) (hr : r ∈ W)
    (hxy : x ≠ y) (hxr : x ≠ r) (hyr : y ≠ r)
    (hxyA : ¬ G.graph.Adj x y) (hxrA : ¬ G.graph.Adj x r)
    (hyrA : ¬ G.graph.Adj y r) : False := by
  have hsub : ({x,y,r} : Finset (Fin G.n)) ⊆ W := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hr
  have hcard : ({x,y,r} : Finset (Fin G.n)).card = 3 := by
    have hx' : x ∉ ({y,r} : Finset (Fin G.n)) := by simp [hxy, hxr]
    have hy' : y ∉ ({r} : Finset (Fin G.n)) := by simp [hyr]
    rw [Finset.card_insert_of_notMem hx', Finset.card_insert_of_notMem hy'] <;> simp
  apply hind _ hsub hcard
  intro u hu v hv huv
  change u ∈ ({x,y,r} : Finset (Fin G.n)) at hu
  change v ∈ ({x,y,r} : Finset (Fin G.n)) at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact (huv rfl).elim
    | exact hxyA
    | exact hxrA
    | exact hyrA
    | exact fun e => hxyA e.symm
    | exact fun e => hxrA e.symm
    | exact fun e => hyrA e.symm

theorem isolated_double_no_rainbow_kempe_obstruction : ∀ (G : Graph) (A T U : Finset (Fin G.n)) (a b c d : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W := ({a,b,c,d} : Finset (Fin G.n)); let K := ({1,2,3} : Finset (Fin 6)); let proper := fun (g : Fin G.n → Fin 6) => ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y; let link := fun (g : Fin G.n → Fin 6) (i j : Fin 6) (x y : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (g w = i ∨ g w = j)) x y; [a,b,c,d].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ W, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → proper f → (∀ u ∈ U, f u = 0) → f a = 1 → f b = 1 → f c = 2 → f d = 2 → (¬ ∃ g, proper g ∧ (∀ u ∈ U, ∀ v ∈ T, g v = g u ↔ v ∈ U) ∧ Set.InjOn g (↑W : Set (Fin G.n))) → ∃ (p q z t : Fin G.n) (g : Fin G.n → Fin 6), [p,q,z,t].Nodup ∧ W = {p,q,z,t} ∧ proper g ∧ (∀ u ∈ U, g u = 0) ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ link g 1 4 p q ∧ link g 1 5 p q ∧ ((g t = 2 ∧ link g 2 3 z t) ∨ (g t = 3 ∧ ∀ i ∈ K, ∀ j ∈ K, i < j → (∀ x ∈ W, ∀ y ∈ W, g x = i → g y = j → ¬ G.graph.Adj x y) → ∃ e, proper e ∧ (∀ w ∈ D, e w = g w ∨ e w = Equiv.swap i j (g w)) ∧ (∀ w ∈ W, g w = i ∨ g w = j → e w = i))) := by
  classical
  intro G A T U a b c d f D W K proper link hn hT _hdisj _hcard
    hind hf hU ha hb hc hd hno
  obtain ⟨p, q, z, t, F, hn', hW, hF, hFU, hp, hq, hz, ht, h14, h15⟩ :=
    doubleKempeNormalize G A T U a b c d f hn hT hf hU ha hb hc hd hno
  change W = ({p,q,z,t} : Finset (Fin G.n)) at hW
  by_cases hzt : link F 2 3 z t
  · exact ⟨p, q, z, t, F, hn', hW, hF, hFU, hp, hq, hz, h14, h15,
      Or.inl ⟨ht, hzt⟩⟩
  have hWD : W ⊆ D := by
    intro w hw
    apply Finset.mem_union.mpr
    right
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr hw)
  have hpW : p ∈ W := by rw [hW]; simp
  have hqW : q ∈ W := by rw [hW]; simp
  have hzW : z ∈ W := by rw [hW]; simp
  have htW : t ∈ W := by rw [hW]; simp
  obtain ⟨g, hg, gon, goff⟩ := doubleKempeSwitch G D F 2 3 t hF
  have keep {w : Fin G.n} (h2 : F w ≠ 2) (h3 : F w ≠ 3) : g w = F w :=
    goff w (fun h => (Within.finish h).2.elim h2 h3)
  have gp : g p = 1 :=
    (keep (by rw [hp]; decide) (by rw [hp]; decide)).trans hp
  have gq : g q = 1 :=
    (keep (by rw [hq]; decide) (by rw [hq]; decide)).trans hq
  have gz : g z = 2 := (goff z (fun h => hzt (Within.reverse h))).trans hz
  have gt : g t = 3 := by
    rw [gon t (Within.refl ⟨hWD htW, Or.inl ht⟩), ht, Equiv.swap_apply_left]
  have gU (u) (hu : u ∈ U) : g u = 0 :=
    (keep (by rw [hFU u hu]; decide) (by rw [hFU u hu]; decide)).trans (hFU u hu)
  have keepLink (k : Fin 6) (hk2 : k ≠ 2) (hk3 : k ≠ 3)
      (h : link F 1 k p q) : link g 1 k p q := by
    refine Within.mono ?_ h
    intro w hw
    refine ⟨hw.1, ?_⟩
    rcases hw.2 with h1 | hk
    · exact Or.inl ((keep (by rw [h1]; decide) (by rw [h1]; decide)).trans h1)
    · exact Or.inr ((keep (by rw [hk]; exact hk2) (by rw [hk]; exact hk3)).trans hk)
  refine ⟨p, q, z, t, g, hn', hW, hg, gU, gp, gq, gz,
    keepLink 4 (by decide) (by decide) h14, keepLink 5 (by decide) (by decide) h15,
    Or.inr ⟨gt, ?_⟩⟩
  have hnp := (List.nodup_cons.mp hn').1
  have hnq := (List.nodup_cons.mp (List.nodup_cons.mp hn').2).1
  have hpq : p ≠ q := fun e => hnp (by simp [e])
  have hpz : p ≠ z := fun e => hnp (by simp [e])
  have hpt : p ≠ t := fun e => hnp (by simp [e])
  have hqz : q ≠ z := fun e => hnq (by simp [e])
  have hqt : q ≠ t := fun e => hnq (by simp [e])
  have hpqA : ¬ G.graph.Adj p q := fun h =>
    hg p (hWD hpW) q (hWD hqW) h (gp.trans gq.symm)
  intro i hi j hj hij hadj
  simp only [K, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    try (exfalso; revert hij; decide)
  · exact (doubleKempeNoStableTriple G W hind hpW hqW hzW hpq hpz hqz hpqA
      (hadj p hpW z hzW gp gz) (hadj q hqW z hzW gq gz)).elim
  · exact (doubleKempeNoStableTriple G W hind hpW hqW htW hpq hpt hqt hpqA
      (hadj p hpW t htW gp gt) (hadj q hqW t htW gq gt)).elim
  · refine ⟨F, hF, ?_, ?_⟩
    · intro w _
      by_cases hw : link F 2 3 t w
      · right
        rcases (Within.finish hw).2 with h | h
        · rw [gon w hw, h, Equiv.swap_apply_left, Equiv.swap_apply_right]
        · rw [gon w hw, h, Equiv.swap_apply_right, Equiv.swap_apply_left]
      · exact Or.inl (goff w hw).symm
    · intro w hw hcol
      change w ∈ W at hw
      rw [hW] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have hbad : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3) := by decide
      rcases hw with rfl | rfl | rfl | rfl
      · rw [gp] at hcol
        exact (hbad hcol).elim
      · rw [gq] at hcol
        exact (hbad hcol).elim
      · exact hz
      · exact ht

end PaperFour.IsolatedDoubleNoRainbowKempeObstruction

#print axioms PaperFour.IsolatedDoubleNoRainbowKempeObstruction.isolated_double_no_rainbow_kempe_obstruction
