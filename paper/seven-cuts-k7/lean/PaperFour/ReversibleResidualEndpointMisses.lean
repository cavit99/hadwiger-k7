import PaperFour.FixedContract
import PaperFour.SideContract
import PaperFour.Quotient
import PaperFour.Glue
import PaperFour.TripleDominate

namespace PaperFour.ReversibleResidualEndpointMisses
open C21 C21.Graph Finset
open scoped Classical
private theorem residual_minor_colouring (G : Graph) (q : ℕ)
    (R K S : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt q G)
    (hRK : Disjoint R K) (hRS : Disjoint R S) (hKS : Disjoint K S)
    (hR : ∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun v => v ∈ R) a b)
    (hK : ∀ a ∈ K, ∀ b ∈ K, Within G.graph (fun v => v ∈ K) a b)
    (hpair : ∃ a ∈ R, ∃ b ∈ R, a ≠ b) :
    ∃ c : Fin G.n → Fin q,
      (∀ a ∈ R, ∀ b ∈ R, c a = c b) ∧
      (∀ a ∈ K, ∀ b ∈ K, c a = c b) ∧
      (∀ a b, Within G.graph (fun v => v ∈ S) a b → c a = c b) ∧
      (∀ a b, G.graph.Adj a b →
        ¬ (a ∈ R ∧ b ∈ R) →
        ¬ (a ∈ K ∧ b ∈ K) →
        ¬ (a ∈ S ∧ b ∈ S) → c a ≠ c b) := by
  let Q (a b : Fin G.n) : Prop :=
    (a ∈ R ∧ b ∈ R) ∨ (a ∈ K ∧ b ∈ K) ∨ (a ∈ S ∧ b ∈ S)
  have hsymm : ∀ {a b}, Q a b → Q b a := by
    intro a b h
    rcases h with hr | hk | hs
    · exact Or.inl ⟨hr.2, hr.1⟩
    · exact Or.inr (Or.inl ⟨hk.2, hk.1⟩)
    · exact Or.inr (Or.inr ⟨hs.2, hs.1⟩)
  have htrans : ∀ {a b d}, Q a b → Q b d → Q a d := by
    intro a b d hab hbd
    rcases hab with hr | hk | hs
    · rcases hbd with hr' | hk' | hs'
      · exact Or.inl ⟨hr.1, hr'.2⟩
      · exact (Finset.disjoint_left.mp hRK hr.2 hk'.1).elim
      · exact (Finset.disjoint_left.mp hRS hr.2 hs'.1).elim
    · rcases hbd with hr' | hk' | hs'
      · exact (Finset.disjoint_left.mp hRK hr'.1 hk.2).elim
      · exact Or.inr (Or.inl ⟨hk.1, hk'.2⟩)
      · exact (Finset.disjoint_left.mp hKS hk.2 hs'.1).elim
    · rcases hbd with hr' | hk' | hs'
      · exact (Finset.disjoint_left.mp hRS hr'.1 hs.2).elim
      · exact (Finset.disjoint_left.mp hKS hk'.1 hs.2).elim
      · exact Or.inr (Or.inr ⟨hs.1, hs'.2⟩)
  have hloop (a : Fin G.n) : ¬ G.graph.Adj a a := by
    obtain ⟨h⟩ := G.graph.loopless
    first | exact h a | exact h
  let J : SimpleGraph (Fin G.n) :=
    { Adj := fun a b => G.graph.Adj a b ∧ Q a b
      symm := by
        constructor
        intro a b h
        exact ⟨h.1.symm, hsymm h.2⟩
      loopless := by
        constructor
        intro a h
        exact hloop a h.1 }
  have hle : J ≤ G.graph := by
    intro a b h
    exact h.1
  have hreach (W : Finset (Fin G.n))
      (hW : ∀ a ∈ W, ∀ b ∈ W, Q a b) {a b : Fin G.n}
      (p : Within G.graph (fun v => v ∈ W) a b) : J.Reachable a b := by
    induction p with
    | refl _ => exact ⟨.nil⟩
    | step p e hz ih =>
        have he : J.Adj _ _ := ⟨e, hW _ p.finish _ hz⟩
        exact ih.trans ⟨.cons he .nil⟩
  have hwalk : ∀ {a b : Fin G.n}, J.Walk a b → a = b ∨ Q a b := by
    intro a b p
    induction p with
    | nil => exact Or.inl rfl
    | cons e p ih =>
        have he : Q _ _ := e.2
        rcases ih with heq | hp
        · exact Or.inr (heq ▸ he)
        · exact Or.inr (htrans he hp)
  have hQR : ∀ a ∈ R, ∀ b ∈ R, Q a b := by
    intro a ha b hb
    exact Or.inl ⟨ha, hb⟩
  have hQK : ∀ a ∈ K, ∀ b ∈ K, Q a b := by
    intro a ha b hb
    exact Or.inr (Or.inl ⟨ha, hb⟩)
  have hQS : ∀ a ∈ S, ∀ b ∈ S, Q a b := by
    intro a ha b hb
    exact Or.inr (Or.inr ⟨ha, hb⟩)
  obtain ⟨a, ha, b, hb, hab⟩ := hpair
  obtain ⟨c, heq, hne⟩ :=
    Quotient.colour_components G q hcrit J hle a b
      (hreach R hQR (hR a ha b hb)) hab
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro x hx z hz
    exact heq x z (hreach R hQR (hR x hx z hz))
  · intro x hx z hz
    exact heq x z (hreach K hQK (hK x hx z hz))
  · intro x z p
    exact heq x z (hreach S hQS p)
  · intro x z e hnR hnK hnS
    apply hne x z e
    rintro ⟨p⟩
    rcases hwalk p with hxz | hq
    · rw [← hxz] at e
      exact hloop x e
    · rcases hq with hr | hk | hs
      · exact hnR hr
      · exact hnK hk
      · exact hnS hs
private theorem residual_repaint (G : Graph) (D S U : Finset (Fin G.n))
    (h c : Fin G.n → Fin 6) (code : Fin 6 → Fin 6)
    (hUS : U ⊆ S)
    (hproper : ∀ x ∈ D, ∀ z ∈ D, G.graph.Adj x z → h x ≠ h z)
    (hc : ∀ x z, Within G.graph (fun v => v ∈ S) x z → c x = c z)
    (hzero : ∀ z ∈ D, z ∉ S → h z ≠ 0)
    (hsafe : ∀ u ∈ U, ∀ x, Within G.graph (fun v => v ∈ S) u x →
      ∀ z ∈ D, z ∉ S → G.graph.Adj x z → h z ≠ code (c x))
    (hU : ∀ u ∈ U, h u = 0) :
    ∃ h' : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ z ∈ D, G.graph.Adj x z → h' x ≠ h' z) ∧
      (∀ u ∈ U, h' u = code (c u)) ∧
      (∀ z ∉ S, h' z = h z) := by
  classical
  let active (x : Fin G.n) : Prop :=
    ∃ u ∈ U, Within G.graph (fun v => v ∈ S) u x
  let h' (x : Fin G.n) : Fin 6 :=
    if active x then Equiv.swap 0 (code (c x)) (h x) else h x
  have hmem {x : Fin G.n} (hx : active x) : x ∈ S := by
    obtain ⟨u, hu, p⟩ := hx
    exact p.finish
  have hstep {x z : Fin G.n} (hx : active x)
      (e : G.graph.Adj x z) (hz : z ∈ S) : active z := by
    obtain ⟨u, hu, p⟩ := hx
    exact ⟨u, hu, p.step e hz⟩
  have hcross {x z : Fin G.n} (hxD : x ∈ D) (hzD : z ∈ D)
      (e : G.graph.Adj x z) (hx : active x) (hz : ¬ active z) :
      h' x ≠ h' z := by
    have hzS : z ∉ S := fun hm => hz (hstep hx e hm)
    obtain ⟨u, hu, p⟩ := hx
    have hfix : Equiv.swap 0 (code (c x)) (h z) = h z :=
      Equiv.swap_apply_of_ne_of_ne (hzero z hzD hzS) (hsafe u hu x p z hzD hzS e)
    have hx' : active x := ⟨u, hu, p⟩
    simp only [h', if_pos hx', if_neg hz]
    intro he
    exact hproper x hxD z hzD e
      ((Equiv.swap 0 (code (c x))).injective (he.trans hfix.symm))
  refine ⟨h', ?_, ?_, ?_⟩
  · intro x hxD z hzD e
    by_cases hx : active x
    · by_cases hz : active z
      · have hp : Within G.graph (fun v => v ∈ S) x z :=
          (Within.refl (hmem hx)).step e (hmem hz)
        have heq := hc x z hp
        simp only [h', if_pos hx, if_pos hz, heq]
        intro he
        exact hproper x hxD z hzD e ((Equiv.swap 0 (code (c z))).injective he)
      · exact hcross hxD hzD e hx hz
    · by_cases hz : active z
      · exact (hcross hzD hxD e.symm hz hx).symm
      · simpa only [h', if_neg hx, if_neg hz] using hproper x hxD z hzD e
  · intro u hu
    have hu' : active u := ⟨u, hu, .refl (hUS hu)⟩
    simp [h', hu', hU u hu]
  · intro z hz
    have hz' : ¬ active z := fun ha => hz (hmem ha)
    simp [h', hz']
private theorem residual_palette (V : Finset (Fin 6)) (p y t : Fin 6)
    (hV : V.card ≤ 2) (hpy : p ≠ y) (hty : t ≠ y) :
    ∃ code : Fin 6 → Fin 6,
      Set.InjOn code (↑(insert p (insert y (insert t V))) : Set (Fin 6)) ∧
      code p = 1 ∧ code y = 2 ∧ code t = (if t = p then 1 else 3) ∧
      (∀ a, code a = 0 ∨ code a = 1 ∨ code a = 2 ∨ code a = 5 ∨
        (t ≠ p ∧ code a = 3)) := by
  classical
  let r : Fin 6 := if h : V.Nonempty then h.choose else 0
  have hr (h : V.Nonempty) : r ∈ V := by
    simpa only [r, dif_pos h] using h.choose_spec
  let code (a : Fin 6) : Fin 6 :=
    if a = p then 1 else if a = y then 2 else
      if a = t ∧ t ≠ p then 3 else if a = r then 0 else 5
  have hrest {a : Fin 6} (ha : a ∈ insert p (insert y (insert t V)))
      (hap : a ≠ p) (hay : a ≠ y) (hat : ¬ (a = t ∧ t ≠ p)) : a ∈ V := by
    have hat' : a ≠ t := fun h => hat ⟨h, fun htp => hap (h.trans htp)⟩
    simpa only [Finset.mem_insert, hap, hay, hat', false_or] using ha
  have htwo {a b : Fin 6} (ha : a ∈ V) (hb : b ∈ V)
      (har : a ≠ r) (hbr : b ≠ r) : a = b := by
    by_contra hab
    have hsub : ({a, b, r} : Finset (Fin 6)) ⊆ V := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · exact h.symm ▸ ha
      · exact h.symm ▸ hb
      · exact h.symm ▸ hr ⟨a, ha⟩
    have hcard : ({a, b, r} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, har]),
        Finset.card_insert_of_notMem (by simp [hbr])]
      simp
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    omega
  let decode (a k : Fin 6) : Prop :=
    if k = 1 then a = p else if k = 2 then a = y else
      if k = 3 then a = t else if k = 0 then a = r else
        a ≠ p ∧ a ≠ y ∧ ¬ (a = t ∧ t ≠ p) ∧ a ≠ r
  have hdecode (a : Fin 6) : decode a (code a) := by
    unfold code
    split_ifs with hap hay hat har
    · exact hap
    · exact hay
    · exact hat.1
    · exact har
    · exact ⟨hap, hay, hat, har⟩
  refine ⟨code, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb he
    have da := hdecode a
    have db : decode b (code a) := by rw [he]; exact hdecode b
    unfold decode at da db
    split_ifs at da db
    · exact da.trans db.symm
    · exact da.trans db.symm
    · exact da.trans db.symm
    · exact da.trans db.symm
    · exact htwo (hrest ha da.1 da.2.1 da.2.2.1)
        (hrest hb db.1 db.2.1 db.2.2.1) da.2.2.2 db.2.2.2
  · simp [code]
  · simp [code, Ne.symm hpy]
  · by_cases ht : t = p
    · simp [code, ht]
    · simp [code, ht, hty]
  · intro a
    unfold code
    split_ifs with hap hay hat har
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr ⟨hat.2, rfl⟩)))
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inl rfl)))
private theorem residual_glue_colouring (G : Graph)
    (T A B U P S : Finset (Fin G.n)) (p y t : Fin G.n)
    (h c : Fin G.n → Fin 6)
    (hsep : G.Separated A B)
    (hT : ∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B)
    (hparts : T = U ∪ P ∪ {y, t})
    (hUS : U ⊆ S) (hPS : Disjoint P S) (hyS : y ∉ S) (htS : t ∉ S)
    (hproper : ∀ x ∈ A ∪ T, ∀ z ∈ A ∪ T, G.graph.Adj x z → h x ≠ h z)
    (hcproper : ∀ x ∉ A, ∀ z ∉ A, G.graph.Adj x z → c x ≠ c z)
    (hc : ∀ x z, Within G.graph (fun v => v ∈ S) x z → c x = c z)
    (hcP : ∀ x ∈ P, c x = c p) (hcpy : c p ≠ c y) (hcty : c t ≠ c y)
    (hU : ∀ x ∈ U, h x = 0) (hP : ∀ x ∈ P, h x = 1)
    (hy : h y = 2) (ht : h t = (if c t = c p then 1 else 3))
    (havoid : ∀ z ∈ A ∪ T, z ∉ S → h z ≠ 0 ∧ h z ≠ 5)
    (hmatch : ∀ u ∈ U, ∀ x, Within G.graph (fun v => v ∈ S) u x →
      ∀ z ∈ A ∪ T, z ∉ S → G.graph.Adj x z →
        (c x = c p → h z ≠ 1) ∧
        (c x = c y → h z ≠ 2) ∧
        (c t ≠ c p → c x = c t → h z ≠ 3))
    (hcard : (U.image (fun u => S.filter
      (fun v => Within G.graph (fun z => z ∈ S) u v))).card ≤ 2) :
    G.graph.Colorable 6 := by
  classical
  let C (u : Fin G.n) := S.filter (fun v => Within G.graph (fun z => z ∈ S) u v)
  let V := U.image c
  let read (X : Finset (Fin G.n)) : Fin 6 :=
    if e : ∃ v ∈ U, C v = X then c e.choose else 0
  have hread (u : Fin G.n) (hu : u ∈ U) : read (C u) = c u := by
    have e : ∃ v ∈ U, C v = C u := ⟨u, hu, rfl⟩
    have hm : u ∈ C u := Finset.mem_filter.mpr ⟨hUS hu, .refl (hUS hu)⟩
    rw [← e.choose_spec.2] at hm
    have heq := hc e.choose u (Finset.mem_filter.mp hm).2
    simpa only [read, dif_pos e] using heq
  have hsub : V ⊆ (U.image C).image read := by
    intro a ha
    obtain ⟨u, hu, e⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨C u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
      (hread u hu).trans e⟩
  have hV : V.card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard)
  obtain ⟨code, hinj, hcp, hcy, hct, hpalette⟩ :=
    residual_palette V (c p) (c y) (c t) hV hcpy hcty
  let W := insert (c p) (insert (c y) (insert (c t) V))
  have hpW : c p ∈ W := by simp [W]
  have hyW : c y ∈ W := by simp [W]
  have htW : c t ∈ W := by simp [W]
  have huW (u : Fin G.n) (hu : u ∈ U) : c u ∈ W := by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩)))
  have hsafe (u : Fin G.n) (hu : u ∈ U) (x : Fin G.n)
      (hx : Within G.graph (fun v => v ∈ S) u x)
      (z : Fin G.n) (hzD : z ∈ A ∪ T) (hzS : z ∉ S)
      (e : G.graph.Adj x z) : h z ≠ code (c x) := by
    have hxW : c x ∈ W := by
      rw [← hc u x hx]
      exact huW u hu
    obtain ⟨hm1, hm2, hm3⟩ := hmatch u hu x hx z hzD hzS e
    rcases hpalette (c x) with h0 | h1 | h2 | h5 | ⟨hm, h3⟩
    · rw [h0]
      exact (havoid z hzD hzS).1
    · rw [h1]
      exact hm1 (hinj hxW hpW (h1.trans hcp.symm))
    · rw [h2]
      exact hm2 (hinj hxW hyW (h2.trans hcy.symm))
    · rw [h5]
      exact (havoid z hzD hzS).2
    · rw [h3]
      exact hm3 hm (hinj hxW htW (h3.trans (hct.trans (if_neg hm)).symm))
  obtain ⟨h', hproper', hpaint, hfixed⟩ :=
    residual_repaint G (A ∪ T) S U h c code hUS hproper hc
      (fun z hz hzS => (havoid z hz hzS).1) hsafe hU
  have hon (x : Fin G.n) (hx : x ∈ T) : c x ∈ W ∧ h' x = code (c x) := by
    rw [hparts] at hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (hu | hp) | ey | et
    · exact ⟨huW x hu, hpaint x hu⟩
    · refine ⟨?_, ?_⟩
      · rw [hcP x hp]
        exact hpW
      · rw [hfixed x (Finset.disjoint_left.mp hPS hp), hP x hp, hcP x hp, hcp]
    · subst x
      exact ⟨hyW, (hfixed y hyS).trans (hy.trans hcy.symm)⟩
    · subst x
      exact ⟨htW, (hfixed t htS).trans (ht.trans hct.symm)⟩
  have hout (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left T hxA
    · exact Finset.mem_union_right A ((hT x).2 ⟨hxA, hx⟩)
  apply Glue.partition_glue G 6 A B h' c hsep
    (fun x hx z hz e => hproper' x (hout x hx) z (hout z hz) e) hcproper
  intro x hxA hxB z hzA hzB
  obtain ⟨hxW, hx⟩ := hon x ((hT x).2 ⟨hxA, hxB⟩)
  obtain ⟨hzW, hz⟩ := hon z ((hT z).2 ⟨hzA, hzB⟩)
  rw [hx, hz]
  exact ⟨hinj hxW hzW, congrArg code⟩
private theorem residual_endpoint_minor (G : Graph)
    (A U P R L S : Finset (Fin G.n)) (w v : Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G)
    (hRL : Disjoint R L) (hRS : Disjoint R S) (hLS : Disjoint L S)
    (hR : ∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun z => z ∈ R) a b)
    (hL : ∀ a ∈ L, ∀ b ∈ L, Within G.graph (fun z => z ∈ L) a b)
    (hK : ∀ a ∈ L.erase w, ∀ b ∈ L.erase w,
      Within G.graph (fun z => z ∈ L.erase w) a b)
    (hpair : ∃ a ∈ R, ∃ b ∈ R, a ≠ b)
    (hwL : w ∈ L) (hvL : v ∈ L) (hwv : w ≠ v)
    (hRcut : ∀ a ∈ R, a ∉ A → a ∈ P)
    (hKcut : ∀ a ∈ L.erase w, a ∉ A → a = v)
    (hScut : ∀ a ∈ S, a ∉ A → a ∈ U)
    (hPind : ∀ a ∈ P, ∀ b ∈ P, ¬ G.graph.Adj a b)
    (hUind : ∀ a ∈ U, ∀ b ∈ U, ¬ G.graph.Adj a b) :
    ∃ c : Fin G.n → Fin 6,
      (∀ a ∈ R, ∀ b ∈ R, c a = c b) ∧
      (∀ a ∈ L.erase w, ∀ b ∈ L.erase w, c a = c b) ∧
      (∀ a b, Within G.graph (fun z => z ∈ S) a b → c a = c b) ∧
      (∀ a ∈ S, ∀ b ∉ S, G.graph.Adj a b → c a ≠ c b) ∧
      (∀ a ∉ A, ∀ b ∉ A, G.graph.Adj a b → c a ≠ c b) ∧
      c w ≠ c v := by
  have hRK : Disjoint R (L.erase w) := by
    apply Finset.disjoint_left.mpr
    intro a ha hk
    exact Finset.disjoint_left.mp hRL ha (Finset.mem_erase.mp hk).2
  have hKS : Disjoint (L.erase w) S := by
    apply Finset.disjoint_left.mpr
    intro a hk hs
    exact Finset.disjoint_left.mp hLS (Finset.mem_erase.mp hk).2 hs
  obtain ⟨c, hcR, hcK, hcS, hcne⟩ :=
    residual_minor_colouring G 6 R (L.erase w) S hcrit hRK hRS hKS hR hK hpair
  have hvK : v ∈ L.erase w := Finset.mem_erase.mpr ⟨hwv.symm, hvL⟩
  have hwK : w ∉ L.erase w := by simp
  have hcontact : ∃ b ∈ L.erase w, G.graph.Adj b w := by
    by_contra hn
    have hstay {a b : Fin G.n} (p : Within G.graph (fun z => z ∈ L) a b) :
        a ∈ L.erase w → b ∈ L.erase w := by
      induction p with
      | refl _ => exact id
      | step p e hz ih =>
          intro ha
          have hb := ih ha
          refine Finset.mem_erase.mpr ⟨?_, hz⟩
          intro he
          exact hn ⟨_, hb, by simpa only [he] using e⟩
    exact hwK (hstay (hL v hvL w hwL) hvK)
  refine ⟨c, hcR, hcK, hcS, ?_, ?_, ?_⟩
  · intro a ha b hb e
    exact hcne a b e
      (fun h => Finset.disjoint_left.mp hRS h.1 ha)
      (fun h => Finset.disjoint_left.mp hKS h.1 ha)
      (fun h => hb h.2)
  · intro a ha b hb e
    apply hcne a b e
    · intro h
      exact hPind a (hRcut a h.1 ha) b (hRcut b h.2 hb) e
    · intro h
      exact e.ne ((hKcut a h.1 ha).trans (hKcut b h.2 hb).symm)
    · intro h
      exact hUind a (hScut a h.1 ha) b (hScut b h.2 hb) e
  · obtain ⟨b, hb, e⟩ := hcontact
    have hbL := (Finset.mem_erase.mp hb).2
    have hwb : c w ≠ c b := hcne w b e.symm
      (fun h => Finset.disjoint_left.mp hRL h.1 hwL)
      (fun h => hwK h.1)
      (fun h => Finset.disjoint_left.mp hLS hwL h.1)
    intro he
    exact hwb (he.trans (hcK b hb v hvK).symm)
theorem reversible_residual_endpoint_misses : ∀ (G : Graph) (T A B U P R L : Finset (Fin G.n)) (y t : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let conn := fun (S : Finset (Fin G.n)) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun z => z ∈ S) a b; let proper := fun (h : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → h a ≠ h b; let C := fun u => (D \ (R ∪ L)).filter (fun v => Within G.graph (fun z => z ∈ D \ (R ∪ L)) u v); let F := U.image C; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ P ∪ {y,t} → Disjoint U (P ∪ {y,t}) → Disjoint P {y,t} → y ≠ t → U.card = 3 → P.card = 2 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑(insert t P) : Set (Fin G.n)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∃ p ∈ P, G.graph.Adj y p) → proper f → proper g → (∀ u ∈ U, g u = 0) → (∀ p ∈ P, g p = 1 ∧ f p = 1) → g y = 2 → g t = 3 → f t = 1 → (∀ v ∈ D, f v = g v ∨ f v = Equiv.swap (1 : Fin 6) 3 (g v)) → R ⊆ D → L ⊆ D → R ∩ T = P → L ∩ T = {y,t} → conn R → conn L → conn (L.erase y) → conn (L.erase t) → (∀ v ∈ R, g v = 1 ∨ g v = 4) → (∀ v ∈ L, g v = 2 ∨ g v = 3) → F.card ≤ 2 → F.card = 2 ∧ (∃ X ∈ F, ∀ x ∈ X, ¬ G.graph.Adj x y) ∧ (∃ Y ∈ F, ∀ x ∈ Y, ¬ G.graph.Adj x t) := by
  classical
  intro G T A B U P R L y t f g D conn proper C F
  intro hcrit hsep hT hparts hUdis hPdis hyt hUcard hPcard hUind hTPind
  intro hmax hadj hf hg hgU hgP hgy hgt hft hrev hRD hLD hRP hLY
  intro hRconn hLconn hLy hLt hgR hgL hF
  let S := D \ (R ∪ L)
  have hUT : U ⊆ T := by
    intro x hx
    simp [hparts, hx]
  have hPT : P ⊆ T := by
    intro x hx
    simp [hparts, hx]
  have hyT : y ∈ T := by simp [hparts]
  have htT : t ∈ T := by simp [hparts]
  have hTD : T ⊆ D := fun _ hx => Finset.mem_union_right A hx
  have hfromD {x : Fin G.n} (hx : x ∈ D) (ha : x ∉ A) : x ∈ T :=
    (Finset.mem_union.mp hx).resolve_left ha
  have hPR : P ⊆ R := by
    intro x hx
    rw [← hRP] at hx
    exact (Finset.mem_inter.mp hx).1
  have hyL : y ∈ L := by
    have hx : y ∈ L ∩ T := by rw [hLY]; simp
    exact (Finset.mem_inter.mp hx).1
  have htL : t ∈ L := by
    have hx : t ∈ L ∩ T := by rw [hLY]; simp
    exact (Finset.mem_inter.mp hx).1
  have hLends {x : Fin G.n} (hx : x ∈ L) (hxT : x ∈ T) : x = y ∨ x = t := by
    have hx' := Finset.mem_inter.mpr ⟨hx, hxT⟩
    rw [hLY] at hx'
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx'
  have hUS : U ⊆ S := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hTD (hUT hx), ?_⟩
    intro hxl
    apply Finset.disjoint_left.mp hUdis hx
    rcases Finset.mem_union.mp hxl with hr | hl
    · apply Finset.mem_union_left
      rw [← hRP]
      exact Finset.mem_inter.mpr ⟨hr, hUT hx⟩
    · apply Finset.mem_union_right
      rw [← hLY]
      exact Finset.mem_inter.mpr ⟨hl, hUT hx⟩
  have hRS : Disjoint R S := Finset.disjoint_left.mpr
    (fun _ hr hs => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left L hr))
  have hLS : Disjoint L S := Finset.disjoint_left.mpr
    (fun _ hl hs => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_right R hl))
  have hRL : Disjoint R L := by
    apply Finset.disjoint_left.mpr
    intro x hr hl
    rcases hgR x hr with er | er <;> rcases hgL x hl with el | el <;>
      have he := er.symm.trans el <;> contradiction
  have hPS : Disjoint P S := Finset.disjoint_left.mpr
    (fun _ hp hs => Finset.disjoint_left.mp hRS (hPR hp) hs)
  have hyS : y ∉ S := Finset.disjoint_left.mp hLS hyL
  have htS : t ∉ S := Finset.disjoint_left.mp hLS htL
  have hScut : ∀ x ∈ S, x ∉ A → x ∈ U := by
    intro x hx ha
    have hxT := hfromD (Finset.mem_sdiff.mp hx).1 ha
    rw [hparts] at hxT
    rcases Finset.mem_union.mp hxT with h | h
    · exact (Finset.mem_union.mp h).resolve_right
        (fun hp => Finset.disjoint_left.mp hPS hp hx)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with e | e
      · exact (hyS (e ▸ hx)).elim
      · exact (htS (e ▸ hx)).elim
  have hRcut : ∀ x ∈ R, x ∉ A → x ∈ P := by
    intro x hx ha
    rw [← hRP]
    exact Finset.mem_inter.mpr ⟨hx, hfromD (hRD hx) ha⟩
  have hpair : ∃ a ∈ R, ∃ b ∈ R, a ≠ b := by
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (show 1 < P.card by omega)
    exact ⟨a, hPR ha, b, hPR hb, hab⟩
  have htP : t ∉ P := fun ht' => Finset.disjoint_left.mp hPdis ht' (by simp)
  have hTPT : insert t P ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with e | hp
    · exact e.symm ▸ htT
    · exact hPT hp
  have hTPcard : (insert t P).card = 3 := by
    rw [Finset.card_insert_of_notMem htP, hPcard]
  have hPnone : ∀ a ∈ P, ∀ b ∈ P, ¬ G.graph.Adj a b := by
    intro a ha b hb e
    exact hTPind (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) e.ne e
  have hUnone : ∀ a ∈ U, ∀ b ∈ U, ¬ G.graph.Adj a b := by
    intro a ha b hb e
    exact hUind ha hb e.ne e
  have houtside {z : Fin G.n} (hz : z ∈ D) (hzS : z ∉ S) : z ∈ R ∨ z ∈ L := by
    by_contra hn
    exact hzS (Finset.mem_sdiff.mpr ⟨hz, fun hm => hn (Finset.mem_union.mp hm)⟩)
  have hnc : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.2
    | exact hcrit.not_colorable
    | exact hcrit.notColorable
    | exact hcrit.noncolorable
    | exact hcrit.nonColorable
    | unfold SevenColour.CriticalAt at hcrit
      aesop
    | exact?
  obtain ⟨p, hp, eyp⟩ := hadj
  have hmiss (w : Fin G.n) (hw : w = y ∨ w = t) :
      ∃ X ∈ F, ∀ x ∈ X, ¬ G.graph.Adj x w := by
    by_contra hn
    let v := if w = y then t else y
    have hcase : (w = y ∧ v = t) ∨ (w = t ∧ v = y) := by
      rcases hw with e | e
      · exact Or.inl ⟨e, if_pos e⟩
      · exact Or.inr ⟨e, if_neg (fun he => hyt (he.symm.trans e))⟩
    have hwL : w ∈ L := hw.elim (fun e => e.symm ▸ hyL) (fun e => e.symm ▸ htL)
    have hwS : w ∉ S := Finset.disjoint_left.mp hLS hwL
    have hvL : v ∈ L := by
      rcases hcase with ⟨_, e⟩ | ⟨_, e⟩
      · exact e.symm ▸ htL
      · exact e.symm ▸ hyL
    have hwv : w ≠ v := by
      rcases hcase with ⟨e, e'⟩ | ⟨e, e'⟩
      · simpa only [e, e'] using hyt
      · simpa only [e, e'] using hyt.symm
    have hKconn : conn (L.erase w) := by
      rcases hw with e | e
      · simpa only [e] using hLy
      · simpa only [e] using hLt
    have hKcut : ∀ x ∈ L.erase w, x ∉ A → x = v := by
      intro x hx ha
      obtain ⟨hxw, hxL⟩ := Finset.mem_erase.mp hx
      have he := hLends hxL (hfromD (hLD hxL) ha)
      rcases hcase with ⟨ew, ev⟩ | ⟨ew, ev⟩
      · exact (he.resolve_left (fun e => hxw (e.trans ew.symm))).trans ev.symm
      · exact (he.resolve_right (fun e => hxw (e.trans ew.symm))).trans ev.symm
    obtain ⟨c, hcR, hcK, hcS, hcross, hcproper, hcwv⟩ :=
      residual_endpoint_minor G A U P R L S w v hcrit hRL hRS hLS
        hRconn hLconn hKconn hpair hwL hvL hwv hRcut hKcut hScut hPnone hUnone
    have hcP (x : Fin G.n) (hx : x ∈ P) : c x = c p :=
      hcR x (hPR hx) p (hPR hp)
    have hcpy : c p ≠ c y :=
      (hcproper y ((hT y).mp hyT).1 p ((hT p).mp (hPT hp)).1 eyp).symm
    have hcty : c t ≠ c y := by
      rcases hcase with ⟨e, e'⟩ | ⟨e, e'⟩
      · simpa only [e, e'] using hcwv.symm
      · simpa only [e, e'] using hcwv
    have hloose (u : Fin G.n) (hu : u ∈ U) : c u ≠ c w := by
      intro he
      apply hn
      refine ⟨C u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
      intro x hx e
      obtain ⟨hxS, hux⟩ := Finset.mem_filter.mp hx
      exact hcross x hxS w hwS e ((hcS u x hux).symm.trans he)
    have hmerged (hm : c t = c p) (u : Fin G.n) (hu : u ∈ U) : c u ≠ c p := by
      have huTP : u ∉ insert t P := by
        intro h
        apply Finset.disjoint_left.mp hUdis hu
        rcases Finset.mem_insert.mp h with e | hp'
        · exact Finset.mem_union_right P (by simp [e])
        · exact Finset.mem_union_left {y,t} hp'
      obtain ⟨a, ha, e⟩ := TripleDominate.triple_dominates G T hmax
        (insert t P) hTPT hTPcard hTPind u (Finset.mem_sdiff.mpr ⟨hUT hu, huTP⟩)
      have hca : c a = c p := by
        rcases Finset.mem_insert.mp ha with he | ha'
        · exact (congrArg c he).trans hm
        · exact hcP a ha'
      intro he
      exact hcproper u ((hT u).mp (hUT hu)).1 a ((hT a).mp (hTPT ha)).1 e
        (he.trans hca.symm)
    let h (z : Fin G.n) := if c t = c p then f z else g z
    have hhproper : proper h := by
      intro a ha b hb e
      by_cases hm : c t = c p
      · simpa only [h, if_pos hm] using hf a ha b hb e
      · simpa only [h, if_neg hm] using hg a ha b hb e
    have hshift (z : Fin G.n) (hz : z ∈ D) :
        h z = g z ∨ h z = Equiv.swap (1 : Fin 6) 3 (g z) := by
      by_cases hm : c t = c p
      · simpa only [h, if_pos hm] using hrev z hz
      · exact Or.inl (if_neg hm)
    have hfix (z : Fin G.n) (hz : z ∈ D) (k : Fin 6) (e : g z = k)
        (ek : Equiv.swap (1 : Fin 6) 3 k = k) : h z = k := by
      rcases hshift z hz with he | he
      · exact he.trans e
      · exact he.trans ((congrArg (Equiv.swap (1 : Fin 6) 3) e).trans ek)
    have hhU (u : Fin G.n) (hu : u ∈ U) : h u = 0 :=
      hfix u (hTD (hUT hu)) 0 (hgU u hu) (by decide)
    have hhP (a : Fin G.n) (ha : a ∈ P) : h a = 1 := by
      unfold h
      rw [(hgP a ha).1, (hgP a ha).2]
      split_ifs <;> rfl
    have hhy : h y = 2 := hfix y (hTD hyT) 2 hgy (by decide)
    have hht : h t = (if c t = c p then 1 else 3) := by
      simp only [h, hft, hgt]
    have hhR (z : Fin G.n) (hz : z ∈ R) : h z = 1 ∨ h z = 3 ∨ h z = 4 := by
      rcases hgR z hz with e | e
      · rcases hshift z (hRD hz) with h' | h'
        · exact Or.inl (h'.trans e)
        · rw [e] at h'
          exact Or.inr (Or.inl (h'.trans (by decide)))
      · exact Or.inr (Or.inr (hfix z (hRD hz) 4 e (by decide)))
    have hhL (z : Fin G.n) (hz : z ∈ L) : h z = 1 ∨ h z = 2 ∨ h z = 3 := by
      rcases hgL z hz with e | e
      · exact Or.inr (Or.inl (hfix z (hLD hz) 2 e (by decide)))
      · rcases hshift z (hLD hz) with h' | h'
        · exact Or.inr (Or.inr (h'.trans e))
        · rw [e] at h'
          exact Or.inl (h'.trans (by decide))
    have havoid (z : Fin G.n) (hz : z ∈ D) (hzS : z ∉ S) : h z ≠ 0 ∧ h z ≠ 5 := by
      rcases houtside hz hzS with hr | hl
      · rcases hhR z hr with e | e | e <;> rw [e] <;> decide
      · rcases hhL z hl with e | e | e <;> rw [e] <;> decide
    have hguard {u x z a : Fin G.n} (hu : u ∈ U)
        (hx : Within G.graph (fun s => s ∈ S) u x)
        (ha : a ∈ L) (hz : z ∈ L) (hzS : z ∉ S) (e : G.graph.Adj x z)
        (hne : a ≠ w → z ≠ w) : c x ≠ c a := by
      by_cases haw : a = w
      · rw [haw, ← hcS u x hx]
        exact hloose u hu
      · intro he
        exact hcross x hx.finish z hzS e
          (he.trans (hcK a (Finset.mem_erase.mpr ⟨haw, ha⟩)
            z (Finset.mem_erase.mpr ⟨hne haw, hz⟩)))
    apply hnc
    refine residual_glue_colouring G T A B U P S p y t h c hsep hT hparts
      hUS hPS hyS htS hhproper hcproper hcS hcP hcpy hcty hhU hhP hhy hht havoid ?_ hF
    intro u hu x hx z hz hzS e
    refine ⟨?_, ?_, ?_⟩
    · intro he h1
      by_cases hm : c t = c p
      · exact hmerged hm u hu ((hcS u x hx).trans he)
      · rcases houtside hz hzS with hr | hl
        · exact hcross x hx.finish z hzS e (he.trans (hcR p (hPR hp) z hr))
        · have hz1 : g z = 1 := (show h z = g z from if_neg hm).symm.trans h1
          rcases hgL z hl with h2 | h3
          · exact (by decide : (2 : Fin 6) ≠ 1) (h2.symm.trans hz1)
          · exact (by decide : (3 : Fin 6) ≠ 1) (h3.symm.trans hz1)
    · intro he h2
      rcases houtside hz hzS with hr | hl
      · rcases hhR z hr with h1 | h3 | h4
        · exact (by decide : (1 : Fin 6) ≠ 2) (h1.symm.trans h2)
        · exact (by decide : (3 : Fin 6) ≠ 2) (h3.symm.trans h2)
        · exact (by decide : (4 : Fin 6) ≠ 2) (h4.symm.trans h2)
      · refine hguard hu hx hyL hl hzS e ?_ he
        intro hyw hzw
        rcases hw with hwy | hwt
        · exact hyw hwy.symm
        · have ht2 : h t = 2 := (congrArg h (hzw.trans hwt)).symm.trans h2
          rw [hht] at ht2
          split_ifs at ht2
          · exact (by decide : (1 : Fin 6) ≠ 2) ht2
          · exact (by decide : (3 : Fin 6) ≠ 2) ht2
    · intro hm he h3
      rcases houtside hz hzS with hr | hl
      · have hz3 : g z = 3 := (show h z = g z from if_neg hm).symm.trans h3
        rcases hgR z hr with h1 | h4
        · exact (by decide : (1 : Fin 6) ≠ 3) (h1.symm.trans hz3)
        · exact (by decide : (4 : Fin 6) ≠ 3) (h4.symm.trans hz3)
      · refine hguard hu hx htL hl hzS e ?_ he
        intro htw hzw
        rcases hw with hwy | hwt
        · have hy3 : h y = 3 := (congrArg h (hzw.trans hwy)).symm.trans h3
          exact (by decide : (2 : Fin 6) ≠ 3) (hhy.symm.trans hy3)
        · exact htw hwt.symm
  have hmy := hmiss y (Or.inl rfl)
  have hmt := hmiss t (Or.inr rfl)
  obtain ⟨X, hXF, hXy⟩ := hmy
  have hyU : y ∉ U := fun hyu => Finset.disjoint_left.mp hUdis hyu (by simp)
  obtain ⟨u, hu, eyu⟩ := TripleDominate.triple_dominates G T hmax U hUT hUcard
    hUind y (Finset.mem_sdiff.mpr ⟨hyT, hyU⟩)
  have huC : u ∈ C u := Finset.mem_filter.mpr ⟨hUS hu, .refl (hUS hu)⟩
  have hneq : C u ≠ X := by
    intro e
    exact hXy u (e ▸ huC) eyu.symm
  have hsub : ({C u, X} : Finset (Finset (Fin G.n))) ⊆ F := by
    intro Z hZ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with e | e
    · exact e.symm ▸ (Finset.mem_image.mpr ⟨u, hu, rfl⟩ : C u ∈ F)
    · exact e.symm ▸ hXF
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hneq), Finset.card_singleton] at hle
  exact ⟨Nat.le_antisymm hF hle, ⟨X, hXF, hXy⟩, hmt⟩

end PaperFour.ReversibleResidualEndpointMisses

#print axioms PaperFour.ReversibleResidualEndpointMisses.reversible_residual_endpoint_misses
