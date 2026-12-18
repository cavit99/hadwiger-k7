import PaperFour.FixedContract
import PaperFour.Glue
import PaperFour.IntervalSwap

namespace PaperFour.TwoPairProtectedReroute
open C21 C21.Graph Finset
open scoped Classical
private theorem paint_separated_regions (G : Graph) (D : Finset (Fin G.n))
    (f : Fin G.n → Fin 6) {ι : Type*} (P : ι → Finset (Fin G.n))
    (c : ι → Fin 6)
    (hsep : ∀ i j, i ≠ j → G.Separated (P i) (P j))
    (hguard : ∀ i, ∀ x ∈ P i, ∀ y ∈ D, y ∉ P i →
      G.graph.Adj x y → (f x = 0 ∨ f x = c i) → f y ≠ 0 ∧ f y ≠ c i)
    (hf : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ i, ∀ x ∈ P i, g x = Equiv.swap 0 (c i) (f x)) ∧
      (∀ x, (∀ i, x ∉ P i) → g x = f x) := by
  classical
  let g : Fin G.n → Fin 6 := fun x =>
    if h : ∃ i, x ∈ P i then Equiv.swap 0 (c (Classical.choose h)) (f x) else f x
  have hpaint (i : ι) (x : Fin G.n) (hx : x ∈ P i) :
      g x = Equiv.swap 0 (c i) (f x) := by
    have hex : ∃ j, x ∈ P j := ⟨i, hx⟩
    have he : Classical.choose hex = i := by
      by_contra hn
      exact Finset.disjoint_left.mp (hsep _ _ hn).1 (Classical.choose_spec hex) hx
    simp only [g, dif_pos hex, he]
  have hout (x : Fin G.n) (hx : ∀ i, x ∉ P i) : g x = f x := by
    have hn : ¬ ∃ i, x ∈ P i := fun ⟨i, hi⟩ => hx i hi
    simp only [g, dif_neg hn]
  have hcross (i : ι) (x y : Fin G.n) (hx : x ∈ D) (hy : y ∈ D)
      (hxi : x ∈ P i) (hyi : y ∉ P i) (e : G.graph.Adj x y) :
      Equiv.swap 0 (c i) (f x) ≠ f y := by
    by_cases hc : f x = 0 ∨ f x = c i
    · obtain ⟨h0, hi⟩ := hguard i x hxi y hy hyi e hc
      have hfix : Equiv.swap 0 (c i) (f y) = f y :=
        Equiv.swap_apply_of_ne_of_ne h0 hi
      intro he
      exact hf x hx y hy e ((Equiv.swap 0 (c i)).injective (he.trans hfix.symm))
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hc (Or.inl h))
          (fun h => hc (Or.inr h))]
      exact hf x hx y hy e
  refine ⟨g, ?_, hpaint, hout⟩
  intro x hx y hy e
  by_cases hex : ∃ i, x ∈ P i
  · obtain ⟨i, hxi⟩ := hex
    by_cases hey : ∃ j, y ∈ P j
    · obtain ⟨j, hyj⟩ := hey
      by_cases hij : i = j
      · subst j
        rw [hpaint i x hxi, hpaint i y hyj]
        intro he
        exact hf x hx y hy e ((Equiv.swap 0 (c i)).injective he)
      · exact ((hsep i j hij).2 x hxi y hyj e).elim
    · have hyn : ∀ j, y ∉ P j := fun j hj => hey ⟨j, hj⟩
      rw [hpaint i x hxi, hout y hyn]
      exact hcross i x y hx hy hxi (hyn i) e
  · have hxn : ∀ i, x ∉ P i := fun i hi => hex ⟨i, hi⟩
    by_cases hey : ∃ j, y ∈ P j
    · obtain ⟨j, hyj⟩ := hey
      rw [hout x hxn, hpaint j y hyj]
      exact (hcross j y x hy hx hyj (hxn j) e.symm).symm
    · have hyn : ∀ j, y ∉ P j := fun j hj => hey ⟨j, hj⟩
      rw [hout x hxn, hout y hyn]
      exact hf x hx y hy e

private theorem paint_residual_components (G : Graph) (D R L : Finset (Fin G.n))
    (f k : Fin G.n → Fin 6)
    (hf : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y)
    (hR : ∀ x ∈ R, f x = 1 ∨ f x = 4)
    (hL : ∀ x ∈ L, f x = 2 ∨ f x = 3)
    (hk : ∀ x ∈ D \ (R ∪ L), k x = 0 ∨ k x = 1 ∨ k x = 2 ∨ k x = 5)
    (hconst : ∀ x ∈ D \ (R ∪ L), ∀ y ∈ D \ (R ∪ L),
      G.graph.Adj x y → k x = k y)
    (hmissR : ∀ x ∈ D \ (R ∪ L), k x = 1 → ∀ y ∈ R, ¬ G.graph.Adj x y)
    (hmissL : ∀ x ∈ D \ (R ∪ L), k x = 2 → ∀ y ∈ L, ¬ G.graph.Adj x y) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ R ∪ L, g x = f x) ∧
      (∀ x ∈ D \ (R ∪ L), f x = 0 → g x = k x) := by
  classical
  let P := fun i : Fin 6 => (D \ (R ∪ L)).filter (fun x => k x = i)
  have hsep : ∀ i j, i ≠ j → G.Separated (P i) (P j) := by
    intro i j hij
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hxi hxj
      exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
    · intro x hx y hy e
      obtain ⟨hxD, hxi⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyD, hyj⟩ := Finset.mem_filter.mp hy
      exact hij (hxi.symm.trans ((hconst x hxD y hyD e).trans hyj))
  have hguard : ∀ i, ∀ x ∈ P i, ∀ y ∈ D, y ∉ P i →
      G.graph.Adj x y → (f x = 0 ∨ f x = i) → f y ≠ 0 ∧ f y ≠ i := by
    intro i x hx y hy hyn e _
    obtain ⟨hxD, hxi⟩ := Finset.mem_filter.mp hx
    have hybag : y ∈ R ∪ L := by
      by_contra h
      have hyD := Finset.mem_sdiff.mpr ⟨hy, h⟩
      exact hyn (Finset.mem_filter.mpr ⟨hyD, (hconst x hxD y hyD e).symm.trans hxi⟩)
    rw [← hxi]
    rcases Finset.mem_union.mp hybag with hyR | hyL
    · have hn : k x ≠ 1 := fun h => hmissR x hxD h y hyR e
      rcases hR y hyR with h | h
      · exact ⟨by rw [h]; decide, by rw [h]; exact hn.symm⟩
      · refine ⟨by rw [h]; decide, ?_⟩
        rcases hk x hxD with hc | hc | hc | hc <;> rw [h, hc] <;> decide
    · have hn : k x ≠ 2 := fun h => hmissL x hxD h y hyL e
      rcases hL y hyL with h | h
      · exact ⟨by rw [h]; decide, by rw [h]; exact hn.symm⟩
      · refine ⟨by rw [h]; decide, ?_⟩
        rcases hk x hxD with hc | hc | hc | hc <;> rw [h, hc] <;> decide
  obtain ⟨g, hg, hpaint, hout⟩ :=
    paint_separated_regions G D f P (fun i => i) hsep hguard hf
  refine ⟨g, hg, ?_, ?_⟩
  · intro x hx
    exact hout x (fun i hi => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2 hx)
  · intro x hx hzero
    have hmem : x ∈ P (k x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
    rw [hpaint (k x) x hmem, hzero]
    simp
private theorem paint_rerouted_components (G : Graph) (D R L X U : Finset (Fin G.n))
    (p : Fin G.n) (f k : Fin G.n → Fin 6)
    (hf : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y)
    (hR : ∀ x ∈ R, f x = 1 ∨ f x = 4)
    (hL : ∀ x ∈ L, f x = 2 ∨ f x = 3)
    (hRL : R ⊆ D \ L)
    (hpR : p ∈ R) (hpX : p ∈ X)
    (hconn : ∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun w => w ∈ R) x y)
    (hU : U ⊆ D \ (R ∪ L)) (hzero : ∀ u ∈ U, f u = 0)
    (hold : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ¬ Within G.graph (fun w => w ∈ D \ (R ∪ L)) u v)
    (hXS : ∀ u ∈ U, ∀ x,
      Within G.graph (fun w => w ∈ D \ L ∧ (f w = 0 ∨ f w = 2)) u x → x ∉ X)
    (hk : ∀ u ∈ U, k u = 0 ∨ k u = 1 ∨ k u = 2 ∨ k u = 5)
    (hconst : ∀ u ∈ U, ∀ v ∈ U,
      Within G.graph (fun w => w ∈ D \ (L ∪ X)) u v → k u = k v)
    (hmissX : ∀ u ∈ U, k u = 1 → ∀ x,
      Within G.graph (fun w => w ∈ D \ (L ∪ X)) u x →
      ∀ y ∈ X, ¬ G.graph.Adj x y)
    (hmissL : ∀ u ∈ U, k u = 2 → ∀ x,
      Within G.graph (fun w => w ∈ D \ (L ∪ X)) u x →
      ∀ y ∈ L, ¬ G.graph.Adj x y) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ R ∪ L, g x = f x) ∧ (∀ u ∈ U, g u = k u) := by
  classical
  let O := D \ (R ∪ L)
  let H := D \ L
  let N := D \ (L ∪ X)
  let J := fun w => w ∈ H ∧ (f w = 0 ∨ f w = 2)
  have hOH : ∀ w ∈ O, w ∈ H := by
    intro w hw
    obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨hd, fun hl => hn (Finset.mem_union_right R hl)⟩
  have hNH : ∀ w ∈ N, w ∈ H := by
    intro w hw
    obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨hd, fun hl => hn (Finset.mem_union_left X hl)⟩
  have hHN : ∀ w ∈ H, w ∉ X → w ∈ N := by
    intro w hw hx
    obtain ⟨hd, hl⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨hd, fun hn => (Finset.mem_union.mp hn).elim hl hx⟩
  have hJO : ∀ w, J w → w ∈ O := by
    intro w hw
    obtain ⟨hd, hl⟩ := Finset.mem_sdiff.mp hw.1
    refine Finset.mem_sdiff.mpr ⟨hd, ?_⟩
    intro hb
    rcases Finset.mem_union.mp hb with hr | hr
    · rcases hR w hr with hc | hc <;> rcases hw.2 with hz | hz <;> simp [hc] at hz
    · exact hl hr
  have hJu (u) (hu : u ∈ U) : J u := ⟨hOH u (hU hu), Or.inl (hzero u hu)⟩
  have hJN (u) (hu : u ∈ U) {x}
      (a : Within G.graph J u x) : Within G.graph (fun w => w ∈ N) u x := by
    induction a with
    | refl hj => exact .refl (hHN u hj.1 (hXS u hu u (.refl hj)))
    | step q e hz ih =>
        exact .step ih e (hHN _ hz.1 (hXS u hu _ (.step q e hz)))
  have hext (u) (hu : u ∈ U) (h1 : k u = 1) {x y}
      (a : Within G.graph (fun w => w ∈ N) u x)
      (b : Within G.graph (fun w => w ∈ H) x y) :
      Within G.graph (fun w => w ∈ N) u y := by
    induction b with
    | refl => exact a
    | step q e hz ih =>
        exact .step ih e (hHN _ hz (fun hy => hmissX u hu h1 _ ih _ hy e))
  have hNO (u) (hu : u ∈ U) (h1 : k u = 1) {x}
      (a : Within G.graph (fun w => w ∈ N) u x) : x ∈ O := by
    obtain ⟨hd, hl⟩ := Finset.mem_sdiff.mp (hNH x a.finish)
    refine Finset.mem_sdiff.mpr ⟨hd, ?_⟩
    intro hb
    rcases Finset.mem_union.mp hb with hr | hr
    · have ap := hext u hu h1 a ((hconn x hr p hpR).mono (fun _ hw => hRL hw))
      exact (Finset.mem_sdiff.mp ap.finish).2 (Finset.mem_union_right L hpX)
    · exact hl hr
  let reach := fun (i : Fin 6) (u x : Fin G.n) =>
    if i = 1 then Within G.graph (fun w => w ∈ N) u x
    else if i = 2 then Within G.graph J u x
    else Within G.graph (fun w => w ∈ O) u x
  have hreachOld (u x) (h1 : k u ≠ 1) (a : reach (k u) u x) :
      Within G.graph (fun w => w ∈ O) u x := by
    by_cases h2 : k u = 2
    · have aj : Within G.graph J u x := by simpa only [reach, if_neg h1, if_pos h2] using a
      exact aj.mono hJO
    · simpa only [reach, if_neg h1, if_neg h2] using a
  have hreachO (u) (hu : u ∈ U) (x) (a : reach (k u) u x) : x ∈ O := by
    by_cases h1 : k u = 1
    · exact hNO u hu h1 (by simpa only [reach, if_pos h1] using a)
    · exact (hreachOld u x h1 a).finish
  have link {F : Fin G.n → Prop} {x y : Fin G.n} (hx : F x) (hy : F y)
      (e : x = y ∨ G.graph.Adj x y) : Within G.graph F x y := by
    rcases e with h | h
    · rw [h]
      exact .refl hy
    · exact .step (.refl hx) h hy
  have noLinkOne (u v x y) (hu : u ∈ U) (hv : v ∈ U) (h1 : k u = 1)
      (hv1 : k v ≠ 1) (a : reach (k u) u x) (b : reach (k v) v y)
      (e : x = y ∨ G.graph.Adj x y) : False := by
    have an : Within G.graph (fun w => w ∈ N) u x := by
      simpa only [reach, if_pos h1] using a
    have bh := (hreachOld v y hv1 b).mono hOH
    have xy := link (hNH x an.finish) bh.finish e
    exact hv1 ((hconst u hu v hv (hext u hu h1 an (xy.trans bh.reverse))).symm.trans h1)
  have noLink (u v x y) (hu : u ∈ U) (hv : v ∈ U) (hne : k u ≠ k v)
      (a : reach (k u) u x) (b : reach (k v) v y)
      (e : x = y ∨ G.graph.Adj x y) : False := by
    by_cases h1 : k u = 1
    · exact noLinkOne u v x y hu hv h1 (fun h => hne (h1.trans h.symm)) a b e
    by_cases h2 : k v = 1
    · exact noLinkOne v u y x hv hu h2 h1 b a (e.elim
        (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    have ao := hreachOld u x h1 a
    have bo := hreachOld v y h2 b
    exact hold u hu v hv (fun h => hne (congrArg k h))
      (ao.trans ((link ao.finish bo.finish e).trans bo.reverse))
  let P := fun i : Fin 6 => Finset.univ.filter (fun x => ∃ u ∈ U, k u = i ∧ reach i u x)
  have hsep : ∀ i j, i ≠ j → G.Separated (P i) (P j) := by
    intro i j hn
    have forbid : ∀ x ∈ P i, ∀ y ∈ P j, (x = y ∨ G.graph.Adj x y) → False := by
      intro x hx y hy e
      obtain ⟨u, hu, hi, a⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨v, hv, hj, b⟩ := (Finset.mem_filter.mp hy).2
      exact noLink u v x y hu hv (fun h => hn (hi.symm.trans (h.trans hj)))
        (hi.symm ▸ a) (hj.symm ▸ b) e
    exact ⟨Finset.disjoint_left.mpr (fun x hx hy => forbid x hx x hy (Or.inl rfl)),
      fun x hx y hy e => forbid x hx y hy (Or.inr e)⟩
  have hguard : ∀ i, ∀ x ∈ P i, ∀ y ∈ D, y ∉ P i → G.graph.Adj x y →
      (f x = 0 ∨ f x = i) → f y ≠ 0 ∧ f y ≠ i := by
    intro i x hx y hy hyn e hc
    obtain ⟨u, hu, hi, a⟩ := (Finset.mem_filter.mp hx).2
    subst i
    have put (b : reach (k u) u y) : False :=
      hyn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, rfl, b⟩⟩)
    rcases hk u hu with h0 | h1 | h2 | h5
    · have hx0 : f x = 0 := hc.elim id (fun h => h.trans h0)
      have hn : f y ≠ 0 := fun h =>
        hf x (Finset.mem_sdiff.mp (hreachO u hu x a)).1 y hy e (hx0.trans h.symm)
      simpa only [h0] using And.intro hn hn
    · have an : Within G.graph (fun w => w ∈ N) u x := by
        simpa only [reach, if_pos h1] using a
      by_cases hl : y ∈ L
      · rcases hL y hl with h | h <;> simp [h, h1]
      · have b := hext u hu h1 an
          (Within.step (Within.refl (hNH x an.finish)) e (Finset.mem_sdiff.mpr ⟨hy, hl⟩))
        exact (put (by simpa only [reach, if_pos h1] using b)).elim
    · have hn : k u ≠ 1 := by rw [h2]; decide
      have aj : Within G.graph J u x := by
        simpa only [reach, if_neg hn, if_pos h2] using a
      have hl : y ∉ L := fun hl => hmissL u hu h2 x (hJN u hu aj) y hl e
      have notPair (hc' : f y = 0 ∨ f y = 2) : False := by
        have b : Within G.graph J u y := .step aj e ⟨Finset.mem_sdiff.mpr ⟨hy, hl⟩, hc'⟩
        exact put (by simpa only [reach, if_neg hn, if_pos h2] using b)
      rw [h2]
      exact ⟨fun h => notPair (Or.inl h), fun h => notPair (Or.inr h)⟩
    · have hn : k u ≠ 1 := by rw [h5]; decide
      have hm : k u ≠ 2 := by rw [h5]; decide
      have hb : y ∈ R ∪ L := by
        by_contra h
        have b := Within.step (hreachOld u x hn a) e
          (show y ∈ O from Finset.mem_sdiff.mpr ⟨hy, h⟩)
        exact put (by simpa only [reach, if_neg hn, if_neg hm] using b)
      rcases Finset.mem_union.mp hb with hr | hl
      · rcases hR y hr with h | h <;> simp [h, h5]
      · rcases hL y hl with h | h <;> simp [h, h5]
  obtain ⟨g, hg, hpaint, hout⟩ :=
    paint_separated_regions G D f P (fun i => i) hsep hguard hf
  refine ⟨g, hg, ?_, ?_⟩
  · intro x hx
    apply hout
    intro i hxi
    obtain ⟨u, hu, hi, a⟩ := (Finset.mem_filter.mp hxi).2
    exact (Finset.mem_sdiff.mp (hreachO u hu x (hi.symm ▸ a))).2 hx
  · intro u hu
    have a : reach (k u) u u := by
      by_cases h1 : k u = 1
      · simpa only [reach, if_pos h1] using hJN u hu (Within.refl (hJu u hu))
      · by_cases h2 : k u = 2
        · simpa only [reach, if_neg h1, if_pos h2] using
            (Within.refl (G := G.graph) (hJu u hu))
        · simpa only [reach, if_neg h1, if_neg h2] using
            (Within.refl (G := G.graph) (B := fun w => w ∈ O) (hU hu))
    have hmem : u ∈ P (k u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, rfl, a⟩⟩
    rw [hpaint (k u) u hmem, hzero u hu]
    simp
private theorem opposite_colour_prescription (G : Graph) (U : Finset (Fin G.n))
    (b : Fin G.n → Fin 6) (i j : Fin 6) (hU : U.card = 3) (hij : i ≠ j) :
    (Set.InjOn b (↑U : Set (Fin G.n)) ∧ Disjoint (U.image b) {i, j}) ∨
      ∃ σ : Fin 6 → Fin 6,
        (∀ a, σ a = 1 ↔ a = i) ∧
        (∀ a, σ a = 2 ↔ a = j) ∧
        (∀ a, σ a = 0 ∨ σ a = 1 ∨ σ a = 2 ∨ σ a = 5) ∧
        Set.InjOn σ (↑(U.image b ∪ {i, j}) : Set (Fin 6)) := by
  classical
  let F : Finset (Fin 6) := U.image b \ {i, j}
  by_cases hF : F.card ≤ 2
  · have hcover : ∃ a d : Fin 6, ∀ x ∈ F, x = a ∨ x = d := by
      by_cases hne : F.Nonempty
      · obtain ⟨a, ha⟩ := hne
        by_cases herase : (F.erase a).Nonempty
        · obtain ⟨d, hd⟩ := herase
          have hda : d ≠ a := (Finset.mem_erase.mp hd).1
          have hdF : d ∈ F := (Finset.mem_erase.mp hd).2
          refine ⟨a, d, ?_⟩
          intro x hx
          by_contra hn
          have hxa : x ≠ a := fun h => hn (Or.inl h)
          have hxd : x ≠ d := fun h => hn (Or.inr h)
          have hsub : ({x, d, a} : Finset (Fin 6)) ⊆ F := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with h | h | h
            · exact h.symm ▸ hx
            · exact h.symm ▸ hdF
            · exact h.symm ▸ ha
          have hthree : ({x, d, a} : Finset (Fin 6)).card = 3 := by
            simp [hxa, hxd, hda]
          have hle := Finset.card_le_card hsub
          omega
        · refine ⟨a, a, fun x hx => Or.inl ?_⟩
          by_contra hn
          exact herase ⟨x, Finset.mem_erase.mpr ⟨hn, hx⟩⟩
      · exact ⟨0, 0, fun x hx => (hne ⟨x, hx⟩).elim⟩
    obtain ⟨a, d, had⟩ := hcover
    let σ : Fin 6 → Fin 6 := fun x =>
      if x = i then 1 else if x = j then 2 else if x = a then 0 else 5
    have hσi (x : Fin 6) (hi : x = i) : σ x = 1 := by
      unfold σ
      rw [if_pos hi]
    have hσj (x : Fin 6) (hi : x ≠ i) (hj : x = j) : σ x = 2 := by
      unfold σ
      rw [if_neg hi, if_pos hj]
    have hσa (x : Fin 6) (hi : x ≠ i) (hj : x ≠ j) (ha : x = a) : σ x = 0 := by
      unfold σ
      rw [if_neg hi, if_neg hj, if_pos ha]
    have hσd (x : Fin 6) (hi : x ≠ i) (hj : x ≠ j) (ha : x ≠ a) : σ x = 5 := by
      unfold σ
      rw [if_neg hi, if_neg hj, if_neg ha]
    have hone (x : Fin 6) : σ x = 1 ↔ x = i := by
      by_cases hi : x = i
      · rw [hσi x hi] <;> simp [hi]
      · by_cases hj : x = j
        · rw [hσj x hi hj] <;> simp [hi]
        · by_cases ha : x = a
          · rw [hσa x hi hj ha] <;> simp [hi]
          · rw [hσd x hi hj ha] <;> simp [hi]
    have htwo (x : Fin 6) : σ x = 2 ↔ x = j := by
      by_cases hi : x = i
      · have hj : x ≠ j := fun h => hij (hi.symm.trans h)
        rw [hσi x hi] <;> simp [hj]
      · by_cases hj : x = j
        · rw [hσj x hi hj] <;> simp [hj]
        · by_cases ha : x = a
          · rw [hσa x hi hj ha] <;> simp [hj]
          · rw [hσd x hi hj ha] <;> simp [hj]
    refine Or.inr ⟨σ, hone, htwo, ?_, ?_⟩
    · intro x
      by_cases hi : x = i
      · exact Or.inr (Or.inl (hσi x hi))
      · by_cases hj : x = j
        · exact Or.inr (Or.inr (Or.inl (hσj x hi hj)))
        · by_cases ha : x = a
          · exact Or.inl (hσa x hi hj ha)
          · exact Or.inr (Or.inr (Or.inr (hσd x hi hj ha)))
    · intro x hx y hy he
      by_cases hxi : x = i
      · exact hxi.trans ((hone y).mp (he.symm.trans ((hone x).mpr hxi))).symm
      by_cases hxj : x = j
      · exact hxj.trans ((htwo y).mp (he.symm.trans ((htwo x).mpr hxj))).symm
      have hyi : y ≠ i := fun h => hxi ((hone x).mp (he.trans ((hone y).mpr h)))
      have hyj : y ≠ j := fun h => hxj ((htwo x).mp (he.trans ((htwo y).mpr h)))
      have fresh (z : Fin 6) (hz : z ∈ U.image b ∪ {i, j}) (hi : z ≠ i) (hj : z ≠ j) :
          z ∈ F := by
        have hn : z ∉ ({i, j} : Finset (Fin 6)) := by simp [hi, hj]
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hz).resolve_right hn, hn⟩
      by_cases hxa : x = a
      · have hya : y = a := by
          by_contra hn
          exact (by decide : (0 : Fin 6) ≠ 5)
            ((hσa x hxi hxj hxa).symm.trans (he.trans (hσd y hyi hyj hn)))
        exact hxa.trans hya.symm
      · have hya : y ≠ a := by
          intro h
          exact (by decide : (5 : Fin 6) ≠ 0)
            ((hσd x hxi hxj hxa).symm.trans (he.trans (hσa y hyi hyj h)))
        exact ((had x (fresh x hx hxi hxj)).resolve_left hxa).trans
          ((had y (fresh y hy hyi hyj)).resolve_left hya).symm
  · have hsub : F ⊆ U.image b := fun _ hx => (Finset.mem_sdiff.mp hx).1
    have hle := Finset.card_le_card hsub
    have himage : (U.image b).card ≤ U.card := Finset.card_image_le
    have heq : (U.image b).card = U.card := by omega
    have hfull : F = U.image b := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine Or.inl ⟨Finset.card_image_iff.mp heq, Finset.disjoint_left.mpr ?_⟩
    intro x hx
    exact (Finset.mem_sdiff.mp (show x ∈ F by rwa [hfull])).2
private theorem connected_tag_quotient (G : Graph) {ι : Type*} (tag : Fin G.n → ι)
    (a b : Fin G.n) (hab : a ≠ b)
    (path : Within G.graph (fun w => tag w = tag a) a b) :
    ∃ (Q : Type) (_ : Fintype Q) (π : Fin G.n → Q),
      (∀ x y, π x = π y ↔ Within G.graph (fun w => tag w = tag x) x y) ∧
        (∀ i : Q, (SimpleGraph.induce (π ⁻¹' {i}) G.graph).Connected) ∧
        Fintype.card Q < G.n := by
  classical
  let S : Setoid (Fin G.n) :=
    { r := fun x y => Within G.graph (fun w => tag w = tag x) x y
      iseqv :=
        { refl := fun _ => Within.refl rfl
          symm := by
            intro x y h
            change Within G.graph (fun w => tag w = tag x) x y at h
            change Within G.graph (fun w => tag w = tag y) y x
            have he : tag y = tag x := h.finish
            rw [he]
            exact h.reverse
          trans := by
            intro x y z hxy hyz
            change Within G.graph (fun w => tag w = tag x) x y at hxy
            change Within G.graph (fun w => tag w = tag y) y z at hyz
            change Within G.graph (fun w => tag w = tag x) x z
            have he : tag y = tag x := hxy.finish
            rw [he] at hyz
            exact hxy.trans hyz } }
  let Q := Quotient S
  let π : Fin G.n → Q := Quotient.mk S
  have hsurj : Function.Surjective π := by
    intro i
    refine Quotient.inductionOn i ?_
    intro x
    exact ⟨x, rfl⟩
  letI : Finite Q := Finite.of_surjective π hsurj
  letI : Fintype Q := Fintype.ofFinite Q
  have heq (x y : Fin G.n) :
      π x = π y ↔ Within G.graph (fun w => tag w = tag x) x y :=
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  refine ⟨Q, inferInstance, π, heq, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := hsurj i
    have hs : (π ⁻¹' {i}) =
        {y | Within G.graph (fun w => tag w = tag x) x y} ∪ (∅ : Set (Fin G.n)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.union_empty, Set.mem_setOf_eq]
      exact ⟨fun h => (heq x y).mp (hx.trans h.symm),
        fun h => ((heq x y).mpr h).symm.trans hx⟩
    rw [hs]
    apply PaperFour.Bundle.within_union_attached_connected
      (G := G.graph) (B := fun w => tag w = tag x) (a := x)
      (U := (∅ : Set (Fin G.n))) rfl
    intro y hy
    simp at hy
  · have habπ : π a = π b := (heq a b).mpr path
    let E : Finset (Fin G.n) := Finset.univ.erase b
    have himage : E.image π = Finset.univ := by
      ext i
      constructor
      · intro _
        exact Finset.mem_univ i
      · intro _
        obtain ⟨x, hx⟩ := hsurj i
        by_cases hxb : x = b
        · exact Finset.mem_image.mpr
            ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩,
              habπ.trans (hxb ▸ hx)⟩
        · exact Finset.mem_image.mpr
            ⟨x, Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩, hx⟩
    have hle : (E.image π).card ≤ E.card := Finset.card_image_le
    rw [himage, Finset.card_univ] at hle
    have hE : E.card = G.n - 1 := by
      simp [E, Finset.card_erase_of_mem (Finset.mem_univ b)]
    have hn := b.isLt
    omega
private theorem colour_connected_fibres (G : Graph) {Q : Type} [Finite Q]
    (critical : Paper2.MinorMinimalNonSixColourable G.graph) (π : Fin G.n → Q)
    (hc : ∀ i : Q, (SimpleGraph.induce (π ⁻¹' {i}) G.graph).Connected)
    (hcard : Paper2.order Q < Paper2.order (Fin G.n)) :
    ∃ b : Fin G.n → Fin 6,
      (∀ x y, π x = π y → b x = b y) ∧
        (∀ x y, G.graph.Adj x y → π x ≠ π y → b x ≠ b y) := by
  classical
  letI : Fintype Q := Fintype.ofFinite Q
  let s : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let ρ : Fin G.n → Fin (Fintype.card Q) := fun x => s (π x)
  let F : Fin (Fintype.card Q) → Set (Fin G.n) := fun i => ρ ⁻¹' {i}
  let H : SimpleGraph (Fin (Fintype.card Q)) :=
    { Adj := fun i j => i ≠ j ∧ ∃ x ∈ F i, ∃ y ∈ F j, G.graph.Adj x y
      symm := ⟨by
        rintro i j ⟨hne, x, hx, y, hy, e⟩
        exact ⟨hne.symm, y, hy, x, hx, e.symm⟩⟩
      loopless := ⟨by
        intro i h
        exact h.1 rfl⟩ }
  have hconn (i) : (SimpleGraph.induce (F i) G.graph).Connected := by
    have he : F i = π ⁻¹' {s.symm i} := by
      ext x
      change s (π x) = i ↔ π x = s.symm i
      exact ⟨fun h => s.injective (h.trans (s.apply_symm_apply i).symm),
        fun h => (congrArg s h).trans (s.apply_symm_apply i)⟩
    rw [he]
    exact hc (s.symm i)
  have hdisj : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    change ρ x = i at hx
    change ρ x = j at hy
    exact hij (hx.symm.trans hy)
  have hlink : ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ F i, ∃ y ∈ F j, G.graph.Adj x y := by
    intro i j h
    exact h.2
  have hmodel : Paper2.IsMinor H G.graph := by
    first
    | exact ⟨F, hdisj, hconn, hlink⟩
    | exact ⟨F, hconn, hdisj, hlink⟩
    | exact ⟨⟨F, hdisj, hconn, hlink⟩⟩
    | exact ⟨⟨F, hconn, hdisj, hlink⟩⟩
    | exact?
  have hm : Fintype.card Q < G.n := by
    simpa [Paper2.order, Nat.card_eq_fintype_card] using hcard
  have hnoiso : IsEmpty (H ≃g G.graph) := by
    refine ⟨fun e => ?_⟩
    have he := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at he
    exact (Nat.ne_of_lt hm) he
  obtain ⟨_, hminor⟩ := critical
  obtain ⟨c⟩ := hminor H hmodel hnoiso
  refine ⟨fun x => c (ρ x), fun x y h => congrArg (fun i : Q => c (s i)) h, ?_⟩
  intro x y e hn
  have he : H.Adj (ρ x) (ρ y) := ⟨fun h => hn (s.injective h), x, rfl, y, rfl, e⟩
  exact c.valid he
private theorem opposite_from_two_bags (G : Graph) (D Y R L : Finset (Fin G.n))
    (p q z : Fin G.n) (critical : Paper2.MinorMinimalNonSixColourable G.graph)
    (hRD : R ⊆ D) (hLD : L ⊆ D) (hRL : Disjoint R L)
    (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q) (hz : z ∈ L)
    (hconnR : ∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun w => w ∈ R) x y)
    (hconnL : ∀ x ∈ L, ∀ y ∈ L, Within G.graph (fun w => w ∈ L) x y)
    (htouch : ∃ x ∈ R, ∃ y ∈ L, G.graph.Adj x y)
    (hind : ∀ x ∈ Y, ∀ y ∈ Y, G.graph.Adj x y →
      ¬ ((x ∈ R ∧ y ∈ R) ∨ (x ∈ L ∧ y ∈ L) ∨
        (x ∈ D \ (R ∪ L) ∧ y ∈ D \ (R ∪ L)))) :
    ∃ b : Fin G.n → Fin 6,
      (∀ x ∈ Y, ∀ y ∈ Y, G.graph.Adj x y → b x ≠ b y) ∧
      (∀ x ∈ R, b x = b p) ∧ (∀ x ∈ L, b x = b z) ∧ b p ≠ b z ∧
      (∀ x y, Within G.graph (fun w => w ∈ D \ (R ∪ L)) x y → b x = b y) ∧
      (∀ x ∈ D \ (R ∪ L), ∀ y ∈ R ∪ L, G.graph.Adj x y → b x ≠ b y) := by
  classical
  let O := D \ (R ∪ L)
  let tag : Fin G.n → Fin 3 ⊕ Fin G.n := fun x =>
    if x ∈ R then Sum.inl 0
    else if x ∈ L then Sum.inl 1
    else if x ∈ D then Sum.inl 2
    else Sum.inr x
  have tagR (x) (hx : x ∈ R) : tag x = Sum.inl 0 := by
    simp [tag, hx]
  have tagL (x) (hx : x ∈ L) : tag x = Sum.inl 1 := by
    have hn : x ∉ R := fun hr => Finset.disjoint_left.mp hRL hr hx
    simp [tag, hn, hx]
  have tagO (x) (hx : x ∈ O) : tag x = Sum.inl 2 := by
    obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hx
    have hr : x ∉ R := fun h => hn (Finset.mem_union_left L h)
    have hl : x ∉ L := fun h => hn (Finset.mem_union_right R h)
    simp [tag, hr, hl, hd]
  have hloc (x) : (x ∈ R ∧ tag x = Sum.inl 0) ∨ (x ∈ L ∧ tag x = Sum.inl 1) ∨
      (x ∈ O ∧ tag x = Sum.inl 2) ∨ tag x = Sum.inr x := by
    by_cases hr : x ∈ R
    · exact Or.inl ⟨hr, tagR x hr⟩
    by_cases hl : x ∈ L
    · exact Or.inr (Or.inl ⟨hl, tagL x hl⟩)
    by_cases hd : x ∈ D
    · have hx : x ∈ O := Finset.mem_sdiff.mpr ⟨hd, fun h =>
        (Finset.mem_union.mp h).elim hr hl⟩
      exact Or.inr (Or.inr (Or.inl ⟨hx, tagO x hx⟩))
    · exact Or.inr (Or.inr (Or.inr (by simp [tag, hr, hl, hd])))
  have sameTag (x y) (h : tag x = tag y) :
      x = y ∨ (x ∈ R ∧ y ∈ R) ∨ (x ∈ L ∧ y ∈ L) ∨ (x ∈ O ∧ y ∈ O) := by
    rcases hloc x with ⟨hr, htx⟩ | ⟨hl, htx⟩ | ⟨ho, htx⟩ | htx <;>
      rcases hloc y with ⟨hr', hty⟩ | ⟨hl', hty⟩ | ⟨ho', hty⟩ | hty <;>
      rw [htx, hty] at h <;>
      first
      | exact Or.inr (Or.inl ⟨hr, hr'⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨hl, hl'⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨ho, ho'⟩))
      | exact Or.inl (Sum.inr.inj h)
      | simp at h
  have pqpath : Within G.graph (fun w => tag w = tag p) p q :=
    (hconnR p hp q hq).mono (fun w hw => (tagR w hw).trans (tagR p hp).symm)
  obtain ⟨Q, instQ, π, heq, hconn, hcard⟩ := connected_tag_quotient G tag p q hpq pqpath
  letI : Fintype Q := instQ
  have hord : Paper2.order Q < Paper2.order (Fin G.n) := by
    simpa [Paper2.order, Nat.card_eq_fintype_card] using hcard
  obtain ⟨b, hsame, hdiff⟩ := colour_connected_fibres G critical π hconn hord
  have tagOfEq (x y) (h : π x = π y) : tag y = tag x := ((heq x y).mp h).finish
  have hbp (x) (hx : x ∈ R) : b x = b p :=
    hsame x p ((heq x p).mpr ((hconnR x hx p hp).mono (fun w hw =>
      (tagR w hw).trans (tagR x hx).symm)))
  have hbz (x) (hx : x ∈ L) : b x = b z :=
    hsame x z ((heq x z).mpr ((hconnL x hx z hz).mono (fun w hw =>
      (tagL w hw).trans (tagL x hx).symm)))
  refine ⟨b, ?_, hbp, hbz, ?_, ?_, ?_⟩
  · intro x hx y hy e
    apply hdiff x y e
    intro he
    rcases sameTag x y (tagOfEq x y he).symm with h | h
    · exact e.ne h
    · exact hind x hx y hy e h
  · obtain ⟨x, hx, y, hy, e⟩ := htouch
    rw [← hbp x hx, ← hbz y hy]
    apply hdiff x y e
    intro he
    have h := tagOfEq x y he
    rw [tagL y hy, tagR x hx] at h
    simp at h
  · intro x y a
    exact hsame x y ((heq x y).mpr (a.mono (fun w hw =>
      (tagO w hw).trans (tagO x a.start).symm)))
  · intro x hx y hy e
    apply hdiff x y e
    intro he
    have h := tagOfEq x y he
    rw [tagO x hx] at h
    rcases Finset.mem_union.mp hy with hr | hl
    · rw [tagR y hr] at h
      simp at h
    · rw [tagL y hl] at h
      simp at h
theorem two_pair_protected_reroute : ∀ (G : Graph) (A B T U R L : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,z,t}; let proper := fun (E : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ x ∈ E ∪ T, ∀ y ∈ E ∪ T, G.graph.Adj x y → g x ≠ g y; let conn := fun E : Finset (Fin G.n) => ∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun w => w ∈ E) x y; let C := fun u => (D \ (R ∪ L)).filter (fun x => Within G.graph (fun w => w ∈ D \ (R ∪ L)) u x); let S := fun u => (D \ L).filter (fun x => Within G.graph (fun w => w ∈ D \ L ∧ (f w = 0 ∨ f w = 2)) u x); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper A f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 2 → R ⊆ D → L ⊆ D → R ∩ T = {p,q} → L ∩ T = {z,t} → conn R → conn L → (∀ x ∈ R, f x = 1 ∨ f x = 4) → (∀ x ∈ L, f x = 2 ∨ f x = 3) → (U.image C).card = 3 ∧ (∃ b : Fin G.n → Fin 6, proper B b ∧ b p = b q ∧ b z = b t ∧ b p ≠ b z ∧ Set.InjOn b (↑U : Set (Fin G.n)) ∧ Disjoint (U.image b) (W.image b)) ∧ (∀ X ⊆ D \ (L ∪ U.biUnion S), p ∈ X → q ∈ X → conn X → ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ¬ Within G.graph (fun w => w ∈ D \ (L ∪ X)) u v) := by
  classical
  intro G A B T U R L p q z t f
  dsimp only
  intro hcrit hsep hT hn hTU hUW hUcard hstable hf hzero hfp hfq hfz hft
    hRD hLD hRT hLT hconnR hconnL hR hL
  let D := A ∪ T
  let W : Finset (Fin G.n) := {p, q, z, t}
  let P : Finset (Fin G.n) := {p, q}
  let Z : Finset (Fin G.n) := {z, t}
  let O := D \ (R ∪ L)
  let C := fun u => O.filter (fun x => Within G.graph (fun w => w ∈ O) u x)
  let S := fun u => (D \ L).filter
    (fun x => Within G.graph (fun w => w ∈ D \ L ∧ (f w = 0 ∨ f w = 2)) u x)
  change R ∩ T = P at hRT
  change L ∩ T = Z at hLT
  have critical : Paper2.MinorMinimalNonSixColourable G.graph := by
    first
    | exact hcrit
    | exact (C21.Graph.critical_iff_paper2 G).mp hcrit
    | apply (C21.Graph.critical_iff_paper2 G).mp
      simpa [SevenColour.CriticalAt, C21.Graph.Critical] using hcrit
    | exact?
  have hnq := (List.nodup_cons.mp hn).2
  have hnz := (List.nodup_cons.mp hnq).2
  have hpq : p ≠ q := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
  have hpz : p ≠ z := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
  have hpt : p ≠ t := fun e => (List.nodup_cons.mp hn).1 (by simp [e])
  have hqz : q ≠ z := fun e => (List.nodup_cons.mp hnq).1 (by simp [e])
  have hqt : q ≠ t := fun e => (List.nodup_cons.mp hnq).1 (by simp [e])
  have hzt : z ≠ t := fun e => (List.nodup_cons.mp hnz).1 (by simp [e])
  have hW (x) : x ∈ W ↔ x ∈ P ∨ x ∈ Z := by
    simp only [W, P, Z, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hsplit (x) : x ∈ T ↔ x ∈ U ∨ x ∈ P ∨ x ∈ Z := by
    rw [hTU, Finset.mem_union, hW]
  have hWT : W ⊆ T := fun x hx => (hsplit x).mpr (Or.inr ((hW x).mp hx))
  have hUT : U ⊆ T := fun x hx => (hsplit x).mpr (Or.inl hx)
  have pair_mem (K J : Finset (Fin G.n)) (h : K ∩ T = J) : J ⊆ K := by
    intro x hx
    have he : x ∈ K ∩ T := by rwa [h]
    exact (Finset.mem_inter.mp he).1
  have hPR : P ⊆ R := pair_mem R P hRT
  have hZL : Z ⊆ L := pair_mem L Z hLT
  have hpR : p ∈ R := hPR (by simp [P])
  have hqR : q ∈ R := hPR (by simp [P])
  have hzL : z ∈ L := hZL (by simp [Z])
  have htL : t ∈ L := hZL (by simp [Z])
  have colP (x) (hx : x ∈ P) : f x = 1 := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.elim (fun h => (congrArg f h).trans hfp) (fun h => (congrArg f h).trans hfq)
  have colZ (x) (hx : x ∈ Z) : f x = 2 := by
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.elim (fun h => (congrArg f h).trans hfz) (fun h => (congrArg f h).trans hft)
  have hRL : Disjoint R L := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    rcases hR x hx with hr | hr <;> rcases hL x hy with hl | hl <;> simp [hr] at hl
  have hUO : U ⊆ O := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right A (hUT hx), ?_⟩
    intro he
    rcases Finset.mem_union.mp he with hr | hl
    · have hp : x ∈ P := by rw [← hRT]; exact Finset.mem_inter.mpr ⟨hr, hUT hx⟩
      exact Finset.disjoint_left.mp hUW hx ((hW x).mpr (Or.inl hp))
    · have hz : x ∈ Z := by rw [← hLT]; exact Finset.mem_inter.mpr ⟨hl, hUT hx⟩
      exact Finset.disjoint_left.mp hUW hx ((hW x).mpr (Or.inr hz))
  have touch : ∃ x ∈ P, ∃ y ∈ Z, G.graph.Adj x y := by
    by_contra hnedge
    have hi : G.graph.IsIndepSet (↑W : Set (Fin G.n)) := by
      intro x hx y hy _ e
      have hxD := Finset.mem_union_right A (hWT hx)
      have hyD := Finset.mem_union_right A (hWT hy)
      rcases (hW x).mp hx with hxP | hxZ <;> rcases (hW y).mp hy with hyP | hyZ
      · exact hf x hxD y hyD e ((colP x hxP).trans (colP y hyP).symm)
      · exact hnedge ⟨x, hxP, y, hyZ, e⟩
      · exact hnedge ⟨y, hyP, x, hxZ, e.symm⟩
      · exact hf x hxD y hyD e ((colZ x hxZ).trans (colZ y hyZ).symm)
    have hcW : W.card = 4 := by simp [W, hpq, hpz, hpt, hqz, hqt, hzt]
    have hle := hstable W hWT hi
    omega
  have common (x) (hy : x ∈ B ∪ T) (hx : x ∈ D) : x ∈ T := by
    rcases Finset.mem_union.mp hy with hb | ht
    · exact (Finset.mem_union.mp hx).elim
        (fun ha => (Finset.disjoint_left.mp hsep.1 ha hb).elim) id
    · exact ht
  have opposite (K : Finset (Fin G.n)) (hKD : K ⊆ D) (hKL : Disjoint K L)
      (hKT : K ∩ T = P)
      (hconnK : ∀ x ∈ K, ∀ y ∈ K, Within G.graph (fun w => w ∈ K) x y) :
      ∃ b : Fin G.n → Fin 6,
        (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → b x ≠ b y) ∧
        (∀ x ∈ K, b x = b p) ∧ (∀ x ∈ L, b x = b z) ∧ b p ≠ b z ∧
        (∀ x y, Within G.graph (fun w => w ∈ D \ (K ∪ L)) x y → b x = b y) ∧
        (∀ x ∈ D \ (K ∪ L), ∀ y ∈ K ∪ L, G.graph.Adj x y → b x ≠ b y) := by
    have hPK := pair_mem K P hKT
    obtain ⟨x, hx, y, hy, e⟩ := touch
    refine opposite_from_two_bags G D (B ∪ T) K L p q z critical hKD hLD hKL
      (hPK (by simp [P])) (hPK (by simp [P])) hpq hzL hconnK hconnL
      ⟨x, hPK hx, y, hZL hy, e⟩ ?_
    have pcol (v) (hv : v ∈ B ∪ T) (hk : v ∈ K) : f v = 1 := by
      apply colP
      rw [← hKT]
      exact Finset.mem_inter.mpr ⟨hk, common v hv (hKD hk)⟩
    have zcol (v) (hv : v ∈ B ∪ T) (hl : v ∈ L) : f v = 2 := by
      apply colZ
      rw [← hLT]
      exact Finset.mem_inter.mpr ⟨hl, common v hv (hLD hl)⟩
    have ucol (v) (hv : v ∈ B ∪ T) (ho : v ∈ D \ (K ∪ L)) : f v = 0 := by
      obtain ⟨hd, hnot⟩ := Finset.mem_sdiff.mp ho
      apply hzero
      rcases (hsplit v).mp (common v hv hd) with hu | hp | hz
      · exact hu
      · exact (hnot (Finset.mem_union_left L (hPK hp))).elim
      · exact (hnot (Finset.mem_union_right K (hZL hz))).elim
    intro x hx y hy e h
    rcases h with ⟨hxK, hyK⟩ | ⟨hxL, hyL⟩ | ⟨hxO, hyO⟩
    · exact hf x (hKD hxK) y (hKD hyK) e ((pcol x hx hxK).trans (pcol y hy hyK).symm)
    · exact hf x (hLD hxL) y (hLD hyL) e ((zcol x hx hxL).trans (zcol y hy hyL).symm)
    · exact hf x (Finset.mem_sdiff.mp hxO).1 y (Finset.mem_sdiff.mp hyO).1 e
        ((ucol x hx hxO).trans (ucol y hy hyO).symm)
  have clash (K : Finset (Fin G.n)) (hKT : K ∩ T = P)
      (b g : Fin G.n → Fin 6) (σ : Fin 6 → Fin 6)
      (hb : ∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → b x ≠ b y)
      (hbK : ∀ x ∈ K, b x = b p) (hbL : ∀ x ∈ L, b x = b z)
      (hg : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y)
      (hkeep : ∀ x ∈ R ∪ L, g x = f x) (hgU : ∀ x ∈ U, g x = σ (b x))
      (h1 : σ (b p) = 1) (h2 : σ (b z) = 2)
      (hinj : Set.InjOn σ (↑(U.image b ∪ {b p, b z}) : Set (Fin 6))) : False := by
    have hPK := pair_mem K P hKT
    have matchT (x) (hx : x ∈ T) : g x = σ (b x) := by
      rcases (hsplit x).mp hx with hu | hp | hz
      · exact hgU x hu
      · rw [hkeep x (Finset.mem_union_left L (hPR hp)), colP x hp, hbK x (hPK hp), h1]
      · rw [hkeep x (Finset.mem_union_right R (hZL hz)), colZ x hz, hbL x (hZL hz), h2]
    have imgT (x) (hx : x ∈ T) : b x ∈ U.image b ∪ {b p, b z} := by
      rcases (hsplit x).mp hx with hu | hp | hz
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem b hu)
      · rw [hbK x (hPK hp)]
        simp
      · rw [hbL x (hZL hz)]
        simp
    have da (x) (hx : x ∉ B) : x ∈ D := by
      by_cases ha : x ∈ A
      · exact Finset.mem_union_left T ha
      · exact Finset.mem_union_right A ((hT x).mpr ⟨ha, hx⟩)
    have db (x) (hx : x ∉ A) : x ∈ B ∪ T := by
      by_cases hb' : x ∈ B
      · exact Finset.mem_union_left T hb'
      · exact Finset.mem_union_right B ((hT x).mpr ⟨hx, hb'⟩)
    apply critical.1
    refine PaperFour.Glue.partition_glue G 6 A B g b hsep
      (fun x hx y hy => hg x (da x hx) y (da y hy))
      (fun x hx y hy => hb x (db x hx) y (db y hy)) ?_
    intro x hxA hxB y hyA hyB
    have hx := (hT x).mpr ⟨hxA, hxB⟩
    have hy := (hT y).mpr ⟨hyA, hyB⟩
    rw [matchT x hx, matchT y hy]
    exact ⟨hinj (imgT x hx) (imgT y hy), congrArg σ⟩
  obtain ⟨b, hb, hbR, hbL, hneq, hbconst, hbedge⟩ :=
    opposite R hRD hRL hRT hconnR
  have good : Set.InjOn b (↑U : Set (Fin G.n)) ∧ Disjoint (U.image b) {b p, b z} := by
    rcases opposite_colour_prescription G U b (b p) (b z) hUcard hneq with hg | hg
    · exact hg
    · obtain ⟨σ, h1, h2, hpal, hinj⟩ := hg
      obtain ⟨g, hg, hkeep, hpaint⟩ := paint_residual_components G D R L f (σ ∘ b)
        hf hR hL (fun x _ => hpal (b x))
        (fun x hx y hy e => congrArg σ (hbconst x y (.step (.refl hx) e hy)))
        (fun x hx h y hy e =>
          hbedge x hx y (Finset.mem_union_left L hy) e (((h1 _).mp h).trans (hbR y hy).symm))
        (fun x hx h y hy e =>
          hbedge x hx y (Finset.mem_union_right R hy) e (((h2 _).mp h).trans (hbL y hy).symm))
      exact (clash R hRT b g σ hb hbR hbL hg hkeep
        (fun x hx => hpaint x (hUO hx) (hzero x hx)) ((h1 _).mpr rfl)
        ((h2 _).mpr rfl) hinj).elim
  have hold (u) (hu : u ∈ U) (v) (hv : v ∈ U) (hn : u ≠ v) :
      ¬ Within G.graph (fun w => w ∈ O) u v :=
    fun h => hn (good.1 hu hv (hbconst u v h))
  have hCinj : Set.InjOn C (↑U : Set (Fin G.n)) := by
    intro u hu v hv he
    have hmem : v ∈ C v := Finset.mem_filter.mpr ⟨hUO hv, .refl (hUO hv)⟩
    rw [← he] at hmem
    by_contra hn
    exact hold u hu v hv hn (Finset.mem_filter.mp hmem).2
  have hWdisj : Disjoint (U.image b) (W.image b) := by
    refine Finset.disjoint_left.mpr ?_
    intro c hc hw
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hw
    apply Finset.disjoint_left.mp good.2 hc
    rcases (hW x).mp hx with hp | hz
    · rw [← he, hbR x (hPR hp)]
      simp
    · rw [← he, hbL x (hZL hz)]
      simp
  refine ⟨(Finset.card_image_iff.mpr hCinj).trans hUcard,
    ⟨b, hb, (hbR q hqR).symm, (hbL t htL).symm, hneq, good.1, hWdisj⟩, ?_⟩
  intro X hX hpX hqX hconnX u hu v hv huv path
  have hXS (w) (hw : w ∈ U) (x)
      (ha : Within G.graph (fun y => y ∈ D \ L ∧ (f y = 0 ∨ f y = 2)) w x) :
      x ∉ X := by
    intro hx
    have hs : x ∈ S w := Finset.mem_filter.mpr ⟨ha.finish.1, ha⟩
    exact (Finset.mem_sdiff.mp (hX hx)).2
      (Finset.mem_union_right L (Finset.mem_biUnion.mpr ⟨w, hw, hs⟩))
  have hXU (x) (hx : x ∈ U) : x ∉ X := by
    apply hXS x hx x
    obtain ⟨hd, hn'⟩ := Finset.mem_sdiff.mp (hUO hx)
    exact .refl ⟨Finset.mem_sdiff.mpr ⟨hd, fun hl => hn' (Finset.mem_union_right R hl)⟩,
      Or.inl (hzero x hx)⟩
  have hXD : X ⊆ D := fun _ hx => (Finset.mem_sdiff.mp (hX hx)).1
  have hXL : Disjoint X L := Finset.disjoint_left.mpr (fun x hx hl =>
    (Finset.mem_sdiff.mp (hX hx)).2 (Finset.mem_union_left _ hl))
  have hXT : X ∩ T = P := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxX, hxT⟩ := Finset.mem_inter.mp hx
      rcases (hsplit x).mp hxT with hxU | hxP | hxZ
      · exact (hXU x hxU hxX).elim
      · exact hxP
      · exact (Finset.disjoint_left.mp hXL hxX (hZL hxZ)).elim
    · intro hx
      refine Finset.mem_inter.mpr ⟨?_, (hsplit x).mpr (Or.inr (Or.inl hx))⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (fun h => h.symm ▸ hpX) (fun h => h.symm ▸ hqX)
  obtain ⟨b', hb', hbX, hbL', hneq', hbconst', hbedge'⟩ :=
    opposite X hXD hXL hXT hconnX
  have swapPath (w x) (h : Within G.graph (fun y => y ∈ D \ (L ∪ X)) w x) :
      Within G.graph (fun y => y ∈ D \ (X ∪ L)) w x := by
    simpa only [Finset.union_comm L X] using h
  rcases opposite_colour_prescription G U b' (b' p) (b' z) hUcard hneq' with hgood | hbad
  · exact huv (hgood.1 hu hv (hbconst' u v (swapPath u v path)))
  · obtain ⟨σ, h1, h2, hpal, hinj⟩ := hbad
    have hRL' : R ⊆ D \ L := fun x hx => Finset.mem_sdiff.mpr
      ⟨hRD hx, fun hl => Finset.disjoint_left.mp hRL hx hl⟩
    obtain ⟨g, hg, hkeep, hpaint⟩ := paint_rerouted_components G D R L X U p f (σ ∘ b')
      hf hR hL hRL' hpR hpX hconnR hUO hzero hold hXS (fun w _ => hpal (b' w))
      (fun w _ w' _ a => congrArg σ (hbconst' w w' (swapPath w w' a)))
      (fun w _ h x a y hy e => hbedge' x (swapPath w x a).finish
        y (Finset.mem_union_left L hy) e
        ((hbconst' w x (swapPath w x a)).symm.trans
          (((h1 _).mp h).trans (hbX y hy).symm)))
      (fun w _ h x a y hy e => hbedge' x (swapPath w x a).finish
        y (Finset.mem_union_right X hy) e
        ((hbconst' w x (swapPath w x a)).symm.trans
          (((h2 _).mp h).trans (hbL' y hy).symm)))
    exact clash X hXT b' g σ hb' hbX hbL' hg hkeep hpaint ((h1 _).mpr rfl)
      ((h2 _).mpr rfl) hinj

end PaperFour.TwoPairProtectedReroute

#print axioms PaperFour.TwoPairProtectedReroute.two_pair_protected_reroute
