import PaperFour.OrderingNormalizedOwnedActualSplit
import PaperFour.OrderingDistinctEndRisksOrSafeSplit
import PaperFour.OrderingExtremeSplitEndWitnesses
import PaperFour.OrderingSafeOwnedSplitGlue
import PaperFour.IntervalSwap
import PaperFour.Glue

namespace PaperFour.OrderingFreshFromMandatoryClasses
open C21 C21.Graph Finset
open scoped Classical
private theorem recolor_residual_components
    (G : Graph) (D N U : Finset (Fin G.n)) (f : Fin G.n → Fin 6)
    (P : Fin G.n → Equiv.Perm (Fin 6)) :
    let C := fun u => N.filter (fun x => Within G.graph (fun w => w ∈ N) u x)
    Set.InjOn C (↑U : Set (Fin G.n)) →
    (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) →
    (∀ u ∈ U, ∀ x ∈ C u, ∀ y ∈ D, y ∉ N →
      G.graph.Adj x y → P u (f y) = f y) →
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ u ∈ U, ∀ x ∈ C u, g x = P u (f x)) ∧
      (∀ x, (¬ ∃ u ∈ U, x ∈ C u) → g x = f x) := by
  classical
  intro C hC hproper hboundary
  have hmem (u x : Fin G.n) :
      x ∈ C u ↔ x ∈ N ∧ Within G.graph (fun w => w ∈ N) u x :=
    Finset.mem_filter
  have heq {u v x : Fin G.n} (hu : x ∈ C u) (hv : x ∈ C v) :
      C u = C v := by
    have huv := ((hmem u x).mp hu).2.trans (((hmem v x).mp hv).2.reverse)
    apply Finset.ext
    intro w
    rw [hmem u w, hmem v w]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, huv.reverse.trans h⟩,
      fun ⟨hw, h⟩ => ⟨hw, huv.trans h⟩⟩
  let covered := fun x => ∃ u ∈ U, x ∈ C u
  let g : Fin G.n → Fin 6 := fun x =>
    if hx : covered x then P (Classical.choose hx) (f x) else f x
  have hval (u : Fin G.n) (hu : u ∈ U) (x : Fin G.n) (hx : x ∈ C u) :
      g x = P u (f x) := by
    have hx' : covered x := ⟨u, hu, hx⟩
    have hs : Classical.choose hx' ∈ U ∧ x ∈ C (Classical.choose hx') :=
      Classical.choose_spec hx'
    have howner : Classical.choose hx' = u := hC hs.1 hu (heq hs.2 hx)
    simp only [g, dif_pos hx', howner]
  have hout (x : Fin G.n) (hx : ¬ covered x) : g x = f x := by
    simp only [g, dif_neg hx]
  have hedge (x y : Fin G.n) (hx : x ∈ D) (hy : y ∈ D)
      (hxy : G.graph.Adj x y) (hc : covered x) : g x ≠ g y := by
    obtain ⟨u, hu, hxu⟩ := hc
    have hne : P u (f x) ≠ P u (f y) :=
      fun h => hproper x hx y hy hxy ((P u).injective h)
    by_cases hyN : y ∈ N
    · have hyu : y ∈ C u :=
        (hmem u y).mpr ⟨hyN, Within.step ((hmem u x).mp hxu).2 hxy hyN⟩
      rw [hval u hu x hxu, hval u hu y hyu]
      exact hne
    · have hyout : ¬ covered y := by
        rintro ⟨v, _, hyv⟩
        exact hyN ((hmem v y).mp hyv).1
      rw [hval u hu x hxu, hout y hyout]
      simpa only [hboundary u hu x hxu y hy hyN hxy] using hne
  refine ⟨g, ?_, hval, hout⟩
  intro x hx y hy hxy
  by_cases hcx : covered x
  · exact hedge x y hx hy hxy hcx
  · by_cases hcy : covered y
    · exact (hedge y x hy hx hxy.symm hcy).symm
    · rw [hout x hcx, hout y hcy]
      exact hproper x hx y hy hxy
private theorem realize_fresh_labels
    (G : Graph) (D N U : Finset (Fin G.n)) (f d a : Fin G.n → Fin 6) :
    let C := fun u => N.filter (fun x => Within G.graph (fun w => w ∈ N) u x)
    let F : Finset (Fin 6) := {0, 4, 5}
    Set.InjOn C (↑U : Set (Fin G.n)) →
    U ⊆ N →
    U.card = 3 →
    (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) →
    (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) →
    (∀ u ∈ U, f u = 0) →
    (∀ y ∈ D, y ∉ N → f y ≠ 0 ∧ f y ≠ 5) →
    Set.InjOn d (↑U : Set (Fin G.n)) →
    (∀ u ∈ U, d u ∈ F) →
    (∀ u ∈ U, a u ∈ F) →
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ u ∈ U, g u = a u) ∧
      (∀ x ∉ N, ∀ i ∉ F, f x = i → d x = i → g x = i) := by
  classical
  intro C F hC hUN hU hf hd hfU hfN hdInj hdF haF
  have hF : F.card = 3 := by
    change ({0, 4, 5} : Finset (Fin 6)).card = 3
    decide
  have haSub : U.image a ⊆ F := by
    intro i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    exact haF u hu
  by_cases haImage : U.image a = F
  · have hdSub : U.image d ⊆ F := by
      intro i hi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
      exact hdF u hu
    have hdCard : (U.image d).card = U.card := Finset.card_image_iff.mpr hdInj
    have hdImage : U.image d = F :=
      Finset.eq_of_subset_of_card_le hdSub (by rw [hdCard, hU, hF])
    have haInj : Set.InjOn a (↑U : Set (Fin G.n)) :=
      Finset.card_image_iff.mp (by rw [haImage, hF, hU])
    let hasD := fun i => ∃ u ∈ U, d u = i
    have hhas (i : Fin 6) : hasD i ↔ i ∈ F := by
      rw [← hdImage]
      exact Finset.mem_image.symm
    let r : Fin 6 → Fin 6 := fun i =>
      if h : hasD i then a (Classical.choose h) else i
    have hr (u : Fin G.n) (hu : u ∈ U) : r (d u) = a u := by
      have h : hasD (d u) := ⟨u, hu, rfl⟩
      have hs : Classical.choose h ∈ U ∧ d (Classical.choose h) = d u :=
        Classical.choose_spec h
      have he : Classical.choose h = u := hdInj hs.1 hu hs.2
      simp only [r, dif_pos h, he]
    have hfix (i : Fin 6) (hi : i ∉ F) : r i = i := by
      have h : ¬ hasD i := fun hh => hi ((hhas i).mp hh)
      simp only [r, dif_neg h]
    have hmem (i : Fin 6) : r i ∈ F ↔ i ∈ F := by
      by_cases hi : i ∈ F
      · obtain ⟨u, hu, he⟩ := (hhas i).mpr hi
        rw [← he, hr u hu]
        exact ⟨fun _ => hdF u hu, fun _ => haF u hu⟩
      · rw [hfix i hi]
    have hrInj : Function.Injective r := by
      intro i j h
      by_cases hi : i ∈ F
      · have hj : j ∈ F := (hmem j).mp (h ▸ (hmem i).mpr hi)
        obtain ⟨u, hu, hui⟩ := (hhas i).mpr hi
        obtain ⟨v, hv, hvj⟩ := (hhas j).mpr hj
        have he : a u = a v := by
          simpa only [← hui, ← hvj, hr u hu, hr v hv] using h
        exact hui.symm.trans ((congrArg d (haInj hu hv he)).trans hvj)
      · have hj : j ∉ F := by
          intro hj
          apply hi
          apply (hmem i).mp
          rw [h]
          exact (hmem j).mpr hj
        simpa only [hfix i hi, hfix j hj] using h
    refine ⟨fun x => r (d x), ?_, hr, ?_⟩
    · intro x hx y hy hxy he
      exact hd x hx y hy hxy (hrInj he)
    · intro x _ i hi _ hdi
      change r (d x) = i
      rw [hdi, hfix i hi]
  · have hmiss : ∃ i ∈ F, i ∉ U.image a := by
      by_contra hh
      apply haImage
      apply le_antisymm haSub
      intro i hi
      by_contra hi'
      exact hh ⟨i, hi, hi'⟩
    obtain ⟨i, hi, hia⟩ := hmiss
    let s := Equiv.swap i (4 : Fin 6)
    have hnormAux : ∀ i j : Fin 6,
        i ∈ ({0, 4, 5} : Finset (Fin 6)) →
        j ∈ ({0, 4, 5} : Finset (Fin 6)) → j ≠ i →
        (Equiv.swap i 4) j = 0 ∨ (Equiv.swap i 4) j = 5 := by
      decide
    have hnorm (u : Fin G.n) (hu : u ∈ U) : s (a u) = 0 ∨ s (a u) = 5 :=
      hnormAux i (a u) hi (haF u hu)
        (fun he => hia (Finset.mem_image.mpr ⟨u, hu, he⟩))
    let P : Fin G.n → Equiv.Perm (Fin 6) := fun u => Equiv.swap 0 (s (a u))
    have hbdy : ∀ u ∈ U, ∀ x ∈ C u, ∀ y ∈ D, y ∉ N →
        G.graph.Adj x y → P u (f y) = f y := by
      intro u hu x hx y hy hyN hxy
      obtain ⟨h0, h5⟩ := hfN y hy hyN
      change (Equiv.swap 0 (s (a u))) (f y) = f y
      apply Equiv.swap_apply_of_ne_of_ne h0
      rcases hnorm u hu with h | h
      · simpa only [h] using h0
      · simpa only [h] using h5
    obtain ⟨b, hb, hbu, hbo⟩ :=
      recolor_residual_components G D N U f P hC hf hbdy
    refine ⟨fun x => s.symm (b x), ?_, ?_, ?_⟩
    · intro x hx y hy hxy he
      exact hb x hx y hy hxy (s.symm.injective he)
    · intro u hu
      have hCu : u ∈ C u :=
        Finset.mem_filter.mpr ⟨hUN hu, Within.refl (hUN hu)⟩
      change s.symm (b u) = a u
      rw [hbu u hu u hCu, hfU u hu]
      change s.symm ((Equiv.swap 0 (s (a u))) 0) = a u
      rw [Equiv.swap_apply_left, Equiv.symm_apply_apply]
    · intro x hx j hj hfj _
      have hbx : b x = f x := by
        apply hbo
        rintro ⟨u, _, hxu⟩
        exact hx (Finset.mem_filter.mp hxu).1
      change s.symm (b x) = j
      rw [hbx, hfj]
      apply s.injective
      rw [Equiv.apply_symm_apply]
      have h4 : (4 : Fin 6) ∈ F := by simp [F]
      exact (Equiv.swap_apply_of_ne_of_ne
        (fun he : j = i => hj (he.symm ▸ hi))
        (fun he : j = 4 => hj (he.symm ▸ h4))).symm
private theorem swap_choice_preserves_other_label
    (b c i j k : Fin 6)
    (h : b = c ∨ b = Equiv.swap i j c)
    (hki : k ≠ i) (hkj : k ≠ j) :
    b = k ↔ c = k := by
  rcases h with h | h
  · rw [h]
  · have hk : (Equiv.swap i j) k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
    constructor
    · intro hb
      apply (Equiv.swap i j).injective
      exact h.symm.trans (hb.trans hk.symm)
    · intro hc
      exact h.trans ((congrArg (Equiv.swap i j) hc).trans hk)

private theorem transfer_mandatory_reversal
    (G : Graph) (D : Finset (Fin G.n)) (f d e : Fin G.n → Fin 6)
    (hd : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y)
    (he : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → e x ≠ e y)
    (hclasses : ∀ x ∈ D, ∀ i ∈ ({1, 2, 3} : Finset (Fin 6)), d x = i ↔ f x = i)
    (hrev : ∀ x ∈ D, e x = f x ∨ e x = Equiv.swap (1 : Fin 6) 3 (f x)) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ D, ∀ i ∈ ({1, 2, 3} : Finset (Fin 6)), g x = i ↔ e x = i) ∧
      (∀ x, f x ≠ 1 → f x ≠ 3 → g x = d x) := by
  classical
  let active := fun x => f x = 1 ∨ f x = 3
  let g : Fin G.n → Fin 6 := fun x => if active x then e x else d x
  have hg₁ (x) (hx : active x) : g x = e x := if_pos hx
  have hg₂ (x) (hx : ¬ active x) : g x = d x := if_neg hx
  have he₁ (x) (hx : x ∈ D) (ha : active x) : e x = 1 ∨ e x = 3 := by
    rcases hrev x hx with h | h
    · rw [h]
      exact ha
    · rcases ha with h₁ | h₃
      · exact Or.inr (by rw [h, h₁, Equiv.swap_apply_left])
      · exact Or.inl (by rw [h, h₃, Equiv.swap_apply_right])
  have he₂ (x) (hx : x ∈ D) (ha : ¬ active x) : e x = f x := by
    rcases hrev x hx with h | h
    · exact h
    · rw [h, Equiv.swap_apply_of_ne_of_ne
        (fun h₁ => ha (Or.inl h₁)) (fun h₃ => ha (Or.inr h₃))]
  have hcross (x y) (hx : x ∈ D) (hy : y ∈ D)
      (hax : active x) (hay : ¬ active y) : g x ≠ g y := by
    rw [hg₁ x hax, hg₂ y hay]
    intro h
    rcases he₁ x hx hax with h₁ | h₃
    · exact hay (Or.inl ((hclasses y hy 1 (by simp)).mp (h.symm.trans h₁)))
    · exact hay (Or.inr ((hclasses y hy 3 (by simp)).mp (h.symm.trans h₃)))
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hax : active x <;> by_cases hay : active y
    · rw [hg₁ x hax, hg₁ y hay]
      exact he x hx y hy hxy
    · exact hcross x y hx hy hax hay
    · exact (hcross y x hy hx hay hax).symm
    · rw [hg₂ x hax, hg₂ y hay]
      exact hd x hx y hy hxy
  · intro x hx i hi
    by_cases ha : active x
    · rw [hg₁ x ha]
    · rw [hg₂ x ha, he₂ x hx ha]
      exact hclasses x hx i hi
  · intro x h₁ h₃
    exact hg₂ x (fun h => h.elim h₁ h₃)
private theorem encode_unused_colors
    (S M F : Finset (Fin 6))
    (hSM : Disjoint S M) (hFM : Disjoint F M) (hcard : S.card ≤ F.card) :
    ∃ r : Fin 6 → Fin 6,
      (∀ i ∈ M, r i = i) ∧
      (∀ i ∈ S, r i ∈ F) ∧
      Set.InjOn r (↑(S ∪ M) : Set (Fin 6)) := by
  classical
  have hc : Fintype.card ↥S ≤ Fintype.card ↥F := by simpa using hcard
  let eS := Fintype.equivFin ↥S
  let eF := Fintype.equivFin ↥F
  let b : ↥S → ↥F := fun x => eF.symm (Fin.castLE hc (eS x))
  have hb : Function.Injective b := by
    intro x y h
    apply eS.injective
    apply Fin.ext
    exact congrArg (fun k : Fin (Fintype.card ↥F) => k.val) (eF.symm.injective h)
  let r : Fin 6 → Fin 6 := fun i => if h : i ∈ S then (b ⟨i, h⟩).val else i
  have hrM (i) (hi : i ∈ M) : r i = i := by
    have his : i ∉ S := fun hs => Finset.disjoint_left.mp hSM hs hi
    exact dite_eq_right his
  have hrS (i) (hi : i ∈ S) : r i ∈ F := by
    change (if h : i ∈ S then (b ⟨i, h⟩).val else i) ∈ F
    rw [dite_eq_left hi]
    exact (b ⟨i, hi⟩).property
  refine ⟨r, hrM, hrS, ?_⟩
  intro i hi j hj he
  change i ∈ S ∪ M at hi
  change j ∈ S ∪ M at hj
  by_cases his : i ∈ S <;> by_cases hjs : j ∈ S
  · have hv : (b ⟨i, his⟩).val = (b ⟨j, hjs⟩).val := by
      simpa only [r, dite_eq_left his, dite_eq_left hjs] using he
    exact congrArg Subtype.val (hb (Subtype.ext hv))
  · have hjm := (Finset.mem_union.mp hj).resolve_left hjs
    have hjf : j ∈ F := by
      rw [← hrM j hjm, ← he]
      exact hrS i his
    exact (Finset.disjoint_left.mp hFM hjf hjm).elim
  · have him := (Finset.mem_union.mp hi).resolve_left his
    have hif : i ∈ F := by
      rw [← hrM i him, he]
      exact hrS j hjs
    exact (Finset.disjoint_left.mp hFM hif him).elim
  · simpa only [hrM i ((Finset.mem_union.mp hi).resolve_left his),
      hrM j ((Finset.mem_union.mp hj).resolve_left hjs)] using he
private theorem realize_fixed_fresh_modes
    (G : Graph) (D N U : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f d : Fin G.n → Fin 6) :
    let proper := fun g : Fin G.n → Fin 6 =>
      ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y
    let W : Finset (Fin G.n) := {p, q, z, t}
    let F : Finset (Fin 6) := {0, 4, 5}
    let rev := ∃ e : Fin G.n → Fin 6,
      proper e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
        ∀ x ∈ D, e x = f x ∨ e x = Equiv.swap (1 : Fin 6) 3 (f x)
    Set.InjOn (fun u => N.filter (fun x => Within G.graph (fun w => w ∈ N) u x))
      (↑U : Set (Fin G.n)) →
    U ⊆ N → N ⊆ D → W ⊆ D \ N → U.card = 3 →
    proper f → proper d →
    (f p = 1 ∧ f q = 1 ∧ f z = 2 ∧ f t = 3) →
    (∀ u ∈ U, f u = 0) →
    (∀ y ∈ D, y ∉ N → f y ≠ 0 ∧ f y ≠ 5) →
    Set.InjOn d (↑U : Set (Fin G.n)) →
    (∀ u ∈ U, d u ∈ F) →
    (∀ x ∈ D, ∀ i ∈ ({1, 2, 3} : Finset (Fin 6)), d x = i ↔ f x = i) →
    ∀ a : Fin G.n → Fin 6, (∀ u ∈ U, a u ∈ F) →
      (∃ g : Fin G.n → Fin 6, proper g ∧
        (g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3) ∧ (∀ u ∈ U, g u = a u)) ∧
      (rev → ∃ e : Fin G.n → Fin 6, proper e ∧
        e p = 1 ∧ e q = 1 ∧ e z = 2 ∧ e t = 1 ∧ ∀ u ∈ U, e u = a u) := by
  classical
  intro proper W F rev hC hUN hND hW hU hf hd hfixed hfU hfN hdInj hdF hclasses a ha
  have hp := Finset.mem_sdiff.mp (hW (show p ∈ W by simp [W]))
  have hq := Finset.mem_sdiff.mp (hW (show q ∈ W by simp [W]))
  have hz := Finset.mem_sdiff.mp (hW (show z ∈ W by simp [W]))
  have ht := Finset.mem_sdiff.mp (hW (show t ∈ W by simp [W]))
  have hcall (e k : Fin G.n → Fin 6) (i : Fin 6) (hi : i = 1 ∨ i = 3)
      (he : proper e) (hk : proper k)
      (heW : e p = 1 ∧ e q = 1 ∧ e z = 2 ∧ e t = i)
      (heU : ∀ u ∈ U, e u = 0)
      (heN : ∀ y ∈ D, y ∉ N → e y ≠ 0 ∧ e y ≠ 5)
      (hkInj : Set.InjOn k (↑U : Set (Fin G.n)))
      (hkF : ∀ u ∈ U, k u ∈ F)
      (hke : ∀ x ∈ D, ∀ j ∈ ({1, 2, 3} : Finset (Fin 6)), k x = j ↔ e x = j) :
      ∃ g : Fin G.n → Fin 6, proper g ∧
        (g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = i) ∧ (∀ u ∈ U, g u = a u) := by
    have hiM : i ∈ ({1, 2, 3} : Finset (Fin 6)) := by
      rcases hi with h | h <;> simp [h]
    have hiF : i ∉ F := by
      rcases hi with h | h <;> simp [h, F]
    obtain ⟨g, hg, hga, hkeep⟩ :=
      realize_fresh_labels G D N U e k a hC hUN hU he hk heU heN hkInj hkF ha
    obtain ⟨hep, heq, hez, het⟩ := heW
    exact ⟨g, hg,
      ⟨hkeep p hp.2 1 (by simp [F]) hep ((hke p hp.1 1 (by simp)).mpr hep),
        hkeep q hq.2 1 (by simp [F]) heq ((hke q hq.1 1 (by simp)).mpr heq),
        hkeep z hz.2 2 (by simp [F]) hez ((hke z hz.1 2 (by simp)).mpr hez),
        hkeep t ht.2 i hiF het ((hke t ht.1 i hiM).mpr het)⟩, hga⟩
  refine ⟨hcall f d 3 (Or.inr rfl) hf hd hfixed hfU hfN hdInj hdF hclasses, ?_⟩
  rintro ⟨e, he, hep, heq, het, hes⟩
  have hez : e z = 2 :=
    (swap_choice_preserves_other_label (e z) (f z) 1 3 2
      (hes z hz.1) (by decide) (by decide)).mpr hfixed.2.2.1
  have heU (u) (hu : u ∈ U) : e u = 0 :=
    (swap_choice_preserves_other_label (e u) (f u) 1 3 0
      (hes u (hND (hUN hu))) (by decide) (by decide)).mpr (hfU u hu)
  have heN (y) (hy : y ∈ D) (hyN : y ∉ N) : e y ≠ 0 ∧ e y ≠ 5 :=
    ⟨fun h => (hfN y hy hyN).1 ((swap_choice_preserves_other_label
        (e y) (f y) 1 3 0 (hes y hy) (by decide) (by decide)).mp h),
      fun h => (hfN y hy hyN).2 ((swap_choice_preserves_other_label
        (e y) (f y) 1 3 5 (hes y hy) (by decide) (by decide)).mp h)⟩
  obtain ⟨k, hk, hke, hkkeep⟩ :=
    transfer_mandatory_reversal G D f d e hd he hclasses hes
  have hkU (u) (hu : u ∈ U) : k u = d u :=
    hkkeep u (by simp [hfU u hu]) (by simp [hfU u hu])
  have hkInj : Set.InjOn k (↑U : Set (Fin G.n)) := by
    intro u hu v hv h
    apply hdInj hu hv
    simpa only [hkU u hu, hkU v hv] using h
  have hkF (u) (hu : u ∈ U) : k u ∈ F := by
    rw [hkU u hu]
    exact hdF u hu
  obtain ⟨g, hg, ⟨hgp, hgq, hgz, hgt⟩, hga⟩ :=
    hcall e k 1 (Or.inl rfl) he hk ⟨hep, heq, hez, het⟩ heU heN hkInj hkF hke
  exact ⟨g, hg, hgp, hgq, hgz, hgt, hga⟩
private theorem match_encoded_boundary_profile
    (G : Graph) (D U W : Finset (Fin G.n)) (b : Fin G.n → Fin 6)
    (F : Finset (Fin 6))
    (hF : Disjoint F (W.image b))
    (hcard : (U.image b \ W.image b).card ≤ F.card)
    (hreal : ∀ a : Fin G.n → Fin 6,
      (∀ u ∈ U,
        (b u ∈ W.image b → a u = b u) ∧ (b u ∉ W.image b → a u ∈ F)) →
      ∃ d : Fin G.n → Fin 6,
        (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) ∧
        (∀ w ∈ W, d w = b w) ∧ (∀ u ∈ U, d u = a u)) :
    ∃ d : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) ∧
      ∀ x ∈ U ∪ W, ∀ y ∈ U ∪ W, d x = d y ↔ b x = b y := by
  classical
  let M := W.image b
  let S := U.image b \ M
  have hSM : Disjoint S M := by
    apply Finset.disjoint_left.mpr
    intro i hi him
    exact (Finset.mem_sdiff.mp hi).2 him
  obtain ⟨r, hrM, hrS, hrInj⟩ := encode_unused_colors S M F hSM hF hcard
  have hmem (x : Fin G.n) (hx : x ∈ U ∪ W) : b x ∈ S ∪ M := by
    by_cases h : b x ∈ M
    · exact Finset.mem_union_right _ h
    · have hxU : x ∈ U := (Finset.mem_union.mp hx).resolve_right
        (fun hxW => h (Finset.mem_image.mpr ⟨x, hxW, rfl⟩))
      exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, hxU, rfl⟩, h⟩)
  obtain ⟨d, hd, hdW, hdU⟩ := hreal (fun x => r (b x)) (by
    intro u hu
    exact ⟨hrM (b u), fun h =>
      hrS (b u) (Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨u, hu, rfl⟩, h⟩)⟩)
  have hval (x : Fin G.n) (hx : x ∈ U ∪ W) : d x = r (b x) := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hdU x hx
    · exact (hdW x hx).trans (hrM (b x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)).symm
  refine ⟨d, hd, ?_⟩
  intro x hx y hy
  rw [hval x hx, hval y hy]
  exact ⟨fun h => hrInj (hmem x hx) (hmem y hy) h, congrArg r⟩

private theorem match_small_safe_profile
    (G : Graph) (D N U W : Finset (Fin G.n)) (f b : Fin G.n → Fin 6) :
    let C := fun u => N.filter (fun x => Within G.graph (fun w => w ∈ N) u x)
    Set.InjOn C (↑U : Set (Fin G.n)) →
    U ⊆ N →
    (∀ w ∈ W, w ∉ N) →
    (∀ w ∈ W, f w = b w) →
    (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) →
    (∀ u ∈ U, f u = 0) →
    (∀ y ∈ D, y ∉ N → f y ≠ 0 ∧ f y ≠ 5) →
    Disjoint ({0, 5} : Finset (Fin 6)) (W.image b) →
    (U.image b \ W.image b).card ≤ 2 →
    (∀ u ∈ U, b u ∈ W.image b →
      ∀ x ∈ C u, ∀ y ∈ D, y ∉ N → G.graph.Adj x y → f y ≠ b u) →
    ∃ d : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) ∧
      ∀ x ∈ U ∪ W, ∀ y ∈ U ∪ W, d x = d y ↔ b x = b y := by
  classical
  intro C hC hUN hWN hW hf hfU hfN hF hcard hsafe
  have htwo : ({0, 5} : Finset (Fin 6)).card = 2 := by decide
  apply match_encoded_boundary_profile G D U W b {0, 5} hF (by rwa [htwo])
  intro a ha
  let P : Fin G.n → Equiv.Perm (Fin 6) := fun u => Equiv.swap 0 (a u)
  have hbdy : ∀ u ∈ U, ∀ x ∈ C u, ∀ y ∈ D, y ∉ N →
      G.graph.Adj x y → P u (f y) = f y := by
    intro u hu x hx y hy hyN hxy
    obtain ⟨h0, h5⟩ := hfN y hy hyN
    change (Equiv.swap 0 (a u)) (f y) = f y
    apply Equiv.swap_apply_of_ne_of_ne h0
    by_cases h : b u ∈ W.image b
    · rw [(ha u hu).1 h]
      exact hsafe u hu h x hx y hy hyN hxy
    · have hm := (ha u hu).2 h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · simpa only [hm] using h0
      · simpa only [hm] using h5
  obtain ⟨d, hd, hdu, hdo⟩ :=
    recolor_residual_components G D N U f P hC hf hbdy
  refine ⟨d, hd, ?_, ?_⟩
  · intro w hw
    have hout : ¬ ∃ u ∈ U, w ∈ C u := by
      rintro ⟨u, _, hwu⟩
      exact hWN w hw (Finset.mem_filter.mp hwu).1
    exact (hdo w hout).trans (hW w hw)
  · intro u hu
    have hCu : u ∈ C u :=
      Finset.mem_filter.mpr ⟨hUN hu, Within.refl (hUN hu)⟩
    rw [hdu u hu u hCu, hfU u hu]
    exact Equiv.swap_apply_left 0 (a u)
theorem ordering_fresh_from_mandatory_classes : ∀ (G : Graph) (T A B U R : Finset (Fin G.n)) (p q z t : Fin G.n) (l : G.graph.Walk z t) (f d : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let C := fun (u : Fin G.n) => (D \ (R ∪ L)).filter (fun (w : Fin G.n) => Within G.graph (fun (v : Fin G.n) => v ∈ D \ (R ∪ L)) u w); let proper := fun (F : Finset (Fin G.n)) (g : Fin G.n → Fin 6) => ∀ a b : Fin G.n, a ∈ F ∪ T → b ∈ F ∪ T → G.graph.Adj a b → g a ≠ g b; let fixed := fun (g : Fin G.n → Fin 6) => g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3; let fresh := fun (i : Fin 6) => i ∈ ({0,4,5} : Finset (Fin 6)); let rev := ∃ e : Fin G.n → Fin 6, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e t = 1 ∧ ∀ w : Fin G.n, w ∈ D → e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w); let sees := fun (a : Fin G.n) => G.graph.Adj a p ∨ G.graph.Adj a q; SevenColour.CriticalAt 6 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ w : Fin G.n, w ∈ T ↔ w ∉ A ∧ w ∉ B) → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → l.IsPath → R ⊆ D → L ⊆ D \ R → R ∩ T = {p,q} → L ∩ T = {z,t} → (∀ a b : Fin G.n, a ∈ R → b ∈ R → Within G.graph (fun (w : Fin G.n) => w ∈ R) a b) → sees z → (sees t ∨ rev) → proper A f → fixed f → (∀ u : Fin G.n, u ∈ U → f u = 0) → (∀ w : Fin G.n, w ∈ R → f w = 1 ∨ f w = 4) → (∀ w : Fin G.n, w ∈ L → f w = 2 ∨ f w = 3) → (U.image C).card = 3 → proper A d → Set.InjOn d (↑U : Set (Fin G.n)) → (∀ u : Fin G.n, u ∈ U → fresh (d u)) → (∀ w : Fin G.n, w ∈ D → ∀ i : Fin 6, i ∈ ({1,2,3} : Finset (Fin 6)) → (d w = i ↔ f w = i)) → (∀ a : Fin G.n → Fin 6, (∀ u : Fin G.n, u ∈ U → fresh (a u)) → ∃ g : Fin G.n → Fin 6, proper A g ∧ fixed g ∧ (∀ u : Fin G.n, u ∈ U → g u = a u) ∧ (rev → ∃ e : Fin G.n → Fin 6, proper A e ∧ e p = 1 ∧ e q = 1 ∧ e z = 2 ∧ e t = 1 ∧ ∀ u : Fin G.n, u ∈ U → e u = a u)) ∧ (∃ b c : Fin G.n → Fin 6, ∃ u v : Fin G.n, proper B b ∧ proper B c ∧ b p = 1 ∧ b q = 1 ∧ b z = 2 ∧ (b t = 3 ∨ (b t = 1 ∧ rev)) ∧ fixed c ∧ u ∈ U ∧ v ∈ U ∧ b u = 2 ∧ c v = 3) ∧ (sees t → ∃ u v : Fin G.n, u ∈ U ∧ v ∈ U ∧ u ≠ v ∧ ¬ G.graph.Adj u z ∧ ¬ G.graph.Adj v t) := by
  classical
  intro G T A B U R p q z t l f d D L C proper fixed fresh rev sees
  intro hcrit hA hB hsep hT hn hTU hUW hU hind hpath hR hL hRT hLT hcR
  intro hsz hst hf hff hfU hfR hfL hCcard hd hdInj hdF hclasses
  let W : Finset (Fin G.n) := {p, q, z, t}
  let N := D \ (R ∪ L)
  let F : Finset (Fin 6) := {0, 4, 5}
  have hUT : U ⊆ T := by
    rw [hTU]
    exact fun _ hu => Finset.mem_union_left _ hu
  have hWT : W ⊆ T := by
    rw [hTU]
    exact fun _ hw => Finset.mem_union_right _ hw
  have hpT : p ∈ T := hWT (by simp [W])
  have hqT : q ∈ T := hWT (by simp [W])
  have htT : t ∈ T := hWT (by simp [W])
  have hRLT : (R ∪ L) ∩ T = W := by
    calc
      _ = (R ∩ T) ∪ (L ∩ T) := by
        apply Finset.ext
        intro w
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hr | hl, hw⟩
          · exact Or.inl ⟨hr, hw⟩
          · exact Or.inr ⟨hl, hw⟩
        · rintro (⟨hr, hw⟩ | ⟨hl, hw⟩)
          · exact ⟨Or.inl hr, hw⟩
          · exact ⟨Or.inr hl, hw⟩
      _ = W := by
        rw [hRT, hLT]
        apply Finset.ext
        intro w
        simp only [W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact or_assoc
  have hUN : U ⊆ N := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hUT hu), ?_⟩
    intro hum
    have huw : u ∈ W := hRLT ▸ (Finset.mem_inter.mpr ⟨hum, hUT hu⟩)
    exact Finset.disjoint_left.mp hUW hu huw
  have hWN : W ⊆ D \ N := by
    intro w hw
    have hm : w ∈ (R ∪ L) ∩ T := hRLT.symm ▸ hw
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_right _ (hWT hw), fun h => (Finset.mem_sdiff.mp h).2
        (Finset.mem_inter.mp hm).1⟩
  have hC : Set.InjOn C (↑U : Set (Fin G.n)) :=
    Finset.card_image_iff.mp (hCcard.trans hU.symm)
  have hfN (y : Fin G.n) (hy : y ∈ D) (hyN : y ∉ N) : f y ≠ 0 ∧ f y ≠ 5 := by
    have hym : y ∈ R ∪ L := by
      by_contra h
      exact hyN (Finset.mem_sdiff.mpr ⟨hy, h⟩)
    rcases Finset.mem_union.mp hym with hyr | hyl
    · rcases hfR y hyr with h | h <;> simp [h]
    · rcases hfL y hyl with h | h <;> simp [h]
  have hreal := realize_fixed_fresh_modes G D N U p q z t f d hC hUN
    (fun _ h => (Finset.mem_sdiff.mp h).1) hWN hU
    (fun x hx y hy h => hf x y hx hy h) (fun x hx y hy h => hd x y hx hy h)
    hff hfU hfN hdInj hdF hclasses
  have hrevD : rev → ∃ e : Fin G.n → Fin 6,
      (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → e x ≠ e y) ∧
      e p = 1 ∧ e q = 1 ∧ e t = 1 ∧
      ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w) := by
    rintro ⟨e, he, hp, hq, ht, hs⟩
    exact ⟨e, fun x hx y hy h => he x y hx hy h, hp, hq, ht, hs⟩
  have hnotSee (b : Fin G.n → Fin 6) (hb : proper B b)
      (hp : b p = 1) (hq : b q = 1) (ht : b t = 1) : ¬ sees t := by
    rintro (h | h)
    · exact hb t p (Finset.mem_union_right _ htT) (Finset.mem_union_right _ hpT)
        h (ht.trans hp.symm)
    · exact hb t q (Finset.mem_union_right _ htT) (Finset.mem_union_right _ hqT)
        h (ht.trans hq.symm)
  have hWcases (w : Fin G.n) (hw : w ∈ W) : w = p ∨ w = q ∨ w = z ∨ w = t := by
    simpa only [W, Finset.mem_insert, Finset.mem_singleton] using hw
  have hWagree (a b : Fin G.n → Fin 6)
      (hp : a p = b p) (hq : a q = b q) (hz : a z = b z) (ht : a t = b t) :
      ∀ w ∈ W, a w = b w := by
    intro w hw
    rcases hWcases w hw with h | h | h | h
    · simpa only [h] using hp
    · simpa only [h] using hq
    · simpa only [h] using hz
    · simpa only [h] using ht
  have hdisF (b : Fin G.n → Fin 6) (hp : b p = 1) (hq : b q = 1)
      (hz : b z = 2) (ht : b t = 1 ∨ b t = 3) : Disjoint F (W.image b) := by
    apply Finset.disjoint_left.mpr
    intro i hi hiW
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hiW
    rw [← he] at hi
    rcases hWcases w hw with h | h | h | h
    · simp [h, hp, F] at hi
    · simp [h, hq, F] at hi
    · simp [h, hz, F] at hi
    · rcases ht with ht | ht <;> simp [h, ht, F] at hi
  have hlarge (b : Fin G.n → Fin 6) (hb : proper B b)
      (hp : b p = 1) (hq : b q = 1) (hz : b z = 2) (ht : b t = 1 ∨ b t = 3)
      (hcard : 3 ≤ (U.image b \ W.image b).card) :
      ∃ g : Fin G.n → Fin 6, proper A g ∧
        ∀ x ∈ T, ∀ y ∈ T, g x = g y ↔ b x = b y := by
    have hsub : U.image b \ W.image b ⊆ U.image b :=
      fun _ hi => (Finset.mem_sdiff.mp hi).1
    have himg : (U.image b).card ≤ U.card := Finset.card_image_le
    have hle : (U.image b).card ≤ 3 := himg.trans (le_of_eq hU)
    have heq := Finset.eq_of_subset_of_card_le hsub (hle.trans hcard)
    have hnot (u : Fin G.n) (hu : u ∈ U) : b u ∉ W.image b := by
      have hm : b u ∈ U.image b := Finset.mem_image.mpr ⟨u, hu, rfl⟩
      rw [← heq] at hm
      exact (Finset.mem_sdiff.mp hm).2
    have hFcard : F.card = 3 := by
      change ({0, 4, 5} : Finset (Fin 6)).card = 3
      decide
    obtain ⟨g, hg, hpart⟩ := match_encoded_boundary_profile G D U W b F
      (hdisF b hp hq hz ht) (by rw [heq, hFcard]; exact hle) (by
        intro a ha
        have haF : ∀ u ∈ U, a u ∈ F := fun u hu => (ha u hu).2 (hnot u hu)
        rcases ht with ht | ht
        · have hr : rev := hst.resolve_left (hnotSee b hb hp hq ht)
          obtain ⟨e, he, hep, heq', hez, het, hea⟩ := (hreal a haF).2 (hrevD hr)
          exact ⟨e, he, hWagree e b (hep.trans hp.symm) (heq'.trans hq.symm)
            (hez.trans hz.symm) (het.trans ht.symm), hea⟩
        · obtain ⟨e, he, ⟨hep, heq', hez, het⟩, hea⟩ := (hreal a haF).1
          exact ⟨e, he, hWagree e b (hep.trans hp.symm) (heq'.trans hq.symm)
            (hez.trans hz.symm) (het.trans ht.symm), hea⟩)
    refine ⟨g, fun x y hx hy h => hg x hx y hy h, ?_⟩
    rw [hTU]
    exact hpart
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨g, hg, hgfix, hga⟩, hrev⟩ := hreal a ha
    refine ⟨g, (fun x y hx hy h => hg x hx y hy h), hgfix, hga, ?_⟩
    intro hr
    obtain ⟨e, he, hep, heq, hez, het, hea⟩ := hrev (hrevD hr)
    exact ⟨e, (fun x y hx hy h => he x hx y hy h), hep, heq, hez, het, hea⟩
  · obtain ⟨b, c, u, v, hb, hc, hbfix, hcfix, hu, hv, hbu, hcv, hct, _, _⟩ :=
      PaperFour.OrderingExtremeSplitEndWitnesses.ordering_extreme_split_end_witnesses
        G T A B U R p q z t l f hcrit hsep hT hA hn hTU hUW hU hind
        hpath hR hL hRT hLT (fun x hx y hy => hcR x y hx hy) hsz
        (fun x hx y hy h => hf x y hx hy h) hfU hff.1 hff.2.1 hff.2.2.1
        hff.2.2.2 hfR hfL (by
          rcases hst with hs | hr
          · exact Or.inl hs
          · exact Or.inr (hrevD hr))
        (Or.inr (by
          intro g hg hfix hcard
          obtain ⟨k, hk, hm⟩ := hlarge g (fun x y hx hy h => hg x hx y hy h)
            hfix.1 hfix.2.1 hfix.2.2.1 hfix.2.2.2 hcard
          exact ⟨k, fun x hx y hy h => hk x y hx hy h, hm⟩))
    obtain ⟨hbp, hbq, hbz, hbt⟩ := hbfix
    have hbt' : b t = 3 ∨ b t = 1 ∧ rev := by
      rcases hbt with h | h
      · exact Or.inr ⟨h, hst.resolve_left
          (hnotSee b (fun x y hx hy hxy => hb x hx y hy hxy) hbp hbq h)⟩
      · exact Or.inl h
    exact ⟨b, c, u, v, (fun x y hx hy h => hb x hx y hy h),
      (fun x y hx hy h => hc x hx y hy h), hbp, hbq, hbz, hbt',
      ⟨hcfix.1, hcfix.2.1, hcfix.2.2.1, hct⟩, hu, hv, hbu, hcv⟩
  · intro hseeT
    have hzt : z ≠ t := by
      intro h
      simp [h] at hn
    rcases PaperFour.OrderingDistinctEndRisksOrSafeSplit.ordering_distinct_end_risks_or_safe_split
        G D U R z t l f hzt hpath hUN hff.2.2.1 hff.2.2.2 hfL with hrisk | hsafe
    · obtain ⟨u, hu, v, hv, hne, hru, hrv⟩ := hrisk
      have huC : u ∈ C u := Finset.mem_filter.mpr ⟨hUN hu, Within.refl (hUN hu)⟩
      have hvC : v ∈ C v := Finset.mem_filter.mpr ⟨hUN hv, Within.refl (hUN hv)⟩
      exact ⟨u, v, hu, hv, fun h => hne (congrArg C h),
        fun h => hru.1 ⟨u, huC, z, by simp, h⟩,
        fun h => hrv.1 ⟨v, hvC, t, by simp, h⟩⟩
    · exfalso
      obtain ⟨J, K, hJK₀, hdis, hzJ, htK, hcJ, hcK, hjk, hav⟩ := hsafe
      have hJK : J ∪ K = L := hJK₀
      have hJL : J ⊆ L := by
        rw [← hJK]
        exact fun _ h => Finset.mem_union_left K h
      have hKL : K ⊆ L := by
        rw [← hJK]
        exact fun _ h => Finset.mem_union_right J h
      have hsingle (I I' : Finset (Fin G.n)) (x y : Fin G.n)
          (hI : I ⊆ L) (hxy : L ∩ T = {x, y}) (hii : Disjoint I I')
          (hxi : x ∈ I) (hyi : y ∈ I') : I ∩ T = {x} := by
        apply Finset.ext
        intro w
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwi, hwt⟩
          have hwL : w ∈ L ∩ T := Finset.mem_inter.mpr ⟨hI hwi, hwt⟩
          rw [hxy] at hwL
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwL
          exact hwL.resolve_right (fun h => Finset.disjoint_left.mp hii hwi (h.symm ▸ hyi))
        · intro h
          have hxLT : x ∈ L ∩ T := by rw [hxy]; simp
          rw [h]
          exact ⟨hxi, (Finset.mem_inter.mp hxLT).2⟩
      have hJT := hsingle J K z t hJL hLT hdis hzJ htK
      have hKT := hsingle K J t z hKL (by
        rw [hLT]
        apply Finset.ext
        intro w
        simp only [Finset.mem_insert, Finset.mem_singleton, or_comm])
        hdis.symm htK hzJ
      have hRJK : Disjoint R (J ∪ K) := by
        rw [hJK]
        exact Finset.disjoint_left.mpr (fun _ hr hl => (Finset.mem_sdiff.mp (hL hl)).2 hr)
      have hsub : R ∪ J ∪ K ⊆ D := by
        rw [Finset.union_assoc, hJK]
        exact fun w hw => (Finset.mem_union.mp hw).elim (fun h => hR h)
          (fun h => (Finset.mem_sdiff.mp (hL h)).1)
      have hjk' : ∃ x y, x ∈ J ∧ y ∈ K ∧ G.graph.Adj x y := by
        obtain ⟨x, hx, y, hy, h⟩ := hjk
        exact ⟨x, y, hx, hy, h⟩
      have htouch (w : Fin G.n) (hw : sees w) :
          ∃ x y, x ∈ ({w} : Finset (Fin G.n)) ∧ y ∈ ({p, q} : Finset (Fin G.n)) ∧
            G.graph.Adj x y := by
        rcases hw with h | h
        · exact ⟨w, p, by simp, by simp, h⟩
        · exact ⟨w, q, by simp, by simp, h⟩
      obtain ⟨b, hb, hbp, hbq, hbz, hbt, _, havoid⟩ :=
        PaperFour.OrderingNormalizedOwnedActualSplit.ordering_normalized_owned_actual_split
          G T A B U R J K p q z t f hcrit hA hB hsep hT hn hTU hUW hU hf
          hfU hff.1 hff.2.1 hff.2.2.1 hff.2.2.2 hsub hRT hJT hKT hRJK hdis
          hcR (fun x y hx hy => hcJ x hx y hy) (fun x y hx hy => hcK x hx y hy)
          hjk' (htouch z hsz) (Or.inl (htouch t hseeT))
      have hbP : proper B b := hb
      have hbt' : b t = 3 := hbt.resolve_right
        (fun h => hnotSee b hbP hbp hbq h.1 hseeT)
      have hprofile : ∃ g : Fin G.n → Fin 6, proper A g ∧
          ∀ x ∈ T, ∀ y ∈ T, g x = g y ↔ b x = b y := by
        by_cases hcard : 3 ≤ (U.image b \ W.image b).card
        · exact hlarge b hbP hbp hbq hbz (Or.inr hbt') hcard
        have hsmall : (U.image b \ W.image b).card ≤ 2 :=
          Nat.le_of_lt_succ (Nat.lt_of_not_ge hcard)
        have hFsub : ({0, 5} : Finset (Fin 6)) ⊆ F := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with h | h <;> simp [F, h]
        have hFsmall : Disjoint ({0, 5} : Finset (Fin 6)) (W.image b) :=
          Finset.disjoint_left.mpr (fun _ hi hm =>
            Finset.disjoint_left.mp (hdisF b hbp hbq hbz (Or.inr hbt')) (hFsub hi) hm)
        obtain ⟨g, hg, hpart⟩ := match_small_safe_profile G D N U W f b hC hUN
          (fun w hw => (Finset.mem_sdiff.mp (hWN hw)).2)
          (hWagree f b (hff.1.trans hbp.symm) (hff.2.1.trans hbq.symm)
            (hff.2.2.1.trans hbz.symm) (hff.2.2.2.trans hbt'.symm))
          (fun x hx y hy h => hf x y hx hy h) hfU hfN hFsmall hsmall (by
            intro u hu hum x hx y hy hyN hxy
            have hcol : b u = 1 ∨ b u = 2 ∨ b u = 3 := by
              obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hum
              rcases hWcases w hw with h | h | h | h <;> rw [h] at he
              · exact Or.inl (he.symm.trans hbp)
              · exact Or.inl (he.symm.trans hbq)
              · exact Or.inr (Or.inl (he.symm.trans hbz))
              · exact Or.inr (Or.inr (he.symm.trans hbt'))
            have hyRL : y ∈ R ∪ L := by
              by_contra h
              exact hyN (Finset.mem_sdiff.mpr ⟨hy, h⟩)
            have hnR (h : b u = 1) : ¬ ∃ a b', a ∈ C u ∧ b' ∈ R ∧ G.graph.Adj a b' := by
              simpa only [C, D, Finset.union_assoc, hJK] using (havoid u hu).1 h
            have hnJ (h : b u = 2) : ¬ ∃ a ∈ C u, ∃ b' ∈ J, G.graph.Adj a b' := by
              rintro ⟨a, ha, b', hb', hab⟩
              apply (havoid u hu).2.1 h
              exact ⟨a, b', by simpa only [C, D, Finset.union_assoc, hJK] using ha, hb', hab⟩
            have hnK (h : b u = 3) : ¬ ∃ a ∈ C u, ∃ b' ∈ K, G.graph.Adj a b' := by
              rintro ⟨a, ha, b', hb', hab⟩
              apply (havoid u hu).2.2 (h.trans hbt'.symm)
              exact ⟨a, b', by simpa only [C, D, Finset.union_assoc, hJK] using ha, hb', hab⟩
            intro he
            rcases Finset.mem_union.mp hyRL with hyR | hyL
            · rcases hcol with h | h | h
              · exact hnR h ⟨x, y, hx, hyR, hxy⟩
              · rcases hfR y hyR with hf' | hf' <;> simp [hf', h] at he
              · rcases hfR y hyR with hf' | hf' <;> simp [hf', h] at he
            · rcases hcol with h | h | h
              · rcases hfL y hyL with hf' | hf' <;> simp [hf', h] at he
              · exact (hav u hu).1 (hnJ h) x hx y hyL (he.trans h) hxy
              · exact (hav u hu).2 (hnK h) x hx y hyL (he.trans h) hxy)
        refine ⟨g, fun x y hx hy h => hg x hx y hy h, ?_⟩
        rw [hTU]
        exact hpart
      obtain ⟨g, hg, hmatch⟩ := hprofile
      have hleft (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
        by_cases ha : x ∈ A
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ ((hT x).mpr ⟨ha, hx⟩)
      have hright (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
        by_cases hb' : x ∈ B
        · exact Finset.mem_union_left _ hb'
        · exact Finset.mem_union_right _ ((hT x).mpr ⟨hx, hb'⟩)
      have hcolor := PaperFour.Glue.partition_glue G 6 A B g b hsep
        (fun x hx y hy h => hg x y (hleft x hx) (hleft y hy) h)
        (fun x hx y hy h => hbP x y (hright x hx) (hright y hy) h)
        (fun x hx hx' y hy hy' => hmatch x ((hT x).mpr ⟨hx, hx'⟩)
          y ((hT y).mpr ⟨hy, hy'⟩))
      exact hcrit.1 hcolor

end PaperFour.OrderingFreshFromMandatoryClasses

#print axioms PaperFour.OrderingFreshFromMandatoryClasses.ordering_fresh_from_mandatory_classes
