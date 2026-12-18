import PaperFour.CertifiedWheelMinorFourColour
import PaperFour.ConnectedBags
import PaperFour.BagModel

namespace PaperFour.CertifiedTriangleRimFourPalette
open C21 C21.Graph Finset
open scoped Classical
private theorem align_four_palette {V : Type*} (S : Finset V)
    (K : Finset (Fin 6)) (c : V → Fin 4) (g : V → Fin 6)
    (hK : K.card = 4) (hg : ∀ x ∈ S, g x ∈ K)
    (hpattern : ∀ x ∈ S, ∀ y ∈ S, c x = c y ↔ g x = g y) :
    ∃ f : Fin 4 → Fin 6, Function.Injective f ∧
      (∀ i, f i ∈ K) ∧ (∀ x ∈ S, f (c x) = g x) := by
  classical
  revert hg hpattern
  induction S using Finset.induction_on with
  | empty =>
      intro _ _
      let e : {i : Fin 6 // i ∈ K} ≃ Fin 4 :=
        Fintype.equivFinOfCardEq (by simpa using hK)
      exact ⟨fun i => (e.symm i).val,
        fun _ _ h => e.symm.injective (Subtype.ext h),
        fun i => (e.symm i).property, by simp⟩
  | @insert a S ha ih =>
      intro hg hpattern
      have ha' : a ∈ insert a S := Finset.mem_insert_self _ _
      have liftMem : ∀ {x : V}, x ∈ S → x ∈ insert a S :=
        fun hx => Finset.mem_insert.mpr (Or.inr hx)
      obtain ⟨f, hf, hfK, hfix⟩ :=
        ih (fun x hx => hg x (liftMem hx))
          (fun x hx y hy => hpattern x (liftMem hx) y (liftMem hy))
      by_cases hfa : f (c a) = g a
      · refine ⟨f, hf, hfK, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxS
        · simpa only [hxa] using hfa
        · exact hfix x hxS
      · refine ⟨fun i => Equiv.swap (f (c a)) (g a) (f i),
          (Equiv.swap (f (c a)) (g a)).injective.comp hf, ?_, ?_⟩
        · intro i
          change Equiv.swap (f (c a)) (g a) (f i) ∈ K
          by_cases h₁ : f i = f (c a)
          · rw [h₁, Equiv.swap_apply_left]
            exact hg a ha'
          · by_cases h₂ : f i = g a
            · rw [h₂, Equiv.swap_apply_right]
              exact hfK (c a)
            · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
              exact hfK i
        · intro x hx
          change Equiv.swap (f (c a)) (g a) (f (c x)) = g x
          rcases Finset.mem_insert.mp hx with hxa | hxS
          · rw [hxa, Equiv.swap_apply_left]
          · have hrel := hpattern x (liftMem hxS) a ha'
            have h₁ : f (c x) ≠ f (c a) := by
              intro he
              exact hfa (he.symm.trans ((hfix x hxS).trans (hrel.mp (hf he))))
            have h₂ : f (c x) ≠ g a := by
              intro he
              have hc : c x = c a := hrel.mpr ((hfix x hxS).symm.trans he)
              exact hfa ((congrArg f hc).symm.trans he)
            rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
            exact hfix x hxS
private theorem triangle_rim_fibres (G : Graph) (A : Finset (Fin G.n))
    (r : Fin 3 → Fin G.n) (d : Fin G.n → Fin 6) :
    let D := (univ : Finset (Fin 3)).image r
    let U := A ∪ D
    let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel
      (fun x y : Fin G.n =>
        (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨
        ∃ i : Fin 3, x = r i ∧ y = r (i + 1))
    let p : Fin G.n → Sum (Fin G.n) (Fin 6) :=
      fun x => if x ∈ A then Sum.inl x else Sum.inr (d x)
    (∀ x ∈ A, ∀ y ∈ U, G.graph.Adj x y → H.Adj x y) ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → H.Adj x y) ∧
      (∀ x ∈ U, ∀ y ∈ U, p x = p y →
        Within H (fun z => z ∈ U ∧ p z = p x) x y) := by
  classical
  intro D U H p
  have htriangle : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → H.Adj x y := by
    intro x hx y hy hxy
    change x ∈ (univ : Finset (Fin 3)).image r at hx
    change y ∈ (univ : Finset (Fin 3)).image r at hy
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := by
      intro he
      exact hxy (hi.symm.trans ((congrArg r he).trans hj))
    have hcycle : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by
      first
      | decide
      | intro i j
        fin_cases i <;> fin_cases j <;> decide
    rcases hcycle i j hij with he | he
    · have hy' : y = r (i + 1) := hj.symm.trans (congrArg r he)
      first
      | exact ⟨hxy, Or.inl (Or.inr ⟨i, hi.symm, hy'⟩)⟩
      | exact ⟨Or.inl (Or.inr ⟨i, hi.symm, hy'⟩), hxy⟩
    · have hx' : x = r (j + 1) := hi.symm.trans (congrArg r he)
      first
      | exact ⟨hxy, Or.inr (Or.inr ⟨j, hj.symm, hx'⟩)⟩
      | exact ⟨Or.inr (Or.inr ⟨j, hj.symm, hx'⟩), hxy⟩
  refine ⟨?_, htriangle, ?_⟩
  · intro x hx y hy hxy
    have hxU : x ∈ U := Finset.mem_union.mpr (Or.inl hx)
    have hne : x ≠ y := by
      first
      | exact hxy.ne
      | exact G.graph.ne_of_adj hxy
      | intro he
        subst y
        exact G.graph.loopless.irrefl x hxy
      | exact?
    first
    | exact ⟨hne, Or.inl (Or.inl ⟨hxU, hy, hxy, Or.inl hx⟩)⟩
    | exact ⟨Or.inl (Or.inl ⟨hxU, hy, hxy, Or.inl hx⟩), hne⟩
  · intro x hx y hy hp
    by_cases hxy : x = y
    · subst y
      exact Within.refl ⟨hx, rfl⟩
    have hnotA : x ∉ A ∧ y ∉ A := by
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · exact False.elim (hxy (by simpa [p, hxA, hyA] using hp))
      · simp [p, hxA, hyA] at hp
      · simp [p, hxA, hyA] at hp
      · exact ⟨hxA, hyA⟩
    have hxD : x ∈ D :=
      (Finset.mem_union.mp (show x ∈ A ∪ D from hx)).resolve_left hnotA.1
    have hyD : y ∈ D :=
      (Finset.mem_union.mp (show y ∈ A ∪ D from hy)).resolve_left hnotA.2
    exact Within.step (Within.refl ⟨hx, rfl⟩) (htriangle x hxD y hyD hxy)
      ⟨hy, hp.symm⟩
private theorem quotient_fibre_model {V W : Type} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (U : Finset V) (p : V → W)
    (hc : ∀ x ∈ U, ∀ y ∈ U, p x = p y →
      Within H (fun z => z ∈ U ∧ p z = p x) x y) :
    let I := {i : W // i ∈ U.image p}
    let R : I → I → Prop := fun i j =>
      ∃ x ∈ U, ∃ y ∈ U, p x = i.val ∧ p y = j.val ∧ H.Adj x y
    let J : SimpleGraph I := SimpleGraph.fromRel R
    Nonempty (C21.Model J H) := by
  classical
  intro I R J
  let B (i : I) : Set V := {x | x ∈ U ∧ p x = i.val}
  refine ⟨⟨B, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    obtain ⟨x, hx, he⟩ :=
      Finset.mem_image.mp (show i.val ∈ U.image p from i.property)
    exact ⟨x, ⟨hx, he⟩⟩
  · intro i j x hx hy
    have hi : x ∈ U ∧ p x = i.val := hx
    have hj : x ∈ U ∧ p x = j.val := hy
    exact Subtype.ext (hi.2.symm.trans hj.2)
  · intro i x y hx hy
    have hi : x ∈ U ∧ p x = i.val := hx
    have hj : y ∈ U ∧ p y = i.val := hy
    exact (hc x hi.1 y hj.1 (hi.2.trans hj.2.symm)).mono
      (fun z hz => ⟨hz.1, hz.2.trans hi.2⟩)
  · intro i j hij
    have h : R i j ∨ R j i := by
      first
      | exact hij.1
      | exact hij.2
    rcases h with h | h
    · obtain ⟨x, hx, y, hy, hi, hj, e⟩ := h
      exact ⟨x, y, ⟨hx, hi⟩, ⟨hy, hj⟩, e⟩
    · obtain ⟨y, hy, x, hx, hj, hi, e⟩ := h
      exact ⟨x, y, ⟨hx, hi⟩, ⟨hy, hj⟩, e.symm⟩
theorem certified_triangle_rim_four_palette : ∀ (G : Graph) (A : Finset (Fin G.n)) (r : Fin 3 → Fin G.n), Function.Injective r → let D := (univ : Finset (Fin 3)).image r; let U := A ∪ D; Disjoint A D → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (V : Type) (J : SimpleGraph V) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n => (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨ ∃ i : Fin 3, x = r i ∧ y = r (i + 1)); let cone := SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ a b : Fin G.n, x = some a ∧ y = some b ∧ H.Adj a b) ∨ (x = none ∧ ∃ a ∈ D, y = some a)); planar (Option (Fin G.n)) cone → (∀ (V : Type) [Fintype V] (J : SimpleGraph V), planar V J → ∃ c : V → Fin 4, ∀ x y : V, J.Adj x y → c x ≠ c y) → ∀ (S : Finset (Fin G.n)) (K : Finset (Fin 6)) (g : Fin G.n → Fin 6), S ⊆ D → K.card = 4 → (∀ x ∈ S, g x ∈ K) → ∃ h : Fin G.n → Fin 6, (∀ x ∈ A, h x ∈ K) ∧ (∀ x ∈ A, ∀ y ∈ A, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ A, ∀ y ∈ S, G.graph.Adj x y → h x ≠ g y) := by
  classical
  intro G A r hr D U hdis K33 planar H cone hplan hfour S K g hS hK hg
  obtain ⟨k, hk⟩ : K.Nonempty := Finset.card_pos.mp (by rw [hK] <;> decide)
  let d : Fin G.n → Fin 6 := fun x => if x ∈ S then g x else k
  let p : Fin G.n → Sum (Fin G.n) (Fin 6) :=
    fun x => if x ∈ A then Sum.inl x else Sum.inr (d x)
  have hAU {x : Fin G.n} (hx : x ∈ A) : x ∈ U :=
    Finset.mem_union.mpr (Or.inl hx)
  have hDU {x : Fin G.n} (hx : x ∈ D) : x ∈ U :=
    Finset.mem_union.mpr (Or.inr hx)
  have hpA (x : Fin G.n) (hx : x ∈ A) : p x = Sum.inl x := by
    simp [p, hx]
  have hpS (x : Fin G.n) (hx : x ∈ S) : p x = Sum.inr (g x) := by
    have hn : x ∉ A := fun ha => Finset.disjoint_left.mp hdis ha (hS hx)
    simp [p, d, hx, hn]
  obtain ⟨hEdge, hTriangle, hFib⟩ := triangle_rim_fibres G A r d
  let I := {i : Sum (Fin G.n) (Fin 6) // i ∈ U.image p}
  letI : Fintype I := inferInstanceAs (Fintype ↥(U.image p))
  let R : I → I → Prop := fun i j =>
    ∃ x ∈ U, ∃ y ∈ U, p x = i.val ∧ p y = j.val ∧ H.Adj x y
  let J : SimpleGraph I := SimpleGraph.fromRel R
  have hM : Nonempty (C21.Model J H) := quotient_fibre_model H U p hFib
  obtain ⟨b, hb⟩ :=
    PaperFour.CertifiedWheelMinorFourColour.certified_wheel_minor_four_colour
      G.n H D hplan hfour I J hM
  let q (x : Fin G.n) (hx : x ∈ U) : I :=
    ⟨p x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  let c : Fin G.n → Fin 4 := fun x => if hx : x ∈ U then b (q x hx) else 0
  have hcU (x : Fin G.n) (hx : x ∈ U) : c x = b (q x hx) := by
    simp [c, hx]
  have hproper (x y : Fin G.n) (hx : x ∈ U) (hy : y ∈ U)
      (e : H.Adj x y) (hne : p x ≠ p y) : c x ≠ c y := by
    have hq : q x hx ≠ q y hy :=
      fun he => hne (congrArg (fun i : I => i.val) he)
    have hR : R (q x hx) (q y hy) := ⟨x, hx, y, hy, rfl, rfl, e⟩
    have hJ : J.Adj (q x hx) (q y hy) := by
      first
      | exact ⟨hq, Or.inl hR⟩
      | exact ⟨Or.inl hR, hq⟩
    rw [hcU x hx, hcU y hy]
    exact hb _ _ hJ
  have hpattern : ∀ x ∈ S, ∀ y ∈ S, c x = c y ↔ g x = g y := by
    intro x hx y hy
    have hxU := hDU (hS hx)
    have hyU := hDU (hS hy)
    constructor
    · intro he
      by_contra hne
      have hpne : p x ≠ p y := by
        intro hp
        rw [hpS x hx, hpS y hy] at hp
        exact hne (Sum.inr.inj hp)
      have hxy : x ≠ y := fun h => hpne (congrArg p h)
      exact hproper x y hxU hyU (hTriangle x (hS hx) y (hS hy) hxy) hpne he
    · intro he
      have hp : p x = p y := by
        rw [hpS x hx, hpS y hy, he]
      have hq : q x hxU = q y hyU := Subtype.ext hp
      rw [hcU x hxU, hcU y hyU, hq]
  obtain ⟨f, hf, hfK, hfix⟩ := align_four_palette S K c g hK hg hpattern
  refine ⟨fun x => f (c x), fun x _ => hfK (c x), ?_, ?_⟩
  · intro x hx y hy e he
    have hxy : x ≠ y := by
      first
      | exact e.ne
      | exact G.graph.ne_of_adj e
      | exact?
    have hpne : p x ≠ p y := by
      rw [hpA x hx, hpA y hy]
      exact fun hp => hxy (Sum.inl.inj hp)
    exact hproper x y (hAU hx) (hAU hy) (hEdge x hx y (hAU hy) e) hpne (hf he)
  · intro x hx y hy e he
    have hyU := hDU (hS hy)
    have hpne : p x ≠ p y := by
      rw [hpA x hx, hpS y hy]
      simp
    have he' : f (c x) = f (c y) := he.trans (hfix y hy).symm
    exact hproper x y (hAU hx) hyU (hEdge x hx y hyU e) hpne (hf he')

end PaperFour.CertifiedTriangleRimFourPalette

#print axioms PaperFour.CertifiedTriangleRimFourPalette.certified_triangle_rim_four_palette
