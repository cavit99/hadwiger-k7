import PaperFour.RouteLiterature
import PaperFour.PaletteCriticalSixBound
import PaperFour.Cuts
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.Glue
import PaperFour.TriangleFreeFour
import PaperFour.IntersectingMarkedOwnership
import PaperFour.IsolatedDoubleRainbowCriticalSix
import PaperFour.PairRuleTriangleFreeStableRemainder
import PaperFour.IsolatedTriplePerfectRemainder
import PaperFour.PairRuleMarkedMatchingPathFrame
import PaperFour.CriticalSixRoutedTwoSetsFromLiterature
import PaperFour.IntersectingAdjacentMoveFromTransportedHubs
import PaperFour.IntersectingFewMoves
import PaperFour.IsolatedSplit
import PaperFour.CommonLabelEliminatesTwoTripleException
import PaperFour.IntersectingMatchingShapeRealization
import PaperFour.IntersectingMarkedShapesClose
import PaperFour.IntersectingCommonLabelMoveEncoding
import PaperFour.IntersectingDisjointPairRuleFromTransportedHubs
import PaperFour.IntersectingRootedExactTagOwnership

namespace PaperFour.StableNoIntersecting
open C21 C21.Graph Finset
open scoped Classical

private theorem normalize3 (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ e : Equiv.Perm (Fin 6), e a = 0 ∧ e b = 1 ∧ e c = 2 := by
  let e₀ := Equiv.swap a (0 : Fin 6)
  have ha₀ : e₀ a = 0 := Equiv.swap_apply_left _ _
  have hb₀ : e₀ b ≠ 0 := fun h => hab (e₀.injective (ha₀.trans h.symm))
  let e₁ := Equiv.swap (e₀ b) (1 : Fin 6)
  have h₁0 : e₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hb₀.symm (by decide)
  have ha₁ : e₁ (e₀ a) = 0 := by rw [ha₀, h₁0]
  have hb₁ : e₁ (e₀ b) = 1 := Equiv.swap_apply_left _ _
  have hc₀ : e₁ (e₀ c) ≠ 0 :=
    fun h => hac (e₀.injective (e₁.injective (ha₁.trans h.symm)))
  have hc₁ : e₁ (e₀ c) ≠ 1 :=
    fun h => hbc (e₀.injective (e₁.injective (hb₁.trans h.symm)))
  let e₂ := Equiv.swap (e₁ (e₀ c)) (2 : Fin 6)
  have h₂0 : e₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hc₀.symm (by decide)
  have h₂1 : e₂ 1 = 1 := Equiv.swap_apply_of_ne_of_ne hc₁.symm (by decide)
  refine ⟨(e₀.trans e₁).trans e₂, ?_, ?_, ?_⟩
  · change e₂ (e₁ (e₀ a)) = 0
    rw [ha₁, h₂0]
  · change e₂ (e₁ (e₀ b)) = 1
    rw [hb₁, h₂1]
  · exact Equiv.swap_apply_left _ _

private theorem normalize4 (a b c d : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e : Equiv.Perm (Fin 6), e a = 0 ∧ e b = 1 ∧ e c = 2 ∧ e d = 3 := by
  obtain ⟨e₀, ha, hb, hc⟩ := normalize3 a b c hab hac hbc
  have hd0 : e₀ d ≠ 0 := fun h => had (e₀.injective (ha.trans h.symm))
  have hd1 : e₀ d ≠ 1 := fun h => hbd (e₀.injective (hb.trans h.symm))
  have hd2 : e₀ d ≠ 2 := fun h => hcd (e₀.injective (hc.trans h.symm))
  let e₁ := Equiv.swap (e₀ d) (3 : Fin 6)
  refine ⟨e₀.trans e₁, ?_, ?_, ?_, ?_⟩
  · change e₁ (e₀ a) = 0
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hd0.symm (by decide)
  · change e₁ (e₀ b) = 1
    rw [hb]
    exact Equiv.swap_apply_of_ne_of_ne hd1.symm (by decide)
  · change e₁ (e₀ c) = 2
    rw [hc]
    exact Equiv.swap_apply_of_ne_of_ne hd2.symm (by decide)
  · exact Equiv.swap_apply_left _ _

private theorem boundary_spec (G : Graph) (X : Finset (Fin G.n)) (v : Fin G.n) :
    v ∈ G.boundary X ↔ v ∉ X ∧ ∃ x ∈ X, G.graph.Adj x v := by
  simpa [C21.Graph.boundary] using mem_vertexBoundary G.graph X v

private theorem cut_of_sep (G : Graph) (T A B : Finset (Fin G.n))
    (hsep : G.Separated A B) (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) : PaperFour.Cut G T := by
  obtain ⟨b, hb⟩ := hB
  refine ⟨A, hA, Finset.disjoint_left.mpr (fun x hx hxt => ((hpart x).mp hxt).1 hx), ?_,
    b, fun hba => Finset.disjoint_left.mp hsep.1 hba hb, fun hbt => ((hpart b).mp hbt).2 hb⟩
  intro x hx
  obtain ⟨hxa, y, hya, hey⟩ := (boundary_spec G A x).mp hx
  exact (hpart x).mpr ⟨hxa, fun hxb => hsep.2 y hya x hxb hey⟩

private theorem full_side (G : Graph) (A B T : Finset (Fin G.n))
    (hK : KConnected 7 G) (hsep : G.Separated A B)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hT : T.card = 7) :
    ∃ C : Finset (Fin G.n), C ⊆ A ∧ G.boundary C = T ∧
      ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun w => w ∈ C) x y := by
  obtain ⟨a, ha⟩ := hA
  have hcut : PaperFour.Cut G T := cut_of_sep G T A B hsep hpart ⟨a, ha⟩ hB
  have hmin : ∀ S ⊂ T, ¬ PaperFour.Cut G S := by
    intro S hST hS
    obtain ⟨X, hX, _, hbd, y, hyX, hyS⟩ := hS
    have hsepX : G.Separated X {y} := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro z hz hzy
        exact hyX ((Finset.mem_singleton.mp hzy) ▸ hz)
      · intro x hx z hz e
        exact hyS (hbd ((boundary_spec G X y).mpr ⟨hyX, x, hx, (Finset.mem_singleton.mp hz) ▸ e⟩))
    have hsmall := Finset.card_lt_card hST
    have hle := Finset.card_le_card hbd
    have hlarge := hK.2 X {y} hX ⟨y, by simp⟩ hsepX
    omega
  obtain ⟨C, hC, hbd⟩ :=
    Cuts.full_boundary G T hcut hmin a (fun hat => ((hpart a).mp hat).1 ha)
  have hside (x : Fin G.n) (p : Within G.graph (fun w => w ∉ T) a x) : x ∈ A := by
    induction p with
    | refl => exact ha
    | step q adj hz ih =>
      by_contra hza
      exact hz ((hpart _).mpr ⟨hza, fun hzb => hsep.2 _ ih _ hzb adj⟩)
  have hpath (x : Fin G.n) (p : Within G.graph (fun w => w ∉ T) a x) :
      Within G.graph (fun w => w ∈ C) a x := by
    induction p with
    | refl h => exact .refl ((hC a).mpr (.refl h))
    | step q adj hz ih => exact .step ih adj ((hC _).mpr (.step q adj hz))
  refine ⟨C, fun x hx => hside x ((hC x).mp hx), hbd, ?_⟩
  intro x hx y hy
  exact (hpath x ((hC x).mp hx)).reverse.trans (hpath y ((hC y).mp hy))

private theorem exact_triple_on_side (G : Graph) (A B T U : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt 6 G) (hK : KConnected 7 G)
    (hsep : G.Separated A B) (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hT : T.card = 7)
    (hUT : U ⊆ T) (hUne : U.Nonempty) (hUind : G.graph.IsIndepSet (↑U : Set (Fin G.n))) :
    ∃ f : Fin G.n → Fin 6,
      (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ u ∈ U, f x = f u ↔ x ∈ U) := by
  obtain ⟨C, hCA, hbd, hcon⟩ := full_side G A B T hK hsep hpart hA hB hT
  obtain ⟨u, hum⟩ := hUne
  let R : Finset (Fin G.n) := insert u (T \ U)
  let r (x : Fin G.n) := if x ∈ U then u else x
  let M (i : Fin G.n) := if i = u then C ∪ U else {i}
  have hct : ∀ x ∈ C, x ∉ T := fun x hx hxt => ((hpart x).mp hxt).1 (hCA hx)
  have hrT : R ⊆ T := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hUT hum
    · exact (Finset.mem_sdiff.mp hi).1
  have hrU : ∀ i ∈ R, i ≠ u → i ∉ U := by
    intro i hi hne
    exact (Finset.mem_sdiff.mp ((Finset.mem_insert.mp hi).resolve_left hne)).2
  have hr : ∀ x ∈ T, r x ∈ R := by
    intro x hx
    by_cases h : x ∈ U <;> simp [r, h, R, hx]
  have hrfix : ∀ i ∈ R, r i = i := by
    intro i hi
    by_cases h : i = u
    · simp [h, r]
    · simp [r, hrU i hi h]
  have htrace : ∀ i ∈ R, ∀ x ∈ T, x ∈ M i ↔ r x = i := by
    intro i hi x hx
    by_cases he : i = u
    · rw [he]
      have hn : x ∉ C := fun h => hct x h hx
      by_cases h : x ∈ U
      · simp [M, r, h]
      · have hxu : x ≠ u := fun e => h (e.symm ▸ hum)
        simp [M, r, h, hn, hxu]
    · by_cases h : x ∈ U
      · have hxi : x ≠ i := fun e => hrU i hi he (e ▸ h)
        simp [M, r, h, he, Ne.symm he, hxi]
      · simp [M, r, h, he]
  have hattach (x : Fin G.n) (hx : x ∈ T) : ∃ y ∈ C, G.graph.Adj y x :=
    ((boundary_spec G C x).mp (hbd.symm ▸ hx)).2
  have hM : ∀ i ∈ R, M i ⊆ A ∪ T ∧
      (∀ x ∈ T, x ∈ M i ↔ r x = i) ∧
      (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    refine ⟨?_, htrace i hi, ?_, ?_⟩
    · intro x hx
      by_cases he : i = u
      · rcases Finset.mem_union.mp (by simpa [M, he] using hx : x ∈ C ∪ U) with h | h
        · exact Finset.mem_union_left _ (hCA h)
        · exact Finset.mem_union_right _ (hUT h)
      · have ex : x = i := by simpa [M, he] using hx
        exact Finset.mem_union_right _ (ex.symm ▸ hrT hi)
    · intro x hx y hy
      by_cases he : i = u
      · have touch (w : Fin G.n) (hw : w ∈ M i) :
            ∃ v ∈ C, Within G.graph (fun z => z ∈ M i) w v := by
          rcases Finset.mem_union.mp (by simpa [M, he] using hw : w ∈ C ∪ U) with h | h
          · exact ⟨w, h, .refl hw⟩
          · obtain ⟨v, hv, e⟩ := hattach w (hUT h)
            exact ⟨v, hv, .step (.refl hw) e.symm (by simp [M, he, hv])⟩
        obtain ⟨v, hv, px⟩ := touch x hx
        obtain ⟨w, hw, py⟩ := touch y hy
        have pw := (hcon v hv w hw).mono (fun z hz => show z ∈ M i by simp [M, he, hz])
        exact px.trans (pw.trans py.reverse)
      · have ex : x = i := by simpa [M, he] using hx
        have ey : y = i := by simpa [M, he] using hy
        rw [ey.trans ex.symm]
        exact .refl hx
    · by_cases he : i = u
      · have hMi : M i = C ∪ U := by simp [M, he]
        have eq : M i ∩ T = U := by
          rw [hMi]
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx | hx, hxt⟩
            · exact (hct x hx hxt).elim
            · exact hx
          · exact fun hx => ⟨Or.inr hx, hUT hx⟩
        rwa [eq]
      · apply TriangleFreeFour.indep_of_card_le_one
        simpa [M, he] using
          (Finset.card_le_card (show ({i} : Finset (Fin G.n)) ∩ T ⊆ {i} from
            fun x hx => (Finset.mem_inter.mp hx).1))
  have hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hx : x ∈ T := by
      by_cases he : i = u
      · have hn : j ≠ u := fun e => hij (he.trans e.symm)
        have ex : x = j := by simpa [M, hn] using hxj
        exact ex.symm ▸ hrT hj
      · have ex : x = i := by simpa [M, he] using hxi
        exact ex.symm ▸ hrT hi
    exact hij (((htrace i hi x hx).mp hxi).symm.trans ((htrace j hj x hx).mp hxj))
  have haBT : Disjoint A (B ∪ T) := Finset.disjoint_left.mpr fun x hx h =>
    (Finset.mem_union.mp h).elim (Finset.disjoint_left.mp hsep.1 hx)
      (fun hxt => ((hpart x).mp hxt).1 hx)
  have hbT : Disjoint B T := Finset.disjoint_left.mpr fun x hx hxt => ((hpart x).mp hxt).2 hx
  obtain ⟨f, hf, hsame, hdiff⟩ :=
    RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T R r M hcrit haBT hbT hA hrT hr hrfix hM hdis
  refine ⟨f, hf, ?_⟩
  intro x hx v hv
  by_cases hxu : x ∈ U
  · exact iff_of_true (hsame x hx v (hUT hv) (by simp [r, hxu, hv])) hxu
  · have hne : x ≠ u := fun e => hxu (e.symm ▸ hum)
    obtain ⟨y, hy, e⟩ := hattach x hx
    have hfx : f v ≠ f x := by
      apply hdiff v (hUT hv) x hx (by simp [r, hv, hxu, Ne.symm hne])
      exact ⟨y, by simp [r, M, hv, hy], x, by simp [r, M, hxu, hne], e⟩
    exact iff_of_false hfx.symm hxu

private theorem own_of_two_eq {G : Graph} {T A B X Y : Finset (Fin G.n)} {i : Fin 2}
    (h : ∃ f : Fin G.n → Fin 6,
      (∀ x ∈ (if i = 0 then A else B) ∪ T, ∀ y ∈ (if i = 0 then A else B) ∪ T,
        G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y))) :
    PaperFour.RouteLiterature.Own G T A B i {X, Y} := by
  obtain ⟨f, hf, hcl⟩ := h
  refine ⟨f, hf, ?_⟩
  intro x hx y hy hxy
  rw [hcl x hx y hy]
  simp [hxy]

private theorem side_marked_ownership
    (G : Graph) (T E E' U : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt 6 G) (hK : KConnected 7 G)
    (hT : T.card = 7) (hsep : G.Separated E E')
    (hpart : ∀ w, w ∈ T ↔ w ∉ E ∧ w ∉ E')
    (hE : E.Nonempty) (hE' : E'.Nonempty)
    (hUT : U ⊆ T) (hU : U.card = 3) (hUind : G.graph.IsIndepSet (↑U : Set (Fin G.n)))
    (hcap : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hno3 : ∀ I ⊆ T \ U, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)))
    (hnoOwn : ¬ ∃ f : Fin G.n → Fin 6,
      (∀ x ∈ E ∪ T, ∀ y ∈ E ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ x ∈ U ∧ y ∈ U))) :
    ∃ P ⊆ T \ U, P.card = 2 ∧
      ∃ f : Fin G.n → Fin 6,
        (∀ x ∈ E ∪ T, ∀ y ∈ E ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ (x ∈ U ∧ y ∈ U) ∨ (x ∈ P ∧ y ∈ P))) := by
  let W : Finset (Fin G.n) := T \ U
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have ⟨u₀, hu₀⟩ := hUne
  have hWcard : W.card = 4 := by
    change (T \ U).card = 4
    rw [Finset.card_sdiff_of_subset hUT, hT, hU]
  have hsep' : G.Separated E' E :=
    ⟨hsep.1.symm, fun x hx y hy e => hsep.2 y hy x hx e.symm⟩
  have hpart' : ∀ w, w ∈ T ↔ w ∉ E' ∧ w ∉ E := fun w => (hpart w).trans and_comm
  let paint := fun f : Fin G.n → Fin 6 =>
    (∀ x ∈ E ∪ T, ∀ y ∈ E ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
    (∀ x ∈ T, ∀ u ∈ U, f x = f u ↔ x ∈ U)
  let rainbow := ∃ f : Fin G.n → Fin 6, paint f ∧ Set.InjOn f (↑W : Set (Fin G.n))
  let ownP := fun P : Finset (Fin G.n) =>
    ∃ f : Fin G.n → Fin 6, paint f ∧ ∀ x ∈ W, ∀ y ∈ W, f x = f y ↔ x = y ∨ (x ∈ P ∧ y ∈ P)
  have hNoRainbow : ¬ rainbow := by
    rintro ⟨f, ⟨hf, hexU⟩, hinj⟩
    apply hnoOwn
    refine ⟨f, hf, ?_⟩
    intro x hx y hy hxy
    constructor
    · intro hfeq
      by_cases hxU : x ∈ U
      · exact ⟨hxU, (hexU y hy x hxU).mp hfeq.symm⟩
      · by_cases hyU : y ∈ U
        · exact ((hxU ((hexU x hx y hyU).mp hfeq))).elim
        · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
          have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨hy, hyU⟩
          exact (hxy (hinj hxW hyW hfeq)).elim
    · rintro ⟨hxU, hyU⟩
      exact ((hexU x hx u₀ hu₀).mpr hxU).trans ((hexU y hy u₀ hu₀).mpr hyU).symm
  have hRainbowOfZero (g : Fin G.n → Fin 6)
      (hg : ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → g a ≠ g b)
      (hgU : ∀ u ∈ U, g u = 0)
      (hgDisj : Disjoint (U.image g) (W.image g))
      (hgInj : Set.InjOn g (↑W : Set (Fin G.n))) : rainbow := by
    refine ⟨g, ⟨hg, ?_⟩, hgInj⟩
    intro x hx u hu
    constructor
    · intro hgu
      by_contra hxU
      have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      have hcU : g u ∈ U.image g := Finset.mem_image.mpr ⟨u, hu, rfl⟩
      have hcW : g x ∈ W.image g := Finset.mem_image.mpr ⟨x, hxW, rfl⟩
      exact Finset.disjoint_left.mp hgDisj hcU (hgu ▸ hcW)
    · intro hxU
      exact (hgU x hxU).trans (hgU u hu).symm
  have hPaint : ∃ f : Fin G.n → Fin 6, paint f :=
    exact_triple_on_side G E' E T U hcrit hK hsep' hpart' hE' hE hT hUT hUne hUind
  have hDouble : ∀ P ⊆ W, P.card = 2 → ∀ f : Fin G.n → Fin 6, paint f →
      (∀ x ∈ P, ∀ y ∈ P, f x = f y) → (∀ x ∈ W \ P, ∀ y ∈ W \ P, f x = f y) → rainbow := by
    intro P hPW hPc f ⟨hf, hexU⟩ hPmono hRmono
    obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp hPc
    have hRcard : (W \ P).card = 2 := by
      rw [Finset.card_sdiff_of_subset hPW, hWcard, hPc]
    obtain ⟨z, t, hzt, hReq⟩ := Finset.card_eq_two.mp hRcard
    have hpP : p ∈ P := by rw [hPeq]; simp
    have hqP : q ∈ P := by rw [hPeq]; simp
    have hzR : z ∈ W \ P := by rw [hReq]; simp
    have htR : t ∈ W \ P := by rw [hReq]; simp
    have hpW : p ∈ W := hPW hpP
    have hqW : q ∈ W := hPW hqP
    have hzW : z ∈ W := (Finset.mem_sdiff.mp hzR).1
    have htW : t ∈ W := (Finset.mem_sdiff.mp htR).1
    have hpz : p ≠ z := fun e => (Finset.mem_sdiff.mp hzR).2 (e ▸ hpP)
    have hpt : p ≠ t := fun e => (Finset.mem_sdiff.mp htR).2 (e ▸ hpP)
    have hqz : q ≠ z := fun e => (Finset.mem_sdiff.mp hzR).2 (e ▸ hqP)
    have hqt : q ≠ t := fun e => (Finset.mem_sdiff.mp htR).2 (e ▸ hqP)
    have hnd : [p, q, z, t].Nodup := by
      simp [List.nodup_cons, hpq, hpz, hpt, hqz, hqt, hzt]
    have hWeq : W = {p, q, z, t} := by
      ext x
      constructor
      · intro hx
        by_cases hxP : x ∈ P
        · rw [hPeq] at hxP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
          rcases hxP with rfl | rfl <;> simp
        · have hxR : x ∈ W \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
          rw [hReq] at hxR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxR ⊢
          rcases hxR with rfl | rfl <;> simp
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hTW : T = U ∪ ({p, q, z, t} : Finset (Fin G.n)) := by
      rw [← hWeq]
      ext x
      simp only [W, Finset.mem_union, Finset.mem_sdiff]
      by_cases hx : x ∈ U
      · simp [hx, hUT hx]
      · simp [hx]
    have hUW : Disjoint U ({p, q, z, t} : Finset (Fin G.n)) := by
      rw [← hWeq]
      exact Finset.disjoint_left.mpr (fun _ hx hw => (Finset.mem_sdiff.mp hw).2 hx)
    have hfup : f u₀ ≠ f p := fun e =>
      (Finset.mem_sdiff.mp hpW).2 ((hexU p (Finset.mem_sdiff.mp hpW).1 u₀ hu₀).mp e.symm)
    have hfuz : f u₀ ≠ f z := fun e =>
      (Finset.mem_sdiff.mp hzW).2 ((hexU z (Finset.mem_sdiff.mp hzW).1 u₀ hu₀).mp e.symm)
    have hfpz : f p ≠ f z := by
      intro e
      let I : Finset (Fin G.n) := {p, q, z}
      have hIW : I ⊆ W := by
        intro x hx
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hIc : I.card = 3 := by
        simp [I, Finset.card_insert_of_notMem, hpq, hpz, hqz]
      apply hno3 I hIW hIc
      intro x hx y hy _ hadj
      change x ∈ I at hx; change y ∈ I at hy
      have hfx : f x = f p := by
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx' | hx' | hx'
        · rw [hx']
        · rw [hx']; exact hPmono q hqP p hpP
        · rw [hx']; exact e.symm
      have hfy : f y = f p := by
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy' | hy' | hy'
        · rw [hy']
        · rw [hy']; exact hPmono q hqP p hpP
        · rw [hy']; exact e.symm
      exact hf x (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hIW hx)).1)
        y (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hIW hy)).1) hadj (hfx.trans hfy.symm)
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := normalize3 (f u₀) (f p) (f z) hfup hfuz hfpz
    let f' : Fin G.n → Fin 6 := fun x => σ (f x)
    have hf' : ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → f' a ≠ f' b :=
      fun a ha b hb hadj he => hf a ha b hb hadj (σ.injective he)
    have hf'U : ∀ u ∈ U, f' u = 0 := fun u hu =>
      (congrArg σ ((hexU u (hUT hu) u₀ hu₀).mpr hu)).trans hσ0
    have hf'p : f' p = 1 := hσ1
    have hf'q : f' q = 1 := (congrArg σ (hPmono q hqP p hpP)).trans hσ1
    have hf'z : f' z = 2 := hσ2
    have hf't : f' t = 2 := (congrArg σ (hRmono t htR z hzR)).trans hσ2
    obtain ⟨g, hg, hgU, hgDisj, hgInj⟩ :=
      PaperFour.IsolatedDoubleRainbowCriticalSix.isolated_double_rainbow_critical_six
        G T E E' U p q z t f' hcrit hK hsep hpart hE hE' hnd hTW hUW hU hcap
        (by rw [← hWeq]; exact hno3) hf' hf'U hf'p hf'q hf'z hf't
    rw [← hWeq] at hgDisj hgInj
    exact hRainbowOfZero g hg hgU hgDisj hgInj
  have hAdjacent : ∀ (P : Finset (Fin G.n)) (z t : Fin G.n),
      P ⊆ W → P.card = 2 → W \ P = {z, t} → ownP P → G.graph.Adj z t → rainbow := by
    intro P z t hPW hPc hzt ⟨f, ⟨hf, hexU⟩, hcl⟩ hadjzt
    by_contra hnr
    have hPind : G.graph.IsIndepSet (↑P : Set (Fin G.n)) := by
      intro x hx y hy hxy hadj
      change x ∈ P at hx; change y ∈ P at hy
      have heq : f x = f y := (hcl x (hPW hx) y (hPW hy)).mpr (Or.inr ⟨hx, hy⟩)
      exact hf x (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hPW hx)).1)
        y (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hPW hy)).1) hadj heq
    have hbcol :=
      (PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
        G T E E' U hcrit hK hsep hpart hE hE' hT hUT hU hUind hcap).2
    obtain ⟨p, q, z', t', hnd, hPeq, hReq, hapz, haqt⟩ :=
      PaperFour.IsolatedTriplePerfectRemainder.isolated_triple_perfect_remainder
        G T U hT hUT hU hbcol hno3 P hPW hPc hPind
    have hz'ne : z' ≠ t' := by
      have hnd' : p ≠ q ∧ p ≠ z' ∧ p ≠ t' ∧ q ≠ z' ∧ q ≠ t' ∧ z' ≠ t' := by
        simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
      exact hnd'.2.2.2.2.2
    have hzt'_eq : ({z', t'} : Finset (Fin G.n)) = {z, t} := hReq.symm.trans hzt
    have hadj' : G.graph.Adj z' t' := by
      have hz'm : z' ∈ ({z, t} : Finset (Fin G.n)) := hzt'_eq ▸ by simp
      have ht'm : t' ∈ ({z, t} : Finset (Fin G.n)) := hzt'_eq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'm ht'm
      rcases hz'm with rfl | rfl <;> rcases ht'm with rfl | rfl
      · exact (hz'ne rfl).elim
      · exact hadjzt
      · exact hadjzt.symm
      · exact (hz'ne rfl).elim
    have hpP : p ∈ P := by rw [hPeq]; simp
    have hqP : q ∈ P := by rw [hPeq]; simp
    have hz'R : z' ∈ W \ P := by rw [hReq]; simp
    have ht'R : t' ∈ W \ P := by rw [hReq]; simp
    have hpW : p ∈ W := hPW hpP
    have hqW : q ∈ W := hPW hqP
    have hz'W : z' ∈ W := (Finset.mem_sdiff.mp hz'R).1
    have ht'W : t' ∈ W := (Finset.mem_sdiff.mp ht'R).1
    have hWeq : W = {p, q, z', t'} := by
      ext x
      constructor
      · intro hx
        by_cases hxP : x ∈ P
        · rw [hPeq] at hxP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxP ⊢
          rcases hxP with rfl | rfl <;> simp
        · have hxR : x ∈ W \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
          rw [hReq] at hxR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxR ⊢
          rcases hxR with rfl | rfl <;> simp
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hTW : T = U ∪ ({p, q, z', t'} : Finset (Fin G.n)) := by
      rw [← hWeq]
      ext x
      simp only [W, Finset.mem_union, Finset.mem_sdiff]
      by_cases hx : x ∈ U
      · simp [hx, hUT hx]
      · simp [hx]
    have hUW : Disjoint U ({p, q, z', t'} : Finset (Fin G.n)) := by
      rw [← hWeq]
      exact Finset.disjoint_left.mpr (fun _ hx hw => (Finset.mem_sdiff.mp hw).2 hx)
    have hfup : f u₀ ≠ f p := fun e =>
      (Finset.mem_sdiff.mp hpW).2 ((hexU p (Finset.mem_sdiff.mp hpW).1 u₀ hu₀).mp e.symm)
    have hfuz : f u₀ ≠ f z' := fun e =>
      (Finset.mem_sdiff.mp hz'W).2 ((hexU z' (Finset.mem_sdiff.mp hz'W).1 u₀ hu₀).mp e.symm)
    have hfut : f u₀ ≠ f t' := fun e =>
      (Finset.mem_sdiff.mp ht'W).2 ((hexU t' (Finset.mem_sdiff.mp ht'W).1 u₀ hu₀).mp e.symm)
    have hfpz : f p ≠ f z' := fun e => by
      rcases (hcl p hpW z' hz'W).mp e with h | ⟨_, h⟩
      · exact (Finset.mem_sdiff.mp hz'R).2 (h ▸ hpP)
      · exact (Finset.mem_sdiff.mp hz'R).2 h
    have hfpt : f p ≠ f t' := fun e => by
      rcases (hcl p hpW t' ht'W).mp e with h | ⟨_, h⟩
      · exact (Finset.mem_sdiff.mp ht'R).2 (h ▸ hpP)
      · exact (Finset.mem_sdiff.mp ht'R).2 h
    have hfzt : f z' ≠ f t' := fun e => by
      rcases (hcl z' hz'W t' ht'W).mp e with h | ⟨h, _⟩
      · exact hz'ne h
      · exact (Finset.mem_sdiff.mp hz'R).2 h
    obtain ⟨σ, hσ0, hσ1, hσ2, hσ3⟩ :=
      normalize4 (f u₀) (f p) (f z') (f t') hfup hfuz hfut hfpz hfpt hfzt
    let f' : Fin G.n → Fin 6 := fun x => σ (f x)
    have hf' : ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → f' a ≠ f' b :=
      fun a ha b hb hadj he => hf a ha b hb hadj (σ.injective he)
    have hf'U : ∀ u ∈ U, f' u = 0 := fun u hu =>
      (congrArg σ ((hexU u (hUT hu) u₀ hu₀).mpr hu)).trans hσ0
    have hf'p : f' p = 1 := hσ1
    have hf'q : f' q = 1 :=
      (congrArg σ ((hcl q hqW p hpW).mpr (Or.inr ⟨hqP, hpP⟩))).trans hσ1
    have hf'z : f' z' = 2 := hσ2
    have hf't : f' t' = 3 := hσ3
    have hnoZero : ¬ ∃ g : Fin G.n → Fin 6,
        (∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → g a ≠ g b) ∧
        (∀ u ∈ U, g u = 0) ∧
        Disjoint (U.image g) (({p, q, z', t'} : Finset (Fin G.n)).image g) ∧
        Set.InjOn g (↑({p, q, z', t'} : Finset (Fin G.n)) : Set (Fin G.n)) := by
      rintro ⟨g, hg, hgU, hgD, hgI⟩
      rw [← hWeq] at hgD hgI
      exact hnr (hRainbowOfZero g hg hgU hgD hgI)
    have hframe :=
      PaperFour.PairRuleMarkedMatchingPathFrame.pair_rule_marked_matching_path_frame
        G T E E' U p q z' t' f' hcrit hK hsep hpart hE hE' hnd hTW hUW hU hcap
        hf' hf'U hf'p hf'q hf'z hf't (Or.inl hapz) (Or.inr haqt) hnoZero
    exact hframe.2.2.1 hadj'
  obtain ⟨⟨P, hPW, hPc, f, ⟨hf, hexU⟩, hcl⟩, _, _⟩ :=
    PaperFour.IntersectingMarkedOwnership.intersecting_marked_ownership
      G E T U hT hUT hU hno3 hPaint hDouble hAdjacent hNoRainbow
  refine ⟨P, hPW, hPc, f, hf, ?_⟩
  intro x hx y hy hxy
  by_cases hxU : x ∈ U
  · constructor
    · intro hfeq
      exact Or.inl ⟨hxU, (hexU y hy x hxU).mp hfeq.symm⟩
    · rintro (⟨_, hyU⟩ | ⟨hxP, _⟩)
      · exact ((hexU x hx u₀ hu₀).mpr hxU).trans ((hexU y hy u₀ hu₀).mpr hyU).symm
      · exact ((Finset.mem_sdiff.mp (hPW hxP)).2 hxU).elim
  · by_cases hyU : y ∈ U
    · constructor
      · intro hfeq
        exact (hxU ((hexU x hx y hyU).mp hfeq)).elim
      · rintro (⟨hx', _⟩ | ⟨_, hyP⟩)
        · exact (hxU hx').elim
        · exact ((Finset.mem_sdiff.mp (hPW hyP)).2 hyU).elim
    · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨hy, hyU⟩
      rw [hcl x hxW y hyW]
      simp [hxy, hxU]

private theorem cover_not_both_own
    (G : Graph) (T A B U : Finset (Fin G.n))
    (hcrit : SevenColour.CriticalAt 6 G) (hsep : G.Separated A B)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) :
    ¬ PaperFour.RouteLiterature.Own G T A B 0 {U} ∨
    ¬ PaperFour.RouteLiterature.Own G T A B 1 {U} := by
  by_contra h
  push Not at h
  obtain ⟨⟨f, hf, hfc⟩, ⟨g, hg, hgc⟩⟩ := h
  have hmemA : ∀ x, x ∉ B → x ∈ A ∪ T := fun x hx => by
    by_cases hA : x ∈ A
    · exact Finset.mem_union_left _ hA
    · exact Finset.mem_union_right _ ((hpart x).mpr ⟨hA, hx⟩)
  have hmemB : ∀ x, x ∉ A → x ∈ B ∪ T := fun x hx => by
    by_cases hB : x ∈ B
    · exact Finset.mem_union_left _ hB
    · exact Finset.mem_union_right _ ((hpart x).mpr ⟨hx, hB⟩)
  have hcol : G.graph.Colorable 6 :=
    PaperFour.Glue.partition_glue G 6 A B f g hsep
      (fun x hx y hy => hf x (hmemA x hx) y (hmemA y hy))
      (fun x hx y hy => hg x (hmemB x hx) y (hmemB y hy))
      (by
        intro x hxA hxB y hyA hyB
        have hxT : x ∈ T := (hpart x).mpr ⟨hxA, hxB⟩
        have hyT : y ∈ T := (hpart y).mpr ⟨hyA, hyB⟩
        by_cases hxy : x = y
        · subst y; simp
        · exact (hfc x hxT y hyT hxy).trans (hgc x hxT y hyT hxy).symm)
  exact hcrit.1 hcol

private theorem full_move
    (G : Graph) (T A B : Finset (Fin G.n))
    (lit : PaperFour.RouteLiterature.Literature G)
    (hcrit : SevenColour.CriticalAt 6 G) (hK : KConnected 7 G) (hT : T.card = 7)
    (hsep : G.Separated A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hcap : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hinter : ∀ U V : Finset (Fin G.n), U ⊆ T → V ⊆ T → U.card = 3 → V.card = 3 →
      G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑V : Set (Fin G.n)) → ¬ Disjoint U V)
    (htransfer : PaperFour.RouteLiterature.PairTransfer G T A B) :
    ∀ (i : Fin 2) (X P : Finset (Fin G.n)),
      X ⊆ T → X.card = 3 → G.graph.IsIndepSet (↑X : Set (Fin G.n)) →
      ¬ PaperFour.RouteLiterature.Own G T A B i {X} →
      P ⊆ T \ X → P.card = 2 → PaperFour.RouteLiterature.Own G T A B i {X, P} →
      ∃ u t z h : Fin G.n,
        u ∈ X ∧ h ∈ X ∧ t ≠ z ∧ T \ (X ∪ P) = {t, z} ∧ ¬ G.graph.Adj t z ∧
        (∀ w ∈ X, ¬ G.graph.Adj z w ↔ w = h) ∧
        let Y := insert t (X.erase u)
        G.graph.IsIndepSet (↑Y : Set (Fin G.n)) ∧
        ¬ PaperFour.RouteLiterature.Own G T A B i {Y} ∧
        ¬ PaperFour.RouteLiterature.Own G T A B i {Y, P} ∧
        (h = u → PaperFour.RouteLiterature.Own G T A B i {X, {t, z}} ∨
                 PaperFour.RouteLiterature.Own G T A B i {Y, {u, z}}) := by
  intro i X P hXT hXc hXi hnotOwn hPX hPc hOwnP
  obtain ⟨u, t, z, h, hu, hh, htz, hrest, hntz, hmiss, hYi, hnotY, hnotYP⟩ :=
    htransfer i X P hXT hXc hXi hnotOwn hPX hPc hOwnP
  refine ⟨u, t, z, h, hu, hh, htz, hrest, hntz, hmiss, hYi, hnotY, hnotYP, ?_⟩
  intro hhu
  subst h
  have hnzu : ¬ G.graph.Adj z u := (hmiss u hu).mpr rfl
  have hnuz : ¬ G.graph.Adj u z := fun e => hnzu e.symm
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let E := if i = 0 then A else B
  let E' := if i = 0 then B else A
  have hsepEE' : G.Separated E E' := by
    fin_cases i
    · exact hsep
    · exact ⟨hsep.1.symm, fun x hx y hy e => hsep.2 y hy x hx e.symm⟩
  have hsepE'E : G.Separated E' E :=
    ⟨hsepEE'.1.symm, fun x hx y hy e => hsepEE'.2 y hy x hx e.symm⟩
  have hpartEE' : ∀ w, w ∈ T ↔ w ∉ E ∧ w ∉ E' := by
    fin_cases i
    · exact hpart
    · exact fun w => (hpart w).trans and_comm
  have hpartE'E : ∀ w, w ∈ T ↔ w ∉ E' ∧ w ∉ E :=
    fun w => (hpartEE' w).trans and_comm
  have hEcard : 2 ≤ E.card := by fin_cases i <;> assumption
  have hE'card : 2 ≤ E'.card := by fin_cases i <;> assumption
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  have hE'ne : E'.Nonempty := Finset.card_pos.mp (by omega)
  have hXerase : (X.erase u).card = 2 := by
    rw [Finset.card_erase_of_mem hu, hXc]
  obtain ⟨v, c, hvc, hXvc⟩ := Finset.card_eq_two.mp hXerase
  obtain ⟨p, q, hpq, hPpq⟩ := Finset.card_eq_two.mp hPc
  have hXeq : X = {u, v, c} := by
    rw [← Finset.insert_erase hu, hXvc]
  have hYeq : insert t (X.erase u) = {t, v, c} := by
    rw [hXvc]
  have hvE : v ∈ X.erase u := by rw [hXvc]; simp
  have hcE : c ∈ X.erase u := by rw [hXvc]; simp
  have hvX : v ∈ X := (Finset.mem_erase.mp hvE).2
  have hcX : c ∈ X := (Finset.mem_erase.mp hcE).2
  have huv : u ≠ v := (Finset.mem_erase.mp hvE).1.symm
  have huc : u ≠ c := (Finset.mem_erase.mp hcE).1.symm
  have hpP : p ∈ P := hPpq.symm ▸ by simp
  have hqP : q ∈ P := hPpq.symm ▸ by simp
  have htRest : t ∈ T \ (X ∪ P) := hrest.symm ▸ by simp
  have hzRest : z ∈ T \ (X ∪ P) := hrest.symm ▸ by simp
  have hpnotX : p ∉ X := (Finset.mem_sdiff.mp (hPX hpP)).2
  have hqnotX : q ∉ X := (Finset.mem_sdiff.mp (hPX hqP)).2
  have htnotX : t ∉ X := fun hx => (Finset.mem_sdiff.mp htRest).2 (Finset.mem_union_left _ hx)
  have hznotX : z ∉ X := fun hx => (Finset.mem_sdiff.mp hzRest).2 (Finset.mem_union_left _ hx)
  have htnotP : t ∉ P := fun hx => (Finset.mem_sdiff.mp htRest).2 (Finset.mem_union_right _ hx)
  have hznotP : z ∉ P := fun hx => (Finset.mem_sdiff.mp hzRest).2 (Finset.mem_union_right _ hx)
  have hnd : [p, q, z, t, u, v, c].Nodup := by
    have hpz : p ≠ z := fun e => hznotP (e ▸ hpP)
    have hpt : p ≠ t := fun e => htnotP (e ▸ hpP)
    have hpu : p ≠ u := fun e => hpnotX (e.symm ▸ hu)
    have hpv : p ≠ v := fun e => hpnotX (e.symm ▸ hvX)
    have hpc : p ≠ c := fun e => hpnotX (e.symm ▸ hcX)
    have hqz : q ≠ z := fun e => hznotP (e ▸ hqP)
    have hqt : q ≠ t := fun e => htnotP (e ▸ hqP)
    have hqu : q ≠ u := fun e => hqnotX (e.symm ▸ hu)
    have hqv : q ≠ v := fun e => hqnotX (e.symm ▸ hvX)
    have hqc : q ≠ c := fun e => hqnotX (e.symm ▸ hcX)
    have hzu : z ≠ u := fun e => hznotX (e.symm ▸ hu)
    have hzv : z ≠ v := fun e => hznotX (e.symm ▸ hvX)
    have hzc : z ≠ c := fun e => hznotX (e.symm ▸ hcX)
    have htu : t ≠ u := fun e => htnotX (e.symm ▸ hu)
    have htv : t ≠ v := fun e => htnotX (e.symm ▸ hvX)
    have htc : t ≠ c := fun e => htnotX (e.symm ▸ hcX)
    simp [List.nodup_cons, hpq, hpz, hpt, hpu, hpv, hpc, hqz, hqt, hqu, hqv, hqc,
      htz.symm, hzu, hzv, hzc, htu, htv, htc, huv, huc, hvc]
  have hTeq : T = {p, q, z, t, u, v, c} := by
    ext w
    constructor
    · intro hw
      by_cases hwX : w ∈ X
      · rw [hXeq] at hwX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwX ⊢
        rcases hwX with rfl | rfl | rfl <;> simp
      · by_cases hwP : w ∈ P
        · rw [hPpq] at hwP
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwP ⊢
          rcases hwP with rfl | rfl <;> simp
        · have hwR : w ∈ T \ (X ∪ P) := Finset.mem_sdiff.mpr ⟨hw, by simp [hwX, hwP]⟩
          rw [hrest] at hwR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
          rcases hwR with rfl | rfl <;> simp
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp (hPX hpP)).1
      · exact (Finset.mem_sdiff.mp (hPX hqP)).1
      · exact (Finset.mem_sdiff.mp hzRest).1
      · exact (Finset.mem_sdiff.mp htRest).1
      · exact hXT hu
      · exact hXT hvX
      · exact hXT hcX
  obtain ⟨pcol, hpcol⟩ :=
    (PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
      G T A B X hcrit hK hsep hpart hAne hBne hT hXT hXc hXi hcap).2
  obtain ⟨H, L, M, hHE', hLE', _, _, hHL, hcH, hcL, htouchHL, hM, hMM, hboth, heither⟩ :=
    PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
      G T E' E X pcol hcrit hK hT hsepE'E hE'card hEne hpartE'E hXT hXc hpcol
      lit.web lit.euler lit.four lit.rst
  have hres :=
    PaperFour.IntersectingAdjacentMoveFromTransportedHubs.intersecting_adjacent_move_from_transported_hubs
      G T E E' H L M p q z t u v c hcrit hK hEne hE'ne hsepEE' hpartEE' hnd hTeq
      (hXeq ▸ hXi) (hYeq ▸ hYi) hntz hnuz hcap hinter hHE' hLE' hHL
      (fun a b ha hb => hcH a ha b hb) (fun a b ha hb => hcL a ha b hb)
      (by obtain ⟨a, ha, b, hb, e⟩ := htouchHL; exact ⟨a, b, ha, hb, e⟩)
      (by
        intro w hw
        obtain ⟨h1, h2, _, h3, h4, h5⟩ := hM w hw
        refine ⟨h1, h2, fun a b ha hb => h3 a ha b hb, h4, h5, ?_⟩
        by_cases hwX : w ∈ X
        · obtain ⟨⟨a, ha, b, hb, e⟩, _⟩ := hboth w hwX
          exact Or.inl ⟨a, b, ha, hb, e⟩
        · rcases heither w (Finset.mem_sdiff.mpr ⟨hw, hwX⟩) with ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩
          · exact Or.inl ⟨a, b, ha, hb, e⟩
          · exact Or.inr ⟨a, b, ha, hb, e⟩)
      (fun a b ha hb hab => hMM a ha b hb hab)
      (by
        intro w hw
        obtain ⟨⟨a, ha, b, hb, e⟩, ⟨a', ha', b', hb', e'⟩⟩ := hboth w (hXeq.symm ▸ hw)
        exact ⟨⟨a, b, ha, hb, e⟩, ⟨a', b', ha', hb', e'⟩⟩)
  rcases hres with h1 | h2
  · left
    rw [hXeq]
    exact own_of_two_eq (by
      obtain ⟨f, hf, hcl⟩ := h1
      exact ⟨f, fun x hx y hy => hf x y hx hy, fun x hx y hy => hcl x y hx hy⟩)
  · right
    rw [hYeq]
    exact own_of_two_eq (by
      obtain ⟨f, hf, hcl⟩ := h2
      exact ⟨f, fun x hx y hy => hf x y hx hy, fun x hx y hy => hcl x y hx hy⟩)

theorem stable_no_intersecting
    (G : Graph) (T A B : Finset (Fin G.n))
    (lit : PaperFour.RouteLiterature.Literature G)
    (hcrit : SevenColour.CriticalAt 6 G) (hK : KConnected 7 G) (hT : T.card = 7)
    (hsep : G.Separated A B) (hA : 2 ≤ A.card) (hB : 2 ≤ B.card)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hinter : ∀ U V : Finset (Fin G.n), U ⊆ T → V ⊆ T → U.card = 3 → V.card = 3 →
      G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑V : Set (Fin G.n)) → ¬ Disjoint U V)
    (hsquare : PaperFour.RouteLiterature.NoComplementSquare G T)
    (htransfer : PaperFour.RouteLiterature.PairTransfer G T A B)
    (hex : ∃ I ⊆ T, I.card = 3 ∧ G.graph.IsIndepSet (↑I : Set (Fin G.n))) : False := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hcut : PaperFour.Cut G T := cut_of_sep G T A B hsep hpart hAne hBne
  have hcap : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I hIT hI
    have h := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound
      G T I hcrit hcut (by omega) hIT hI
    omega
  have hno3_rest : ∀ U ⊆ T, U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) →
      ∀ I ⊆ T \ U, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
    intro U hUT hUc hUi I hIU hIc hIi
    exact hinter U I hUT (hIU.trans Finset.sdiff_subset) hUc hIc hUi hIi
      (Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp (hIU hy)).2 hx))
  have hmarked : ∀ (i : Fin 2) (U : Finset (Fin G.n)),
      U ⊆ T → U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) →
      ¬ PaperFour.RouteLiterature.Own G T A B i {U} →
      ∃ P ⊆ T \ U, P.card = 2 ∧ PaperFour.RouteLiterature.Own G T A B i {U, P} := by
    intro i U hUT hUc hUi hnoOwn
    let E := if i = 0 then A else B
    let E' := if i = 0 then B else A
    have hsepEE' : G.Separated E E' := by
      fin_cases i
      · exact hsep
      · exact ⟨hsep.1.symm, fun x hx y hy e => hsep.2 y hy x hx e.symm⟩
    have hpartEE' : ∀ w, w ∈ T ↔ w ∉ E ∧ w ∉ E' := by
      fin_cases i
      · exact hpart
      · exact fun w => (hpart w).trans and_comm
    have hEne : E.Nonempty := by fin_cases i <;> assumption
    have hE'ne : E'.Nonempty := by fin_cases i <;> assumption
    have hnoOwn' : ¬ ∃ f : Fin G.n → Fin 6,
        (∀ x ∈ E ∪ T, ∀ y ∈ E ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ x ∈ U ∧ y ∈ U)) := by
      rintro ⟨f, hf, hcl⟩
      apply hnoOwn
      refine ⟨f, hf, ?_⟩
      intro x hx y hy hxy
      simp [hcl x hx y hy hxy]
    obtain ⟨P, hPU, hPc, f, hf, hcl⟩ :=
      side_marked_ownership G T E E' U hcrit hK hT hsepEE' hpartEE' hEne hE'ne
        hUT hUc hUi hcap (hno3_rest U hUT hUc hUi) hnoOwn'
    refine ⟨P, hPU, hPc, f, hf, ?_⟩
    intro x hx y hy hxy
    simpa using hcl x hx y hy hxy
  have hmove_full := full_move G T A B lit hcrit hK hT hsep hA hB hpart hcap hinter htransfer
  let S : Finset (Finset (Fin G.n)) :=
    (T.powersetCard 3).filter (fun U : Finset (Fin G.n) => G.graph.IsIndepSet (↑U : Set (Fin G.n)))
  have hSmem : ∀ U, U ∈ S ↔ U ⊆ T ∧ U.card = 3 ∧ G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro U
    simp [S, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]
  have hSne : S.Nonempty := by
    obtain ⟨I, hIT, hIc, hIi⟩ := hex
    exact ⟨I, (hSmem I).mpr ⟨hIT, hIc, hIi⟩⟩
  -- Step 5: 3 ≤ S.card
  let mark₀ (i : Fin 2) (U : Finset (Fin G.n)) : Prop :=
    ¬ PaperFour.RouteLiterature.Own G T A B i {U}
  let uses₀ (i : Fin 2) (U P : Finset (Fin G.n)) : Prop :=
    mark₀ i U ∧ P ⊆ T \ U ∧ P.card = 2 ∧ PaperFour.RouteLiterature.Own G T A B i {U, P}
  have hS3 : 3 ≤ S.card := by
    refine PaperFour.IntersectingFewMoves.intersecting_few_moves G T mark₀ uses₀ hSne ?_ ?_ ?_
    · intro U _
      exact cover_not_both_own G T A B U hcrit hsep hpart
    · intro i U hU hm
      obtain ⟨hUT, hUc, hUi⟩ := (hSmem U).mp hU
      obtain ⟨P, hPU, hPc, hOwnP⟩ := hmarked i U hUT hUc hUi hm
      exact ⟨P, hm, hPU, hPc, hOwnP⟩
    · intro i U hU P ⟨hm, hPU, hPc, hOwnP⟩
      obtain ⟨hUT, hUc, hUi⟩ := (hSmem U).mp hU
      obtain ⟨u, t, z, h, hu, hh, htz, hrest, hntz, hmiss, hVi, hnotV, _, hadj⟩ :=
        hmove_full i U P hUT hUc hUi hm hPU hPc hOwnP
      have htRest : t ∈ T \ (U ∪ P) := hrest.symm ▸ by simp
      have hzRest : z ∈ T \ (U ∪ P) := hrest.symm ▸ by simp
      have htT : t ∈ T := (Finset.mem_sdiff.mp htRest).1
      have hzT : z ∈ T := (Finset.mem_sdiff.mp hzRest).1
      have htU : t ∉ U := fun hx => (Finset.mem_sdiff.mp htRest).2 (Finset.mem_union_left _ hx)
      have hzU : z ∉ U := fun hx => (Finset.mem_sdiff.mp hzRest).2 (Finset.mem_union_left _ hx)
      let V := insert t (U.erase u)
      have hVT : V ⊆ T := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact htT
        · exact hUT (Finset.mem_erase.mp hx).2
      have hVc : V.card = 3 := by
        have htErase : t ∉ U.erase u := fun hx => htU (Finset.mem_erase.mp hx).2
        rw [Finset.card_insert_of_notMem htErase, Finset.card_erase_of_mem hu, hUc]
      have hVS : V ∈ S := (hSmem V).mpr ⟨hVT, hVc, hVi⟩
      refine ⟨u, t, z, h, hu, hh, hPU, hPc, htz, hrest, hntz, (hmiss h hh).mpr rfl, hVS, hnotV, ?_⟩
      intro hhu
      rcases hadj hhu with h1 | h2
      · left
        refine ⟨hm, ?_, Finset.card_pair htz, h1⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨htT, htU⟩
        · exact Finset.mem_sdiff.mpr ⟨hzT, hzU⟩
      · right
        have huz : u ≠ z := fun e => hzU (e ▸ hu)
        refine ⟨hnotV, ?_, Finset.card_pair huz, h2⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · refine Finset.mem_sdiff.mpr ⟨hUT hu, ?_⟩
          intro huV
          rcases Finset.mem_insert.mp huV with e | e
          · exact htU (e ▸ hu)
          · exact (Finset.mem_erase.mp e).1 rfl
        · refine Finset.mem_sdiff.mpr ⟨hzT, ?_⟩
          intro hzV
          rcases Finset.mem_insert.mp hzV with e | e
          · exact htz e.symm
          · exact hzU (Finset.mem_erase.mp e).2
  -- Step 6: Common label r and disjoint triangles L, R
  have htri_free : ∀ U ∈ S,
      ∀ a ∈ T \ U, ∀ b ∈ T \ U, ∀ c ∈ T \ U,
        ¬ (G.graph.Adj a b ∧ G.graph.Adj b c ∧ G.graph.Adj c a) := by
    intro U hU
    obtain ⟨hUT, hUc, hUi⟩ := (hSmem U).mp hU
    exact (PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
      G T A B U hcrit hK hsep hpart hAne hBne hT hUT hUc hUi hcap).1
  have hsplit_full : ∀ U ∈ S, ∃ P W : Finset (Fin G.n),
      P.card = 2 ∧ W.card = 2 ∧ Disjoint P W ∧ P ∪ W = T \ U ∧
      G.graph.IsIndepSet (↑P : Set (Fin G.n)) ∧ G.graph.IsIndepSet (↑W : Set (Fin G.n)) := by
    intro U hU
    obtain ⟨hUT, hUc, hUi⟩ := (hSmem U).mp hU
    have hWcard : (T \ U).card = 4 := by
      rw [Finset.card_sdiff_of_subset hUT, hT, hUc]
    have halpha : ∀ I ⊆ T \ U, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2 := by
      intro I hIU hIi
      by_contra h
      obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq (show 3 ≤ I.card by omega)
      exact hno3_rest U hUT hUc hUi J (hJI.trans hIU) hJc
        (fun x hx y hy hxy => hIi (hJI hx) (hJI hy) hxy)
    obtain ⟨P, W, hun, hdis, hPc, hWc, hPi, hWi, _, _⟩ :=
      PaperFour.IsolatedSplit.isolated_split G (T \ U) hWcard
        (fun a ha b hb c hc eab ebc eca => htri_free U hU a ha b hb c hc ⟨eab, ebc, eca⟩)
        halpha
    exact ⟨P, W, hPc, hWc, hdis, hun, hPi, hWi⟩
  obtain ⟨r, hr, hroot, L, R, hLc, hRc, hLcl, hRcl, hLRdisj, hLRun⟩ :=
    PaperFour.CommonLabelEliminatesTwoTripleException.common_label_eliminates_two_triple_exception
      G T hT hS3
      (fun U hU V hV => by
        obtain ⟨hUT, hUc, hUi⟩ := (hSmem U).mp hU
        obtain ⟨hVT, hVc, hVi⟩ := (hSmem V).mp hV
        exact hinter U V hUT hVT hUc hVc hUi hVi)
      (fun X hXT hXc hXi => by have := hcap X hXT hXi; omega)
      hsquare
      (by
        intro U hU ⟨X, hXU, hXc, hXcl⟩
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
        have hXa : (X.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hXc]
        obtain ⟨b, c, hbc, hXbc⟩ := Finset.card_eq_two.mp hXa
        have hbE : b ∈ X.erase a := by rw [hXbc]; simp
        have hcE : c ∈ X.erase a := by rw [hXbc]; simp
        have hbX : b ∈ X := (Finset.mem_erase.mp hbE).2
        have hcX : c ∈ X := (Finset.mem_erase.mp hcE).2
        have hab : a ≠ b := (Finset.mem_erase.mp hbE).1.symm
        have hca : c ≠ a := (Finset.mem_erase.mp hcE).1
        exact htri_free U hU a (hXU ha) b (hXU hbX) c (hXU hcX)
          ⟨hXcl a ha b hbX hab, hXcl b hbX c hcX hbc, hXcl c hcX a ha hca⟩)
      (by
        intro U hU
        obtain ⟨P, W, hPc, hWc, _, hun, hPi, hWi⟩ := hsplit_full U hU
        exact ⟨P, W, hPc, hWc, hPi, hWi, hun⟩)
  -- Step 7: Shape realization on Fin 6
  have hshare : ∀ U ∈ S, ∃ V ∈ S, V ≠ U ∧ (U ∩ V).card = 2 := by
    intro U hU
    obtain ⟨hUT, hUc, hUi⟩ := (hSmem U).mp hU
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, ¬ PaperFour.RouteLiterature.Own G T A B i {U} := by
      rcases cover_not_both_own G T A B U hcrit hsep hpart with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    obtain ⟨P, hPU, hPc, hOwnP⟩ := hmarked i U hUT hUc hUi hi
    obtain ⟨u, t, z, h, hu, _, _, hrest, _, _, hVi, _, _⟩ :=
      htransfer i U P hUT hUc hUi hi hPU hPc hOwnP
    have htRest : t ∈ T \ (U ∪ P) := hrest.symm ▸ by simp
    have htT : t ∈ T := (Finset.mem_sdiff.mp htRest).1
    have htU : t ∉ U := fun hx => (Finset.mem_sdiff.mp htRest).2 (Finset.mem_union_left _ hx)
    let V := insert t (U.erase u)
    have hVT : V ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact htT
      · exact hUT (Finset.mem_erase.mp hx).2
    have hVc : V.card = 3 := by
      have htE : t ∉ U.erase u := fun hx => htU (Finset.mem_erase.mp hx).2
      rw [Finset.card_insert_of_notMem htE, Finset.card_erase_of_mem hu, hUc]
    have hVS : V ∈ S := (hSmem V).mpr ⟨hVT, hVc, hVi⟩
    have hVU : V ≠ U := fun e => htU (e ▸ Finset.mem_insert_self t _)
    have hUVeq : U ∩ V = U.erase u := by
      ext x
      simp only [V, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxU, rfl | ⟨hxu, _⟩⟩
        · exact (htU hxU).elim
        · exact ⟨hxu, hxU⟩
      · rintro ⟨hxu, hxU⟩
        exact ⟨hxU, Or.inr ⟨hxu, hxU⟩⟩
    exact ⟨V, hVS, hVU, by rw [hUVeq, Finset.card_erase_of_mem hu, hUc]⟩
  have hnoSquare_erase : ∀ a b c d : Fin G.n,
      [a, b, c, d].Nodup → ({a, b, c, d} : Finset (Fin G.n)) ⊆ T.erase r →
      (∀ x ∈ ({a, b, c, d} : Finset (Fin G.n)), ¬ G.graph.Adj r x) →
      ¬ (¬ G.graph.Adj a b ∧ ¬ G.graph.Adj b c ∧ ¬ G.graph.Adj c d ∧ ¬ G.graph.Adj d a) := by
    intro a b c d hnd hsub hnr
    have hrNot : r ∉ [a, b, c, d] := by
      intro hmem
      have hfin : r ∈ ({a, b, c, d} : Finset (Fin G.n)) := by
        simpa using hmem
      exact (Finset.mem_erase.mp (hsub hfin)).1 rfl
    have hsubT : ({r, a, b, c, d} : Finset (Fin G.n)) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hr
      · exact (Finset.mem_erase.mp (hsub hx)).2
    exact hsquare r a b c d (List.nodup_cons.mpr ⟨hrNot, hnd⟩) hsubT hnr
  obtain ⟨e, F, L', R', he, heimg, _, _, hL'c, hR'c, hL'R'disj, hL'R'un, hF, hLRbip, hshape⟩ :=
    PaperFour.IntersectingMatchingShapeRealization.intersecting_matching_shape_realization
      G T L R r hT hr hLc hRc hLRdisj hLRun
      (by
        intro Z hZ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
        rcases hZ with rfl | rfl
        · exact hLcl
        · exact hRcl)
      hS3 hroot hshare hsplit_full hnoSquare_erase
  -- Step 8: Final contradiction via IntersectingMarkedShapesClose
  let S' : Finset (Fin 6) := (univ : Finset (Fin 6)).filter (fun a => ¬ G.graph.Adj r (e a))
  let D := fun (a b : Fin 6) => a ∈ S' ∧ b ∈ S' ∧ F.Adj a b
  let edge := fun (P : Finset (Fin 6)) => ∃ p q : Fin 6, P = {p, q} ∧ F.Adj p q
  let K := fun (x y : Option (Fin 6)) => match x, y with
    | none, none => False
    | none, some a => a ∈ S'
    | some a, none => a ∈ S'
    | some a, some b => F.Adj a b
  let trip (X : Finset (Fin 6)) : Finset (Fin G.n) := insert r (X.image e)
  let mark' (i : Fin 2) (X : Finset (Fin 6)) : Prop :=
    (∃ x y : Fin 6, X = {x, y} ∧ D x y) ∧ ¬ PaperFour.RouteLiterature.Own G T A B i {trip X}
  let uses' (i : Fin 2) (X P : Finset (Fin 6)) : Prop :=
    P.card = 2 ∧ Disjoint P X ∧ PaperFour.RouteLiterature.Own G T A B i {trip X, P.image e}
  have heT (a : Fin 6) : e a ∈ T ∧ e a ≠ r := by
    have ha : e a ∈ T.erase r := heimg ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    exact ⟨(Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1⟩
  have hpre {v : Fin G.n} (hv : v ∈ T) (hvr : v ≠ r) : ∃ a : Fin 6, e a = v := by
    have hv' : v ∈ univ.image e := heimg.symm ▸ Finset.mem_erase.mpr ⟨hvr, hv⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv'
    exact ⟨a, ha⟩
  have hD_of_pair {a b x y : Fin 6} (heq : ({a, b} : Finset (Fin 6)) = {x, y}) (hD : D x y) :
      D a b := by
    have hxy : x ≠ y := ((hF x y).mp hD.2.2).1
    have hcard : ({a, b} : Finset (Fin 6)).card = 2 := by rw [heq, Finset.card_pair hxy]
    have hab : a ≠ b := by
      intro h; subst h; simp at hcard
    have ha : a ∈ ({x, y} : Finset (Fin 6)) := heq ▸ by simp
    have hb : b ∈ ({x, y} : Finset (Fin 6)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hD
    · exact ⟨hD.2.1, hD.1, hD.2.2.symm⟩
    · exact (hab rfl).elim
  have htrip_S {a b : Fin 6} (hD : D a b) : trip {a, b} ∈ S := by
    obtain ⟨haS, hbS, habF⟩ := hD
    obtain ⟨hab, hnab⟩ := (hF a b).mp habF
    have hnrA : ¬ G.graph.Adj r (e a) := by simpa [S'] using haS
    have hnrB : ¬ G.graph.Adj r (e b) := by simpa [S'] using hbS
    have htp : trip {a, b} = {r, e a, e b} := by
      simp [trip, Finset.image_insert, Finset.image_singleton]
    rw [hSmem, htp]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hr
      · exact (heT a).1
      · exact (heT b).1
    · have hra : r ≠ e a := (heT a).2.symm
      have hrb : r ≠ e b := (heT b).2.symm
      have heab : e a ≠ e b := fun h => hab (he h)
      simp [Finset.card_insert_of_notMem, hra, hrb, heab]
    · intro x hx y hy hxy
      change x ∈ ({r, e a, e b} : Finset (Fin G.n)) at hx
      change y ∈ ({r, e a, e b} : Finset (Fin G.n)) at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact (hxy rfl).elim
        | exact hnrA
        | exact hnrB
        | exact hnab
        | exact fun h => hnrA h.symm
        | exact fun h => hnrB h.symm
        | exact fun h => hnab h.symm
  refine PaperFour.IntersectingMarkedShapesClose.intersecting_marked_shapes_close
    F L' R' S' mark' uses' hL'c hR'c hL'R'disj hL'R'un hLRbip hshape ?_ ?_ ?_ ?_ ?_
  · -- (3) H_cover
    intro a b hD
    rcases cover_not_both_own G T A B (trip {a, b}) hcrit hsep hpart with h0 | h1
    · exact Or.inl ⟨⟨a, b, rfl, hD⟩, h0⟩
    · exact Or.inr ⟨⟨a, b, rfl, hD⟩, h1⟩
  · -- (4) H_marked
    intro i a b ⟨⟨x, y, hxy, hDxy⟩, hnotOwn⟩
    have hD : D a b := hD_of_pair hxy hDxy
    refine ⟨hD, ?_⟩
    obtain ⟨hUT, hUc, hUi⟩ := (hSmem (trip {a, b})).mp (htrip_S hD)
    obtain ⟨P', hP'sub, hP'c, hOwnP'⟩ := hmarked i (trip {a, b}) hUT hUc hUi hnotOwn
    let P : Finset (Fin 6) := univ.filter (fun z => e z ∈ P')
    have hPimg : P.image e = P' := by
      ext v
      constructor
      · intro hv
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hz).2
      · intro hv
        have hvT : v ∈ T := (Finset.mem_sdiff.mp (hP'sub hv)).1
        have hvr : v ≠ r := fun h => (Finset.mem_sdiff.mp (hP'sub hv)).2 (h ▸ Finset.mem_insert_self r _)
        obtain ⟨z, hz⟩ := hpre hvT hvr
        exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.symm ▸ hv⟩, hz⟩
    have hPc : P.card = 2 := by
      rw [← Finset.card_image_of_injective P he, hPimg, hP'c]
    have hPdisj : Disjoint P {a, b} := by
      apply Finset.disjoint_left.mpr
      intro z hzP hzab
      have hezP' : e z ∈ P' := (Finset.mem_filter.mp hzP).2
      have hezTrip : e z ∈ trip {a, b} :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z, hzab, rfl⟩)
      exact (Finset.mem_sdiff.mp (hP'sub hezP')).2 hezTrip
    exact ⟨P, hPc, hPdisj, hPimg.symm ▸ hOwnP'⟩
  · -- (5) H_used
    intro i a b P ⟨⟨x, y, hxy, hDxy⟩, hnotOwn⟩ ⟨hPc, hPdisj, hOwnP⟩
    have hD : D a b := hD_of_pair hxy hDxy
    have hcommon : ∀ X ⊆ T, X.card = 3 → G.graph.IsIndepSet (↑X : Set (Fin G.n)) → r ∈ X :=
      fun X hXT hXc hXi => hroot X ((hSmem X).mpr ⟨hXT, hXc, hXi⟩)
    obtain ⟨hPedge, u, k, t, z, huk, hneuk, hrest6, hFtz, hzdom, hDkt, hnotkt, hnotktP, hadj6⟩ :=
      PaperFour.IntersectingCommonLabelMoveEncoding.intersecting_common_label_move_encoding
        G T A B r e F hr he heimg hF hcommon hmove_full i a b P hD hnotOwn hPc hPdisj hOwnP
    refine ⟨hPedge, hPdisj, u, k, t, z, huk, hneuk, hrest6, hFtz, hzdom,
      ⟨⟨k, t, rfl, hDkt⟩, hnotkt⟩, fun h => hnotktP h.2.2, ?_⟩
    intro hFzu
    have htz : t ≠ z := ((hF t z).mp hFtz).1
    have htRest6 : t ∈ univ \ ({a, b} ∪ P) := by rw [hrest6]; simp
    have hzRest6 : z ∈ univ \ ({a, b} ∪ P) := by rw [hrest6]; simp
    have htOut : t ∉ ({a, b} : Finset (Fin 6)) := fun h =>
      (Finset.mem_sdiff.mp htRest6).2 (Finset.mem_union_left _ h)
    have hzOut : z ∉ ({a, b} : Finset (Fin 6)) := fun h =>
      (Finset.mem_sdiff.mp hzRest6).2 (Finset.mem_union_left _ h)
    have huab : u ∈ ({a, b} : Finset (Fin 6)) := huk ▸ by simp
    have hkab : k ∈ ({a, b} : Finset (Fin 6)) := huk ▸ by simp
    rcases hadj6 hFzu with h1 | h2
    · left
      refine ⟨Finset.card_pair htz, ?_, h1⟩
      apply Finset.disjoint_left.mpr
      intro w hw1 hw2
      rw [huk] at hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
      rcases hw1 with rfl | rfl
      · exact htOut hw2
      · exact hzOut hw2
    · right
      have huz : u ≠ z := fun h => hzOut (h ▸ huab)
      have hut : u ≠ t := fun h => htOut (h ▸ huab)
      have hzk : z ≠ k := fun h => hzOut (h ▸ hkab)
      refine ⟨Finset.card_pair huz, ?_, h2⟩
      apply Finset.disjoint_left.mpr
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
      · exact hneuk rfl
      · exact hut rfl
      · exact hzk rfl
      · exact htz.symm rfl
  · -- (6) H_disjoint
    intro i a b c d hnd ⟨⟨x₁, y₁, hxy₁, hD₁⟩, _⟩ ⟨⟨x₂, y₂, hxy₂, hD₂⟩, _⟩ ⟨f, hf⟩
    have hDab : D a b := hD_of_pair hxy₁ hD₁
    have hDcd : D c d := hD_of_pair hxy₂ hD₂
    have hne4 : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne4
    let E := if i = 0 then A else B
    let E' := if i = 0 then B else A
    have hsepEE' : G.Separated E E' := by
      fin_cases i
      · exact hsep
      · exact ⟨hsep.1.symm, fun x hx y hy e => hsep.2 y hy x hx e.symm⟩
    have hsepE'E : G.Separated E' E :=
      ⟨hsepEE'.1.symm, fun x hx y hy e => hsepEE'.2 y hy x hx e.symm⟩
    have hpartEE' : ∀ w, w ∈ T ↔ w ∉ E ∧ w ∉ E' := by
      fin_cases i
      · exact hpart
      · exact fun w => (hpart w).trans and_comm
    have hpartE'E : ∀ w, w ∈ T ↔ w ∉ E' ∧ w ∉ E :=
      fun w => (hpartEE' w).trans and_comm
    have hEcard : 2 ≤ E.card := by fin_cases i <;> assumption
    have hE'card : 2 ≤ E'.card := by fin_cases i <;> assumption
    have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
    have hE'ne : E'.Nonempty := Finset.card_pos.mp (by omega)
    let Q : Finset (Fin G.n) := {e a, e b, e c}
    have hQT : Q ⊆ T := by
      intro w hw
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact (heT _).1
    have hQc : Q.card = 3 := by
      have heab : e a ≠ e b := fun h => hab (he h)
      have heac : e a ≠ e c := fun h => hac (he h)
      have hebc : e b ≠ e c := fun h => hbc (he h)
      simp [Q, Finset.card_insert_of_notMem, heab, heac, hebc]
    let inv (v : Fin G.n) : Option (Fin 6) :=
      if h : ∃ x : Fin 6, e x = v then some (Classical.choose h) else none
    have hinv_r : inv r = none := by
      have hn : ¬ ∃ x : Fin 6, e x = r := fun ⟨x, hx⟩ => (heT x).2 hx
      simp [inv, hn]
    have hinv_e (x : Fin 6) : inv (e x) = some x := by
      have hex' : ∃ y : Fin 6, e y = e x := ⟨x, rfl⟩
      simp only [inv, dite_eq_left hex']
      exact congrArg some (he (Classical.choose_spec hex'))
    let pcol (v : Fin G.n) : Bool := f (inv v)
    let W := insert (none : Option (Fin 6)) ((univ \ ({a, b, c} : Finset (Fin 6))).image some)
    have hinv_mem : ∀ v ∈ T \ Q, inv v ∈ W := by
      intro v hv
      obtain ⟨hvT, hvQ⟩ := Finset.mem_sdiff.mp hv
      by_cases hvr : v = r
      · rw [hvr, hinv_r]
        exact Finset.mem_insert_self _ _
      · obtain ⟨x, hx⟩ := hpre hvT hvr
        rw [← hx, hinv_e x]
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, ?_, rfl⟩)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hxabc
        apply hvQ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxabc
        simp only [Q, Finset.mem_insert, Finset.mem_singleton]
        rcases hxabc with rfl | rfl | rfl
        · exact Or.inl hx.symm
        · exact Or.inr (Or.inl hx.symm)
        · exact Or.inr (Or.inr hx.symm)
    have hpcol : ∀ u ∈ T \ Q, ∀ v ∈ T \ Q, G.graph.Adj u v → pcol u ≠ pcol v := by
      intro u hu v hv huv
      have huT := (Finset.mem_sdiff.mp hu).1
      have hvT := (Finset.mem_sdiff.mp hv).1
      have hne_uv : u ≠ v := huv.ne
      apply hf (inv u) (hinv_mem u hu) (inv v) (hinv_mem v hv)
      · by_cases hur : u = r <;> by_cases hvr : v = r
        · exact (hne_uv (hur.trans hvr.symm)).elim
        · obtain ⟨y, rfl⟩ := hpre hvT hvr
          rw [hur, hinv_r, hinv_e]; simp
        · obtain ⟨x, rfl⟩ := hpre huT hur
          rw [hvr, hinv_r, hinv_e]; simp
        · obtain ⟨x, rfl⟩ := hpre huT hur
          obtain ⟨y, rfl⟩ := hpre hvT hvr
          rw [hinv_e, hinv_e]
          intro h; exact hne_uv (congrArg e (Option.some.inj h))
      · by_cases hur : u = r <;> by_cases hvr : v = r
        · exact (hne_uv (hur.trans hvr.symm)).elim
        · obtain ⟨y, rfl⟩ := hpre hvT hvr
          rw [hur] at huv
          rw [hur, hinv_r, hinv_e]
          simpa [K, S'] using huv
        · obtain ⟨x, rfl⟩ := hpre huT hur
          rw [hvr] at huv
          rw [hvr, hinv_r, hinv_e]
          simpa [K, S'] using huv.symm
        · obtain ⟨x, rfl⟩ := hpre huT hur
          obtain ⟨y, rfl⟩ := hpre hvT hvr
          rw [hinv_e, hinv_e]
          change ¬ F.Adj x y
          rw [hF]
          exact fun h => h.2 huv
    obtain ⟨H, L, M, hHE', hLE', _, _, hHL, hcH, hcL, htouchHL, hM, hMM, hboth, heither⟩ :=
      PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
        G T E' E Q pcol hcrit hK hT hsepE'E hE'card hEne hpartE'E hQT hQc hpcol
        lit.web lit.euler lit.four lit.rst
    have hnd5 : [r, e a, e b, e c, e d].Nodup := by
      have hea := (heT a).2.symm
      have heb := (heT b).2.symm
      have hec := (heT c).2.symm
      have hed := (heT d).2.symm
      have heab : e a ≠ e b := fun h => hab (he h)
      have heac : e a ≠ e c := fun h => hac (he h)
      have head : e a ≠ e d := fun h => had (he h)
      have hebc : e b ≠ e c := fun h => hbc (he h)
      have hebd : e b ≠ e d := fun h => hbd (he h)
      have hecd : e c ≠ e d := fun h => hcd (he h)
      simp [List.nodup_cons, hea, heb, hec, hed, heab, heac, head, hebc, hebd, hecd]
    have hsub5 : ({r, e a, e b, e c, e d} : Finset (Fin G.n)) ⊆ T := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hr
      · exact (heT a).1
      · exact (heT b).1
      · exact (heT c).1
      · exact (heT d).1
    have hXab : trip {a, b} = {r, e a, e b} := by simp [trip, Finset.image_insert, Finset.image_singleton]
    have hXcd : trip {c, d} = {r, e c, e d} := by simp [trip, Finset.image_insert, Finset.image_singleton]
    have hSab : G.graph.IsIndepSet (↑({r, e a, e b} : Finset (Fin G.n)) : Set (Fin G.n)) :=
      hXab ▸ ((hSmem (trip {a, b})).mp (htrip_S hDab)).2.2
    have hScd : G.graph.IsIndepSet (↑({r, e c, e d} : Finset (Fin G.n)) : Set (Fin G.n)) :=
      hXcd ▸ ((hSmem (trip {c, d})).mp (htrip_S hDcd)).2.2
    have hres :=
      PaperFour.IntersectingDisjointPairRuleFromTransportedHubs.intersecting_disjoint_pair_rule_from_transported_hubs
        G T E E' H L M r (e a) (e b) (e c) (e d)
        hcrit hK hEne hE'ne hsepEE' hpartEE' hT hnd5 hsub5 hSab hScd hcap hinter
        hHE' hLE' hHL (fun x y hx hy => hcH x hx y hy) (fun x y hx hy => hcL x hx y hy)
        (by obtain ⟨x, hx, y, hy, e⟩ := htouchHL; exact ⟨x, y, hx, hy, e⟩)
        (by
          intro w hw
          obtain ⟨h1, h2, _, h3, h4, h5⟩ := hM w hw
          refine ⟨h1, h2, fun x y hx hy => h3 x hx y hy, h4, h5, ?_⟩
          by_cases hwQ : w ∈ Q
          · obtain ⟨⟨x, hx, y, hy, e⟩, _⟩ := hboth w hwQ
            exact Or.inl ⟨x, y, hx, hy, e⟩
          · rcases heither w (Finset.mem_sdiff.mpr ⟨hw, hwQ⟩) with ⟨x, hx, y, hy, e⟩ | ⟨x, hx, y, hy, e⟩
            · exact Or.inl ⟨x, y, hx, hy, e⟩
            · exact Or.inr ⟨x, y, hx, hy, e⟩)
        (fun x y hx hy hxy => hMM x hx y hy hxy)
        (by
          intro w hw
          obtain ⟨⟨x, hx, y, hy, e⟩, ⟨x', hx', y', hy', e'⟩⟩ := hboth w hw
          exact ⟨⟨x, y, hx, hy, e⟩, ⟨x', y', hx', hy', e'⟩⟩)
    have hdisj_cd_ab : Disjoint ({c, d} : Finset (Fin 6)) {a, b} := by
      apply Finset.disjoint_left.mpr
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
      · exact hac rfl
      · exact hbc rfl
      · exact had rfl
      · exact hbd rfl
    rcases hres with h1 | h2
    · left
      refine ⟨Finset.card_pair hcd, hdisj_cd_ab, ?_⟩
      rw [hXab, Finset.image_insert, Finset.image_singleton]
      exact own_of_two_eq (by
        obtain ⟨g, hg, hcl⟩ := h1
        exact ⟨g, fun x hx y hy => hg x y hx hy, fun x hx y hy => hcl x y hx hy⟩)
    · right
      refine ⟨Finset.card_pair hab, hdisj_cd_ab.symm, ?_⟩
      rw [hXcd, Finset.image_insert, Finset.image_singleton]
      exact own_of_two_eq (by
        obtain ⟨g, hg, hcl⟩ := h2
        exact ⟨g, fun x hx y hy => hg x y hx hy, fun x hx y hy => hcl x y hx hy⟩)
  · -- (7) H_star_rule
    intro i a b hDab
    let E := if i = 0 then A else B
    let E' := if i = 0 then B else A
    have hsepEE' : G.Separated E E' := by
      fin_cases i
      · exact hsep
      · exact ⟨hsep.1.symm, fun x hx y hy e => hsep.2 y hy x hx e.symm⟩
    have hsepE'E : G.Separated E' E :=
      ⟨hsepEE'.1.symm, fun x hx y hy e => hsepEE'.2 y hy x hx e.symm⟩
    have hpartEE' : ∀ w, w ∈ T ↔ w ∉ E ∧ w ∉ E' := by
      fin_cases i
      · exact hpart
      · exact fun w => (hpart w).trans and_comm
    have hpartE'E : ∀ w, w ∈ T ↔ w ∉ E' ∧ w ∉ E :=
      fun w => (hpartEE' w).trans and_comm
    have hEcard : 2 ≤ E.card := by fin_cases i <;> assumption
    have hE'card : 2 ≤ E'.card := by fin_cases i <;> assumption
    have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
    let DT := trip {a, b}
    obtain ⟨hDTT, hDTc, hDTi⟩ := (hSmem DT).mp (htrip_S hDab)
    obtain ⟨pcol, hpcol⟩ :=
      (PaperFour.PairRuleTriangleFreeStableRemainder.pair_rule_triangle_free_stable_remainder
        G T A B DT hcrit hK hsep hpart hAne hBne hT hDTT hDTc hDTi hcap).2
    obtain ⟨H, L, M, hHE', hLE', hHne, hLne, hHL, hcH, hcL, htouchHL, hM, hMM, hboth, heither⟩ :=
      PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
        G T E' E DT pcol hcrit hK hT hsepE'E hE'card hEne hpartE'E hDTT hDTc hpcol
        lit.web lit.euler lit.four lit.rst
    obtain ⟨tag₀, htag₀⟩ :=
      PaperFour.IntersectingRootedExactTagOwnership.intersecting_rooted_exact_tag_ownership
        G E E' T DT H L M hcrit hK hsepEE' hpartEE' hEne hT hDTT hHne hLne hHE' hLE' hHL
        hcH hcL htouchHL
        (by
          intro w hw
          obtain ⟨h1, h2, _, h3, h4, h5⟩ := hM w hw
          refine ⟨h1, h2, h3, h4, h5, ?_⟩
          by_cases hwD : w ∈ DT
          · exact Or.inl (hboth w hwD).1
          · exact heither w (Finset.mem_sdiff.mpr ⟨hw, hwD⟩))
        hboth hMM hcap (fun X hX Y hY => hinter X Y hX hY)
    refine ⟨fun x => tag₀ (e x), ?_⟩
    intro X Y ⟨⟨x₁, x₂, hXeq, hDx⟩, _⟩ hXY ⟨y₁, y₂, hYeq, hFy⟩ ⟨e₀, heX, heY⟩
    have hy12 : y₁ ≠ y₂ := ((hF y₁ y₂).mp hFy).1
    have hYc : Y.card = 2 := by rw [hYeq, Finset.card_pair hy12]
    obtain ⟨hX'T, hX'c, hX'i⟩ := (hSmem (trip X)).mp (hXeq.symm ▸ htrip_S hDx)
    have hY'T : Y.image e ⊆ T := by
      intro w hw
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw
      exact (heT y).1
    have hY'c : (Y.image e).card = 2 := by
      rw [Finset.card_image_of_injective Y he, hYc]
    have hY'i : G.graph.IsIndepSet (↑(Y.image e) : Set (Fin G.n)) := by
      rw [hYeq, Finset.image_insert, Finset.image_singleton]
      intro u hu v hv huv
      change u ∈ ({e y₁, e y₂} : Finset (Fin G.n)) at hu
      change v ∈ ({e y₁, e y₂} : Finset (Fin G.n)) at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have hn12 : ¬ G.graph.Adj (e y₁) (e y₂) := ((hF y₁ y₂).mp hFy).2
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · exact hn12
      · exact fun h => hn12 h.symm
      · exact (huv rfl).elim
    have hdisj' : Disjoint (trip X) (Y.image e) := by
      apply Finset.disjoint_left.mpr
      intro w hwX hwY
      obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hwY
      rcases Finset.mem_insert.mp hwX with h | h
      · exact (heT y).2 h
      · obtain ⟨x, hxX, hxy⟩ := Finset.mem_image.mp h
        exact Finset.disjoint_left.mp hXY hxX ((he hxy) ▸ hyY)
    have htags' : ∃ e₁ : Bool,
        (∀ x ∈ trip X \ DT, tag₀ x = e₁) ∧ (∀ y ∈ Y.image e \ DT, tag₀ y = !e₁) := by
      refine ⟨e₀, ?_, ?_⟩
      · intro w hw
        obtain ⟨hwX, hwD⟩ := Finset.mem_sdiff.mp hw
        rcases Finset.mem_insert.mp hwX with hwr | hwX'
        · exact (hwD (hwr.symm ▸ Finset.mem_insert_self r _)).elim
        · obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hwX'
          have hxab : x ∉ ({a, b} : Finset (Fin 6)) := fun h =>
            hwD (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, h, rfl⟩))
          exact heX x (Finset.mem_sdiff.mpr ⟨hxX, hxab⟩)
      · intro w hw
        obtain ⟨hwY, hwD⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hwY
        have hyab : y ∉ ({a, b} : Finset (Fin 6)) := fun h =>
          hwD (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, h, rfl⟩))
        exact heY y (Finset.mem_sdiff.mpr ⟨hyY, hyab⟩)
    refine ⟨hYc, hXY.symm, ?_⟩
    exact own_of_two_eq (htag₀ (trip X) (Y.image e) hX'T hY'T hX'c hY'c hdisj' hX'i hY'i htags')

#print axioms stable_no_intersecting
end PaperFour.StableNoIntersecting
