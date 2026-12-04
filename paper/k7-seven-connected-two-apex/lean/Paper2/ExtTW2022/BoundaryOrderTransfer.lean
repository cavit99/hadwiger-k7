module

public import Paper2.ExtTW2022.BoundaryAlternation
public import Paper2.ExtTW2022.SocietyCrossPacking
public import Paper2.ExtTW2022.RimCycleDrawing
import GraphMinor.GM06.Section2Dual
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section9
import GraphMinor.Compute.Bridge13

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem crosses_iff_min_max {V : Type} {Ω : CyclicPerm V} (O : RimLinearOrder Ω)
    {a c b d : V} (ha : a ∈ Ω.bar) (hc : c ∈ Ω.bar) (hb : b ∈ Ω.bar) (hd : d ∈ Ω.bar)
    (hac : a ≠ c) (hbd : b ≠ d) :
    Ω.Crosses a c b d ↔
      (min (O.rank a) (O.rank c) < min (O.rank b) (O.rank d) ∧
        min (O.rank b) (O.rank d) < max (O.rank a) (O.rank c) ∧
        max (O.rank a) (O.rank c) < max (O.rank b) (O.rank d)) ∨
      (min (O.rank b) (O.rank d) < min (O.rank a) (O.rank c) ∧
        min (O.rank a) (O.rank c) < max (O.rank b) (O.rank d) ∧
        max (O.rank b) (O.rank d) < max (O.rank a) (O.rank c)) := by
  rcases lt_or_gt_of_ne (O.injective.ne ha hc hac) with hac | hac <;>
    rcases lt_or_gt_of_ne (O.injective.ne hb hd hbd) with hbd | hbd
  · simpa only [min_eq_left hac.le, max_eq_right hac.le, min_eq_left hbd.le, max_eq_right hbd.le]
      using O.crosses_iff ha hc hb hd hac hbd
  · have hs : Ω.Crosses a c b d ↔ Ω.Crosses a c d b :=
      ⟨CyclicPerm.Crosses.swap_right Ω, CyclicPerm.Crosses.swap_right Ω⟩
    simpa only [hs, min_eq_left hac.le, max_eq_right hac.le, min_eq_right hbd.le, max_eq_left hbd.le]
      using O.crosses_iff ha hc hd hb hac hbd
  · have hs : Ω.Crosses a c b d ↔ Ω.Crosses c a b d :=
      ⟨CyclicPerm.Crosses.swap_left Ω, CyclicPerm.Crosses.swap_left Ω⟩
    simpa only [hs, min_eq_right hac.le, max_eq_left hac.le, min_eq_left hbd.le, max_eq_right hbd.le]
      using O.crosses_iff hc ha hb hd hac hbd
  · have hs : Ω.Crosses a c b d ↔ Ω.Crosses c a d b :=
      ⟨fun h => CyclicPerm.Crosses.swap_right Ω (CyclicPerm.Crosses.swap_left Ω h),
        fun h => CyclicPerm.Crosses.swap_right Ω (CyclicPerm.Crosses.swap_left Ω h)⟩
    simpa only [hs, min_eq_right hac.le, max_eq_left hac.le, min_eq_right hbd.le, max_eq_left hbd.le]
      using O.crosses_iff hc ha hd hb hac hbd

/-- Some pairing of four distinct rim vertices alternates. -/
theorem cyclic_crossing_pairing {V : Type} {Ω : CyclicPerm V}
    {a c b d : V} (ha : a ∈ Ω.bar) (hc : c ∈ Ω.bar) (hb : b ∈ Ω.bar) (hd : d ∈ Ω.bar)
    (hac : a ≠ c) (hbd : b ≠ d) (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) :
    Ω.Crosses a c b d ∨ Ω.Crosses a b c d ∨ Ω.Crosses a d b c := by
  obtain ⟨O⟩ := exists_rim_linear_order Ω
  have h1 := O.injective.ne ha hc hac
  have h2 := O.injective.ne hb hd hbd
  have h3 := O.injective.ne ha hb hab
  have h4 := O.injective.ne ha hd had
  have h5 := O.injective.ne hc hb hcb
  have h6 := O.injective.ne hc hd hcd
  rw [crosses_iff_min_max O ha hc hb hd hac hbd,
    crosses_iff_min_max O ha hb hc hd hab hcd, crosses_iff_min_max O ha hd hb hc had hcb.symm]
  simp only [min_def, max_def]
  split_ifs <;> omega

/-- Two sets of terminals with no alternating pairs can be separated by a
closed rim interval whose extreme points are terminals of the first set. -/
theorem exists_segment_between_separated_terminals {V : Type} [Finite V]
    {Ω : CyclicPerm V} {A B : Set V} (hA : A ⊆ Ω.bar) (hB : B ⊆ Ω.bar)
    (hAB : Disjoint A B) (hTwo : ∃ a ∈ A, ∃ c ∈ A, a ≠ c) (hNonempty : B.Nonempty)
    (hNo : ∀ a ∈ A, ∀ c ∈ A, ∀ b ∈ B, ∀ d ∈ B, ¬ Ω.Crosses a c b d) :
    ∃ (a c : V) (X : Set V), a ∈ A ∧ c ∈ A ∧ a ≠ c ∧ twSegment Ω X ∧
      A ⊆ X ∧ B ⊆ Ω.bar \ X ∧
      (∀ ⦃b d⦄, b ∈ X \ {a, c} → d ∈ Ω.bar \ X → Ω.Crosses a c b d) ∧
      ∃ O : RimLinearOrder Ω, X = {v ∈ Ω.bar | O.rank v ∈ Icc (O.rank a) (O.rank c)} := by
  obtain ⟨b₀, hb₀⟩ := hNonempty
  obtain ⟨O, hZero⟩ := exists_rim_linear_order_starting_at Ω (hB hb₀)
  obtain ⟨x, hx, y, hy, hxy⟩ := hTwo
  obtain ⟨a, ha, hMin⟩ := A.exists_min_image O.rank (Set.toFinite A) ⟨x, hx⟩
  obtain ⟨c, hc, hMax⟩ := A.exists_max_image O.rank (Set.toFinite A) ⟨x, hx⟩
  have hac : O.rank a < O.rank c := by
    have hne := O.injective.ne (hA hx) (hA hy) hxy
    have := hMin x hx
    have := hMin y hy
    have := hMax x hx
    have := hMax y hy
    omega
  let X := {v ∈ Ω.bar | O.rank v ∈ Icc (O.rank a) (O.rank c)}
  have hZa : 0 < O.rank a := by
    have hne := O.injective.ne (hA ha) (hB hb₀) (fun h => Set.disjoint_left.mp hAB ha (h.symm ▸ hb₀))
    omega
  have hX : twSegment Ω X := by
    refine ⟨inter_subset_left, ?_⟩
    intro u v w z hu hw hv hz hClock
    have hCross : Ω.Crosses u w v z := Or.inl hClock
    obtain ⟨_, _, hvBd, hzBd, hne₁, hne₂⟩ := Compute.crosses_mem_and_ne hCross
    have hv' : O.rank v < O.rank a ∨ O.rank c < O.rank v := by
      have hNot (h : O.rank v ∈ Icc (O.rank a) (O.rank c)) : False := hv ⟨hvBd, h⟩
      change ¬ (_ ≤ _ ∧ _ ≤ _) at hNot
      omega
    have hz' : O.rank z < O.rank a ∨ O.rank c < O.rank z := by
      have hNot (h : O.rank z ∈ Icc (O.rank a) (O.rank c)) : False := hz ⟨hzBd, h⟩
      change ¬ (_ ≤ _ ∧ _ ≤ _) at hNot
      omega
    have hAlt := (crosses_iff_min_max O hu.1 hw.1 hvBd hzBd hne₁ hne₂).mp hCross
    have hu' : O.rank a ≤ O.rank u ∧ O.rank u ≤ O.rank c := hu.2
    have hw' : O.rank a ≤ O.rank w ∧ O.rank w ≤ O.rank c := hw.2
    simp only [min_def, max_def] at hAlt
    split_ifs at hAlt <;> omega
  refine ⟨a, c, X, ha, hc, fun he => hac.ne (congrArg O.rank he), hX,
    fun v hv => ⟨hA hv, hMin _ hv, hMax _ hv⟩, ?_, ?_, O, rfl⟩
  · intro b hb
    refine ⟨hB hb, fun hxB => ?_⟩
    have hBne (z : V) (hz : z ∈ A) : O.rank b ≠ O.rank z :=
      O.injective.ne (hB hb) (hA hz) (fun he => Set.disjoint_left.mp hAB hz (he ▸ hb))
    have hRange : O.rank a ≤ O.rank b ∧ O.rank b ≤ O.rank c := hxB.2
    have hCross := (O.crosses_iff (hA ha) (hA hc) (hB hb₀) (hB hb) hac (by omega)).mpr
      (Or.inr ⟨by omega, by have := hBne a ha; omega, by have := hBne c hc; omega⟩)
    exact hNo a ha c hc b₀ hb₀ b hb hCross
  · intro b d hb hd
    have hb' : O.rank a < O.rank b ∧ O.rank b < O.rank c := by
      have ha' := O.injective.ne hb.1.1 (hA ha) (fun h => hb.2 (Or.inl h))
      have hc' := O.injective.ne hb.1.1 (hA hc) (fun h => hb.2 (Or.inr h))
      have hRange : O.rank a ≤ O.rank b ∧ O.rank b ≤ O.rank c := hb.1.2
      omega
    have hNot : ¬ (O.rank a ≤ O.rank d ∧ O.rank d ≤ O.rank c) := fun h => hd.2 ⟨hd.1, h⟩
    rcases (show O.rank d < O.rank a ∨ O.rank c < O.rank d by omega) with h | h
    · exact ((O.crosses_iff (hA ha) (hA hc) hd.1 hb.1.1 hac (by omega)).mpr
        (Or.inr ⟨h, hb'.1, hb'.2⟩)).swap_right
    · exact (O.crosses_iff (hA ha) (hA hc) hb.1.1 hd.1 hac (by omega)).mpr
        (Or.inl ⟨hb'.1, hb'.2, h⟩)

private theorem circle_middle_of_crossing {a c b d : Circle}
    (h : GM06.CrossesOn (univ : Set Circle) a c b d) :
    (a.angleDiff b < a.angleDiff c ∧ a.angleDiff c < a.angleDiff d) ∨
      (a.angleDiff d < a.angleDiff c ∧ a.angleDiff c < a.angleDiff b) := by
  obtain ⟨_, _, _, _, hcb, hcd, hIff⟩ := GM06.crossesOn_univ_iff_angleDiff.mp h
  have h1 : a.angleDiff c ≠ a.angleDiff b := (circleCoordFrom a).injective.ne hcb
  have h2 : a.angleDiff c ≠ a.angleDiff d := (circleCoordFrom a).injective.ne hcd
  by_cases h : a.angleDiff b < a.angleDiff c
  · exact Or.inl ⟨h, lt_of_le_of_ne (le_of_not_gt (hIff.mp h)) h2⟩
  · exact Or.inr ⟨not_not.mp (fun k => h (hIff.mpr k)), lt_of_le_of_ne (le_of_not_gt h) h1⟩

/-- For four distinct points of an O-arc only one pairing alternates. -/
theorem pairsCrossOn_other_pairings_excluded {S : Type} [TopologicalSpace S]
    {F : Set S} (hF : IsOArc F) {a c b d : S} (h : PairsCrossOn F a c b d) :
    ¬ PairsCrossOn F a b c d ∧ ¬ PairsCrossOn F a d b c := by
  obtain ⟨φ⟩ := hF
  let a' := φ.symm ⟨a,h.1⟩
  let b' := φ.symm ⟨b,h.2.1⟩
  let c' := φ.symm ⟨c,h.2.2.1⟩
  let d' := φ.symm ⟨d,h.2.2.2.1⟩
  have ha : GM06.oArcMap φ a' = a := by simp [GM06.oArcMap,a']
  have hb : GM06.oArcMap φ b' = b := by simp [GM06.oArcMap,b']
  have hc : GM06.oArcMap φ c' = c := by simp [GM06.oArcMap,c']
  have hd : GM06.oArcMap φ d' = d := by simp [GM06.oArcMap,d']
  rw [← ha, ← hb, ← hc, ← hd] at h ⊢
  have h₁ := circle_middle_of_crossing ((GM06.crossesOn_oArcMap_iff φ).mp h)
  constructor <;> intro h₂ <;>
    have h₃ := circle_middle_of_crossing ((GM06.crossesOn_oArcMap_iff φ).mp h₂) <;>
    rcases h₁ with h₁ | h₁ <;> rcases h₃ with h₃ | h₃ <;> linarith only [h₁.1, h₁.2, h₃.1, h₃.2]

private theorem pairs_cross_on_of_natural_order {S V : Type} [TopologicalSpace S]
    {F : Set S} {Ω : CyclicPerm V} {point : V ↪ S}
    (hNat : GM14.IsNaturalOrderFrom point Ω F) {a c b d : V} (h : Ω.Crosses a c b d) :
    PairsCrossOn F (point a) (point c) (point b) (point d) := by
  obtain ⟨_, φ, hOrder⟩ := hNat
  have hSetOrder : SetAgreesWithOArcHomeo (fun v => {point v}) Ω F φ :=
    ⟨fun v hv => singleton_subset_iff.mpr (hOrder.1 v hv), hOrder.2⟩
  exact pairsCrossOn_of_crosses_set (fun h h' => h.trans h'.symm)
    (fun h h' => point.injective (h.symm.trans h')) hSetOrder h rfl rfl rfl rfl

/-- At four rim points, alternation of the drawing points recovers
alternation in the corresponding natural cyclic order. -/
theorem crosses_iff_pairs_cross_on {S V : Type} [TopologicalSpace S]
    {F : Set S} {Ω : CyclicPerm V} {point : V ↪ S} (hNat : GM14.IsNaturalOrderFrom point Ω F)
    {a c b d : V} (ha : a ∈ Ω.bar) (hc : c ∈ Ω.bar) (hb : b ∈ Ω.bar) (hd : d ∈ Ω.bar) :
    Ω.Crosses a c b d ↔ PairsCrossOn F (point a) (point c) (point b) (point d) := by
  refine ⟨pairs_cross_on_of_natural_order hNat, fun h => ?_⟩
  have hNo := pairsCrossOn_other_pairings_excluded hNat.1 h
  obtain ⟨_, _, _, _, hac, hbd, hab, had, hcb, hcd, _⟩ := h
  rcases cyclic_crossing_pairing ha hc hb hd (fun e => hac (congrArg point e))
    (fun e => hbd (congrArg point e)) (fun e => hab (congrArg point e))
    (fun e => had (congrArg point e)) (fun e => hcb (congrArg point e))
    (fun e => hcd (congrArg point e)) with h' | h' | h'
  · exact h'
  · exact (hNo.1 (pairs_cross_on_of_natural_order hNat h')).elim
  · exact (hNo.2 (pairs_cross_on_of_natural_order hNat h')).elim

/-- Disjoint arms between two nooses transport the crossing relation
between their two natural cyclic orders. -/
theorem exterior_arms_preserve_crosses {S V W : Type} [TopologicalSpace S] [T2Space S]
    {E Δ : Set S} (hE : IsClosedDisc E) (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ E)
    {Ω : CyclicPerm V} {Ψ : CyclicPerm W} {f : V ↪ S} {g : W ↪ S}
    (hf : GM14.IsNaturalOrderFrom f Ω (discBd E)) (hg : GM14.IsNaturalOrderFrom g Ψ (discBd Δ))
    (outer : Fin 4 ↪ V) (inner : Fin 4 ↪ W)
    (hOut : ∀ i, outer i ∈ Ω.bar) (hIn : ∀ i, inner i ∈ Ψ.bar)
    (A : Fin 4 → Set S)
    (hArms : ∀ i, IsCompact (A i) ∧ IsConnected (A i) ∧ A i ⊆ E ∧
      f (outer i) ∈ A i ∧ g (inner i) ∈ A i ∧ A i ∩ Δ ⊆ {g (inner i)})
    (hDis : Pairwise fun i j => Disjoint (A i) (A j)) :
    Ω.Crosses (outer 0) (outer 2) (outer 1) (outer 3) ↔
      Ψ.Crosses (inner 0) (inner 2) (inner 1) (inner 3) := by
  have hInnerBd (i) : g (inner i) ∈ discBd Δ := hg.2.choose_spec.1 _ (hIn i)
  have hForward : ∀ e : Fin 4 ≃ Fin 4,
      Ω.Crosses (outer (e 0)) (outer (e 2)) (outer (e 1)) (outer (e 3)) →
      Ψ.Crosses (inner (e 0)) (inner (e 2)) (inner (e 1)) (inner (e 3)) := by
    intro e h
    have h' := pairs_cross_on_of_natural_order hf h
    have hArms' (i : Fin 4) : IsCompact (A (e i)) ∧ IsConnected (A (e i)) ∧ A (e i) ⊆ E ∧
        f (outer (e i)) ∈ A (e i) ∧ g (inner (e i)) ∈ A (e i) ∧ g (inner (e i)) ∈ discBd Δ ∧
        A (e i) ∩ Δ ⊆ {g (inner (e i))} :=
      ⟨(hArms _).1,(hArms _).2.1,(hArms _).2.2.1,(hArms _).2.2.2.1,
        (hArms _).2.2.2.2.1,hInnerBd _, (hArms _).2.2.2.2.2⟩
    have hI := outer_crosses_imp_inner_crosses hE hΔ hSub (fun i => A (e i))
      (fun i => f (outer (e i))) (fun i => g (inner (e i)))
      (g.injective.comp (inner.injective.comp e.injective)) hArms'
      (fun _ _ hij => hDis (e.injective.ne hij)) h'
    exact (crosses_iff_pairs_cross_on hg (hIn _) (hIn _) (hIn _) (hIn _)).mpr hI
  refine ⟨hForward (Equiv.refl _), fun h => ?_⟩
  have h' := pairs_cross_on_of_natural_order hg h
  have hNo := pairsCrossOn_other_pairings_excluded hΔ.isOArc_discBd h'
  rcases cyclic_crossing_pairing (hOut 0) (hOut 2) (hOut 1) (hOut 3)
    (outer.injective.ne (by decide)) (outer.injective.ne (by decide)) (outer.injective.ne (by decide))
    (outer.injective.ne (by decide)) (outer.injective.ne (by decide)) (outer.injective.ne (by decide)) with h | h | h
  · exact h
  · have he := hForward (Equiv.swap 1 2)
    have hIn' : Ψ.Crosses (inner 0) (inner 1) (inner 2) (inner 3) := he h
    exact (hNo.1 (pairs_cross_on_of_natural_order hg hIn')).elim
  · have he := hForward (Equiv.swap 2 3)
    have hIn' : Ψ.Crosses (inner 0) (inner 3) (inner 1) (inner 2) := he h
    exact (hNo.2 (pairs_cross_on_of_natural_order hg hIn')).elim

/-- The exterior prefixes of a tight linkage preserve every crossing
relation among their terminal vertices. -/
theorem tight_boundary_linkage_preserves_crosses {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hVor : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    {k : ℕ} (P : TWLinkage G Ω.bar (R.rendition.dec.boundary Δ) k)
    (hOut : ∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ Δ)
    {U : Set V} {Ψ : CyclicPerm U}
    (hNat : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    (i : Fin 4 ↪ Fin k) (inner : Fin 4 → U) (hInner : ∀ j, (inner j).val = P.last (i j))
    (hIn : ∀ j, inner j ∈ Ψ.bar) :
    Ω.Crosses (P.first (i 0)) (P.first (i 2)) (P.first (i 1)) (P.first (i 3)) ↔
      Ψ.Crosses (inner 0) (inner 2) (inner 1) (inner 3) := by
  have firstInj : Function.Injective P.first := by
    intro j k h
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (P.path j).start_mem_support
      (h.symm ▸ (P.path k).start_mem_support)
  have lastInj : Function.Injective P.last := by
    intro j k h
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (P.path j).end_mem_support
      (h.symm ▸ (P.path k).end_mem_support)
  let outer : Fin 4 ↪ V := ⟨P.first ∘ i, firstInj.comp i.injective⟩
  let innerEmb : Fin 4 ↪ U := ⟨inner, fun x y h => i.injective (lastInj
    ((hInner x).symm.trans ((congrArg Subtype.val h).trans (hInner y))))⟩
  let point : U ↪ S := ⟨R.point ∘ Subtype.val, R.point.injective.comp Subtype.val_injective⟩
  obtain ⟨A, hA, hDis, _⟩ := exists_clean_exterior_arms hS R hClean hΔ hVor
    (hBd.trans (image_subset_range _ _)) P hOut
  refine exterior_arms_preserve_crosses R.rendition.isDisc hΔ hSub R.rendition.order
    (g := point) hNat outer innerEmb (fun j => P.first_mem (i j)) hIn (fun j => A (i j))
    (fun j => ?_) (fun _ _ hn => hDis (i.injective.ne hn))
  obtain ⟨hC,hCon,hSub,hFirst,hLast,hMeet⟩ := hA (i j)
  change IsCompact (A (i j)) ∧ IsConnected (A (i j)) ∧ A (i j) ⊆ R.rendition.disk ∧
    R.point (P.first (i j)) ∈ A (i j) ∧ R.point (inner j).val ∈ A (i j) ∧
    A (i j) ∩ Δ ⊆ {R.point (inner j).val}
  rw [hInner]
  exact ⟨hC,hCon,hSub,hFirst,hLast,hMeet⟩

end Paper2.ExtTW2022
