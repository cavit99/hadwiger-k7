module

public import Paper2.Surfaces.TWRendition
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Restriction

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Set Function

private noncomputable def subtypeStep {V : Type} {U : Set V}
    (Ω : CyclicPerm V) (hU : Ω.bar ⊆ U) (x : U) : U := by
  classical
  exact if hx : x.val ∈ Ω.bar then ⟨Ω x.val, hU (Ω.bijOn.mapsTo hx)⟩ else x

private theorem subtypeStep_value {V : Type} {U : Set V}
    (Ω : CyclicPerm V) (hU : Ω.bar ⊆ U) {x : U} (hx : x.val ∈ Ω.bar) :
    (subtypeStep Ω hU x).val = Ω x.val := by
  classical
  simp [subtypeStep, hx]

private theorem iterate_subtypeStep {V : Type} {U : Set V}
    (Ω : CyclicPerm V) (hU : Ω.bar ⊆ U) {x : U} (hx : x.val ∈ Ω.bar) (k : ℕ) :
    ((subtypeStep Ω hU)^[k] x).val = Ω.toFun^[k] x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      subtypeStep_value Ω hU (ih.symm ▸ Ω.iterate_mem k hx), ih]

/-- Read an order whose bar is contained in a subset on the subtype of
that subset. -/
noncomputable def cyclicPermOnSubtype {V : Type} {U : Set V}
    (Ω : CyclicPerm V) (hU : Ω.bar ⊆ U) : CyclicPerm U where
  bar := Subtype.val ⁻¹' Ω.bar
  toFun := subtypeStep Ω hU
  finite_bar := Ω.finite_bar.preimage Subtype.val_injective.injOn
  bijOn := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change (subtypeStep Ω hU x).val ∈ Ω.bar
      rw [subtypeStep_value Ω hU hx]
      exact Ω.bijOn.mapsTo hx
    · intro x hx y hy he
      apply Subtype.ext
      apply Ω.bijOn.injOn hx hy
      have hv := congrArg Subtype.val he
      rwa [subtypeStep_value Ω hU hx, subtypeStep_value Ω hU hy] at hv
    · intro y hy
      obtain ⟨x, hx, he⟩ := Ω.bijOn.surjOn hy
      exact ⟨⟨x, hU hx⟩, hx, Subtype.ext ((subtypeStep_value Ω hU hx).trans he)⟩
  single_orbit := by
    intro x hx y hy
    obtain ⟨k, hk⟩ := Ω.single_orbit x.val hx y.val hy
    exact ⟨k, Subtype.ext ((iterate_subtypeStep Ω hU hx k).trans hk)⟩

theorem cyclicPermOnSubtype_apply_val {V : Type} {U : Set V}
    (Ω : CyclicPerm V) (hU : Ω.bar ⊆ U) {x : U} (hx : x ∈ (cyclicPermOnSubtype Ω hU).bar) :
    ((cyclicPermOnSubtype Ω hU) x).val = Ω x.val :=
  subtypeStep_value Ω hU hx

private theorem clockwise3_on_subtype {V : Type} {U : Set V}
    {Ω : CyclicPerm V} (hU : Ω.bar ⊆ U) {a b c : U}
    (h : (cyclicPermOnSubtype Ω hU).IsClockwise3 a b c) :
    Ω.IsClockwise3 a.val b.val c.val := by
  let Ω₀ := cyclicPermOnSubtype Ω hU
  have hHit {X : Set U} {x y : U} (hx : x ∈ Ω₀.bar)
      (hh : Ω₀.FirstHitIn X x y) : Ω.FirstHitIn (Subtype.val '' X) x.val y.val := by
    obtain ⟨k, hk, he, hy, hless⟩ := hh
    refine ⟨k, hk, (iterate_subtypeStep Ω hU hx k).symm.trans (congrArg Subtype.val he),
      mem_image_of_mem _ hy, ?_⟩
    rintro j hj hjk ⟨z, hz, hEq⟩
    exact hless j hj hjk (Subtype.ext (hEq.trans (iterate_subtypeStep Ω hU hx j).symm) ▸ hz)
  obtain ⟨hab, hac, hbc, ha, hb, hc, h₁, h₂, h₃⟩ := Ω₀.isClockwise3_iff.mp h
  have hImage : Subtype.val '' ({a, b, c} : Set U) = ({a.val, b.val, c.val} : Set V) := by
    rw [image_insert_eq, image_insert_eq, image_singleton]
  exact Ω.isClockwise3_iff.mpr
    ⟨Subtype.val_injective.ne hab, Subtype.val_injective.ne hac, Subtype.val_injective.ne hbc,
      ha, hb, hc, hImage ▸ hHit ha h₁, hImage ▸ hHit hb h₂, hImage ▸ hHit hc h₃⟩

/-- Restrict a natural order to a retained shore and change the vertex
type to the shore subtype. -/
theorem exists_restricted_natural_order {S V : Type} [TopologicalSpace S]
    {p : V → S} {Ω : CyclicPerm V} {L : Set S} (hOrder : GM14.IsNaturalOrderFrom p Ω L)
    (U : Set V) :
    ∃ (Ω' : CyclicPerm V) (Ω₀ : CyclicPerm U), Ω.IsRestriction U Ω' ∧
      Ω₀.bar = Subtype.val ⁻¹' Ω'.bar ∧
      (∀ x ∈ Ω₀.bar, (Ω₀ x).val = Ω' x.val) ∧
      GM14.IsNaturalOrderFrom (p ∘ Subtype.val) Ω₀ L := by
  obtain ⟨Ω', hRestrict⟩ := Ω.exists_isRestriction U
  have hSub : Ω'.bar ⊆ U := hRestrict.1 ▸ inter_subset_right
  let Ω₀ := cyclicPermOnSubtype Ω' hSub
  obtain ⟨hCirc, φ, hMem, hClock⟩ := hOrder
  refine ⟨Ω', Ω₀, hRestrict, rfl, fun _ hx => cyclicPermOnSubtype_apply_val Ω' hSub hx,
    hCirc, φ, fun x hx => hMem x.val (hRestrict.bar_subset hx), ?_⟩
  intro a b c h
  exact hClock a.val b.val c.val
    ((hRestrict.isClockwise3_iff.mp (clockwise3_on_subtype hSub h)).2.2.2)

end Paper2.ExtTW2022
