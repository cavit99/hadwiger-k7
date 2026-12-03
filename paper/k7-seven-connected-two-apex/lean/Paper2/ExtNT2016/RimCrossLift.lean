module

public import Paper2.ExtNT2016.CrossLift
public import Paper2.ExtNT2016.RemoteRailJump
public import Paper2.ExtNT2016.RimAssignment
public import Paper2.ExtNT2016.RingCross
import Paper2.Elementary
import Paper2.ExtNT2016.RetainedVaneAvoidance

/-! A lifted rim cross retains both hub contacts of every vane away
from its two path interiors. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

private theorem shifted_omissions (kept : Set (Fin 52)) (a : Fin 52) :
    (shiftedKept kept a)ᶜ.ncard = keptᶜ.ncard := by
  change (((fun i : Fin 52 => i + a) ⁻¹' keptᶜ).ncard = keptᶜ.ncard)
  exact ncard_preimage_of_injective_subset_range (f := fun i => i + a)
    (fun _ _ h => add_right_cancel h) (fun w _ => ⟨w - a, sub_add_cancel _ _⟩)

theorem hasK7Minor_of_shifted_ordered_ring_cross {kept : Set (Fin 52)}
    {J : SimpleGraph (PinwheelVertex kept)} (hJ : pinwheel kept ≤ J)
    (hkept : keptᶜ.ncard ≤ 3) (s : Fin 2) (a : Fin 52) (c : Fin 4 → Fin 104)
    (hc : StrictMono c) (hfirst : 23 ≤ (c 0).val)
    (h₀ : J.Adj (.inl (s, evenColumn a + c 0)) (.inl (s, evenColumn a + c 2)))
    (h₁ : J.Adj (.inl (s, evenColumn a + c 1)) (.inl (s, evenColumn a + c 3))) : HasK7Minor J := by
  let flip := decide (s = 1)
  have hside : (if flip then 1 - (0 : Fin 2) else 0) = s := by
    have hs : s = 0 ∨ s = 1 := by fin_cases s <;> decide
    rcases hs with rfl | rfl <;> rfl
  let f := shiftPinwheel (kept := kept) a flip
  have hadj (i j : Fin 4)
      (h : J.Adj (.inl (s, evenColumn a + c i)) (.inl (s, evenColumn a + c j))) :
      (J.comap f).Adj (.inl (0, c i)) (.inl (0, c j)) := by
    change J.Adj (shiftPinwheel a flip (.inl (0, c i))) (shiftPinwheel a flip (.inl (0, c j)))
    rw [shiftPinwheel_rail, shiftPinwheel_rail, hside, add_comm (c i), add_comm (c j)]
    exact h
  have hkeep : (shiftedKept kept a)ᶜ.ncard ≤ 3 := shifted_omissions kept a ▸ hkept
  have hm := mobius_of_ordered_ring_cross_of_few_omissions
    (pinwheel_le_shift_comap hJ a flip) hfirst (hc (show (0 : Fin 4) < 1 by decide))
    (hc (show (1 : Fin 4) < 2 by decide)) (hc (show (2 : Fin 4) < 3 by decide))
    hkeep (hadj 0 2 h₀) (hadj 1 3 h₁)
  exact MobiusPinwheel.twelve_hasK7Minor.trans
    (hm.trans ⟨MinorModel.ofHom (Hom.comap f J) (shiftPinwheel_injective a flip)⟩)

def rimPathStart (t : Fin 2) : Fin 4 := t.castLE (by decide)

/-- A rim cross in rotated order lifts through the retained vane sets
and cuts on its four actual subdivision feet. -/
theorem RetainedVanes.hasK7Minor_of_ordered_rim_paths {kept : Set (Fin 52)}
    (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 3) (s : Fin 2) (a : Fin 52)
    (step pos c : Fin 4 → ℕ) (hstep : ∀ p, step p + 1 < 104)
    (hc : StrictMono c) (hfirst : 23 ≤ c 0)
    (hcoord : ∀ p, c p = step p ∨ (c p = step p + 1 ∧ 0 < pos p))
    (hpos : ∀ ⦃p q⦄, p < q → step p = step q → pos p < pos q)
    (hlen : ∀ p,
      pos p < (S.path (.rim s (evenColumn a + ⟨step p, by have := hstep p; omega⟩))).length)
    {x : Fin 4 → V}
    (hfeet : ∀ p,
      (S.path (.rim s (evenColumn a + ⟨step p, by have := hstep p; omega⟩))).getVert (pos p) = x p)
    (P : ∀ t, G.Walk (x (rimPathStart t)) (x (rimPathStart t + 2))) (hp : ∀ t, (P t).IsPath)
    (hout : ∀ t, walkInterior (P t) ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support})
    (hav : ∀ t i, Disjoint (walkInterior (P t)) (B.verts i)) : HasK7Minor G := by
  obtain ⟨C, hC⟩ := exists_rimCuts_with_assignment (kept := kept) s (evenColumn a) step pos c
    hstep hc hcoord hpos hlen
  let column (p : Fin 4) : Fin 104 :=
    ⟨c p, by have := hstep p; rcases hcoord p with he | ⟨he, _⟩ <;> omega⟩
  have hcol : StrictMono column := hc
  let N := B.toMinorModel C
  let r (p : Fin 4) : PinwheelVertex kept := .inl (s, evenColumn a + column p)
  have hr : Function.Injective r := fun _ _ he =>
    hcol.injective (add_left_cancel (congrArg Prod.snd (Sum.inl.inj he)))
  have hfoot (p : Fin 4) : x p ∈ N.bag (r p) := by
    change x p ∈ (B.toMinorModel C).bag (r p)
    rw [RetainedVanes.toMinorModel_bag]
    exact hfeet p ▸ hC p
  let u (t : Fin 2) := r (rimPathStart t)
  let v (t : Fin 2) := r (rimPathStart t + 2)
  have hu : u 0 ≠ u 1 := hr.ne (by decide)
  have huv (t w : Fin 2) : u t ≠ v w := by
    apply hr.ne
    fin_cases t <;> fin_cases w <;> decide
  have havoid (t : Fin 2) (w : PinwheelVertex kept) : Disjoint (walkInterior (P t)) (N.bag w) := by
    change Disjoint (walkInterior (P t)) ((B.toMinorModel C).bag w)
    rw [RetainedVanes.toMinorModel_bag]
    exact B.bag_disjoint_exterior C (hout t) (hav t) w
  have hminor := exists_minorModel_with_two_path_edges N u v hu huv P hp hpair
    (fun t => hfoot (rimPathStart t)) (fun t => hfoot (rimPathStart t + 2)) havoid
  let J := pinwheel kept ⊔ fromEdgeSet {s(u 0, v 0)} ⊔ fromEdgeSet {s(u 1, v 1)}
  have hJ : pinwheel kept ≤ J := le_sup_left.trans le_sup_left
  have h₀ : J.Adj (u 0) (v 0) := Or.inl (Or.inr ⟨rfl, huv 0 0⟩)
  have h₁ : J.Adj (u 1) (v 1) := Or.inr ⟨rfl, huv 1 1⟩
  exact (hasK7Minor_of_shifted_ordered_ring_cross hJ hkept s a column hcol hfirst h₀ h₁).trans hminor

/-- Reserve the two interiors of a rotated rim cross after a prior
omission. The four cuts are on rim segments. -/
theorem RetainedVanes.hasK7Minor_of_ordered_rim_paths_with_reservations {kept : Set (Fin 52)}
    (B : RetainedVanes S hubs kept) (hkept : keptᶜ.ncard ≤ 1) (s : Fin 2) (a : Fin 52)
    (step pos c : Fin 4 → ℕ) (hstep : ∀ p, step p + 1 < 104)
    (hc : StrictMono c) (hfirst : 23 ≤ c 0)
    (hcoord : ∀ p, c p = step p ∨ (c p = step p + 1 ∧ 0 < pos p))
    (hpos : ∀ ⦃p q⦄, p < q → step p = step q → pos p < pos q)
    (hlen : ∀ p,
      pos p < (S.path (.rim s (evenColumn a + ⟨step p, by have := hstep p; omega⟩))).length)
    {x : Fin 4 → V}
    (hfeet : ∀ p,
      (S.path (.rim s (evenColumn a + ⟨step p, by have := hstep p; omega⟩))).getVert (pos p) = x p)
    (P : ∀ t, G.Walk (x (rimPathStart t)) (x (rimPathStart t + 2))) (hp : ∀ t, (P t).IsPath)
    (hnil : ∀ t, ¬ (P t).Nil)
    (hout : ∀ t, walkInterior (P t) ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support}) : HasK7Minor G := by
  classical
  by_contra hfree
  obtain ⟨_, _, hcount, B', havoid⟩ := exists_retained_vanes_for_cross B hkept hfree
    (fun t => walkInterior (P t)) hout (fun t => walk_interior_connected (P t) (hp t) (hnil t))
  exact hfree (B'.hasK7Minor_of_ordered_rim_paths hcount s a step pos c hstep hc hfirst
    hcoord (fun _ _ hlt he => hpos hlt he) hlen hfeet P hp hout hpair havoid)

/-- Only the two path interiors can require a vane omission when the
cuts all lie on a rim. -/
theorem hasK7Minor_of_ordered_rim_paths
    (M : FeasibleMould S hubs) (hn : ¬ United M) (s : Fin 2) (a : Fin 52)
    (step pos c : Fin 4 → ℕ) (hstep : ∀ p, step p + 1 < 104)
    (hc : StrictMono c) (hfirst : 23 ≤ c 0)
    (hcoord : ∀ p, c p = step p ∨ (c p = step p + 1 ∧ 0 < pos p))
    (hpos : ∀ ⦃p q⦄, p < q → step p = step q → pos p < pos q)
    (hlen : ∀ p,
      pos p < (S.path (.rim s (evenColumn a + ⟨step p, by have := hstep p; omega⟩))).length)
    {x : Fin 4 → V}
    (hfeet : ∀ p,
      (S.path (.rim s (evenColumn a + ⟨step p, by have := hstep p; omega⟩))).getVert (pos p) = x p)
    (P : ∀ t, G.Walk (x (rimPathStart t)) (x (rimPathStart t + 2))) (hp : ∀ t, (P t).IsPath)
    (hnil : ∀ t, ¬ (P t).Nil)
    (hout : ∀ t, walkInterior (P t) ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hpair : Disjoint {z | z ∈ (P 0).support} {z | z ∈ (P 1).support}) : HasK7Minor G := by
  classical
  obtain ⟨omitted, hom, hav⟩ := exists_omitted_vanes M hn (fun t => walkInterior (P t))
    hout (fun t => walk_interior_connected (P t) (hp t) (hnil t))
  let kept : Set (Fin 52) := (↑omitted : Set (Fin 52))ᶜ
  have hkept : keptᶜ.ncard ≤ 3 := by
    rw [show keptᶜ = (↑omitted : Set (Fin 52)) from compl_compl _, ncard_coe_finset]
    omega
  let B (i : kept) : VaneBag M i.val := Classical.choice (exists_vaneBag M i.val)
  exact (RetainedVanes.ofCast M B).hasK7Minor_of_ordered_rim_paths hkept s a step pos c hstep hc hfirst
    hcoord (fun _ _ hlt he => hpos hlt he) hlen hfeet P hp hout hpair
    (fun t i => (hav i.val i.property t).mono_right (B i).located)

end Paper2.ExtNT2016
