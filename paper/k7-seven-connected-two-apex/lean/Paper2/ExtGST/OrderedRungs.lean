module

public import Paper2.ExtGST.SectorGeometry

@[expose] public section

namespace Paper2.ExtGST

open Set GraphMinor Surface

theorem ordered_feet_in_arc {α : Type} [Fintype α] {F : Set ℂ}
    (hF : IsOArc F) {a : α → ℂ} (ha : ∀ t, a t ∈ F) (hi : Function.Injective a)
    {m : ℕ} (hm : 2 * m + 2 ≤ Fintype.card α) :
    ∃ (g : unitInterval → ℂ) (_ : IsArcMap g) (r : Fin m → α) (c : Fin m → unitInterval)
      (z : α), range g ⊆ F ∧ StrictMono c ∧ (∀ t, g (c t) = a (r t)) ∧
      (∀ t, 0 < c t) ∧ g 0 = a z := by
  classical
  obtain ⟨φ⟩ := hF
  have hcard : 1 < Fintype.card α := by omega
  obtain ⟨u, v, huv⟩ := (Fintype.one_lt_card_iff_nontrivial.1 hcard).exists_pair_ne
  obtain ⟨f, g, hf, hg, hf0, _, hg0, _, hcov, _⟩ :=
    exists_two_arcs φ (ha u) (ha v) (fun h => huv (hi h))
  let C : Finset α := (Finset.univ.erase u).erase v
  have hC (t : α) : t ∈ C ↔ t ≠ u ∧ t ≠ v := by
    simp [C, and_comm]
  have hCcard : C.card = Fintype.card α - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  have hSelect (e : unitInterval → ℂ) (he : IsArcMap e) (heF : range e ⊆ F)
      (D : Finset α) (hD : m ≤ D.card) (hd : ∀ x ∈ D, x ∈ C ∧ a x ∈ range e)
      (h0 : e 0 = a u) :
      ∃ (g : unitInterval → ℂ) (_ : IsArcMap g) (r : Fin m → α) (c : Fin m → unitInterval)
        (z : α), range g ⊆ F ∧ StrictMono c ∧ (∀ t, g (c t) = a (r t)) ∧
        (∀ t, 0 < c t) ∧ g 0 = a z := by
    obtain ⟨D', hD'D, hD'⟩ := Finset.exists_subset_card_eq hD
    have hs (x : D') : ∃ t, e t = a x := (hd x (hD'D x.property)).2
    choose pos hpos using hs
    have hp : Function.Injective pos := by
      intro x y hxy
      exact Subtype.ext (hi ((hpos x).symm.trans ((congrArg e hxy).trans (hpos y))))
    let T := Finset.univ.map ⟨pos, hp⟩
    have hT : T.card = m := by simpa [T] using hD'
    let c := T.orderEmbOfFin hT
    have hex (j : Fin m) : ∃ x : D', pos x = c j := by
      obtain ⟨x, _, hx⟩ := Finset.mem_map.1 (T.orderEmbOfFin_mem hT j)
      exact ⟨x, hx⟩
    choose x hx using hex
    have hceq (j) : e (c j) = a (x j) := (congrArg e (hx j)).symm.trans (hpos (x j))
    refine ⟨e, he, fun j => x j, c, u, heF, c.strictMono, hceq, ?_, h0⟩
    intro j
    apply lt_of_le_of_ne unitInterval.nonneg'
    intro h
    exact ((hC (x j)).1 (hd _ (hD'D (x j).property)).1).1
      (hi ((hceq j).symm.trans ((congrArg e h.symm).trans h0)))
  have hsum := C.card_filter_add_card_filter_not (fun t => a t ∈ range f)
  by_cases hfcount : m ≤ (C.filter fun t => a t ∈ range f).card
  · exact hSelect f hf (hcov ▸ subset_union_left) _ hfcount
      (fun _ hx => Finset.mem_filter.1 hx) hf0
  · have hgcount : m ≤ (C.filter fun t => a t ∉ range f).card := by omega
    exact hSelect g hg (hcov ▸ subset_union_right) _ hgcount
      (fun t ht => ⟨(Finset.mem_filter.1 ht).1,
        (show a t ∈ range f ∪ range g from hcov.symm ▸ ha t).resolve_left
          (Finset.mem_filter.1 ht).2⟩) hg0

/-- A subinterval of a parametrised rim arc is a line with the prescribed ends. -/
theorem interval_line {f : unitInterval → ℂ} (hf : IsArcMap f)
    {s t : unitInterval} (hst : s < t) :
    IsLineWithEnds (f '' Icc s t) (f s) (f t) := by
  have h := (isArcMap_pieceA hf s.property.1 (show (s : ℝ) < t from hst) t.property.2).isLineWithEnds
  rw [range_pieceA f s.property.1 (show (s : ℝ) ≤ t from hst.le) t.property.2,
    pieceA_zero, pieceA_one, extI_coe, extI_coe] at h
  have heq : extI f '' Icc (s : ℝ) (t : ℝ) = f '' Icc s t := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨s.property.1.trans hx.1, hx.2.trans t.property.2⟩
      exact ⟨⟨x, hx'⟩, hx, (extI_of_mem f hx').symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, extI_coe f x⟩
  exact heq ▸ h

namespace RungBand

variable {α : Type} {L : α → Set ℂ} {F I : Set ℂ} {B : RungBand L F I}

/-- The prescribed angular interval is the outer arc of one of the two
sectors between the rungs at its ends. -/
theorem interval_sector {f : unitInterval → ℂ} (hf : IsArcMap f) (hfF : range f ⊆ F)
    {r s : α} (K : B.Partition r s) {x y : unitInterval} (hxy : x < y)
    (hx : f x = B.outerEnd r) (hy : f y = B.outerEnd s) :
    ∃ k, K.outerArc k = f '' Icc x y := by
  have hl := interval_line hf hxy
  have hSub : f '' Icc x y ⊆ K.outerArc false ∪ K.outerArc true :=
    K.outer_cover.symm ▸ (image_subset_range _ _).trans hfF
  rcases line_eq_of_split_rim (K.outer_line false) (K.outer_line true) K.outer_meet
    (hx ▸ hy ▸ hl) hSub with H | H
  · exact ⟨false, H.symm⟩
  · exact ⟨true, H.symm⟩

end RungBand

end Paper2.ExtGST
