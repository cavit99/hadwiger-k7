module

public import Paper2.ExtGST.RungBand

@[expose] public section

namespace Paper2.ExtGST

open Set GraphMinor Surface

namespace RungBand

variable {α : Type} {L : α → Set ℂ} {F I : Set ℂ} {r s t : α}

theorem outerEnd_unique {B : RungBand L F I} (K : B.Partition r s)
    (htr : t ≠ r) (hts : t ≠ s) {k l : Bool}
    (hk : B.outerEnd t ∈ K.outerArc k) (hl : B.outerEnd t ∈ K.outerArc l) : k = l := by
  by_contra hne
  have hm : B.outerEnd t ∈ ({B.outerEnd r, B.outerEnd s} : Set ℂ) := by
    cases k <;> cases l
    · exact (hne rfl).elim
    · exact K.outer_meet ⟨hk, hl⟩
    · exact K.outer_meet ⟨hl, hk⟩
    · exact (hne rfl).elim
  exact hm.elim (fun h => htr (B.outerEnd_injective h)) (fun h => hts (B.outerEnd_injective h))

theorem openRung_subset_of_outerEnd {B : RungBand L F I} (K : B.Partition r s)
    (htr : t ≠ r) (hts : t ≠ s) {k : Bool} (hk : B.outerEnd t ∈ K.outerArc k) :
    B.openRung t ⊆ Surface.inner (K.boundary k) := by
  obtain ⟨l, hl, hEnd, _⟩ := B.rung_sector K htr hts
  exact outerEnd_unique K htr hts hEnd hk ▸ hl

/-- A narrower band retains the sector assignment of each rail when two
reference rungs place witnesses on both sides. -/
theorem transfer_partition {F' I' : Set ℂ}
    {B : RungBand L F I} {B' : RungBand L F' I'} (K : B.Partition r s)
    (K' : B'.Partition r s) (hOuter : closedInner F' ⊆ Surface.inner F)
    (hInner : closedInner I ⊆ Surface.inner I')
    (hBoth : ∀ k, ∃ t, t ≠ r ∧ t ≠ s ∧ B.outerEnd t ∈ K.outerArc k) :
    ∃ e : Bool → Bool, Function.Injective e ∧
      ∀ k, Surface.inner (K'.boundary (e k)) ⊆ Surface.inner (K.boundary k) ∧
        ∀ t, t ≠ r → t ≠ s → B.outerEnd t ∈ K.outerArc k →
          B'.outerEnd t ∈ K'.outerArc (e k) ∧ B'.innerEnd t ∈ K'.innerArc (e k) := by
  classical
  have hBand : Surface.inner F' \ closedInner I' ⊆ Surface.inner F \ closedInner I :=
    fun _ hx => ⟨hOuter (Or.inl hx.1), fun hi => hx.2 (Or.inl (hInner hi))⟩
  have hRung (t) : B'.openRung t ⊆ B.openRung t := by
    rw [B'.openRung_eq, B.openRung_eq]
    exact inter_subset_inter_right _ hBand
  have hMap (k : Bool) : ∃ l, Surface.inner (K'.boundary k) ⊆ Surface.inner (K.boundary l) := by
    obtain ⟨φ⟩ := K'.boundary_jordan k
    apply K.preconnected_lies_in_sector (isJordanParts φ).isConnected_inner.isPreconnected
    intro x hx
    have ho := K'.inside_subset k hx
    have hX : x ∈ Surface.inner F' \ closedInner I' := ⟨ho.1, fun h => ho.2 (Or.inl (Or.inl h))⟩
    refine ⟨(hBand hX).1, ?_⟩
    rintro ((hi | hr) | hs)
    · exact (hBand hX).2 hi
    · exact ho.2 (Or.inl (Or.inr (B'.covers r ⟨B.arc_subset r hr, hX⟩)))
    · exact ho.2 (Or.inr (B'.covers s ⟨B.arc_subset s hs, hX⟩))
  choose f hf using hMap
  have hRel {k l : Bool} {t : α} (ht : B.outerEnd t ∈ K.outerArc k)
      (htr : t ≠ r) (hts : t ≠ s) (hl : B'.openRung t ⊆ Surface.inner (K'.boundary l)) : f l = k := by
    by_contra hn
    obtain ⟨x, hx⟩ := B'.openRung_nonempty t
    exact disjoint_left.1 (K.disjoint_inside hn) (hf l (hl hx))
      (openRung_subset_of_outerEnd K htr hts ht (hRung t hx))
  have hSurj : Function.Surjective f := by
    intro k
    obtain ⟨t, htr, hts, ht⟩ := hBoth k
    obtain ⟨l, hl, _, _⟩ := B'.rung_sector K' htr hts
    exact ⟨l, hRel ht htr hts hl⟩
  have hInj := Finite.injective_iff_surjective.mpr hSurj
  let e := (Equiv.ofBijective f ⟨hInj, hSurj⟩).symm
  have he (k) : f (e k) = k := e.symm_apply_apply k
  refine ⟨e, e.injective, fun k => ⟨?_, ?_⟩⟩
  · have h := hf (e k)
    rw [he k] at h
    exact h
  · intro t htr hts ht
    obtain ⟨l, hl, ho, hi⟩ := B'.rung_sector K' htr hts
    have hle : l = e k := hInj ((hRel ht htr hts hl).trans (he k).symm)
    exact hle ▸ ⟨ho, hi⟩

end RungBand

end Paper2.ExtGST
