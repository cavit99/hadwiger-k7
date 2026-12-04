module

public import Paper2.ExtGST.OrderedRungs

@[expose] public section

namespace Paper2.ExtGST

open Set GraphMinor Surface

private def block (h : ℕ) (b : Bool) : ℕ := if b then 2 * h + 1 else 0

private def leftRail {h : ℕ} (b : Bool) (i : Fin h) : Fin (4 * h + 2) :=
  ⟨block h b + (h - 1 - i.val), by cases b <;> simp [block] <;> omega⟩

private def rightRail {h : ℕ} (b : Bool) (i : Fin h) : Fin (4 * h + 2) :=
  ⟨block h b + h + 1 + i.val, by cases b <;> simp [block] <;> omega⟩

private def middleRail (h : ℕ) (b : Bool) : Fin (4 * h + 2) :=
  ⟨block h b + h, by cases b <;> simp [block] <;> omega⟩

private theorem bool_eq_not_of_ne : ∀ a b : Bool, a ≠ b → a = !b := by decide

set_option maxHeartbeats 1000000 in
/-- A reference band and successively narrower bands give two nests.
Together, their innermost interiors cover the innermost open band. -/
theorem nests_in_rungBands {α : Type} [Fintype α] {L : α → Set ℂ}
    {h : ℕ} (hh : 0 < h) (hCount : 8 * h + 6 ≤ Fintype.card α)
    {F₀ I₀ : Set ℂ} (B₀ : RungBand L F₀ I₀) {F I : Fin h → Set ℂ}
    (B : ∀ i, RungBand L (F i) (I i))
    (hrefF : ∀ i, closedInner (F i) ⊆ Surface.inner F₀)
    (hrefI : ∀ i, closedInner I₀ ⊆ Surface.inner (I i))
    (hF : ∀ i j, i < j → closedInner (F j) ⊆ Surface.inner (F i))
    (hI : ∀ i j, i < j → closedInner (I i) ⊆ Surface.inner (I j))
    {x : ℂ} (hx : x ∈ Surface.inner (F ⟨h - 1, by omega⟩) \ closedInner (I ⟨h - 1, by omega⟩)) :
    ∃ C : Fin h → Set ℂ,
      (∀ i, IsOArc (C i) ∧ C i ⊆ F i ∪ I i ∪ ⋃ t, L t ∧
        closedInner (C i) ⊆ closedInner (F i) \ Surface.inner (I i)) ∧
      (∀ i j, i < j → closedInner (C j) ⊆ Surface.inner (C i)) ∧
      x ∈ Surface.inner (C ⟨h - 1, by omega⟩) := by
  classical
  obtain ⟨g, hg, r, c, z, hgF, hc, hPos, hc0, hz⟩ :=
    ordered_feet_in_arc B₀.outer_jordan B₀.outer_mem B₀.outerEnd_injective
      (m := 4 * h + 2) (by omega : 2 * (4 * h + 2) + 2 ≤ _)
  have hr : Function.Injective r := by
    intro i j he
    exact hc.injective (hg.2 ((hPos i).trans (he ▸ (hPos j).symm)))
  have hzOff (t : Fin (4 * h + 2)) : z ≠ r t := by
    intro he
    have eq : (0 : unitInterval) = c t := hg.2 (hz.trans (he ▸ (hPos t).symm))
    exact (hc0 t).ne eq
  let a (b : Bool) (i : Fin h) := leftRail b i
  let d (b : Bool) (i : Fin h) := rightRail b i
  have had (b : Bool) (i : Fin h) : a b i < d b i := by
    change block h b + (h - 1 - i.val) < block h b + h + 1 + i.val
    omega
  have heq (b : Bool) (i : Fin h) : r (a b i) ≠ r (d b i) :=
    fun h' => (had b i).ne (hr h')
  let J b i := Classical.choice (B₀.partition_nonempty (heq b i))
  let K b i := Classical.choice ((B i).partition_nonempty (heq b i))
  have hAngular (b : Bool) (i : Fin h) :
      ∃ k, (J b i).outerArc k = g '' Icc (c (a b i)) (c (d b i)) :=
    RungBand.interval_sector hg hgF (J b i) (hc (had b i)) (hPos _) (hPos _)
  choose o ho using hAngular
  have hPosI (b : Bool) (i : Fin h) (t : Fin (4 * h + 2)) :
      B₀.outerEnd (r t) ∈ (J b i).outerArc (o b i) ↔ a b i ≤ t ∧ t ≤ d b i := by
    rw [ho, ← hPos t]
    constructor
    · rintro ⟨y, hy, he⟩
      have eq := hg.2 he
      exact ⟨hc.le_iff_le.mp (eq ▸ hy.1), hc.le_iff_le.mp (eq ▸ hy.2)⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨c t, ⟨hc.monotone hy, hc.monotone hy'⟩, rfl⟩
  have hComplement (b : Bool) (i : Fin h) {t : α}
      (ht : B₀.outerEnd t ∉ (J b i).outerArc (o b i)) :
      B₀.outerEnd t ∈ (J b i).outerArc (!(o b i)) := by
    have hm : B₀.outerEnd t ∈ (J b i).outerArc false ∪ (J b i).outerArc true :=
      (J b i).outer_cover.symm ▸ B₀.outer_mem t
    generalize o b i = k at ht ⊢
    cases k
    · exact hm.resolve_left ht
    · exact hm.resolve_right ht
  have hzSide (b : Bool) (i : Fin h) : B₀.outerEnd z ∈ (J b i).outerArc (!(o b i)) := by
    apply hComplement
    rw [ho, ← hz]
    rintro ⟨y, hy, he⟩
    exact (hc0 (a b i)).not_ge ((hg.2 he) ▸ hy.1)
  have hmLt (b : Bool) (i : Fin h) : a b i < middleRail h b ∧ middleRail h b < d b i := by
    change block h b + (h - 1 - i.val) < block h b + h ∧
      block h b + h < block h b + h + 1 + i.val
    omega
  have hBoth (b : Bool) (i : Fin h) (k : Bool) :
      ∃ t, t ≠ r (a b i) ∧ t ≠ r (d b i) ∧ B₀.outerEnd t ∈ (J b i).outerArc k := by
    rcases eq_or_ne k (o b i) with rfl | hk
    · have hm := hmLt b i
      exact ⟨r (middleRail h b), fun h' => hm.1.ne (hr h').symm,
        fun h' => hm.2.ne (hr h'), (hPosI _ _ _).2 ⟨hm.1.le, hm.2.le⟩⟩
    · have he := bool_eq_not_of_ne k (o b i) hk
      exact ⟨z, hzOff _, hzOff _, he.symm ▸ hzSide b i⟩
  have hTransfer (b : Bool) (i : Fin h) := RungBand.transfer_partition (J b i) (K b i)
    (hrefF i) (hrefI i) (hBoth b i)
  choose e he hReg using hTransfer
  let small b i := e b i (o b i)
  let large b i := e b i (!(o b i))
  have hSwap (b : Bool) (i : Fin h) : Bool.not (large b i) = small b i := by
    have hne : small b i ≠ large b i := fun h' => (Bool.not_ne_self (o b i)) ((he b i h').symm)
    exact (bool_eq_not_of_ne _ _ hne).symm
  have hzIn (b : Bool) (i : Fin h) :
      (B i).openRung z ⊆ Surface.inner ((K b i).boundary (large b i)) :=
    RungBand.openRung_subset_of_outerEnd (K b i) (hzOff _) (hzOff _)
      ((hReg b i (!(o b i))).2 z (hzOff _) (hzOff _) (hzSide b i)).1
  have hNest (b : Bool) (i j : Fin h) (hij : i < j) :
      closedInner ((K b j).boundary (large b j)) ⊆ Surface.inner ((K b i).boundary (large b i)) := by
    apply RungBand.nested_sectors (K b i) (K b j) (hF i j hij) (hI i j hij)
    · intro t ht
      have hlt : a b j < a b i ∧ d b i < d b j := by
        change block h b + (h - 1 - j.val) < block h b + (h - 1 - i.val) ∧
          block h b + h + 1 + i.val < block h b + h + 1 + j.val
        change i.val < j.val at hij
        omega
      have hmem (w : Fin (4 * h + 2)) (ha : a b j < w) (hd : w < d b j) :
          r w ≠ r (a b j) ∧ r w ≠ r (d b j) ∧
            (B j).outerEnd (r w) ∈ (K b j).outerArc (!(large b j)) ∧
            (B j).innerEnd (r w) ∈ (K b j).innerArc (!(large b j)) := by
        have hne₁ : r w ≠ r (a b j) := fun h' => ha.ne (hr h').symm
        have hne₂ : r w ≠ r (d b j) := fun h' => hd.ne (hr h')
        rw [hSwap]
        exact ⟨hne₁, hne₂, (hReg b j (o b j)).2 _ hne₁ hne₂ ((hPosI _ _ _).2 ⟨ha.le, hd.le⟩)⟩
      rcases ht with ht | ht
      · exact ht.symm ▸ hmem _ hlt.1 ((had b i).trans hlt.2)
      · exact ht.symm ▸ hmem _ (hlt.1.trans (had b i)) hlt.2
    · obtain ⟨y, hy⟩ := (B j).openRung_nonempty z
      have hsub : (B j).openRung z ⊆ (B i).openRung z := by
        rw [(B i).openRung_eq, (B j).openRung_eq]
        exact fun _ hw => ⟨hw.1, hF i j hij (Or.inl hw.2.1),
          fun hc' => hw.2.2 (Or.inl (hI i j hij hc'))⟩
      exact ⟨y, hzIn b i (hsub hy), hzIn b j hy⟩
  let last : Fin h := ⟨h - 1, by omega⟩
  have hApart (b : Bool) (w : Fin (4 * h + 2))
      (hw : a b last ≤ w ∧ w ≤ d b last) :
      r w ≠ r (a (!b) last) ∧ r w ≠ r (d (!b) last) ∧
        (B last).outerEnd (r w) ∈ (K (!b) last).outerArc (!(small (!b) last)) ∧
        (B last).innerEnd (r w) ∈ (K (!b) last).innerArc (!(small (!b) last)) := by
    have hDiff : w < a (!b) last ∨ d (!b) last < w := by
      cases b
      · left
        have hw' := hw.2
        change w.val ≤ block h false + h + 1 + last.val at hw'
        change w.val < block h true + (h - 1 - last.val)
        simp [block] at hw' ⊢
        omega
      · right
        have hw' := hw.1
        change block h true + (h - 1 - last.val) ≤ w.val at hw'
        change block h false + h + 1 + last.val < w.val
        simp [block] at hw' ⊢
        omega
    have hna : r w ≠ r (a (!b) last) := fun ht =>
      hDiff.elim (fun h' => h'.ne (hr ht))
        (fun h' => ((had (!b) last).trans h').ne (hr ht).symm)
    have hnd : r w ≠ r (d (!b) last) := fun ht =>
      hDiff.elim (fun h' => (h'.trans (had (!b) last)).ne (hr ht))
        (fun h' => h'.ne (hr ht).symm)
    have hout : B₀.outerEnd (r w) ∈ (J (!b) last).outerArc (!(o (!b) last)) := by
      apply hComplement
      rw [hPosI]
      exact fun hw' => hDiff.elim (fun h' => h'.not_ge hw'.1) (fun h' => h'.not_ge hw'.2)
    have hs : Bool.not (small (!b) last) = large (!b) last := by
      rw [← hSwap (!b) last, Bool.not_not]
    rw [hs]
    exact ⟨hna, hnd, (hReg (!b) last (!(o (!b) last))).2 _ hna hnd hout⟩
  have hSmall : Disjoint (closedInner ((K false last).boundary (small false last)))
      (closedInner ((K true last).boundary (small true last))) := by
    apply RungBand.disjoint_sectors
    · intro t ht
      rcases ht with heq' | heq'
      · exact heq'.symm ▸ hApart false _ ⟨le_rfl, (had false last).le⟩
      · exact heq'.symm ▸ hApart false _ ⟨(had false last).le, le_rfl⟩
    · intro t ht
      rcases ht with heq' | heq'
      · exact heq'.symm ▸ hApart true _ ⟨le_rfl, (had true last).le⟩
      · exact heq'.symm ▸ hApart true _ ⟨(had true last).le, le_rfl⟩
  have hIn (b : Bool) (hOff : x ∉ closedInner ((K b last).boundary (small b last))) :
      x ∈ Surface.inner ((K b last).boundary (large b last)) := by
    have h := (K b last).inside_cover ▸ (show x ∈ Surface.inner (F last) \
        (closedInner (I last) ∪ (B last).arc (r (a b last)) ∪ (B last).arc (r (d b last))) by
      refine ⟨hx.1, ?_⟩
      rintro ((hh' | h') | h')
      · exact hx.2 hh'
      · exact hOff (Or.inr (Or.inr (Or.inl (Or.inl h'))))
      · exact hOff (Or.inr (Or.inr (Or.inr h'))))
    rw [← hSwap b last] at hOff
    generalize large b last = k at hOff ⊢
    cases k
    · exact h.resolve_right fun h' => hOff (Or.inl h')
    · exact h.resolve_left fun h' => hOff (Or.inl h')
  have hChoose : ∃ b, x ∈ Surface.inner ((K b last).boundary (large b last)) := by
    by_cases hf : x ∈ closedInner ((K false last).boundary (small false last))
    · exact ⟨true, hIn true (disjoint_left.1 hSmall hf)⟩
    · exact ⟨false, hIn false hf⟩
  obtain ⟨b, hb⟩ := hChoose
  refine ⟨fun i => (K b i).boundary (large b i), ?_, hNest b, hb⟩
  intro i
  refine ⟨(K b i).boundary_jordan _, ((K b i).boundary_subset _).trans ?_,
    RungBand.closedDomain_in_closedBand (K b i) _⟩
  rintro y ((hy | hy) | hy)
  · exact Or.inl hy
  · exact Or.inr (mem_iUnion.2 ⟨_, (B i).arc_subset _ hy⟩)
  · exact Or.inr (mem_iUnion.2 ⟨_, (B i).arc_subset _ hy⟩)

end Paper2.ExtGST
