module

public import Paper2.ExtKNTW18Leaps.BandSplice
import GraphMinor.GM09.Section10e
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09

/-- Assign each piece of a band to a new slot. The first order condition
compares pieces meeting both banks. The second prevents a piece
without a new foot from enclosing another piece's old port. -/
theorem exists_ordered_band_blocks {ι : Type} {p q : ℕ}
    (old : ι → Set (Fin (p + 1))) (new : ι → Set (Fin (q + 1)))
    (hone : ∀ C i j, i ∈ new C → j ∈ new C → i = j)
    (horder : ∀ {C D i j x y}, C ≠ D → i ∈ new C → j ∈ new D → i < j →
      x ∈ old C → y ∈ old D → x ≤ y)
    (hskip : ∀ {C D x y z}, C ≠ D → new C = ∅ → (new D).Nonempty →
      x ∈ old C → z ∈ old C → y ∈ old D → x < y → y < z → False) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (home : ι → Fin (q + 1)),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧
      (∀ C i, i ∈ new C → home C = i) ∧
      ∀ C j, j ∈ old C → j ≤ b (home C) ∧ ∀ k < home C, b k ≤ j := by
  classical
  let reaches (i : Fin (q + 1)) (x : Fin (p + 1)) :=
    ∃ C k, k ≤ i ∧ k ∈ new C ∧ x ∈ old C
  let F (i : Fin (q + 1)) :=
    insert 0 (Finset.univ.filter fun x => i = Fin.last q ∨ reaches i x)
  have hF (i : Fin (q + 1)) : (F i).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let b (i : Fin (q + 1)) := (F i).max' (hF i)
  have hmem (i : Fin (q + 1)) (x : Fin (p + 1)) :
      x ∈ F i ↔ x = 0 ∨ i = Fin.last q ∨ reaches i x := by simp [F]
  have hb (i : Fin (q + 1)) : b i ∈ F i := (F i).max'_mem (hF i)
  have hbound {i : Fin (q + 1)} {x : Fin (p + 1)} (hx : x ∈ F i) : x ≤ b i :=
    (F i).le_max' x hx
  have hlast : b (Fin.last q) = Fin.last p :=
    le_antisymm (Fin.le_last _) (hbound ((hmem _ _).mpr (Or.inr (Or.inl rfl))))
  have hmono : Monotone b := by
    intro i i' hii
    apply hbound
    rcases (hmem _ _).mp (hb i) with h | h | ⟨C, k, hki, hC, hx⟩
    · exact (hmem _ _).mpr (Or.inl h)
    · have hi' : i' = Fin.last q := le_antisymm (Fin.le_last _) (h ▸ hii)
      exact (hmem _ _).mpr (Or.inr (Or.inl hi'))
    · exact (hmem _ _).mpr (Or.inr (Or.inr ⟨C, k, hki.trans hii, hC, hx⟩))
  have hhome (C : ι) :
      ∃ i, (∀ j ∈ new C, i = j) ∧
        ∀ x ∈ old C, x ≤ b i ∧ ∀ k < i, b k ≤ x := by
    rcases (new C).eq_empty_or_nonempty with hC | ⟨i, hi⟩
    · rcases (old C).eq_empty_or_nonempty with hL | hL
      · simp [hC, hL]
      · let L := (toFinite (old C)).toFinset
        have hLm (x : Fin (p + 1)) : x ∈ L ↔ x ∈ old C := Finite.mem_toFinset _
        have hLn : L.Nonempty := by
          obtain ⟨x, hx⟩ := hL
          exact ⟨x, (hLm _).mpr hx⟩
        let z := L.max' hLn
        have hz : z ∈ old C := (hLm _).mp (L.max'_mem hLn)
        let A := Finset.univ.filter fun i => z ≤ b i
        have hA : A.Nonempty := ⟨Fin.last q, by simp [A, hlast, Fin.le_last]⟩
        let i := A.min' hA
        have hi : z ≤ b i := (Finset.mem_filter.mp (A.min'_mem hA)).2
        refine ⟨i, by simp [hC], fun x hx => ⟨(L.le_max' _ ((hLm _).mpr hx)).trans hi, ?_⟩⟩
        intro k hk
        by_contra! hbk
        have hkz : b k < z := by
          by_contra! he
          exact hk.not_ge (A.min'_le k (by simpa [A] using he))
        rcases (hmem _ _).mp (hb k) with h | h | ⟨D, l, _, hl, hD⟩
        · exact (Fin.zero_le x).not_gt (h ▸ hbk)
        · exact (Fin.le_last i).not_gt (h ▸ hk)
        · have hne : C ≠ D := fun he => by simp [← he, hC] at hl
          exact hskip hne hC ⟨l, hl⟩ hx hz hD hbk hkz
    · refine ⟨i, fun j hj => hone C i j hi hj, fun x hx => ⟨?_, ?_⟩⟩
      · exact hbound ((hmem _ _).mpr (Or.inr (Or.inr ⟨C, i, le_rfl, hi, hx⟩)))
      · intro k hk
        rcases (hmem _ _).mp (hb k) with h | h | ⟨D, j, hj, hD, hy⟩
        · exact h.symm ▸ Fin.zero_le x
        · exact ((Fin.le_last i).not_gt (h ▸ hk)).elim
        · have hji := hj.trans_lt hk
          have hne : D ≠ C := fun he => hji.ne (hone C j i (he ▸ hD) hi)
          exact horder hne hD hi hji hy hx
  choose home hnew hold using hhome
  exact ⟨b, home, hmono, hlast, hnew, hold⟩


variable {V E ι : Type} {S : Society V E}

/-- Contacts of disjoint interior pieces cannot alternate along a rural
boundary. The support condition also permits an edge between two
boundary vertices as a piece with empty interior. -/
theorem no_crossing_piece_contacts (hr : S.IsRuralSociety)
    {inside feet : ι → Set V} (hf : ∀ C, feet C ⊆ S.Ω.bar)
    (hi : ∀ C, Disjoint (inside C) S.Ω.bar)
    (hd : Pairwise fun C D => Disjoint (inside C) (inside D))
    (hp : ∀ C ⦃a b⦄, a ∈ feet C → b ∈ feet C → a ≠ b →
      ∃ P, IsGraphPathWithEnds S.G P a b ∧ V(P) ⊆ inside C ∪ {a, b})
    {C D : ι} (hCD : C ≠ D) {a b c d : V}
    (ha : a ∈ feet C) (hb : b ∈ feet C) (hc : c ∈ feet D) (hd' : d ∈ feet D)
    (hab : a ≠ b) (hcd : c ≠ d) (hends : Disjoint ({a, b} : Set V) {c, d}) :
    ¬ S.Ω.Crosses a b c d := by
  intro h
  obtain ⟨P, hP, hVP⟩ := hp C ha hb hab
  obtain ⟨Q, hQ, hVQ⟩ := hp D hc hd' hcd
  obtain ⟨_, _, _, hR⟩ := hr
  apply not_omegaPathsCross_of_isRural hR (P₁ := P) (P₂ := Q)
  have hdis : Disjoint (inside C ∪ {a, b}) (inside D ∪ {c, d}) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hd hCD,
      (hi C).mono_right (pair_subset (hf D hc) (hf D hd'))⟩,
      disjoint_union_right.mpr ⟨(hi D).symm.mono_left (pair_subset (hf C ha) (hf C hb)), hends⟩⟩
  exact ⟨hdis.mono hVP hVQ, a, b, c, d, ⟨hP, hab, hf C ha, hf C hb⟩, ⟨hQ, hcd, hf D hc, hf D hd'⟩, h⟩

/-- In a rural band, the contact order of separate pieces implies the
monotone block assignment. The crossing hypotheses describe the two
banks in opposite orders on the boundary of the disc. -/
theorem planar_band_has_ordered_blocks {p q : ℕ} (hr : S.IsRuralSociety)
    (s : Fin (p + 1) → V) (r : Fin (q + 1) → V) (hs : Function.Injective s)
    (hcommon : ∀ j i, s j = r i → (j = 0 ∧ i = 0) ∨ (j = Fin.last p ∧ i = Fin.last q))
    {inside feet : ι → Set V} (hf : ∀ C, feet C ⊆ S.Ω.bar)
    (hi : ∀ C, Disjoint (inside C) S.Ω.bar)
    (hd : Pairwise fun C D => Disjoint (inside C) (inside D))
    (hp : ∀ C ⦃a b⦄, a ∈ feet C → b ∈ feet C → a ≠ b →
      ∃ P, IsGraphPathWithEnds S.G P a b ∧ V(P) ⊆ inside C ∪ {a, b})
    (hone : ∀ C i j, r i ∈ feet C → r j ∈ feet C → i = j)
    (hrinj : Function.Injective r)
    (hcross₁ : ∀ {i j x y}, i < j → y < x →
      Disjoint ({r i, s x} : Set V) {r j, s y} → S.Ω.Crosses (r i) (s x) (r j) (s y))
    (hcross₂ : ∀ {i x y z}, x < y → y < z →
      Disjoint ({s x, s z} : Set V) {r i, s y} → S.Ω.Crosses (s x) (s z) (r i) (s y)) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (home : ι → Fin (q + 1)),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧
      (∀ C i, r i ∈ feet C → home C = i) ∧
      ∀ C j, s j ∈ feet C → j ≤ b (home C) ∧ ∀ k < home C, b k ≤ j := by
  apply exists_ordered_band_blocks (fun C => s ⁻¹' feet C) (fun C => r ⁻¹' feet C) hone
  · intro C D i j x y hCD hi' hj hij hx hy
    by_contra! hxy
    have hix : r i ≠ s x := by
      intro he
      rcases hcommon x i he.symm with ⟨he, _⟩ | ⟨_, he⟩
      · exact (Fin.zero_le y).not_gt (he ▸ hxy)
      · exact (Fin.le_last j).not_gt (he ▸ hij)
    have hjy : r j ≠ s y := by
      intro he
      rcases hcommon y j he.symm with ⟨_, he⟩ | ⟨he, _⟩
      · exact (Fin.zero_le i).not_gt (he ▸ hij)
      · exact (Fin.le_last x).not_gt (he ▸ hxy)
    have hiy : r i ≠ s y := fun he => hij.ne (hone D i j (he.symm ▸ hy) hj)
    have hjx : s x ≠ r j := fun he => hij.ne (hone C i j hi' (he ▸ hx))
    have hh : Disjoint ({r i, s x} : Set V) {r j, s y} := by
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨⟨hrinj.ne hij.ne, hiy⟩, hjx, hs.ne hxy.ne.symm⟩
    exact no_crossing_piece_contacts hr hf hi hd hp hCD hi' hx hj hy hix hjy hh (hcross₁ hij hxy hh)
  · intro C D x y z hCD hnone hD hx hz hy hxy hyz
    obtain ⟨i, hii⟩ := hD
    have hnot : r i ∉ feet C := by
      change i ∉ r ⁻¹' feet C
      rw [hnone]
      exact notMem_empty _
    have hx' : s x ≠ r i := fun he => hnot (he ▸ hx)
    have hz' : s z ≠ r i := fun he => hnot (he ▸ hz)
    have hy' : r i ≠ s y := by
      intro he
      rcases hcommon y i he.symm with ⟨he, _⟩ | ⟨he, _⟩
      · exact (Fin.zero_le x).not_gt (he ▸ hxy)
      · exact (Fin.le_last z).not_gt (he ▸ hyz)
    have hh : Disjoint ({s x, s z} : Set V) {r i, s y} := by
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨⟨hx', hs.ne hxy.ne⟩, hz', hs.ne hyz.ne.symm⟩
    exact no_crossing_piece_contacts hr hf hi hd hp hCD hx hz hii hy
      (hs.ne (hxy.trans hyz).ne) hy' hh (hcross₂ hxy hyz hh)

end Paper2.ExtKNTW18Leaps
