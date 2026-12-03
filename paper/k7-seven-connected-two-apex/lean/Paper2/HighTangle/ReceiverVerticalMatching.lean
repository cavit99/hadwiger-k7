module

public import Paper2.HighTangle.ReceiverShellPlacement

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25

variable {I U V : Type}

private def receiverMatchingLeaves [Finite I] (pt : I ↪ ℂ) :
    PlaneEmbedding (⊥ : SimpleGraph I) univ where
  pt := pt
  line := fun _ _ => ∅
  finite := Set.toFinite _
  injOn := pt.injective.injOn
  line_comm := fun _ _ => rfl
  isLine := fun _ _ _ _ h => h.elim
  inter := fun _ _ _ _ _ _ _ _ h => h.elim
  avoid := fun _ _ _ _ h => h.elim

private theorem receiverMatchingLeaves_U [Finite I] (pt : I ↪ ℂ) :
    (receiverMatchingLeaves pt).U = range pt := by
  ext z
  constructor
  · rintro (⟨i, _, rfl⟩ | hz)
    · exact mem_range_self i
    · obtain ⟨_, _, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨_, _, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨f, _⟩ := mem_iUnion.1 hz
      exact f.elim
  · rintro ⟨i, rfl⟩
    exact Or.inl ⟨i, mem_univ _, rfl⟩

/-- Attach a family of vertical spokes, each split by a literal leaf
of the collar. All segments have distinct columns, including those
belonging to different catalogue copies. -/
theorem receiver_vertical_matching_drawing [Finite I] [Finite U] [Finite V]
    {G : SimpleGraph U} {K : SimpleGraph V} (d : PlaneEmbedding G univ) (k : PlaneEmbedding K univ)
    (l : I ↪ U) (r : I ↪ V) (x : I ↪ ℝ) (t : I → ℝ) (apart : Disjoint d.U k.U)
    (pLeft : ∀ i, d.pt (l i) = ⟨x i, t i⟩) (pRight : ∀ i, k.pt (r i) = ⟨x i, t i - 1 / 2⟩)
    (clearLeft : ∀ i z, z.re = x i → t i - 1 / 2 ≤ z.im → z.im < t i → z ∉ d.U)
    (clearRight : ∀ i z, z.re = x i → t i - 1 / 2 < z.im → z.im ≤ t i → z ∉ k.U) :
    let C := receiverMatchedSum G (⊥ : SimpleGraph I) l (Equiv.refl _).toEmbedding
    let leaf : I ↪ (U ⊕ I) := ⟨Sum.inr, Sum.inr_injective⟩
    ∃ D : PlaneEmbedding (receiverMatchedSum C K leaf r) univ,
      (∀ u, D.pt (Sum.inl (Sum.inl u)) = d.pt u) ∧
      (∀ u, D.pt (Sum.inr u) = k.pt u) ∧
      (∀ u v, D.line (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) = d.line u v) ∧
      (∀ u v, D.line (Sum.inr u) (Sum.inr v) = k.line u v) := by
  intro C leaf
  let pt : I ↪ ℂ := ⟨fun i => ⟨x i, t i - 1 / 4⟩, fun _ _ h => x.injective (congrArg Complex.re h)⟩
  let m := receiverMatchingLeaves pt
  have mid (i : I) : m.pt i = ⟨x i, t i - 1 / 4⟩ := rfl
  have pm (i : I) : (pt i).re = x i := rfl
  have mU : m.U = range pt := receiverMatchingLeaves_U pt
  have upper {i : I} {z : ℂ} (h : z ∈ segment ℝ (d.pt (l i)) (m.pt i)) :
      z.re = x i ∧ t i - 1 / 4 ≤ z.im ∧ z.im ≤ t i := by
    rw [pLeft, mid] at h
    exact receiver_vertical_segment_coordinates (by linarith) h
  have lower {i : I} {z : ℂ} (h : z ∈ segment ℝ (m.pt i) (k.pt (r i))) :
      z.re = x i ∧ t i - 1 / 2 ≤ z.im ∧ z.im ≤ t i - 1 / 4 := by
    rw [mid, pRight] at h
    exact receiver_vertical_segment_coordinates (by linarith) h
  have leftMid : Disjoint d.U m.U := by
    refine disjoint_left.2 ?_
    intro z hz hm
    obtain ⟨i, rfl⟩ := mU ▸ hm
    exact clearLeft i (pt i) (pm i) (by change t i - 1 / 2 ≤ t i - 1 / 4; linarith)
      (by change t i - 1 / 4 < t i; linarith) hz
  have upperLeft (i : I) : segment ℝ (d.pt (l i)) (m.pt i) ∩ d.U ⊆ {d.pt (l i)} := by
    intro z hz
    obtain ⟨hr, hlo, hhi⟩ := upper hz.1
    have eh : z.im = t i := le_antisymm hhi (le_of_not_gt (fun he =>
      clearLeft i z hr (by linarith) he hz.2))
    rw [mem_singleton_iff, pLeft]
    exact Complex.ext hr eh
  have upperMid (i : I) : segment ℝ (d.pt (l i)) (m.pt i) ∩ m.U ⊆ {m.pt i} := by
    intro z hz
    have hr := (upper hz.1).1
    obtain ⟨j, rfl⟩ := mU ▸ hz.2
    have hij := x.injective ((pm j).symm.trans hr)
    subst j
    exact mem_singleton _
  have apartUpper : Pairwise (fun i j => Disjoint (segment ℝ (d.pt (l i)) (m.pt i))
      (segment ℝ (d.pt (l j)) (m.pt j))) := by
    intro i j h
    exact disjoint_left.2 fun z hi hj =>
      h (x.injective ((upper hi).1.symm.trans (upper hj).1))
  obtain ⟨c, hleft, hmid, lineLeft, _, _, cU⟩ :=
    receiver_matched_sum_drawing d m l (Equiv.refl _).toEmbedding leftMid upperLeft upperMid apartUpper
  have catalogueApart : Disjoint c.U k.U := by
    refine disjoint_left.2 ?_
    intro z hc hk
    rcases cU hc with (hd | hm) | hUpper
    · exact disjoint_left.1 apart hd hk
    · obtain ⟨i, rfl⟩ := mU ▸ hm
      exact clearRight i (pt i) (pm i) (by change t i - 1 / 2 < t i - 1 / 4; linarith)
        (by change t i - 1 / 4 ≤ t i; linarith) hk
    · obtain ⟨i, hz⟩ := mem_iUnion.1 hUpper
      obtain ⟨hr, hlo, hhi⟩ := upper hz
      exact clearRight i z hr (by linarith) hhi hk
  have midPos (i : I) : c.pt (leaf i) = m.pt i := hmid i
  have lower' {i : I} {z : ℂ} (h : z ∈ segment ℝ (c.pt (leaf i)) (k.pt (r i))) :
      z.re = x i ∧ t i - 1 / 2 ≤ z.im ∧ z.im ≤ t i - 1 / 4 := by
    rw [midPos] at h
    exact lower h
  have lowerMid (i : I) : segment ℝ (c.pt (leaf i)) (k.pt (r i)) ∩ c.U ⊆ {c.pt (leaf i)} := by
    intro z hz
    obtain ⟨hr, hlo, hhi⟩ := lower' hz.1
    rcases cU hz.2 with (hd | hm) | hUpper
    · exact (clearLeft i z hr hlo (by linarith) hd).elim
    · obtain ⟨j, rfl⟩ := mU ▸ hm
      have hij := x.injective ((pm j).symm.trans hr)
      subst j
      exact (midPos i).symm
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hUpper
      obtain ⟨hs, hb, _⟩ := upper hj
      have hij := x.injective (hr.symm.trans hs)
      subst j
      rw [mem_singleton_iff, midPos, mid]
      exact Complex.ext hr (le_antisymm hhi hb)
  have lowerRight (i : I) : segment ℝ (c.pt (leaf i)) (k.pt (r i)) ∩ k.U ⊆ {k.pt (r i)} := by
    intro z hz
    obtain ⟨hr, hlo, hhi⟩ := lower' hz.1
    have eh : z.im = t i - 1 / 2 := le_antisymm (le_of_not_gt (fun he =>
      clearRight i z hr he (by linarith) hz.2)) hlo
    rw [mem_singleton_iff, pRight]
    exact Complex.ext hr eh
  have apartLower : Pairwise (fun i j => Disjoint (segment ℝ (c.pt (leaf i)) (k.pt (r i)))
      (segment ℝ (c.pt (leaf j)) (k.pt (r j)))) := by
    intro i j h
    exact disjoint_left.2 fun z hi hj =>
      h (x.injective ((lower' hi).1.symm.trans (lower' hj).1))
  obtain ⟨D, hp, hK, hline, hKline, _, _⟩ :=
    receiver_matched_sum_drawing c k leaf r catalogueApart lowerMid lowerRight apartLower
  exact ⟨D, fun u => (hp _).trans (hleft u), hK, fun u v => (hline _ _).trans (lineLeft u v), hKline⟩

end Paper2.HighTangle
