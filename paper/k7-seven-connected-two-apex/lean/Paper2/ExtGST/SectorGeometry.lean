module

public import Paper2.ExtGST.SectorTransfer
public import Paper2.ExtGST.JordanNesting

@[expose] public section

namespace Paper2.ExtGST

open Set GraphMinor Surface

namespace RungBand

variable {α : Type} {L : α → Set ℂ} {F I : Set ℂ} {B : RungBand L F I}

private theorem contact_subset_arc {F' A C : Set ℂ} {u v z : ℂ} {r s t : α}
    (hA : IsLineWithEnds A u v) (hC : IsLineWithEnds C u v)
    (hCover : A ∪ C = F') (hMeet : A ∩ C ⊆ {u, v})
    (hConnected : IsPreconnected (L t ∩ F'))
    (htr : Disjoint (L t) (L r)) (hts : Disjoint (L t) (L s))
    (hu : u ∈ L r) (hv : v ∈ L s) (hz : z ∈ L t) (hzA : z ∈ A) :
    L t ∩ F' ⊆ A := by
  have hd : Disjoint (L t ∩ F') {u, v} := by
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases hx' with hx' | hx'
    · exact disjoint_left.1 htr hx.1 (hx'.symm ▸ hu)
    · exact disjoint_left.1 hts hx.1 (hx'.symm ▸ hv)
  have hZF : z ∈ L t ∩ F' := ⟨hz, hCover ▸ Or.inl hzA⟩
  exact (preconnected_split_rim hA hC hMeet hConnected
    (hCover.symm ▸ inter_subset_right) hd).resolve_right fun h =>
      disjoint_left.1 hd hZF (hMeet ⟨hzA, h hZF⟩)

theorem outer_contact_subset {r s t : α} (K : B.Partition r s) (htr : t ≠ r) (hts : t ≠ s)
    {k : Bool} (hk : B.outerEnd t ∈ K.outerArc k) : L t ∩ F ⊆ K.outerArc k := by
  have hCover : K.outerArc k ∪ K.outerArc (!k) = F := by
    cases k
    · exact K.outer_cover
    · exact (union_comm _ _).trans K.outer_cover
  have hMeet : K.outerArc k ∩ K.outerArc (!k) ⊆ {B.outerEnd r, B.outerEnd s} := by
    cases k
    · exact K.outer_meet
    · simpa only [Bool.not_true, inter_comm] using K.outer_meet
  exact contact_subset_arc (K.outer_line k) (K.outer_line (!k)) hCover hMeet
    (B.outer_connected t) (B.disjoint htr) (B.disjoint hts)
    (B.arc_subset r (B.line r).left_mem) (B.arc_subset s (B.line s).left_mem)
    (B.arc_subset t (B.line t).left_mem) hk

theorem inner_contact_subset {r s t : α} (K : B.Partition r s) (htr : t ≠ r) (hts : t ≠ s)
    {k : Bool} (hk : B.innerEnd t ∈ K.innerArc k) : L t ∩ I ⊆ K.innerArc k := by
  have hCover : K.innerArc k ∪ K.innerArc (!k) = I := by
    cases k
    · exact K.inner_cover
    · exact (union_comm _ _).trans K.inner_cover
  have hMeet : K.innerArc k ∩ K.innerArc (!k) ⊆ {B.innerEnd r, B.innerEnd s} := by
    cases k
    · exact K.inner_meet
    · simpa only [Bool.not_true, inter_comm] using K.inner_meet
  exact contact_subset_arc (K.inner_line k) (K.inner_line (!k)) hCover hMeet
    (B.inner_connected t) (B.disjoint htr) (B.disjoint hts)
    (B.arc_subset r (B.line r).right_mem) (B.arc_subset s (B.line s).right_mem)
    (B.arc_subset t (B.line t).right_mem) hk

private theorem boundary_in_closedBand {r s : α} (K : B.Partition r s) (k : Bool) :
    K.boundary k ⊆ closedInner F \ Surface.inner I := by
  have hRung (a : α) : B.arc a ⊆ closedInner F \ Surface.inner I := by
    intro x hx
    by_cases hF : x = B.outerEnd a
    · exact ⟨Or.inr (hF.symm ▸ B.outer_mem a), fun hi =>
        (B.nested (Or.inl hi)).1 (hF.symm ▸ B.outer_mem a)⟩
    by_cases hI : x = B.innerEnd a
    · exact ⟨Or.inl (B.nested (Or.inr (hI.symm ▸ B.inner_mem a))),
        fun hi => hi.1 (hI.symm ▸ B.inner_mem a)⟩
    have ho := B.proper a ⟨hx, fun h => h.elim hF hI⟩
    exact ⟨Or.inl ho.1, fun hi => ho.2 (Or.inl hi)⟩
  rintro x (h | (h | h) | h)
  · exact ⟨Or.inr (K.outerArc_subset k h), fun hi =>
      (B.nested (Or.inl hi)).1 (K.outerArc_subset k h)⟩
  · exact hRung r h
  · have hI := K.innerArc_subset k h
    exact ⟨Or.inl (B.nested (Or.inr hI)), fun hi => hi.1 hI⟩
  · exact hRung s h

theorem closedDomain_in_closedBand {r s : α} (K : B.Partition r s) (k : Bool) :
    closedInner (K.boundary k) ⊆ closedInner F \ Surface.inner I := by
  rintro x (hx | hx)
  · have ho := K.inside_subset k hx
    exact ⟨Or.inl ho.1, fun h => ho.2 (Or.inl (Or.inl (Or.inl h)))⟩
  · exact boundary_in_closedBand K k hx

/-- The inner domain is strictly inside the outer domain when the old
cutting rails lie on the side omitted by the inner domain. -/
theorem nested_sectors {F' I' : Set ℂ} {B' : RungBand L F' I'}
    {r s u v : α} (K : B.Partition r s) (K' : B'.Partition u v)
    {k l : Bool} (hOuter : closedInner F' ⊆ Surface.inner F) (hInner : closedInner I ⊆ Surface.inner I')
    (hRail : ∀ t ∈ ({r, s} : Set α), t ≠ u ∧ t ≠ v ∧
      B'.outerEnd t ∈ K'.outerArc (!l) ∧ B'.innerEnd t ∈ K'.innerArc (!l))
    (hMeet : (Surface.inner (K.boundary k) ∩ Surface.inner (K'.boundary l)).Nonempty) :
    closedInner (K'.boundary l) ⊆ Surface.inner (K.boundary k) := by
  have hRim (t) (ht : t ∈ ({r, s} : Set α)) : Disjoint (L t) (K'.boundary l) := by
    obtain ⟨hu, hv, ho, hi⟩ := hRail t ht
    have hBO := outer_contact_subset K' hu hv ho
    have hBI := inner_contact_subset K' hu hv hi
    have hOff {a b : ℂ} (ha : a ∈ L u) (hb : b ∈ L v) {x : ℂ} (hx : x ∈ L t) :
        x ∉ ({a, b} : Set ℂ) := by
      rintro (h | h)
      · exact disjoint_left.1 (B.disjoint hu) hx (h.symm ▸ ha)
      · exact disjoint_left.1 (B.disjoint hv) hx (h.symm ▸ hb)
    refine disjoint_left.2 fun x hx hxK => ?_
    rcases hxK with h | (h | h) | h
    · have hy := hBO ⟨hx, K'.outerArc_subset l h⟩
      apply hOff (B'.arc_subset u (B'.line u).left_mem) (B'.arc_subset v (B'.line v).left_mem) hx
      cases l
      · exact K'.outer_meet ⟨h, hy⟩
      · exact K'.outer_meet ⟨hy, h⟩
    · exact disjoint_left.1 (B.disjoint hu) hx (B'.arc_subset u h)
    · have hy := hBI ⟨hx, K'.innerArc_subset l h⟩
      apply hOff (B'.arc_subset u (B'.line u).right_mem) (B'.arc_subset v (B'.line v).right_mem) hx
      cases l
      · exact K'.inner_meet ⟨h, hy⟩
      · exact K'.inner_meet ⟨hy, h⟩
    · exact disjoint_left.1 (B.disjoint hv) hx (B'.arc_subset v h)
  have hNew : K'.boundary l ⊆ Surface.inner F \ closedInner I := by
    intro x hx
    have h := boundary_in_closedBand K' l hx
    exact ⟨hOuter h.1, fun hi => h.2 (hInner hi)⟩
  have hd : Disjoint (K.boundary k) (K'.boundary l) := by
    refine disjoint_left.2 fun x hx hy => ?_
    rcases hx with h | (h | h) | h
    · exact (hNew hy).1.1 (K.outerArc_subset k h)
    · exact disjoint_left.1 (hRim r (Or.inl rfl)) (B.arc_subset r h) hy
    · exact (hNew hy).2 (Or.inr (K.innerArc_subset k h))
    · exact disjoint_left.1 (hRim s (Or.inr rfl)) (B.arc_subset s h) hy
  refine (nested_of_disjoint_jordan (K.boundary_jordan k) (K'.boundary_jordan l)
    hd hMeet).resolve_left fun h => ?_
  have hx : B.outerEnd r ∈ K.boundary k := Or.inl (K.outer_line k).left_mem
  have hy := closedDomain_in_closedBand K' l (Or.inl (h (Or.inr hx)))
  exact (hOuter hy.1).1 (B.outer_mem r)

/-- Two sectors of one band have disjoint closed domains when each of
the four cutting rails avoids the other sector's two rim arcs. -/
theorem disjoint_sectors {r s u v : α} (K : B.Partition r s) (K' : B.Partition u v)
    (k l : Bool)
    (h₁ : ∀ t ∈ ({r, s} : Set α), t ≠ u ∧ t ≠ v ∧
      B.outerEnd t ∈ K'.outerArc (!l) ∧ B.innerEnd t ∈ K'.innerArc (!l))
    (h₂ : ∀ t ∈ ({u, v} : Set α), t ≠ r ∧ t ≠ s ∧
      B.outerEnd t ∈ K.outerArc (!k) ∧ B.innerEnd t ∈ K.innerArc (!k)) :
    Disjoint (closedInner (K.boundary k)) (closedInner (K'.boundary l)) := by
  have hAvoid {r' s' t : α} (J : B.Partition r' s') (j : Bool)
      (htr : t ≠ r') (hts : t ≠ s') (ho : B.outerEnd t ∈ J.outerArc (!j))
      (hi : B.innerEnd t ∈ J.innerArc (!j)) :
      Disjoint (L t) (J.outerArc j) ∧ Disjoint (L t) (J.innerArc j) := by
    have hO := outer_contact_subset J htr hts ho
    have hI := inner_contact_subset J htr hts hi
    have hNe {a b : ℂ} (ha : a ∈ L r') (hb : b ∈ L s') {x : ℂ} (hx : x ∈ L t) :
        x ∉ ({a, b} : Set ℂ) := by
      rintro (h | h)
      · exact disjoint_left.1 (B.disjoint htr) hx (h.symm ▸ ha)
      · exact disjoint_left.1 (B.disjoint hts) hx (h.symm ▸ hb)
    constructor
    · refine disjoint_left.2 fun x hx hx' => ?_
      have hy := hO ⟨hx, J.outerArc_subset j hx'⟩
      apply hNe (B.arc_subset r' (B.line r').left_mem) (B.arc_subset s' (B.line s').left_mem) hx
      cases j
      · exact J.outer_meet ⟨hx', hy⟩
      · exact J.outer_meet ⟨hy, hx'⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      have hy := hI ⟨hx, J.innerArc_subset j hx'⟩
      apply hNe (B.arc_subset r' (B.line r').right_mem) (B.arc_subset s' (B.line s').right_mem) hx
      cases j
      · exact J.inner_meet ⟨hx', hy⟩
      · exact J.inner_meet ⟨hy, hx'⟩
  have dost (t) (ht : t ∈ ({r, s} : Set α)) := by
    obtain ⟨hu, hv, ho, hi⟩ := h₁ t ht
    exact hAvoid K' l hu hv ho hi
  have dnew (t) (ht : t ∈ ({u, v} : Set α)) := by
    obtain ⟨hr, hs, ho, hi⟩ := h₂ t ht
    exact hAvoid K k hr hs ho hi
  have hBound (t) (ht : t ∈ ({r, s} : Set α)) :
      Disjoint (B.arc t) (K'.boundary l) := by
    have hd := dost t ht
    refine disjoint_left.2 fun x hx hy => ?_
    have hxL := B.arc_subset t hx
    rcases hy with h | (h | h) | h
    · exact disjoint_left.1 hd.1 hxL h
    · exact disjoint_left.1 (B.disjoint (h₁ t ht).1) hxL (B.arc_subset u h)
    · exact disjoint_left.1 hd.2 hxL h
    · exact disjoint_left.1 (B.disjoint (h₁ t ht).2.1) hxL (B.arc_subset v h)
  have hF : Disjoint (K.outerArc k) (K'.outerArc l) := by
    refine disjoint_lines_of_avoid_ends B.outer_jordan (K.outer_line k) (K'.outer_line l)
      (K.outerArc_subset k) (K'.outerArc_subset l) ?_ ?_
    · refine disjoint_left.2 fun x hx hy => ?_
      rcases hy with h | h
      · exact disjoint_left.1 (dnew u (Or.inl rfl)).1
          (B.arc_subset u (B.line u).left_mem) (h ▸ hx)
      · exact disjoint_left.1 (dnew v (Or.inr rfl)).1
          (B.arc_subset v (B.line v).left_mem) (h ▸ hx)
    · refine disjoint_left.2 fun x hx hy => ?_
      rcases hy with h | h
      · exact disjoint_left.1 (dost r (Or.inl rfl)).1
          (B.arc_subset r (B.line r).left_mem) (h ▸ hx)
      · exact disjoint_left.1 (dost s (Or.inr rfl)).1
          (B.arc_subset s (B.line s).left_mem) (h ▸ hx)
  have hI : Disjoint (K.innerArc k) (K'.innerArc l) := by
    refine disjoint_lines_of_avoid_ends B.inner_jordan (K.inner_line k) (K'.inner_line l)
      (K.innerArc_subset k) (K'.innerArc_subset l) ?_ ?_
    · refine disjoint_left.2 fun x hx hy => ?_
      rcases hy with h | h
      · exact disjoint_left.1 (dnew u (Or.inl rfl)).2
          (B.arc_subset u (B.line u).right_mem) (h ▸ hx)
      · exact disjoint_left.1 (dnew v (Or.inr rfl)).2
          (B.arc_subset v (B.line v).right_mem) (h ▸ hx)
    · refine disjoint_left.2 fun x hx hy => ?_
      rcases hy with h | h
      · exact disjoint_left.1 (dost r (Or.inl rfl)).2
          (B.arc_subset r (B.line r).right_mem) (h ▸ hx)
      · exact disjoint_left.1 (dost s (Or.inr rfl)).2
          (B.arc_subset s (B.line s).right_mem) (h ▸ hx)
  have hFI : Disjoint F I := disjoint_left.2 fun _ hf hi => (B.nested (Or.inr hi)).1 hf
  have hd : Disjoint (K.boundary k) (K'.boundary l) := by
    refine disjoint_left.2 fun x hx hy => ?_
    rcases hx with h | (h | h) | h
    · rcases hy with g | (g | g) | g
      · exact disjoint_left.1 hF h g
      · exact disjoint_left.1 (dnew u (Or.inl rfl)).1 (B.arc_subset u g) h
      · exact disjoint_left.1 hFI (K.outerArc_subset k h) (K'.innerArc_subset l g)
      · exact disjoint_left.1 (dnew v (Or.inr rfl)).1 (B.arc_subset v g) h
    · exact disjoint_left.1 (hBound r (Or.inl rfl)) h hy
    · rcases hy with g | (g | g) | g
      · exact disjoint_left.1 hFI (K'.outerArc_subset l g) (K.innerArc_subset k h)
      · exact disjoint_left.1 (dnew u (Or.inl rfl)).2 (B.arc_subset u g) h
      · exact disjoint_left.1 hI h g
      · exact disjoint_left.1 (dnew v (Or.inr rfl)).2 (B.arc_subset v g) h
    · exact disjoint_left.1 (hBound s (Or.inr rfl)) h hy
  have hInt : Disjoint (Surface.inner (K.boundary k)) (Surface.inner (K'.boundary l)) := by
    refine disjoint_left.2 fun x hx hy => ?_
    rcases nested_of_disjoint_jordan (K.boundary_jordan k) (K'.boundary_jordan l) hd ⟨x, hx, hy⟩
      with h | h
    · exact (K'.inside_subset l (h (Or.inr (Or.inl (K.outer_line k).left_mem)))).1.1
        (B.outer_mem r)
    · exact (K.inside_subset k (h (Or.inr (Or.inl (K'.outer_line l).left_mem)))).1.1
        (B.outer_mem u)
  obtain ⟨f⟩ := (show IsOArc (K.boundary k) from K.boundary_jordan k)
  obtain ⟨g⟩ := (show IsOArc (K'.boundary l) from K'.boundary_jordan l)
  have hf := isJordanParts f
  have hg := isJordanParts g
  have hc₁ : Disjoint (Surface.inner (K.boundary k)) (K'.boundary l) := by
    have hc : Disjoint (Surface.inner (K.boundary k)) (closure (Surface.inner (K'.boundary l))) :=
      hInt.closure_right hf.isOpen_inner
    exact hc.mono_right (by rw [hg.closure_inner]; exact subset_union_right)
  have hc₂ : Disjoint (K.boundary k) (Surface.inner (K'.boundary l)) := by
    have hc : Disjoint (closure (Surface.inner (K.boundary k))) (Surface.inner (K'.boundary l)) :=
      hInt.closure_left hg.isOpen_inner
    exact hc.mono_left (by rw [hf.closure_inner]; exact subset_union_right)
  exact (hInt.union_right hc₁).union_left (hc₂.union_right hd)

end RungBand

end Paper2.ExtGST
