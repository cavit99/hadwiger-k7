module

public import Paper2.HighTangle.WheelSubdivisionTransfer

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {U W V : Type} [LinearOrder U] [LinearOrder W]
  {H : SimpleGraph U} {K : SimpleGraph W} {G : SimpleGraph V}

/-- Restricting a template subdivision along an ordered graph inclusion
uses exactly its replacement walk along every selected edge. -/
theorem TemplateSubdivision.restrict_replacement_of_strictMono (S : TemplateSubdivision K G)
    (f : H →g K) (hf : StrictMono f) {x y : U} (h : H.Adj x y) :
    (S.restrict f hf.injective).replacement h = S.replacement (f.map_adj h) := by
  unfold TemplateSubdivision.replacement
  by_cases ht : x < y
  · rw [dite_eq_left ht, dite_eq_left (hf ht)]
    simp only [TemplateSubdivision.restrict, TemplateSubdivision.replacement, dite_eq_left (hf ht)]
  · rw [dite_eq_right ht]
    have h' : ¬ f x < f y := fun e => ht (hf.lt_iff_lt.1 e)
    rw [dite_eq_right h']
    apply congrArg Walk.reverse
    have hlt : f y < f x := hf (lt_of_le_of_ne (le_of_not_gt ht) h.ne.symm)
    simp only [TemplateSubdivision.restrict, TemplateSubdivision.replacement, hlt, dite_eq_left]

/-- The literal walk observed in a restricted subdivision agrees with the
walk observed in the full template through the inclusion. -/
theorem TemplateSubdivision.restrict_liftWalk_of_strictMono (S : TemplateSubdivision K G)
    (f : H →g K) (hf : StrictMono f) {x y : U} (P : H.Walk x y) :
    (S.restrict f hf.injective).liftWalk P = S.liftWalk (P.map f) := by
  induction P with
  | nil => rfl
  | cons h tail ih =>
    simp only [TemplateSubdivision.liftWalk, Walk.map_cons, S.restrict_replacement_of_strictMono f hf, ih]
    rfl

/-- Every vertex or replacement-path vertex of a restricted subdivision
belongs to the support of the full subdivision. -/
theorem TemplateSubdivision.restrict_support_subset (S : TemplateSubdivision K G)
    (f : H →g K) (hf : Function.Injective f) : (S.restrict f hf).support ⊆ S.support := by
  rintro z (⟨u, rfl⟩ | hz)
  · exact Or.inl ⟨f u, rfl⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hz
    let h := f.map_adj e.2.2
    have hh : z ∈ (S.replacement h).support := he
    exact Or.inr (mem_iUnion.2 ⟨templateEdgeIndex h, (S.mem_replacement h).1 hh⟩)

/-- Every lifted walk is supported in the corresponding subdivision. -/
theorem TemplateSubdivision.liftWalk_support_subset (S : TemplateSubdivision H G)
    {x y : U} (P : H.Walk x y) : walkVertices (S.liftWalk P) ⊆ S.support := by
  induction P with
  | @nil u =>
    intro z hz
    exact Or.inl ⟨u, (List.mem_singleton.1 hz).symm⟩
  | cons h tail ih =>
    intro z hz
    change z ∈ ((S.replacement h).append (S.liftWalk tail)).support at hz
    rcases (Walk.mem_support_append_iff _ _).1 hz with left | right
    · exact Or.inr (mem_iUnion.2 ⟨templateEdgeIndex h, (S.mem_replacement h).1 left⟩)
    · exact ih right

end Paper2.HighTangle
