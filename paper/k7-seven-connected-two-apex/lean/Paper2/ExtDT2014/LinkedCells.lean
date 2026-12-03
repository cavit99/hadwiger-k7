module

public import Paper2.Basic

@[expose] public section

namespace Paper2.ExtDT2014

open Set SimpleGraph

/-- The rooted minor models in the cells give one model of the skeleton.
A vertex shared by two cells belongs to both boundaries and is assigned
to the same branch set by both local models. -/
def minorModel_of_linkedCells {V W I : Type} {G : SimpleGraph V} {K : SimpleGraph W}
    (loc : W ↪ V) (B : I → Set W) (P : I → Set V)
    (M : ∀ i, MinorModel (⊤ : SimpleGraph (B i)) G)
    (hP : ∀ i v, (M i).bag v ⊆ P i)
    (hroot : ∀ i (v : B i), loc v.val ∈ (M i).bag v)
    (hboundary : ∀ i, loc ⁻¹' P i ⊆ B i)
    (hshare : ∀ i j, i ≠ j → P i ∩ P j ⊆ loc '' (B i ∩ B j))
    (hK : ∀ ⦃v w⦄, K.Adj v w → ∃ i, v ∈ B i ∧ w ∈ B i) : MinorModel K G := by
  let bag (w : W) : Set V := insert (loc w) (⋃ i, ⋃ hw : w ∈ B i, (M i).bag ⟨w, hw⟩)
  have localSub (i : I) (w : B i) : (M i).bag w ⊆ bag w.val := fun _ hx =>
    Or.inr (mem_iUnion₂.mpr ⟨i, w.2, hx⟩)
  have localOwner (i : I) (w : B i) (x : W) (hx : loc x ∈ (M i).bag w) : w.val = x := by
    have hxB : x ∈ B i := hboundary i (hP i w hx)
    by_contra hwx
    exact Set.disjoint_left.mp ((M i).disjoint (fun he => hwx (congrArg Subtype.val he)))
      hx (hroot i ⟨x, hxB⟩)
  refine ⟨bag, ?_, ?_, ?_⟩
  · intro w
    let r : bag w := ⟨loc w, mem_insert _ _⟩
    refine ((G.induce (bag w)).connected_iff_exists_forall_reachable).mpr ⟨r, ?_⟩
    intro x
    rcases x.2 with he | hm
    · have hxr : x = r := Subtype.ext he
      exact hxr ▸ Reachable.rfl
    · obtain ⟨i, hw, hx⟩ := mem_iUnion₂.mp hm
      let wr : (M i).bag ⟨w, hw⟩ := ⟨loc w, hroot i ⟨w, hw⟩⟩
      let wx : (M i).bag ⟨w, hw⟩ := ⟨x.val, hx⟩
      let f : G.induce ((M i).bag ⟨w, hw⟩) →g G.induce (bag w) :=
        ⟨fun z => ⟨z.val, localSub i ⟨w, hw⟩ z.2⟩, fun h => h⟩
      exact ((M i).connected ⟨w, hw⟩).preconnected wr wx |>.map f
  · intro v w hvw
    refine Set.disjoint_left.mpr fun x hx hy => hvw ?_
    rcases hx with rfl | hx <;> rcases hy with hy | hy
    · exact loc.injective hy
    · obtain ⟨j, hw, hy⟩ := mem_iUnion₂.mp hy
      exact (localOwner j ⟨w, hw⟩ v hy).symm
    · obtain ⟨i, hv, hx⟩ := mem_iUnion₂.mp hx
      exact localOwner i ⟨v, hv⟩ w (hy ▸ hx)
    · obtain ⟨i, hv, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨j, hw, hy⟩ := mem_iUnion₂.mp hy
      by_cases hij : i = j
      · subst j
        exact False.elim (Set.disjoint_left.mp
          ((M i).disjoint (fun he => hvw (congrArg Subtype.val he))) hx hy)
      · obtain ⟨y, _, rfl⟩ := hshare i j hij ⟨hP i ⟨v, hv⟩ hx, hP j ⟨w, hw⟩ hy⟩
        exact (localOwner i ⟨v, hv⟩ y hx).trans (localOwner j ⟨w, hw⟩ y hy).symm
  · intro v w hvw
    obtain ⟨i, hv, hw⟩ := hK hvw
    have hadd : (⊤ : SimpleGraph (B i)).Adj ⟨v, hv⟩ ⟨w, hw⟩ :=
      fun h => hvw.ne (congrArg Subtype.val h)
    obtain ⟨x, hx, y, hy, he⟩ := (M i).contact hadd
    exact ⟨x, localSub i ⟨v, hv⟩ hx, y, localSub i ⟨w, hw⟩ hy, he⟩

end Paper2.ExtDT2014
