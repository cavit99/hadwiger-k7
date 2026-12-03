module

public import GraphMinor.HP25.EdgeFaces

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25

variable {I U : Type}

/-- A labelled family of disjoint copies of a single receiver graph. -/
def receiverCopiesGraph (I : Type) (K : SimpleGraph U) : SimpleGraph (I × U) where
  Adj a b := a.1 = b.1 ∧ K.Adj a.2 b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => K.irrefl h.2⟩

/-- Put the catalogue copies in their separated regions, retaining their
vertex positions and edge lines. -/
theorem receiverCopies_drawing [Finite I] [Finite U] {K : SimpleGraph U}
    (d : I → PlaneEmbedding K univ) (apart : Pairwise fun i j => Disjoint (d i).U (d j).U) :
    ∃ D : PlaneEmbedding (receiverCopiesGraph I K) univ,
      (∀ i u, D.pt (i, u) = (d i).pt u) ∧
      (∀ i u v, D.line (i, u) (i, v) = (d i).line u v) ∧
      D.U ⊆ ⋃ i, (d i).U := by
  classical
  let pt (x : I × U) := (d x.1).pt x.2
  let line (a b : I × U) : Set ℂ := if a.1 = b.1 then (d a.1).line a.2 b.2 else ∅
  have ptMem (x : I × U) : pt x ∈ (d x.1).U := (d x.1).pt_mem_U (mem_univ _)
  have lineEq (a b : I × U) (h : a.1 = b.1) : line a b = (d a.1).line a.2 b.2 := ite_eq_left h
  have lineMem (a b : I × U) (h : (receiverCopiesGraph I K).Adj a b) :
      line a b ⊆ (d a.1).U :=
    (lineEq a b h.1).symm ▸ (d a.1).line_subset_U (mem_univ _) (mem_univ _) h.2
  let D : PlaneEmbedding (receiverCopiesGraph I K) univ :=
    { pt := pt
      line := line
      finite := Set.toFinite _
      injOn := by
        rintro ⟨i, u⟩ _ ⟨j, v⟩ _ he
        by_cases h : i = j
        · subst j
          exact Prod.ext rfl ((d i).injOn (mem_univ _) (mem_univ _) he)
        · exact (disjoint_left.1 (apart h) (ptMem (i, u)) (he.symm ▸ ptMem (j, v))).elim
      line_comm := by
        rintro ⟨i, u⟩ ⟨j, v⟩
        by_cases h : i = j
        · subst j
          rw [lineEq (i, u) (i, v) rfl, lineEq (i, v) (i, u) rfl, (d i).line_comm]
        · simp [line, h, Ne.symm h]
      isLine := by
        rintro ⟨i, u⟩ _ ⟨j, v⟩ _ ⟨rfl, h⟩
        rw [lineEq (i, u) (i, v) rfl]
        exact (d i).isLine u (mem_univ _) v (mem_univ _) h
      inter := by
        rintro ⟨i, u⟩ _ ⟨_, v⟩ _ ⟨j, w⟩ _ ⟨_, x⟩ _ ⟨rfl, h⟩ ⟨rfl, g⟩ hn z hz
        by_cases he : i = j
        · subst j
          have hn' : s(u, v) ≠ s(w, x) := fun eq => hn (congrArg (Sym2.map (Prod.mk i)) eq)
          have hl : z ∈ (d i).line u v ∩ (d i).line w x :=
            ⟨lineEq (i, u) (i, v) rfl ▸ hz.1, lineEq (i, w) (i, x) rfl ▸ hz.2⟩
          obtain ⟨y, ⟨hy, hy'⟩, he⟩ := (d i).inter u (mem_univ _) v (mem_univ _) w
            (mem_univ _) x (mem_univ _) h g hn' hl
          exact ⟨(i, y), ⟨hy.imp (congrArg (Prod.mk i)) (congrArg (Prod.mk i)),
            hy'.imp (congrArg (Prod.mk i)) (congrArg (Prod.mk i))⟩, he⟩
        · exact (disjoint_left.1 (apart he) (lineMem (i, u) (i, v) ⟨rfl, h⟩ hz.1)
            (lineMem (j, w) (j, x) ⟨rfl, g⟩ hz.2)).elim
      avoid := by
        rintro ⟨i, u⟩ _ ⟨_, v⟩ _ ⟨rfl, h⟩ ⟨j, w⟩ _ hz
        by_cases he : i = j
        · subst j
          exact ((d i).avoid u (mem_univ _) v (mem_univ _) h w (mem_univ _)
            (lineEq (i, u) (i, v) rfl ▸ hz)).imp (congrArg (Prod.mk i)) (congrArg (Prod.mk i))
        · exact (disjoint_left.1 (apart he) (lineMem (i, u) (i, v) ⟨rfl, h⟩ hz)
            (ptMem (j, w))).elim }
  refine ⟨D, fun _ _ => rfl, fun i u v => lineEq (i, u) (i, v) rfl, ?_⟩
  rintro z (⟨v, _, rfl⟩ | hz)
  · exact mem_iUnion.2 ⟨v.1, ptMem v⟩
  · obtain ⟨a, _, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨b, _, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨h, hl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨a.1, lineMem a b h hl⟩

end Paper2.HighTangle
