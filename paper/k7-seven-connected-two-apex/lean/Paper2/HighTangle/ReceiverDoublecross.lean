module

public import Paper2.HighTangle.Society
import GraphMinor.GM09.Basic

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

/-- On the side of a receiver cut that avoids the old society boundary,
the connecting path of a separated doublecross can meet each bump at
most once. This holds for either reading direction of the eight feet,
even when both original attachment vertices are on the same bump:
at least one such attachment must have been a boundary vertex. -/
theorem receiver_doublecross_cut_contacts (S : Society V E)
    (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V)
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet)
    (left : a ∈ (P 0).vertexSet ∪ closedSocietyInterval S.Ω (v 3) (u 1))
    (right : b ∈ (P 2).vertexSet ∪ closedSocietyInterval S.Ω (v 1) (u 3))
    (ends : ∀ i, u i ∈ S.Ω.bar ∧ v i ∈ S.Ω.bar)
    (otherwise : Disjoint (Q.vertexSet \ {a, b}) (⋃ i, (P i).vertexSet))
    (X : Set V) (outside : Disjoint X S.Ω.bar) :
    ∀ i, ∃ c : V, Q.vertexSet ∩ (P i).vertexSet ∩ X ⊆ {c} := by
  have interval {x y : V} (hx : x ∈ S.Ω.bar) (hy : y ∈ S.Ω.bar) :
      closedSocietyInterval S.Ω x y ⊆ S.Ω.bar := by
    rintro z ((rfl | rfl) | hz)
    · exact hx
    · exact hy
    · exact S.Ω.interval_subset_bar x y hz
  have no_two (i : Fin 4) (ha : a ∈ (P i).vertexSet ∩ X) (hb : b ∈ (P i).vertexSet ∩ X) :
      False := by
    have ha₀ : a ∈ (P 0).vertexSet := left.resolve_right
      (fun h => disjoint_left.1 outside ha.2 (interval (ends 3).2 (ends 1).1 h))
    have hb₂ : b ∈ (P 2).vertexSet := right.resolve_right
      (fun h => disjoint_left.1 outside hb.2 (interval (ends 1).2 (ends 3).1 h))
    have ha' : i = 0 := by
      by_contra h
      exact disjoint_left.1 (apart h) ha.1 ha₀
    have hb' : i = 2 := by
      by_contra h
      exact disjoint_left.1 (apart h) hb.1 hb₂
    exact (by decide : (0 : Fin 4) ≠ 2) (ha'.symm.trans hb')
  have contact (i : Fin 4) (x : V) (hx : x ∈ Q.vertexSet ∩ (P i).vertexSet ∩ X) :
      x = a ∨ x = b := by
    by_contra h
    exact disjoint_left.1 otherwise ⟨hx.1.1, h⟩ (mem_iUnion.2 ⟨i, hx.1.2⟩)
  intro i
  by_cases ha : a ∈ (P i).vertexSet ∩ X
  · refine ⟨a, fun x hx => mem_singleton_iff.2 ?_⟩
    rcases contact i x hx with h | rfl
    · exact h
    · exact (no_two i ha ⟨hx.1.2, hx.2⟩).elim
  · refine ⟨b, fun x hx => mem_singleton_iff.2 ?_⟩
    rcases contact i x hx with rfl | h
    · exact (ha ⟨hx.1.2, hx.2⟩).elim
    · exact h

end Paper2.HighTangle
