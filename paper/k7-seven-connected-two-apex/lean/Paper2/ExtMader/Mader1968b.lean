module

public import Paper2.ExtMader.SmallBoundary

@[expose] public section

namespace Paper2

open SimpleGraph Set ExtMader

/-- Mader's Satz 6 for six-colourability. A minor-minimal obstruction of
chromatic number seven is either the seven-clique or seven-connected. -/
theorem Mader1968b :
    ∀ {n} (G : SimpleGraph (Fin n)), G.Colorable 7 →
      MinorMinimalNonSixColourable G → IsEmpty (G ≃g clique 7) → IsSevenConnected G := by
  intro n G h7 critical hclique
  have horder : 7 < order (Fin n) := by
    simpa using critical_order_gt_seven h7 critical.1 hclique
  have h6 := critical_sixConnected critical (by omega : 6 < order (Fin n))
  refine ⟨horder,?_⟩
  intro A B ha hb hd hsep
  by_contra! h
  have he : (A ∪ B)ᶜ.ncard = 6 := by have := h6.2 A B ha hb hd hsep; omega
  refine critical_no_small_boundary_of_independence_at_most_two critical ha hb hd hsep (by omega) ?_
  intro T hT hi
  by_contra! hn
  apply critical_no_minimum_boundary_with_three_outside critical ha hb hd hsep (he.symm ▸ h6)
    (by omega) hT ?_ hi ?_
  · exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  · have := Set.ncard_sdiff_add_ncard_of_subset hT
    omega

end Paper2
