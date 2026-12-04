module

public import Paper2.Basic

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {U V W : Type} {F : SimpleGraph U} {H : SimpleGraph V} {G : SimpleGraph W}

/-- The union of the branch sets indexed by a vertex set of the modelled graph. -/
def MinorModel.liftSet (M : MinorModel H G) (S : Set V) : Set W :=
  {x | ∃ i ∈ S, x ∈ M.bag i}

private def liftVertex (M : MinorModel H G) (S : Set V)
    (i : ↥S) (x : ↥(M.bag i.1)) : ↥(M.liftSet S) :=
  ⟨x.1, i.1, i.2, x.2⟩

private theorem liftWithin (M : MinorModel H G) (S : Set V)
    (i : ↥S) (x y : ↥(M.bag i.1)) :
    (G.induce (M.liftSet S)).Reachable (liftVertex M S i x) (liftVertex M S i y) := by
  let e := G.induceHomOfLE (show M.bag i.1 ⊆ M.liftSet S from fun _ hx => ⟨i.1, i.2, hx⟩)
  exact ((M.connected i.1).preconnected x y).map e.toHom

private theorem liftWalk (M : MinorModel H G) (S : Set V) {i j : ↥S}
    (p : (H.induce S).Walk i j) (x : ↥(M.bag i.1)) (y : ↥(M.bag j.1)) :
    (G.induce (M.liftSet S)).Reachable (liftVertex M S i x) (liftVertex M S j y) := by
  induction p with
  | nil => exact liftWithin M S _ _ _
  | @cons a b c hab p ih =>
    obtain ⟨u, hu, v, hv, huv⟩ := M.contact (show H.Adj a.1 b.1 from hab)
    have hstep : (G.induce (M.liftSet S)).Adj
        (liftVertex M S a ⟨u, hu⟩) (liftVertex M S b ⟨v, hv⟩) := huv
    exact (liftWithin M S a x ⟨u, hu⟩).trans (hstep.reachable.trans (ih ⟨v, hv⟩ y))

/-- Composition keeps each lifted branch set equal to the union of exactly
the inner branch sets assigned to it. -/
def MinorModel.comp (N : MinorModel F H) (M : MinorModel H G) : MinorModel F G where
  bag i := M.liftSet (N.bag i)
  connected i := by
    let S := N.bag i
    obtain ⟨j⟩ := (N.connected i).nonempty
    obtain ⟨x⟩ := (M.connected j.1).nonempty
    have : Nonempty ↥(M.liftSet S) := ⟨liftVertex M S j x⟩
    refine ⟨?_⟩
    rintro ⟨u, a, ha, hu⟩ ⟨v, b, hb, hv⟩
    obtain ⟨p⟩ := (N.connected i).preconnected ⟨a, ha⟩ ⟨b, hb⟩
    exact liftWalk M S p ⟨u, hu⟩ ⟨v, hv⟩
  disjoint i j hij := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    by_cases hab : a = b
    · exact Set.disjoint_left.1 (N.disjoint hij) ha (hab ▸ hb)
    · exact Set.disjoint_left.1 (M.disjoint hab) hx hy
  contact := by
    intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := N.contact hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.contact hab
    exact ⟨x, ⟨a, ha, hx⟩, y, ⟨b, hb, hy⟩, hxy⟩

theorem IsMinor.trans (h : IsMinor F H) (h' : IsMinor H G) : IsMinor F G := by
  obtain ⟨N⟩ := h
  obtain ⟨M⟩ := h'
  exact ⟨N.comp M⟩

end Paper2
