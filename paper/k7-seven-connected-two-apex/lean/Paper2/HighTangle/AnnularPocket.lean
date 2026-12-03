module

public import Paper2.HighTangle.AnnulusObstruction
public import Paper2.HighTangle.LowContact

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- A connected set meeting both shores of a vertex set meets its
external neighbourhood. -/
theorem boundary_meets_connected_set {D S : Set V}
    (hS : (G.induce S).Connected) (h₁ : (S ∩ D).Nonempty) (h₂ : (S \ D).Nonempty) :
    (S ∩ boundary G D).Nonempty := by
  by_contra h
  have stays {u v : S} (p : (G.induce S).Walk u v) (hu : u.val ∈ D) : v.val ∈ D := by
    induction p with
    | nil => exact hu
    | @cons u v w hadj p ih =>
      apply ih
      by_contra hv
      exact h ⟨v.val, v.2, hv, u.val, hu, (show G.Adj u.val v.val from hadj).symm⟩
  obtain ⟨u, hu, huD⟩ := h₁
  obtain ⟨v, hv, hvD⟩ := h₂
  obtain ⟨p⟩ := hS.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact hvD (stays p huD)

/-- The confinement count of Lemma 4.1. A pocket avoiding the four
inner rail ends cannot reach all four disjoint intervening rings. -/
theorem pocket_misses_some_ring [Finite V] (D : Set V) (hD : (boundary G D).ncard ≤ 3)
    (C P : Fin 4 → Set V)
    (hC : ∀ i, (G.induce (C i)).Connected)
    (hP : ∀ i, (G.induce (P i)).Connected)
    (hCd : Pairwise fun i j => Disjoint (C i) (C j))
    (hPd : Pairwise fun i j => Disjoint (P i) (P j))
    (hCP : ∀ i j, (C i ∩ P j).Nonempty) (hStart : ∀ i, (P i \ D).Nonempty) :
    ∃ i, Disjoint (C i) D := by
  obtain ⟨j, hj⟩ := exists_disjoint_member_of_small_set hPd (lt_of_le_of_lt hD (by decide))
  have havoids : Disjoint (P j) D := by
    by_contra hh
    obtain ⟨u, hu, hx⟩ := boundary_meets_connected_set (hP j)
      (Set.not_disjoint_iff_nonempty_inter.1 hh) (hStart j)
    exact Set.disjoint_left.1 hj hu hx
  obtain ⟨i, hi⟩ := exists_disjoint_member_of_small_set hCd (lt_of_le_of_lt hD (by decide))
  refine ⟨i, ?_⟩
  by_contra hh
  obtain ⟨v, hv, hvP⟩ := hCP i j
  obtain ⟨w, hw, hwb⟩ := boundary_meets_connected_set (hC i)
    (Set.not_disjoint_iff_nonempty_inter.1 hh)
    ⟨v, hv, fun hz => Set.disjoint_left.1 havoids hvP hz⟩
  exact Set.disjoint_left.1 hi hw hwb

end Paper2.HighTangle
