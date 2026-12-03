module

public import Paper2.ExtNT2016.ChordTwist
import Paper2.Join

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

theorem fourConnected_delete_hubs {V : Type} [Finite V] {G : SimpleGraph V}
    (h : IsKConnected 6 G) (hubs : Fin 2 ↪ V) :
    IsKConnected 4 (delete G (range hubs)) := by
  have hc : (range hubs).ncard = 2 := by
    rw [Set.ncard_range_of_injective hubs.injective, Nat.card_fin]
  simpa only [hc, show 6 - 2 = 4 by decide] using
    h.delete (S := range hubs) (by rw [hc]; decide)

/-- The planarity obligation after replacing a feasible cast by a
full cast and excluding the united case. -/
def FullCastPlanarity : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : LadderSubdivision G)
    (hubs : Fin 2 ↪ V) (M : FeasibleMould S hubs),
    (∀ i a, FullLink S.carrier (range hubs) (M.link i a)) →
      IsKConnected 6 G → (¬ HasK7Minor G) → IsPlanar (delete G (range hubs))

theorem nt2016_10_2_iff_fullCastPlanarity : NT2016_10_2 ↔ FullCastPlanarity := by
  constructor
  · intro h V _ G S hubs M _ hconn hfree
    exact (h G S hubs hconn ⟨M⟩).resolve_right hfree
  · intro h V _ G S hubs hconn hM
    classical
    obtain ⟨M⟩ := hM
    by_cases hminor : HasK7Minor G
    · exact Or.inr hminor
    · obtain ⟨N, hN, _⟩ := exists_fullCast_of_not_united M (fun hu => hminor (hasK7Minor_of_united M hu))
      exact Or.inl (h G S hubs N hN hconn hminor)

end Paper2.ExtNT2016
