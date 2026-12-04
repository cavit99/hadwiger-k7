module

public import Paper2.Basic

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem connected_of_rank (root : V) (rank : V → ℕ)
    (step : ∀ v, v ≠ root → ∃ u, rank u < rank v ∧ G.Adj u v) : G.Connected := by
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨root, ?_⟩
  have reach : ∀ n v, rank v = n → G.Reachable root v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hr : v = root
      · subst v
        exact Reachable.rfl
      · obtain ⟨u, hu, huv⟩ := step v hr
        exact (ih (rank u) (hv ▸ hu) u rfl).trans huv.reachable
  exact fun v => reach (rank v) v rfl

/-- A finite minor certificate: ownership, one root per bag, a decreasing
rank for each branch tree, and one contact per edge of the target. -/
structure MinorCertificate {U : Type} (H : SimpleGraph U) (G : SimpleGraph V) where
  owner : V → U
  root : U → V
  rank : V → ℕ
  root_owned : ∀ i, owner (root i) = i
  step : ∀ v, v ≠ root (owner v) →
    ∃ u, owner u = owner v ∧ rank u < rank v ∧ G.Adj u v
  contact : ∀ i j, H.Adj i j →
    ∃ x y, owner x = i ∧ owner y = j ∧ G.Adj x y

def MinorCertificate.model {U : Type} {H : SimpleGraph U}
    (C : MinorCertificate H G) : MinorModel H G where
  bag i := {v | C.owner v = i}
  connected i := by
    apply connected_of_rank ⟨C.root i, C.root_owned i⟩ (fun v => C.rank v.val)
    intro v hv
    obtain ⟨u, hu, hlt, hadj⟩ := C.step v.val (fun h => hv (Subtype.ext
      (h.trans (congrArg C.root v.property))))
    exact ⟨⟨u, hu.trans v.property⟩, hlt, hadj⟩
  disjoint := fun _ _ hij => Set.disjoint_left.mpr (fun _ hi hj => hij (hi.symm.trans hj))
  contact := by
    intro i j hij
    obtain ⟨x, y, hx, hy, hadj⟩ := C.contact i j hij
    exact ⟨x, hx, y, hy, hadj⟩

end Paper2.Surfaces
