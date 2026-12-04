module

public import Paper2.ExtBridges.FMWFaceTransfer

@[expose] public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Vertex-disjoint paths between the indicated pairs of endpoints. -/
def HasLinkage (G : SimpleGraph V) (a b c d : V) : Prop :=
  ∃ (p : G.Walk a b) (q : G.Walk c d),
    p.IsPath ∧ q.IsPath ∧ Disjoint {z | z ∈ p.support} {z | z ∈ q.support}

namespace HasLinkage

theorem reverseFirst {a b c d : V} (h : HasLinkage G a b c d) : HasLinkage G b a c d := by
  obtain ⟨p, q, hp, hq, hd⟩ := h
  exact ⟨p.reverse, q, hp.reverse, hq, by simpa using hd⟩

theorem reverseSecond {a b c d : V} (h : HasLinkage G a b c d) : HasLinkage G a b d c := by
  obtain ⟨p, q, hp, hq, hd⟩ := h
  exact ⟨p, q.reverse, hp, hq.reverse, by simpa using hd⟩

theorem swapPairs {a b c d : V} (h : HasLinkage G a b c d) : HasLinkage G c d a b := by
  obtain ⟨p, q, hp, hq, hd⟩ := h
  exact ⟨q, p, hq, hp, hd.symm⟩

end HasLinkage

/-- The pairing between opposite positions of the cyclic order. -/
def HasOppositeLinkage (G : SimpleGraph V) (x : Fin 4 ↪ V) : Prop :=
  HasLinkage G (x 0) (x 2) (x 1) (x 3)

/-- The three partitions of the four roots into two pairs all have linkages. -/
def ThreePairings (G : SimpleGraph V) (x : Fin 4 ↪ V) : Prop :=
  HasLinkage G (x 0) (x 1) (x 2) (x 3) ∧ HasOppositeLinkage G x ∧
    HasLinkage G (x 0) (x 3) (x 1) (x 2)

private theorem linkage_of_distinct_four (x : Fin 4 ↪ V) (h : ThreePairings G x)
    {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    HasLinkage G (x i) (x j) (x k) (x l) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  change HasLinkage G (x 0) (x 2) (x 1) (x 3) at h₂
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    fin_cases k <;> simp at hik hjk <;> fin_cases l <;> simp at hil hjl hkl
  all_goals
    first
    | assumption
    | exact HasLinkage.reverseFirst (by assumption)
    | exact HasLinkage.reverseSecond (by assumption)
    | exact HasLinkage.reverseFirst (HasLinkage.reverseSecond (by assumption))
    | exact HasLinkage.swapPairs (by assumption)
    | exact HasLinkage.swapPairs (HasLinkage.reverseFirst (by assumption))
    | exact HasLinkage.swapPairs (HasLinkage.reverseSecond (by assumption))
    | exact HasLinkage.swapPairs (HasLinkage.reverseFirst (HasLinkage.reverseSecond (by assumption)))

theorem threePairings_iff_forall_opposite (x : Fin 4 ↪ V) :
    ThreePairings G x ↔ ∀ π : Equiv.Perm (Fin 4), HasOppositeLinkage G (π.toEmbedding.trans x) := by
  constructor
  · intro h π
    exact linkage_of_distinct_four x h
      (π.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      (π.injective.ne (by decide : (0 : Fin 4) ≠ 1))
      (π.injective.ne (by decide : (0 : Fin 4) ≠ 3))
      (π.injective.ne (by decide : (2 : Fin 4) ≠ 1))
      (π.injective.ne (by decide : (2 : Fin 4) ≠ 3))
      (π.injective.ne (by decide : (1 : Fin 4) ≠ 3))
  · intro h
    have h₁ := h (Equiv.swap 1 2)
    have h₂ := h (Equiv.refl _)
    have h₃ := h (Equiv.swap 2 3)
    exact ⟨h₁, h₂, h₃⟩

/-- Failure of one of the three pairings gives a common face in the
prescribed embedding. -/
theorem common_face_of_not_three_pairings [Finite V] (conn : IsKConnected 3 G)
    (F : PlaneEmbedding G univ) (x : Fin 4 ↪ V) (h : ¬ThreePairings G x) :
    ∃ face ∈ F.faces, ∀ i, F.pt (x i) ∈ frontier face := by
  classical
  obtain ⟨π, hπ⟩ := not_forall.mp (fun hf => h ((threePairings_iff_forall_opposite x).mpr hf))
  obtain ⟨face, hface, hx⟩ := common_face_of_no_opposite_pair conn F _ hπ
  exact ⟨face, hface, fun i => by simpa using hx (π.symm i)⟩

end Paper2.ExtBridges
