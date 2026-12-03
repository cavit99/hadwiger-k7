module

public import Paper2.ExtHT2018.MinorArms

/-! A finite minor gives a subdivision after vertex splitting. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph

variable {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {G : SimpleGraph V}

omit [Finite U] in
private theorem minor_card_le (M : MinorModel F G) : Nat.card U ≤ Nat.card V := by
  classical
  let f (u : U) : M.bag u := (M.connected u).nonempty.some
  apply Nat.card_le_card_of_injective (fun u => (f u).val)
  intro u v huv
  change (f u).val = (f v).val at huv
  by_contra h
  exact Set.disjoint_left.mp (M.disjoint h) (f u).property (huv.symm ▸ (f v).property)

/-- A minor model can either realise a subdivision or be refined at a
vertex to realise a split as a minor. -/
theorem subdivision_or_split_minor (M : MinorModel F G) :
    Nonempty (Subdivision F G) ∨ ∃ (v : U) (S : Split F v), IsMinor S.graph G := by
  classical
  obtain ⟨P⟩ := exists_minorContacts M
  by_cases hs : ∃ (v : U) (S : Split F v), IsMinor S.graph G
  · exact Or.inr hs
  · have ha (v : U) : Nonempty (BranchArms P v) := by
      rcases P.split_or_arms v with ⟨S, hS⟩ | h
      · exact (hs ⟨v, S, hS⟩).elim
      · exact h
    exact Or.inl (BranchArms.exists_subdivision (fun v => (ha v).some))

/-- Starting from a finite minor, conforming splits reach either a
subdivision or a minor model that admits a nonconforming split. -/
theorem exists_conforming_expansion_subdivision_or_nonconforming_split
    {V : Type} [Finite V] {G : SimpleGraph V}
    (A : GraphWithDisks) [Finite A.Vertex] (hA : IsMinor A.graph G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep A B ∧
      (Nonempty (Subdivision B.graph G) ∨
        ∃ (v : B.Vertex) (S : Split B.graph v), ¬ S.Conforming B.disks ∧ IsMinor S.graph G) := by
  classical
  let Goal (n : ℕ) := ∀ (A : GraphWithDisks) [Finite A.Vertex],
    Nat.card V - Nat.card A.Vertex = n → IsMinor A.graph G →
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep A B ∧
      (Nonempty (Subdivision B.graph G) ∨
        ∃ (v : B.Vertex) (S : Split B.graph v), ¬ S.Conforming B.disks ∧ IsMinor S.graph G)
  have prove (n : ℕ) : Goal n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A _ hn hA
      obtain ⟨M⟩ := hA
      rcases subdivision_or_split_minor M with h | ⟨v, S, hS⟩
      · exact ⟨A, .refl, Or.inl h⟩
      · by_cases hconf : S.Conforming A.disks
        · let B : GraphWithDisks := ⟨Option A.Vertex, S.graph, S.disks A.disks⟩
          let _ : Finite B.Vertex := inferInstanceAs (Finite (Option A.Vertex))
          have hmore : Nat.card B.Vertex = Nat.card A.Vertex + 1 := by
            change Nat.card (Option A.Vertex) = Nat.card A.Vertex + 1
            let _ := Fintype.ofFinite A.Vertex
            simp [Nat.card_eq_fintype_card]
          obtain ⟨N⟩ := hS
          have hle : Nat.card B.Vertex ≤ Nat.card V := minor_card_le N
          have hr : Nat.card V - Nat.card B.Vertex < n := by omega
          obtain ⟨C, hBC, hC⟩ := ih _ hr B rfl ⟨N⟩
          exact ⟨C, .head ⟨v, S, hconf, rfl⟩ hBC, hC⟩
        · exact ⟨A, .refl, Or.inr ⟨v, S, hconf, hS⟩⟩
  exact prove _ A rfl hA

end Paper2.Surfaces.HegdeThomas
