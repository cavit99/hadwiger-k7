import Section6Pilot.BasicSpare

/-! Grow all three pairs' bags together. The labels may in fact be arbitrary. -/
namespace Section6Pilot.Paired
open C21 C21.Graph Finset
open scoped Classical
abbrev I := Fin 7
abbrev Edge := I × I
variable {G : Graph} {T A : Finset (Fin G.n)} {t : I ≃ ↥T}
  {L : Fin G.n → Fin 3} {D : I → Finset (Fin G.n)}

structure Bags (G : Graph) {T : Finset (Fin G.n)} (t : I ≃ ↥T)
    (A : Finset (Fin G.n)) (L : Fin G.n → Fin 3) (D : I → Finset (Fin G.n)) : Prop where
  root : ∀ i, (t i).val ∈ D i
  inside : ∀ i x, x ∈ D i → x ∈ A ∪ T
  same : ∀ i x, x ∈ D i → L x = L (t i)
  unique : ∀ i j x, x ∈ D i → x ∈ D j → i = j
  path : ∀ i x, x ∈ D i → Within G.graph (fun z => z ∈ D i) (t i) x

def Closed (G : Graph) (S : Finset (Fin G.n)) (L : Fin G.n → Fin 3)
    (D : I → Finset (Fin G.n)) : Prop :=
  ∀ i x, x ∈ D i → ∀ y ∈ S, G.graph.Adj x y → L x = L y → ∃ j, y ∈ D j

theorem grow (t : I ≃ ↥T) (A : Finset (Fin G.n)) (L : Fin G.n → Fin 3) :
    ∃ D, Bags G t A L D ∧ Closed G (A ∪ T) L D := by
  let U := fun E : I → Finset (Fin G.n) => univ.biUnion E
  let S := univ.filter (Bags G t A L)
  have init : S.Nonempty := by
    refine ⟨fun i => {(t i).val}, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    refine ⟨fun i => mem_singleton_self _, ?_, ?_, ?_, ?_⟩
    · intro i x hx
      rw [mem_singleton.mp hx]
      exact mem_union_right _ (t i).property
    · exact fun i x hx => congrArg L (mem_singleton.mp hx)
    · exact fun i j x h k => t.injective (Subtype.ext
        ((mem_singleton.mp h).symm.trans (mem_singleton.mp k)))
    · intro i x hx
      rw [mem_singleton.mp hx]
      exact .refl (mem_singleton_self _)
  obtain ⟨D, hd, hm⟩ := exists_max_image S (fun E => (U E).card) init
  have b := (mem_filter.mp hd).2
  refine ⟨D, b, ?_⟩
  intro i x hx y hy adj eq
  by_contra miss
  let E := fun j => if j = i then insert y (D j) else D j
  have sub (j) : D j ⊆ E j := by unfold E; split <;> simp
  have casesE (j z) (hz : z ∈ E j) : z ∈ D j ∨ (j = i ∧ z = y) := by
    unfold E at hz
    split at hz
    · exact (mem_insert.mp hz).elim (fun h => .inr ⟨by assumption, h⟩) Or.inl
    · exact .inl hz
  have ey : y ∈ E i := by simp [E]
  have good : Bags G t A L E := by
    refine ⟨fun j => sub j (b.root j), ?_, ?_, ?_, ?_⟩
    · intro j z hz
      rcases casesE j z hz with h | ⟨rfl, rfl⟩
      · exact b.inside j z h
      exact hy
    · intro j z hz
      rcases casesE j z hz with h | ⟨rfl, rfl⟩
      · exact b.same j z h
      exact eq.symm.trans (b.same _ _ hx)
    · intro j k z hj hk
      rcases casesE j z hj with h | ⟨h, rfl⟩ <;> rcases casesE k z hk with g | ⟨g, gz⟩
      · exact b.unique _ _ _ h g
      · exact (miss ⟨_, gz ▸ h⟩).elim
      · exact (miss ⟨_, g⟩).elim
      · exact h.trans g.symm
    · intro j z hz
      rcases casesE j z hz with h | ⟨rfl, rfl⟩
      · exact Within.mono (fun _ => @sub j _) (b.path j z h)
      exact .step (Within.mono (fun _ => @sub _ _) (b.path _ _ hx)) adj ey
  apply (not_lt_of_ge (hm E (mem_filter.mpr ⟨mem_univ _, good⟩)))
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨j, hj, sub j h⟩
  · intro h
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp (h (mem_biUnion.mpr ⟨i, mem_univ _, ey⟩))
    exact miss ⟨j, hj⟩

theorem Bags.connected (b : Bags G t A L D) (i : I) :
    (G.graph.induce (↑(D i) : Set (Fin G.n))).Connected := by
  let P := fun x => x ∈ D i
  have eq : (↑(D i) : Set (Fin G.n)) = {x | Within G.graph P (t i) x} := by
    ext x
    refine ⟨b.path i x, ?_⟩
    intro h
    change Within _ _ _ _ at h
    cases h <;> assumption
  rw [eq]
  let v : ↥{x | Within G.graph P (t i) x} := ⟨_, .refl (b.root i)⟩
  have r (x : ↥{x | Within G.graph P (t i) x}) :
      (G.graph.induce {x | Within G.graph P (t i) x}).Reachable v x :=
    PaperFour.Bundle.within_component_reachable (b.root i) x.property
  exact @SimpleGraph.Connected.mk _ _ (fun x y => (r x).symm.trans (r y)) ⟨v⟩

#print axioms grow
#print axioms Bags.connected
end Section6Pilot.Paired
