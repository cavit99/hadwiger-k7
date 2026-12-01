import C21.Restriction
import C21.Quotient

namespace C21.Graph.BilightGlobal

variable {G : Graph}

/-- At a degree-five vertex, a clique neighbourhood and one exterior
component reaching all five neighbours give the seven required bags. -/
theorem cliqueNeighbourhood (minimal : MinBad 7 G) (five : KConnected 5 G)
    (v : Fin G.n) (dv : G.deg v = 5) :
    ∃ a b, G.graph.Adj v a ∧ G.graph.Adj v b ∧ a ≠ b ∧ ¬G.graph.Adj a b := by
  classical
  by_contra missing
  have adj {a b : Fin G.n} (ha : a ∈ G.neighbours v) (hb : b ∈ G.neighbours v) (ne : a ≠ b) :
      G.graph.Adj a b := by_contra (fun no => missing
        ⟨a,b,(mem_neighbours _ _ _).mp ha,(mem_neighbours _ _ _).mp hb,ne,no⟩)
  have size := SmallOrder.seven_le_order G minimal.1.1 minimal.1.2.2.1
  obtain ⟨D,sub,lower,model⟩ := neighbourhoodQuotient G five v (by omega)
  have eq : G.neighbours v = D :=
    (Finset.eq_of_subset_of_card_le sub (by rwa [card_neighbours,dv])).symm
  let r : Fin 5 ≃ ↥(G.neighbours v) := Fintype.equivOfCardEq (by simp [card_neighbours,dv])
  let f : Fin 7 → Slot ↥(G.neighbours v) :=
    Fin.cases .centre (Fin.cases .exterior (fun i => .root (r i)))
  have fi : Function.Injective f := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · refine Fin.cases ?_ (fun j => ?_) j <;> intro h <;> contradiction
    · refine Fin.cases ?_ (fun i => ?_) i <;> intro h <;> contradiction
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun _ => rfl
      · intro h; contradiction
      · intro h; contradiction
      · intro h
        exact congrArg (fun k : Fin 5 => k.succ.succ) (r.injective (Slot.root.inj h))
  apply minimal.1.2.2.2
  apply IsMinor.trans _ model
  refine ⟨Model.ofInjectiveHom f fi ?_⟩
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact fun h => (h.1 rfl).elim
  · refine Fin.cases ?_ (fun _ _ => trivial) j
    exact fun h => (h.2 (.inl ⟨rfl,rfl⟩)).elim
  · refine Fin.cases ?_ (fun _ _ => trivial) i
    exact fun h => (h.2 (.inr ⟨rfl,rfl⟩)).elim
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun h => (h.1 rfl).elim
    · exact fun _ => eq ▸ (r j).property
    · exact fun _ => eq ▸ (r i).property
    · intro h
      apply adj (r i).property (r j).property
      exact fun e => h.1 (congrArg (fun k : Fin 5 => k.succ.succ) (r.injective (Subtype.ext e)))

end C21.Graph.BilightGlobal
