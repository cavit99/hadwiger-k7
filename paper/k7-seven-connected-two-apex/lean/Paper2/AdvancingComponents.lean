module

public import Paper2.ClawCrossing
public import Paper2.IsolatedClawPage
public import Paper2.ComponentOrder
public import Paper2.ComponentStationary

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}

/-- The recurrent adjacency graph on the advancing rail labels. -/
def RailDecomp.advancingGraph (D : RailDecomp G q (n + 1)) (j : Fin n) :
    SimpleGraph D.movingRails where
  Adj r s := D.BridgeAdjacent j.castSucc_le_succ r.val s.val
  symm := ⟨fun _ _ h => D.bridgeAdjacent_symm _ h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace RailDecomp

variable (hom : D.Homogeneous)

include hom

/-- Every vertex of the advancing graph has a neighbour. -/
theorem advancingGraph_has_neighbour [Finite V]
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (hn : 11 ≤ n)
    (j : Fin n) (r : D.movingRails) : ∃ s, (D.advancingGraph j).Adj r s := by
  have hcon : (⊥ : SimpleGraph (Fin 1)).Connected := by
    constructor
    intro u v
    rw [Subsingleton.elim u v]
  have hS := hom.component_stationary_ncard_le_four hn hfree j (fun _ : Fin 1 => r.val)
    (⊥ : SimpleGraph (Fin 1)) hcon (fun _ => r.2)
    (fun _ _ h => h.elim)
  obtain ⟨s, hs, adj⟩ := hom.exists_moving_neighbour hG hq (by omega) j r.2 hS
  exact ⟨⟨s, hs⟩, adj⟩

/-- Any advancing rail of degree at least three gives an isolated claw
on the actual chosen slab. -/
theorem isolated_claw_of_large_degree [Finite V] (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (hn : 1000 * (q + 2) < n)
    (j : Fin n) (o : D.movingRails) (hd : 3 ≤ ((D.advancingGraph j).neighborSet o).ncard)
    {a b : Fin (n + 1)} (hab : a < b) :
    ∃ C : IsolatedRailClaw D hab,
      ∀ i : Fin 3, D.BridgeAdjacent hab.le (C.label 0) (C.label i.succ) := by
  classical
  obtain ⟨leaves, hLeaves, cardLeaves⟩ := Set.exists_subset_card_eq hd
  have hFin : Nat.card leaves = 3 := by rw [Nat.card_coe_set_eq, cardLeaves]
  let leaf : Fin 3 ≃ leaves := (Finite.equivFinOfCardEq hFin).symm
  let L : Fin 3 ↪ Fin q := ⟨fun i => (leaf i).val.val, fun _ _ he =>
    leaf.injective (Subtype.ext (Subtype.ext he))⟩
  have ladj (i : Fin 3) : D.BridgeAdjacent j.castSucc_le_succ o.val (L i) :=
    hLeaves (leaf i).2
  let σ : Fin 4 ↪ Fin q := ⟨Fin.cases o.val L, by
    intro r s he
    cases r using Fin.cases with
    | zero =>
      cases s using Fin.cases with
      | zero => rfl
      | succ s => exact ((ladj s).1 he).elim
    | succ r =>
      cases s using Fin.cases with
      | zero => exact ((ladj r).1 he.symm).elim
      | succ s => exact congrArg Fin.succ (L.injective he)⟩
  have moving (r : Fin 4) : ¬ D.Stationary (σ r) := by
    cases r using Fin.cases with
    | zero => exact o.2
    | succ i => exact (leaf i).val.2
  have hadj (i : Fin 4) (hi : i ≠ 0) : D.BridgeAdjacent j.castSucc_le_succ (σ 0) (σ i) := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => exact ladj i
  have isolate (i : Fin 4) (r : Fin q) (h : D.BridgeAdjacent hab.le (σ i) r) :
      r ∈ range σ := by
    by_contra hOut
    obtain ⟨i', _, _, h'⟩ := (D.bridgeAdjacent_iff_exists_fine hab).mp h
    exact Handoff.advancing_claw_isolated hom hG hfree σ moving j hadj hn i hOut
      ((hom.bridgeAdjacent i' j (σ i) r).mp h')
  have no_edge {r s : Fin 3} (hne : r ≠ s) (edge : D.BridgeAdjacent hab.le (L r) (L s)) : False := by
    obtain ⟨i', _, _, h'⟩ := (D.bridgeAdjacent_iff_exists_fine hab).mp edge
    have leafEdge := (hom.bridgeAdjacent i' j (L r) (L s)).mp h'
    let f : Fin 3 → Fin q := Fin.cases o.val (Fin.cases (L r) (fun _ => L s))
    have inj : Function.Injective f := by
      intro a b he
      fin_cases a <;> fin_cases b
      · rfl
      · exact ((ladj r).1 he).elim
      · exact ((ladj s).1 he).elim
      · exact ((ladj r).1 he.symm).elim
      · rfl
      · exact (hne (L.injective he)).elim
      · exact ((ladj s).1 he.symm).elim
      · exact (hne (L.injective he.symm)).elim
      · rfl
    let ψ : Fin 3 ↪ Fin q := ⟨f, inj⟩
    have hm (i : Fin 3) : ¬ D.Stationary (ψ i) := by
      fin_cases i
      · exact o.2
      · exact (leaf r).val.2
      · exact (leaf s).val.2
    apply Handoff.no_advancing_triangle hom hG hfree hq hn ψ hm j
    intro u v huv
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · exact ladj r
    · exact ladj s
    · exact D.bridgeAdjacent_symm _ (ladj r)
    · exact (huv rfl).elim
    · exact leafEdge
    · exact D.bridgeAdjacent_symm _ (ladj s)
    · exact D.bridgeAdjacent_symm _ leafEdge
    · exact (huv rfl).elim
  refine ⟨⟨σ, fun i => neq_of_not_stationary hom hab (moving i), isolate, ?_⟩, ?_⟩
  · intro i j hne edge
    change D.BridgeAdjacent hab.le (Fin.cases o.val L i.succ) (Fin.cases o.val L j.succ) at edge
    rw [Fin.cases_succ, Fin.cases_succ] at edge
    exact no_edge hne edge
  · exact fun i => hom.bridgeAdjacent_in_slab hab j (hadj i.succ (Fin.succ_ne_zero _))

omit hom

/-- Relabel a connected component by its path or cycle order, including
the absence of a singleton component. -/
theorem advancing_component_order [Finite V] (j : Fin n)
    (degree : ∀ o, ((D.advancingGraph j).neighborSet o).ncard ≤ 2)
    (neighbour : ∀ o, ∃ s, (D.advancingGraph j).Adj o s)
    (C : (D.advancingGraph j).ConnectedComponent) :
    ∃ (k : ℕ) (label : Fin (k + 1) ≃ C.supp) (cyclic : Prop), 2 ≤ k + 1 ∧
      (cyclic → 3 ≤ k + 1) ∧
      ∀ i l, (D.advancingGraph j).Adj (label i).val (label l).val ↔
        i.val + 1 = l.val ∨ l.val + 1 = i.val ∨
          cyclic ∧ ((i.val = 0 ∧ l.val = k) ∨ (l.val = 0 ∧ i.val = k)) := by
  let A := D.advancingGraph j
  have hdeg (o : C.supp) : ((A.induce C.supp).neighborSet o).ncard ≤ 2 :=
    (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn).trans
      (degree o.val)
  obtain ⟨k, label, cyclic, hc, adj⟩ :=
    exists_path_or_cycle_order C.maximal_connected_induce_supp.1 hdeg
  have hsize : 2 ≤ k + 1 := by
    obtain ⟨s, hs⟩ := neighbour (label 0).val
    have hsC : s ∈ C.supp := C.mem_supp_of_adj_mem_supp (label 0).2 hs
    let i := label.symm ⟨s, hsC⟩
    have hne : i ≠ 0 := fun hi => hs.ne (congrArg (fun i => (label i).val)
      hi.symm |>.trans (congrArg Subtype.val (label.apply_symm_apply ⟨s, hsC⟩)))
    have hi := i.isLt
    have hpos := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
    omega
  exact ⟨k, label, cyclic, hsize, hc, adj⟩

end RailDecomp

end Paper2
