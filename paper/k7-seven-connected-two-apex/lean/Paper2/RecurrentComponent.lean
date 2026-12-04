module

public import Paper2.GroupedComponentOrder
public import Paper2.GroupedPathMarks

@[expose] public section

namespace Paper2.GroupedRailSections

open Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q m n g : ℕ} (D : GroupedRailSections G q m n g)

/-- Bridge records on a grouped section are the same records as in
every constituent fine section. -/
theorem grouped_bridge_iff (j : Fin n) (i : Fin m) (r s : Fin q) :
    D.grouped.BridgeAdjacent j.castSucc_le_succ r s ↔
      D.fine.BridgeAdjacent i.castSucc_le_succ r s := by
  let h := D.increasing j.castSucc_lt_succ
  change D.fine.BridgeAdjacent h.le r s ↔ _
  constructor
  · intro hAdj
    obtain ⟨j', _, _, hj'⟩ := (D.fine.bridgeAdjacent_iff_exists_fine h).mp hAdj
    exact (D.homogeneous.bridgeAdjacent j' i r s).mp hj'
  · exact D.homogeneous.bridgeAdjacent_in_slab h i

/-- A component in the recurrent advancing graph gives an embedding of
its rail labels, in any prescribed order, with no other advancing
neighbour in the fine decomposition. -/
theorem component_recurrent_data {t : ℕ} (j : Fin n) (i : Fin m)
    (C : (D.grouped.advancingGraph j).ConnectedComponent) (label : Fin t ≃ C.supp) :
    ∃ ρ : Fin t ↪ Fin q,
      (∀ r, ¬ D.fine.Stationary (ρ r)) ∧
      (∀ r s, (D.grouped.advancingGraph j).Adj (label r).val (label s).val ↔
        D.fine.BridgeAdjacent i.castSucc_le_succ (ρ r) (ρ s)) ∧
      ∀ r s, D.fine.BridgeAdjacent i.castSucc_le_succ (ρ r) s →
        s ∈ range ρ ∨ D.fine.Stationary s := by
  classical
  let ρ : Fin t ↪ Fin q := ⟨fun r => (label r).val.val,
    fun _ _ he => label.injective (Subtype.ext (Subtype.ext he))⟩
  refine ⟨ρ, ?_, fun r s => D.grouped_bridge_iff j i _ _, ?_⟩
  · intro r hs
    exact (label r).val.2 (fun cut => (hs (D.cuts cut)).trans (hs (D.cuts 0)).symm)
  · intro r s h
    by_cases hs : D.fine.Stationary s
    · exact Or.inr hs
    · let v : D.grouped.movingRails := ⟨s, D.grouped_moving j.castSucc_lt_succ hs⟩
      have adj : (D.grouped.advancingGraph j).Adj (label r).val v :=
        (D.grouped_bridge_iff j i _ _).mpr h
      have hC : v ∈ C.supp := C.mem_supp_of_adj_mem_supp (label r).property adj
      exact Or.inl ⟨label.symm ⟨v, hC⟩,
        congrArg (fun x : C.supp => x.val.val) (label.apply_symm_apply ⟨v, hC⟩)⟩

/-- Pull a recurrent path or cycle back to the actual fine rails, so
both drawing branches can consume the same connected component. -/
theorem exists_recurrent_path_or_cycle [Finite V] {w : ℕ}
    (D : GroupedRailSections G q m (groupedSectionCount w) (sectionGroupSize w))
    (input : BoundedTwExternalInputs) (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hq : 7 ≤ q) (hqw : q ≤ w) (i : Fin m) :
    ∃ (start t : ℕ) (ρ : Fin t ↪ Fin q),
      start + cleanSectionCount w ≤ groupedSectionCount w ∧ 2 ≤ t ∧
      (∀ l : Fin (groupedSectionCount w), start ≤ l.val → l.val < start + cleanSectionCount w →
        ∀ e, ¬ Handoff.sectionObstruction D.grouped l e) ∧
      (∀ r, ¬ D.fine.Stationary (ρ r)) ∧
      (∀ r s, D.fine.BridgeAdjacent i.castSucc_le_succ (ρ r) s →
        s ∈ range ρ ∨ D.fine.Stationary s) ∧
      ((∀ r s, D.fine.BridgeAdjacent i.castSucc_le_succ (ρ r) (ρ s) ↔
        railLinearNext r s ∨ railLinearNext s r) ∨
        (3 ≤ t ∧ ∀ r s, (railCycle t).Adj r s ↔ D.fine.BridgeAdjacent i.castSucc_le_succ (ρ r) (ρ s))) := by
  classical
  obtain ⟨start, len, clean, order⟩ := D.lemma_5_6 input hG hfree hq hqw
  have hlong := long_groupedSectionCount hqw
  let j : Fin (groupedSectionCount w) := ⟨0, by omega⟩
  obtain ⟨r, _, _⟩ := D.grouped_two_moving (by omega)
  let v : D.grouped.movingRails := ⟨r.val, D.grouped.moving_not_stationary j r⟩
  let C := (D.grouped.advancingGraph j).connectedComponentMk v
  obtain ⟨k, label, cyclic, hsize, hcycleSize, hOrd⟩ := order j C
  obtain ⟨ρ, moving, edges, closed⟩ := D.component_recurrent_data j i C label
  refine ⟨start, k + 1, ρ, len, hsize, clean, moving, closed, ?_⟩
  by_cases hcyc : cyclic
  · right
    refine ⟨hcycleSize hcyc, fun r s => ?_⟩
    rw [← edges, hOrd]
    have maxIndex (l : Fin (k + 1)) : l.val + 1 = k + 1 ↔ l.val = k := by omega
    change (r ≠ s ∧ ((r.val + 1 = s.val ∨ r.val + 1 = k + 1 ∧ s.val = 0) ∨
      (s.val + 1 = r.val ∨ s.val + 1 = k + 1 ∧ r.val = 0))) ↔ _
    simp only [hcyc, true_and, maxIndex]
    constructor
    · rintro ⟨_, ((h | ⟨hl, hr⟩) | (h | ⟨hr, hl⟩))⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr ⟨hr, hl⟩))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨hl, hr⟩))
    · intro h
      have hn : r ≠ s := by
        intro he
        subst s
        have hk := hcycleSize hcyc
        rcases h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
      refine ⟨hn, ?_⟩
      rcases h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h', h⟩)
      · exact Or.inl (Or.inr ⟨h', h⟩)
  · left
    intro r s
    rw [← edges, hOrd]
    simp [hcyc, railLinearNext]

end Paper2.GroupedRailSections
