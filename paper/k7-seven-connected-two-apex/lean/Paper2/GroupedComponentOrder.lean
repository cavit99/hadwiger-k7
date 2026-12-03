module

public import Paper2.GroupedCleanWindow
public import Paper2.ClawExteriorFan

@[expose] public section

namespace Paper2.GroupedRailSections

open Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q m n g : ℕ}
variable (D : GroupedRailSections G q m n g)

theorem advancing_degree_le_two [Finite V] (input : BoundedTwExternalInputs)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q)
    (hlen : 1000 * (q + 2) < n) {a b : Fin (n + 1)} (hab : a < b)
    (hspan : a.val + 7 ≤ b.val)
    (clean : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → ∀ e,
      ¬ Handoff.sectionObstruction D.grouped i e)
    (j : Fin n) (o : D.grouped.movingRails) : ((D.grouped.advancingGraph j).neighborSet o).ncard ≤ 2 := by
  classical
  by_contra! hd
  let hom : D.grouped.Homogeneous := D.grouped_homogeneous
  obtain ⟨C, hAdj⟩ := RailDecomp.isolated_claw_of_large_degree hom hG hfree hq hlen j o (by omega) hab
  have moving (r : Fin 4) : ¬ D.grouped.Stationary (C.label r) := fun h =>
    C.advancing r ((h a).trans (h b).symm)
  have stable : C.hostBoundary.inducedLinkage.StableBridges :=
    hom.section_stable hab C.label C.label.injective moving
      (fun i r h => Or.inl (C.isolated i r h)) (D.grouped_stable hab)
  apply C.no_long_claw input input.EulerBipartite hG hom hspan stable hAdj
  · intro i P Q disj hx hy
    let next (r s : Fin 4) := r = 0 ∧ s = i.succ
    have hne {r s} (h : next r s) : r ≠ s := by
      obtain ⟨rfl, rfl⟩ := h
      exact (Fin.succ_ne_zero i).symm
    exact Handoff.no_twist_of_clean_advancing_interval hom hab C.label C.label.injective moving
      next (by intro r s h; exact hne h) clean ⟨0, i.succ, ⟨rfl, rfl⟩, P, Q, disj, hx, hy⟩
  · intro i l hne
    apply Handoff.no_tunnel_of_clean_advancing_interval hom hab C.label C.label.injective moving
      (IsolatedRailClaw.clawTunnelOrder l i) ?_ clean
    intro x y z h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · exact (Fin.succ_ne_zero l he.symm).elim
    · exact ⟨fun he => hne (Fin.succ_injective _ he.symm), Fin.succ_ne_zero l, Fin.succ_ne_zero i⟩
    · exact (hne (Fin.succ_injective _ he)).elim
    · exact (Fin.succ_ne_zero i he).elim

private theorem degree_of_clean_run [Finite V] (input : BoundedTwExternalInputs)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q)
    (hlong : 1000 * (q + 2) < n) {a len : ℕ} (h : a + len ≤ n) (hL : 7 ≤ len)
    (clean : ∀ i : Fin n, a ≤ i.val → i.val < a + len → ∀ e,
      ¬ Handoff.sectionObstruction D.grouped i e)
    (j : Fin n) (o : D.grouped.movingRails) :
    ((D.grouped.advancingGraph j).neighborSet o).ncard ≤ 2 := by
  let a' : Fin (n + 1) := ⟨a, by omega⟩
  let b' : Fin (n + 1) := ⟨a + len, by omega⟩
  have hab : a' < b' := show a < a + len from by omega
  refine D.advancing_degree_le_two input hG hfree hq hlong hab
    (show a + 7 ≤ a + len from by omega) ?_ j o
  intro i ha hb
  have ha' : a ≤ i.val := Fin.le_def.mp ha
  have hb' : i.val + 1 ≤ a + len := Fin.le_def.mp hb
  exact clean i ha' (Nat.lt_of_succ_le hb')

/-- Lemma 5.6 on the stabilised grouped rails. It yields a clean
consecutive interval of length L and a path or cycle order on each
advancing component, with at least two rails in every component. -/
theorem lemma_5_6 [Finite V] {w : ℕ}
    (D : GroupedRailSections G q m (groupedSectionCount w) (sectionGroupSize w))
    (input : BoundedTwExternalInputs) (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hq : 7 ≤ q) (hqw : q ≤ w) :
    ∃ a, a + cleanSectionCount w ≤ groupedSectionCount w ∧
      (∀ i : Fin (groupedSectionCount w), a ≤ i.val → i.val < a + cleanSectionCount w →
        ∀ e, ¬ Handoff.sectionObstruction D.grouped i e) ∧
      (∀ j : Fin (groupedSectionCount w), ∀ C : (D.grouped.advancingGraph j).ConnectedComponent,
        ∃ (k : ℕ) (label : Fin (k + 1) ≃ C.supp) (cyclic : Prop), 2 ≤ k + 1 ∧
          (cyclic → 3 ≤ k + 1) ∧ ∀ i l,
            (D.grouped.advancingGraph j).Adj (label i).val (label l).val ↔
              i.val + 1 = l.val ∨ l.val + 1 = i.val ∨
                cyclic ∧ ((i.val = 0 ∧ l.val = k) ∨ (l.val = 0 ∧ i.val = k))) := by
  obtain ⟨a, h, clean⟩ := Handoff.exists_clean_advancing_interval D.grouped_homogeneous hG hfree hq hqw
  have hlong := long_groupedSectionCount hqw
  have hL : 7 ≤ cleanSectionCount w := by
    have hp : 1 ≤ (w + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
    have hc : 10 ^ 9 ≤ 10 ^ 9 * (w + 2) ^ 8 := by omega
    have hm' : 10 ^ 9 * (w + 2) ^ 8 ≤ cleanSectionCount w :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  refine ⟨a, h, clean, fun j C => D.grouped.advancing_component_order j ?_ ?_ C⟩
  · exact D.degree_of_clean_run input hG hfree hq hlong h hL clean j
  · exact RailDecomp.advancingGraph_has_neighbour D.grouped_homogeneous hG hfree hq (by omega) j

end Paper2.GroupedRailSections
