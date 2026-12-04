module

public import Paper2.HighTangle.WheelRingTemplate
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

/-- Translated copies meet the common exterior path at their spine ports. -/
def wheelCopies (p : ℕ) : SimpleGraph (Fin p × Fin 93) where
  Adj x y := (x.1 = y.1 ∧ wheelGadget.Adj x.2 y.2) ∨
    (x.2 = wheelSpine ∧ y.2 = wheelSpine ∧ (pathGraph p).Adj x.1 y.1)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩)
    (fun h => Or.inr ⟨h.2.1, h.1, h.2.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.ne rfl) (fun h => h.2.2.ne rfl)⟩

def wheelCopyEmbedding {p : ℕ} (i : Fin p) : wheelGadget ↪g wheelCopies p where
  toFun u := (i, u)
  inj' _ _ h := congrArg Prod.snd h
  map_rel_iff' := by
    intro a b
    change (i = i ∧ wheelGadget.Adj a b) ∨
      (a = wheelSpine ∧ b = wheelSpine ∧ (pathGraph p).Adj i i) ↔ wheelGadget.Adj a b
    simp

def wheelSpineHom (p : ℕ) : pathGraph p →g wheelCopies p :=
  ⟨fun i => (i, wheelSpine), fun h => Or.inr ⟨rfl, rfl, h⟩⟩

@[instance_reducible] noncomputable def wheelCopyOrder (p : ℕ) : LinearOrder (Fin p × Fin 93) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

private theorem path_degree_le_two {p : ℕ} (i : Fin p) : degree (pathGraph p) i ≤ 2 := by
  let f (j : (pathGraph p).neighborSet i) : Fin 2 := if j.val.val < i.val then 0 else 1
  have hf : Function.Injective f := by
    intro a b he
    have ha := pathGraph_adj.1 (show (pathGraph p).Adj i a.val from a.2)
    have hb := pathGraph_adj.1 (show (pathGraph p).Adj i b.val from b.2)
    apply Subtype.ext
    apply Fin.ext
    change (if a.val.val < i.val then (0 : Fin 2) else 1) =
      (if b.val.val < i.val then (0 : Fin 2) else 1) at he
    split_ifs at he <;> omega
  have h := Nat.card_le_card_of_injective f hf
  simpa only [degree, Nat.card_coe_set_eq, Nat.card_fin] using h

private theorem wheelCopies_neighbors {p : ℕ} (x : Fin p × Fin 93) :
    (wheelCopies p).neighborSet x =
      (fun u => (x.1, u)) '' wheelGadget.neighborSet x.2 ∪
        (if x.2 = wheelSpine then (fun i => (i, wheelSpine)) '' (pathGraph p).neighborSet x.1 else ∅) := by
  classical
  ext y
  change (x.1 = y.1 ∧ wheelGadget.Adj x.2 y.2) ∨
    (x.2 = wheelSpine ∧ y.2 = wheelSpine ∧ (pathGraph p).Adj x.1 y.1) ↔ _
  constructor
  · rintro (⟨he, ha⟩ | ⟨hx, hy, ha⟩)
    · exact Or.inl ⟨y.2, ha, Prod.ext he rfl⟩
    · exact Or.inr (by rw [ite_eq_left hx]; exact ⟨y.1, ha, Prod.ext rfl hy.symm⟩)
  · rintro (⟨v, hv, rfl⟩ | h)
    · exact Or.inl ⟨rfl, hv⟩
    · by_cases hx : x.2 = wheelSpine
      · rw [ite_eq_left hx] at h
        obtain ⟨v, hv, rfl⟩ := h
        exact Or.inr ⟨hx, rfl, hv⟩
      · rw [ite_eq_right hx] at h
        exact h.elim

theorem wheelCopies_subcubic {p : ℕ} (x : Fin p × Fin 93) : degree (wheelCopies p) x ≤ 3 := by
  classical
  unfold degree
  rw [wheelCopies_neighbors]
  by_cases hx : x.2 = wheelSpine
  · rw [ite_eq_left hx]
    refine (ncard_union_le _ _).trans ?_
    rw [ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      ncard_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    have h := wheelGadget_degree x.2
    rw [ite_eq_left hx] at h
    exact Nat.add_le_add h (path_degree_le_two x.1)
  · rw [ite_eq_right hx, union_empty, ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    simpa only [degree, ite_eq_right hx] using wheelGadget_degree x.2

theorem wheelCopy_leaf_degree {p : ℕ} (i : Fin p) (j : Fin 6) (a : Fin 2) :
    degree (wheelCopies p) (wheelCopyEmbedding i (wheelCentreInclusion (wheelForkLeaf j a))) = 1 := by
  classical
  have hn : wheelCentreInclusion (wheelForkLeaf j a) ≠ wheelSpine := by
    fin_cases j <;> fin_cases a <;> decide
  let v := wheelCentreInclusion (wheelForkLeaf j a)
  change ((wheelCopies p).neighborSet (i, v)).ncard = 1
  rw [wheelCopies_neighbors, ite_eq_right (show v ≠ wheelSpine from hn), union_empty,
    ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  exact wheelGadget_leaf_degree _ _

end Paper2.HighTangle
