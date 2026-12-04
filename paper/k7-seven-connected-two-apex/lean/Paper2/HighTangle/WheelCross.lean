module

public import Paper2.HighTangle.DispersedApex

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

/-- The start bags of the two diagonals and of the connector between apices. -/
def wheelCrossSource : Fin 3 → Fin 7 := ![0, 1, 5]

/-- The end bags of the two diagonals and of the connector between apices. -/
def wheelCrossTarget : Fin 3 → Fin 7 := ![2, 3, 6]

def isWheelCrossPair (i j : Fin 7) : Prop :=
  ∃ k, (i = wheelCrossSource k ∧ j = wheelCrossTarget k) ∨ (i = wheelCrossTarget k ∧ j = wheelCrossSource k)

/-- The wheel on rim vertices 0 to 3 and centre 4, with both apices 5 and 6
adjacent to every wheel vertex. Its three missing edges are the two rim
diagonals and the edge between the apices. -/
def wheelWithApices : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ ¬ isWheelCrossPair i j
  symm := ⟨by
    rintro i j ⟨hne, hn⟩
    refine ⟨hne.symm, ?_⟩
    rintro ⟨k, h | h⟩
    · exact hn ⟨k, Or.inr h.symm⟩
    · exact hn ⟨k, Or.inl h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem wheelCrossSource_injective : Function.Injective wheelCrossSource := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem wheelCrossSource_ne_target (k : Fin 3) : wheelCrossSource k ≠ wheelCrossTarget k := by
  fin_cases k <;> decide

/-- The final minor construction in Theorem 4.2. The three walks join the
endpoint bags of the missing edges in order. The first two are the diagonal
cross and the last goes between the apices, using the private fork if needed. -/
theorem k7_minor_of_wheel_and_cross {V : Type} {G : SimpleGraph V}
    (M : MinorModel wheelWithApices G) (x y : Fin 3 → V)
    (P : ∀ i, G.Walk (x i) (y i)) (hp : ∀ i, (P i).IsPath)
    (hx : ∀ i, x i ∈ M.bag (wheelCrossSource i))
    (hy : ∀ i, y i ∈ M.bag (wheelCrossTarget i))
    (outside : ∀ i j, Disjoint {v | v ∈ (P i).support ∧ v ≠ x i ∧ v ≠ y i} (M.bag j))
    (apart : Pairwise fun i j => Disjoint
      {v | v ∈ (P i).support ∧ v ≠ x i ∧ v ≠ y i} {v | v ∈ (P j).support ∧ v ≠ x j ∧ v ≠ y j}) :
    HasK7Minor G := by
  have hne (i : Fin 3) : x i ≠ y i := fun h =>
    Set.disjoint_left.1 (M.disjoint (wheelCrossSource_ne_target i)) (hx i) (h.symm ▸ hy i)
  have hnil (i : Fin 3) : ¬ (P i).Nil := fun h => hne i (Walk.Nil.eq h)
  let L (i : Fin 3) : Set V := {v | v ∈ (P i).dropLast.support}
  let B (j : Fin 7) := M.bag j ∪ ⋃ i : {i // wheelCrossSource i = j}, L i.val
  have hbase (j : Fin 7) : M.bag j ⊆ B j := subset_union_left
  have hprefix {i : Fin 3} {v : V} (hv : v ∈ L i) :
      v = x i ∨ v ∈ (P i).support ∧ v ≠ x i ∧ v ≠ y i := by
    by_cases he : v = x i
    · exact Or.inl he
    have hs := (hp i).support_nodup
    rw [← (P i).support_dropLast_concat (hnil i), List.nodup_append'] at hs
    have hv' : v ∈ (P i).support := by
      rw [← (P i).support_dropLast_concat (hnil i)]
      exact List.mem_append_left _ hv
    exact Or.inr ⟨hv', he, fun h => hs.2.2 hv (List.mem_singleton.2 h)⟩
  have hloc {j : Fin 7} {v : V} (hv : v ∈ B j) :
      v ∈ M.bag j ∨ ∃ i, wheelCrossSource i = j ∧
        v ∈ (P i).support ∧ v ≠ x i ∧ v ≠ y i := by
    rcases hv with h | h
    · exact Or.inl h
    obtain ⟨⟨i, hi⟩, hL⟩ := mem_iUnion.1 h
    rcases hprefix hL with rfl | hv
    · exact Or.inl (hi ▸ hx i)
    · exact Or.inr ⟨i, hi, hv⟩
  have hconnected (j : Fin 7) : (G.induce (B j)).Connected := by
    by_cases h : ∃ i, wheelCrossSource i = j
    · obtain ⟨i, rfl⟩ := h
      have he : B (wheelCrossSource i) = M.bag (wheelCrossSource i) ∪ L i := by
        ext v
        simp only [B, mem_union, mem_iUnion, Subtype.exists]
        constructor
        · rintro (h | ⟨k, hk, h⟩)
          · exact Or.inl h
          · exact Or.inr (wheelCrossSource_injective hk ▸ h)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨i, rfl, h⟩
      rw [he]
      exact induce_union_connected (M.connected _).preconnected
        (P i).dropLast.connected_induce_support.preconnected
        ⟨x i, hx i, (P i).dropLast.start_mem_support⟩
    · have he : B j = M.bag j := by
        refine le_antisymm (fun v hv => ?_) (hbase j)
        exact (hloc hv).resolve_right (fun ⟨i, hi, _⟩ => h ⟨i, hi⟩)
      exact he.symm ▸ M.connected j
  have hdisjoint : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j h
    refine Set.disjoint_left.2 fun v hv hw => ?_
    rcases hloc hv with hv | ⟨a, ha, hv⟩ <;> rcases hloc hw with hw | ⟨b, hb, hw⟩
    · exact Set.disjoint_left.1 (M.disjoint h) hv hw
    · exact Set.disjoint_left.1 (outside b i) hw hv
    · exact Set.disjoint_left.1 (outside a j) hv hw
    · exact Set.disjoint_left.1 (apart (by rintro rfl; exact h (ha.symm.trans hb))) hv hw
  have contact (k : Fin 3) : ∃ v ∈ B (wheelCrossSource k), ∃ w ∈ B (wheelCrossTarget k), G.Adj v w :=
    ⟨(P k).penultimate, Or.inr (mem_iUnion.2 ⟨⟨k, rfl⟩, (P k).dropLast.end_mem_support⟩),
      y k, hbase _ (hy k), (P k).adj_penultimate (hnil k)⟩
  refine ⟨⟨B, hconnected, hdisjoint, ?_⟩⟩
  intro i j hij
  by_cases h : isWheelCrossPair i j
  · obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact contact k
    · obtain ⟨v, hv, w, hw, hadj⟩ := contact k
      exact ⟨w, hw, v, hv, hadj.symm⟩
  · obtain ⟨v, hv, w, hw, hadj⟩ := M.contact ⟨hij.ne, h⟩
    exact ⟨v, hbase _ hv, w, hbase _ hw, hadj⟩

end Paper2.HighTangle
