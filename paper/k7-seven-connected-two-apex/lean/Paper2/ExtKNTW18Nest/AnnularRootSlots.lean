module

public import Paper2.ExtKNTW18Leaps.BandSplice

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph Paper2.ExtKNTW18Leaps

variable {V E : Type}

/-- Reserve a common slot for every consecutive pair of new-bank roots,
with the same traverser bound as the ordinary band schedule. -/
theorem band_schedule_with_consecutive_roots {p q : ℕ} {B : Graph V E}
    (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hsB : range s ⊆ V(B)) (hrB : range r ⊆ V(B))
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b)
    (hend : b (Fin.last q) = Fin.last p)
    (hshared : ∀ j i, s j = r i → j ≤ b i ∧ ∀ k < i, b k ≤ j)
    (home : V → Fin (q + 1))
    (hedge : ∀ e ∈ E(B), ∃ i : Fin (q + 1), ∀ v, B.Inc e v →
      (∃ j, s j = v ∧ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∨
      (∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val)) ∨
      (v ∉ range s ∧ v ∉ range r ∧ home v = i)) :
    ∃ a : BoundaryArcs V q, a.CoversEdges B ∧
      (∀ i, i ∈ a.slots (r i)) ∧
      (∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ a.slots (s j)) ∧
      (∀ i, a.traversers V(B) i ⊆ {s (b i), r i}) ∧
      a.traversers V(B) (Fin.last q) = ∅ ∧
      ∀ j k, j.val + 1 = k.val → (a.slots (r j) ∩ a.slots (r k)).Nonempty := by
  let Next := {jk : Fin (q + 1) × Fin (q + 1) // jk.1.val + 1 = jk.2.val}
  let a₀ (jk : Next) := r jk.1.1
  let a₁ (jk : Next) := r jk.1.2
  let L : E ⊕ Next → V → V → Prop :=
    Sum.elim B.IsLink (fun jk x y => (x = a₀ jk ∧ y = a₁ jk) ∨ (x = a₁ jk ∧ y = a₀ jk))
  let H : Graph V (E ⊕ Next) :=
    { vertexSet := V(B)
      IsLink := L
      isLink_symm := by
        rintro (e | jk) _
        · exact ⟨fun _ _ (h : B.IsLink e _ _) => h.symm⟩
        · exact ⟨fun _ _ h => h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
      eq_or_eq_of_isLink_of_isLink := by
        rintro (e | jk) x y u v h h'
        · exact (show B.IsLink e x y from h).left_eq_or_eq (show B.IsLink e u v from h')
        · rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
            rcases h' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      left_mem_of_isLink := by
        rintro (e | jk) x y h
        · exact (show B.IsLink e x y from h).left_mem
        · rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hrB (mem_range_self _)
          · exact hrB (mem_range_self _) }
  have hHedge : ∀ e ∈ E(H), ∃ i : Fin (q + 1), ∀ v, H.Inc e v →
      (∃ j, s j = v ∧ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∨
      (∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val)) ∨
      (v ∉ range s ∧ v ∉ range r ∧ home v = i) := by
    rintro (e | jk) he
    · obtain ⟨x, y, h⟩ := H.exists_isLink_of_mem_edgeSet he
      exact hedge e (show B.IsLink e x y from h).edge_mem
    · refine ⟨jk.1.2, fun v hv => Or.inr (Or.inl ?_)⟩
      obtain ⟨w, hw⟩ := hv
      rcases hw with (⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact ⟨jk.1.1, rfl, Or.inr jk.2⟩
      · exact ⟨jk.1.2, rfl, Or.inl rfl⟩
  obtain ⟨a, ha, har, has, hload, hzero⟩ :=
    BoundaryArcs.band_schedule s r hs hr (B := H) hsB hrB b hb hend hshared home hHedge
  refine ⟨a, ?_, har, has, hload, hzero, ?_⟩
  · intro e he
    obtain ⟨x, y, h⟩ := B.exists_isLink_of_mem_edgeSet he
    exact ha (.inl e) (show H.IsLink (.inl e) x y from h).edge_mem
  · intro j k hjk
    let jk : Next := ⟨(j, k), hjk⟩
    have h : H.IsLink (.inr jk) (r j) (r k) := Or.inl ⟨rfl, rfl⟩
    obtain ⟨i, hi⟩ := ha (.inr jk) h.edge_mem
    exact ⟨i, hi _ h.inc_left, hi _ h.inc_right⟩

end Paper2.ExtKNTW18Nest
