import PaperFour

namespace PaperFour.FourRootRimMixedContacts
open C21 C21.Graph Finset
open scoped Classical
private theorem rim_cyclic_propagation {n : ℕ} (next : Fin n → Fin n)
    (hnext : ∀ i, (next i).val = (i.val + 1) % n)
    (P : Fin n → Prop) (step : ∀ i, P i → P (next i))
    (i : Fin n) (hi : P i) : ∀ j, P j := by
  have rise : ∀ a b : Fin n, a.val ≤ b.val → P a → P b := by
    intro a b hab ha
    have reach : ∀ d : ℕ, ∀ c : Fin n, c.val = a.val + d → P c := by
      intro d
      induction d with
      | zero =>
          intro c hc
          have e : c = a := Fin.ext (by omega)
          simpa only [e] using ha
      | succ d ih =>
          intro c hc
          have hc' := c.isLt
          have hd : a.val + d + 1 < n := by omega
          let k : Fin n := ⟨a.val + d, by omega⟩
          have e : next k = c := by
            apply Fin.ext
            calc
              (next k).val = (k.val + 1) % n := hnext k
              _ = a.val + d + 1 := Nat.mod_eq_of_lt hd
              _ = c.val := by omega
          rw [← e]
          exact step k (ih k rfl)
    exact reach (b.val - a.val) b (by omega)
  have hn := Nat.zero_lt_of_lt i.isLt
  let last : Fin n := ⟨n - 1, by omega⟩
  let zero : Fin n := ⟨0, hn⟩
  have hl : P last := rise i last (by
    change i.val ≤ n - 1
    have hi' := i.isLt
    omega) hi
  have e : next last = zero := by
    apply Fin.ext
    rw [hnext]
    change (n - 1 + 1) % n = 0
    rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  have hz := step last hl
  rw [e] at hz
  intro j
  exact rise zero j (Nat.zero_le _) hz

private theorem rim_directed_transition {V : Type} {n : ℕ}
    (f : Fin n → V) (next : Fin n → Fin n)
    (hnext : ∀ i, (next i).val = (i.val + 1) % n)
    (X Y Z : Set V) (hXY : Disjoint X Y) (hZ : Disjoint (X ∪ Y) Z)
    (hX : ∃ i, f i ∈ X) (hY : ∃ i, f i ∈ Y)
    (halt : ∀ i, (f i ∈ X ∪ Y ∧ f (next i) ∈ Z) ∨
      (f i ∈ Z ∧ f (next i) ∈ X ∪ Y)) :
    ∃ i, f i ∈ X ∧ f (next i) ∈ Z ∧ f (next (next i)) ∈ Y := by
  classical
  by_contra h
  have toZ : ∀ i, f i ∈ X ∪ Y → f (next i) ∈ Z := by
    intro i hi
    rcases halt i with hforward | hback
    · exact hforward.2
    · exact (Set.disjoint_left.mp hZ hi hback.1).elim
  have stepX : ∀ i, f i ∈ X → f (next (next i)) ∈ X := by
    intro i hi
    have hz := toZ i (Or.inl hi)
    have hu : f (next (next i)) ∈ X ∪ Y := by
      rcases halt (next i) with hforward | hback
      · exact (Set.disjoint_left.mp hZ hforward.1 hz).elim
      · exact hback.2
    rcases hu with hx | hy
    · exact hx
    · exact (h ⟨i, hi, hz, hy⟩).elim
  obtain ⟨i, hi⟩ := hX
  obtain ⟨j, hj⟩ := hY
  let P : Fin n → Prop := fun k => f k ∈ X ∨ f (next k) ∈ X
  have hp : ∀ k, P k → P (next k) := by
    intro k hk
    change f k ∈ X ∨ f (next k) ∈ X at hk
    rcases hk with hx | hx
    · exact Or.inr (stepX k hx)
    · exact Or.inl hx
  have hjp := rim_cyclic_propagation next hnext P hp i (Or.inl hi) j
  change f j ∈ X ∨ f (next j) ∈ X at hjp
  rcases hjp with hx | hx
  · exact Set.disjoint_left.mp hXY hx hj
  · exact Set.disjoint_left.mp hZ (Or.inl hx) (toZ j (Or.inr hj))

theorem four_root_rim_mixed_contacts : ∀ (V : Type) (G : SimpleGraph V) (L : List V) (X Y Z : Set V), let next := fun (i : Fin L.length) => (⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin L.length); L.Nodup → Disjoint X Y → Disjoint (X ∪ Y) Z → (∃ a ∈ L, a ∈ X) → (∃ c ∈ L, c ∈ Y) → (∀ i : Fin L.length, G.Adj (L.get i) (L.get (next i))) → (∀ i : Fin L.length, (L.get i ∈ X ∪ Y ∧ L.get (next i) ∈ Z) ∨ (L.get i ∈ Z ∧ L.get (next i) ∈ X ∪ Y)) → ∃ u v, u ≠ v ∧ u ∈ Z ∧ v ∈ Z ∧ (∀ w, w = u ∨ w = v → (∃ x ∈ X, G.Adj x w) ∧ (∃ y ∈ Y, G.Adj y w)) := by
  intro V G L X Y Z
  dsimp only
  intro hL hXY hZ hX hY hAdj halt
  let next : Fin L.length → Fin L.length := fun i =>
    ⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have hnext (i : Fin L.length) : (next i).val = (i.val + 1) % L.length := rfl
  change (∀ i, G.Adj (L.get i) (L.get (next i))) at hAdj
  change (∀ i, (L.get i ∈ X ∪ Y ∧ L.get (next i) ∈ Z) ∨
    (L.get i ∈ Z ∧ L.get (next i) ∈ X ∪ Y)) at halt
  have index {a : V} (ha : a ∈ L) : ∃ i : Fin L.length, L.get i = a := by
    first
    | exact List.mem_iff_get.mp ha
    | simpa only [eq_comm] using (List.mem_iff_get.mp ha)
    | obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨i, hi⟩, by simpa using he⟩
  have indexSet (S : Set V) (hs : ∃ a ∈ L, a ∈ S) : ∃ i, L.get i ∈ S := by
    obtain ⟨a, ha, hs⟩ := hs
    obtain ⟨i, e⟩ := index ha
    exact ⟨i, by rw [e]; exact hs⟩
  have hx := indexSet X hX
  have hy := indexSet Y hY
  obtain ⟨i, hiX, hiZ, hiY⟩ :=
    rim_directed_transition L.get next hnext X Y Z hXY hZ hx hy halt
  have hZ' : Disjoint (Y ∪ X) Z := by
    simpa only [Set.union_comm Y X] using hZ
  have halt' : ∀ k, (L.get k ∈ Y ∪ X ∧ L.get (next k) ∈ Z) ∨
      (L.get k ∈ Z ∧ L.get (next k) ∈ Y ∪ X) := by
    intro k
    simpa only [Set.union_comm Y X] using halt k
  obtain ⟨j, hjY, hjZ, hjX⟩ :=
    rim_directed_transition L.get next hnext Y X Z hXY.symm hZ' hy hx halt'
  have hinj : Function.Injective L.get := by
    first
    | exact List.nodup_iff_injective_get.mp hL
    | exact hL.get_injective
    | intro a b e
      exact (hL.get_inj_iff).mp e
    | exact?
  have hne : L.get (next i) ≠ L.get (next j) := by
    intro h
    have e := hinj h
    have hx' : L.get (next (next i)) ∈ X := by
      rw [e]
      exact hjX
    exact Set.disjoint_left.mp hXY hx' hiY
  refine ⟨L.get (next i), L.get (next j), hne, hiZ, hjZ, ?_⟩
  intro w hw
  rcases hw with e | e
  · rw [e]
    exact ⟨⟨_, hiX, hAdj i⟩, ⟨_, hiY, (hAdj (next i)).symm⟩⟩
  · rw [e]
    exact ⟨⟨_, hjX, (hAdj (next j)).symm⟩, ⟨_, hjY, hAdj j⟩⟩

end PaperFour.FourRootRimMixedContacts

#print axioms PaperFour.FourRootRimMixedContacts.four_root_rim_mixed_contacts
