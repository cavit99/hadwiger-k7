module

public import Paper2.Elementary
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V W : Type} {G : SimpleGraph V}

/-- The join of an edge with the graph `H`. -/
def joinTwo (H : SimpleGraph V) : SimpleGraph (Fin 2 ⊕ V) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inr a, .inr b => H.Adj a b
    | _, _ => True
  symm := ⟨by intro x y; cases x <;> cases y <;> simp [ne_comm, adj_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

@[simp] theorem joinTwo_adj_inr_inr (H : SimpleGraph V) (u v : V) :
    (joinTwo H).Adj (.inr u) (.inr v) ↔ H.Adj u v := Iff.rfl

theorem joinTwo_adj_inl (H : SimpleGraph V) (a : Fin 2) (z : Fin 2 ⊕ V) :
    (joinTwo H).Adj (.inl a) z ↔ z ≠ .inl a := by
  cases z <;> simp [joinTwo, ne_comm]

private theorem joinTwo_degree_inr [Finite V] (H : SimpleGraph V) (v : V) :
    degree (joinTwo H) (.inr v) = 2 + degree H v := by
  change order ↥((joinTwo H).neighborSet (.inr v)) = 2 + order ↥(H.neighborSet v)
  let e : (Fin 2 ⊕ ↥(H.neighborSet v)) ≃ ↥((joinTwo H).neighborSet (.inr v)) := {
    toFun x := match x with
      | .inl a => ⟨.inl a, trivial⟩
      | .inr w => ⟨.inr w.1, w.2⟩
    invFun x := match x with
      | ⟨.inl a, _⟩ => .inl a
      | ⟨.inr w, hw⟩ => .inr ⟨w, hw⟩
    left_inv := by intro x; cases x <;> rfl
    right_inv := by rintro ⟨x, hx⟩; cases x <;> rfl }
  rw [order, Nat.card_congr e.symm, Nat.card_sum, Nat.card_fin]

theorem edgeCount_joinTwo [Finite V] (H : SimpleGraph V) :
    edgeCount (joinTwo H) = edgeCount H + 2 * order V + 1 := by
  classical
  let := Fintype.ofFinite V
  have hleft (a : Fin 2) : degree (joinTwo H) (.inl a) = 1 + order V := by
    have hs : (joinTwo H).neighborSet (.inl a) = ({Sum.inl a} : Set (Fin 2 ⊕ V))ᶜ := by
      ext z
      exact joinTwo_adj_inl H a z
    rw [degree, hs, Set.ncard_compl, Set.ncard_singleton, Nat.card_sum, Nat.card_fin]
    change 2 + order V - 1 = _
    omega
  have hs := sum_degree (joinTwo H)
  rw [Fintype.sum_sum_type] at hs
  simp only [hleft, joinTwo_degree_inr, Fintype.card_fin, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sum_degree] at hs
  have hc : Fintype.card V = order V := Nat.card_eq_fintype_card.symm
  rw [hc] at hs
  norm_num at hs
  omega

/-- Pull disjoint shores through a vertex deletion. -/
theorem IsKConnected.delete [Finite V] {k : ℕ} (h : IsKConnected k G) {S : Set V}
    (hS : S.ncard ≤ k) :
    IsKConnected (k - S.ncard) (delete G S) := by
  refine ⟨?_, ?_⟩
  · have hn := h.1
    rw [order_delete]
    omega
  · intro A B hA hB hd hab
    let f : ↥Sᶜ → V := Subtype.val
    have hsep := h.2 (f '' A) (f '' B) (hA.image _) (hB.image _)
      (Set.disjoint_image_of_injective Subtype.val_injective hd)
      (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hab a ha b hb)
    have heq : (f '' A ∪ f '' B)ᶜ = S ∪ f '' (A ∪ B)ᶜ := by
      ext x
      constructor
      · intro hx
        by_cases hxs : x ∈ S
        · exact Or.inl hxs
        · refine Or.inr ⟨⟨x, hxs⟩, ?_, rfl⟩
          rintro (ha | hb)
          · exact hx (Or.inl ⟨_, ha, rfl⟩)
          · exact hx (Or.inr ⟨_, hb, rfl⟩)
      · rintro (hx | ⟨x, hx, rfl⟩) (⟨a, ha, he⟩ | ⟨b, hb, he⟩)
        · exact a.2 (show f a ∈ S by rw [he]; exact hx)
        · exact b.2 (show f b ∈ S by rw [he]; exact hx)
        · exact hx (Or.inl (Subtype.val_injective he ▸ ha))
        · exact hx (Or.inr (Subtype.val_injective he ▸ hb))
    rw [heq] at hsep
    have hcard := Set.ncard_union_le S (f '' (A ∪ B)ᶜ)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
    omega

theorem joinTwo_connected [Finite V] {H : SimpleGraph V} {k : ℕ} (h : IsKConnected k H) :
    IsKConnected (k + 2) (joinTwo H) := by
  refine ⟨?_, ?_⟩
  · change k + 2 < Nat.card (Fin 2 ⊕ V)
    rw [Nat.card_sum, Nat.card_fin]
    have hn := h.1
    change k < Nat.card V at hn
    omega
  · intro A B hA hB hd hab
    have left_apex (a : Fin 2) : Sum.inl a ∉ A := by
      intro ha
      obtain ⟨b, hb⟩ := hB
      exact hab _ ha b hb ((joinTwo_adj_inl H a b).2
        (fun he => Set.disjoint_left.1 hd ha (he ▸ hb)))
    have right_apex (a : Fin 2) : Sum.inl a ∉ B := by
      intro hb
      obtain ⟨a', ha'⟩ := hA
      exact hab a' ha' _ hb (((joinTwo_adj_inl H a a').2
        (fun he => Set.disjoint_left.1 hd (he ▸ ha') hb)).symm)
    let A' : Set V := Sum.inr ⁻¹' A
    let B' : Set V := Sum.inr ⁻¹' B
    have hA' : A'.Nonempty := by
      obtain ⟨a | a, ha⟩ := hA
      · exact (left_apex a ha).elim
      · exact ⟨a, ha⟩
    have hB' : B'.Nonempty := by
      obtain ⟨b | b, hb⟩ := hB
      · exact (right_apex b hb).elim
      · exact ⟨b, hb⟩
    have hsep := h.2 A' B' hA' hB'
      (Set.disjoint_left.2 (fun _ ha hb => Set.disjoint_left.1 hd ha hb))
      (fun a ha b hb hadj => hab (.inr a) ha (.inr b) hb hadj)
    have heq : (A ∪ B)ᶜ = range Sum.inl ∪ Sum.inr '' (A' ∪ B')ᶜ := by
      ext z
      cases z with
      | inl a => simp [left_apex a, right_apex a]
      | inr v => simp [A', B']
    have hdisj : Disjoint (range (Sum.inl : Fin 2 → Fin 2 ⊕ V))
        (Sum.inr '' (A' ∪ B')ᶜ) := by
      rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, _, h⟩
      cases h
    rw [heq, Set.ncard_union_eq hdisj, Set.ncard_range_of_injective Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Nat.card_fin]
    omega

/-- Deleting the two apex vertices discards at most two branch sets. -/
theorem k5_minor_of_k7_joinTwo [Finite V] {H : SimpleGraph V} (h : HasK7Minor (joinTwo H)) :
    IsMinor (clique 5) H := by
  classical
  obtain ⟨M⟩ := h
  let good : Set (Fin 7) := {i | ∀ a : Fin 2, Sum.inl a ∉ M.bag i}
  have bad (i : ↥goodᶜ) : ∃ a : Fin 2, Sum.inl a ∈ M.bag i.1 := by
    have hn := i.2
    change ¬ (∀ a : Fin 2, Sum.inl a ∉ M.bag i.1) at hn
    push Not at hn
    exact hn
  choose pick hpick using bad
  have hinj : Function.Injective pick := by
    intro i j hij
    apply Subtype.ext
    by_contra! hne
    exact Set.disjoint_left.1 (M.disjoint hne) (hpick i) (hij ▸ hpick j)
  have hc : goodᶜ.ncard ≤ 2 := by
    change Nat.card ↥goodᶜ ≤ 2
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective pick hinj
  have hg : 5 ≤ good.ncard := by
    have hsum := Set.ncard_add_ncard_compl good
    rw [Nat.card_fin] at hsum
    omega
  obtain ⟨I, hI, hcard⟩ := Set.exists_subset_card_eq hg
  let := Fintype.ofFinite ↥I
  let e : Fin 5 ≃ ↥I := Fintype.equivOfCardEq (by simp [Set.fintypeCard_eq_ncard, hcard])
  let ind (i : Fin 5) := (e i).1
  have hi (i : Fin 5) : ind i ∈ good := hI (e i).2
  have ih : Function.Injective ind := Subtype.val_injective.comp e.injective
  let bag (i : Fin 5) : Set V := Sum.inr ⁻¹' M.bag (ind i)
  have hright (i : Fin 5) {x} (hx : x ∈ M.bag (ind i)) : ∃ y : V, Sum.inr y = x := by
    cases x with
    | inl a => exact (hi i a hx).elim
    | inr y => exact ⟨y, rfl⟩
  refine ⟨⟨bag, ?_, ?_, ?_⟩⟩
  · intro i
    let lift : ↥(bag i) → ↥(M.bag (ind i)) := fun x => ⟨.inr x.1, x.2⟩
    have hlift : Function.Bijective lift := ⟨fun x y h =>
      Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), by
      intro x
      obtain ⟨y, hy⟩ := hright i x.2
      exact ⟨⟨y, show Sum.inr y ∈ M.bag (ind i) by rw [hy]; exact x.2⟩, Subtype.ext hy⟩⟩
    let iso : H.induce (bag i) ≃g (joinTwo H).induce (M.bag (ind i)) :=
      ⟨Equiv.ofBijective lift hlift, Iff.rfl⟩
    exact (M.connected (ind i)).map iso.symm.toHom iso.symm.surjective
  · intro i j hij
    exact Set.disjoint_left.2 (fun _ hx hy => Set.disjoint_left.1
      (M.disjoint (fun h => hij (ih h))) hx hy)
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.contact (show (clique 7).Adj (ind i) (ind j)
      from fun h => hij (ih h))
    obtain ⟨u, rfl⟩ := hright i hx
    obtain ⟨v, rfl⟩ := hright j hy
    exact ⟨u, hx, v, hy, hxy⟩

end Paper2
