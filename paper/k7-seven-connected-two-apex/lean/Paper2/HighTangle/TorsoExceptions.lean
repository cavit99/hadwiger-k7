module

public import Paper2.HighTangle.MarkedMinor

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V I : Type} {G : SimpleGraph V}

private theorem count_nonadjacent_component_contacts [Finite V] [Finite I]
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (A W : Set V) (hW : 4 ≤ W.ncard)
    (D : I → Set V) (hD : ∀ i, (G.induce (D i)).Connected)
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hsep : Pairwise (fun i j => ∀ x ∈ D i, ∀ y ∈ D j, ¬ G.Adj x y))
    (hWdis : ∀ i, Disjoint (D i) W)
    (houter : ∀ i, boundary G (D i) ⊆ A ∪ W)
    (hcontact : ∀ i, (boundary G (D i) ∩ W).ncard ≤ 3) :
    (⋃ i, boundary G (D i) ∩ W).ncard ≤ 291 * 2 ^ A.ncard := by
  refine (count_low_contacts A W D hcontact ?_).2
  intro U _
  let J := {i : I // boundary G (D i) ∩ A = U}
  change Nat.card J ≤ 97
  by_contra! h97
  obtain ⟨j⟩ : Nonempty J := (Nat.card_pos_iff.1 (show 0 < Nat.card J by omega)).1
  have hmin : 4 ≤ U.ncard := by
    rw [← j.2]
    exact boundary_exceptional_card hG hW (Set.nonempty_coe_sort.1 (hD j).nonempty)
      (hWdis j) (houter j) (hcontact j)
  have hlabel (j : J) : U ⊆ boundary G (D j) := by
    intro x hx
    have he : boundary G (D j.val) ∩ A = U := j.2
    exact (show x ∈ boundary G (D j.val) ∩ A from he.symm ▸ hx).1
  have hdis' : Pairwise fun i j : J => Disjoint (D i) (D j) :=
    fun _ _ h => hdis (fun he => h (Subtype.ext he))
  by_cases hU : U.ncard = 4
  · have h3 (j : J) : (boundary G (D j) \ U).ncard ≤ 3 := by
      apply (ncard_le_ncard ?_).trans (hcontact j)
      intro x hx
      exact ⟨hx.1, (houter j hx.1).resolve_left (fun h => hx.2 (j.2 ▸ ⟨hx.1, h⟩))⟩
    exact (not_le_of_gt h97) (four_attachment_class_le hG hfree U hU
      (fun j => D j.val) (fun j => hD j.val) hdis'
      (fun _ _ h => hsep (fun he => h (Subtype.ext he))) hlabel h3)
  · have h5 : 5 ≤ U.ncard := by omega
    have h := large_attachment_class_le hG hfree U (fun j : J => D j.val) h5
      (fun j => hD j.val) hdis' hlabel
    omega

/-- Contacts of discarded components that meet the exceptional boundary
are charged to those boundary vertices. All other discarded components
are counted by their attachments in the enlarged exceptional set. -/
theorem discarded_component_contact_bound [Finite V] [Finite I]
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (A W T : Set V) (hW : 4 ≤ (W \ T).ncard)
    (D : I → Set V) (hD : ∀ i, (G.induce (D i)).Connected)
    (hdis : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hsep : Pairwise (fun i j => ∀ x ∈ D i, ∀ y ∈ D j, ¬ G.Adj x y))
    (hWdis : ∀ i, Disjoint (D i) W)
    (houter : ∀ i, Disjoint (D i) T → boundary G (D i) ⊆ A ∪ W)
    (hcontact : ∀ i, (boundary G (D i) ∩ W).ncard ≤ 3) :
    (T ∪ ⋃ i, boundary G (D i) ∩ W).ncard ≤ 4 * T.ncard + 291 * 2 ^ (A ∪ T).ncard := by
  classical
  let J := {i : I // (D i ∩ T).Nonempty}
  let K := {i : I // Disjoint (D i) T}
  let bad := ⋃ j : J, boundary G (D j.val) ∩ W
  let good := ⋃ j : K, boundary G (D j.val) ∩ (W \ T)
  have hJ : Nat.card J ≤ T.ncard := by
    choose x hx using fun j : J => j.2
    let f : J → T := fun j => ⟨x j, (hx j).2⟩
    exact Nat.card_le_card_of_injective f (fun i j h => by
      by_contra hn
      have hn' : i.val ≠ j.val := fun e => hn (Subtype.ext e)
      have he : x i = x j := congrArg Subtype.val h
      exact Set.disjoint_left.1 (hdis hn') (hx i).1 (he.symm ▸ (hx j).1))
  have hbad : bad.ncard ≤ 3 * T.ncard := by
    let _ : Fintype J := Fintype.ofFinite J
    calc
      bad.ncard ≤ ∑ j : J, (boundary G (D j.val) ∩ W).ncard := ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _j : J, 3 := Finset.sum_le_sum (fun j _ => hcontact j.val)
      _ = 3 * Nat.card J := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]
      _ ≤ 3 * T.ncard := Nat.mul_le_mul_left 3 hJ
  have hgood : good.ncard ≤ 291 * 2 ^ (A ∪ T).ncard := by
    apply count_nonadjacent_component_contacts hG hfree (A ∪ T) (W \ T) hW
      (fun j : K => D j.val) (fun j => hD j.val)
      (fun _ _ h => hdis (fun e => h (Subtype.ext e)))
      (fun _ _ h => hsep (fun e => h (Subtype.ext e)))
      (fun j => (hWdis j.val).mono_right sdiff_subset)
    · intro j w hw
      rcases houter j.val j.2 hw with ha | hw
      · exact Or.inl (Or.inl ha)
      · by_cases ht : w ∈ T
        · exact Or.inl (Or.inr ht)
        · exact Or.inr ⟨hw, ht⟩
    · intro j
      exact (ncard_le_ncard (inter_subset_inter_right _ sdiff_subset)).trans (hcontact j.val)
  have hcover : T ∪ (⋃ i, boundary G (D i) ∩ W) ⊆ T ∪ (bad ∪ good) := by
    rintro x (hx | hx)
    · exact Or.inl hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    by_cases hxT : x ∈ T
    · exact Or.inl hxT
    by_cases h : (D i ∩ T).Nonempty
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩))
    · have hd : Disjoint (D i) T := by
        by_contra hn
        exact h (Set.not_disjoint_iff_nonempty_inter.1 hn)
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨i, hd⟩, hi.1, hi.2, hxT⟩))
  have hcount := (ncard_le_ncard hcover).trans (ncard_union_le _ _)
  have hs := ncard_union_le bad good
  omega

end Paper2.HighTangle
