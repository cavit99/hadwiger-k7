module

public import Paper2.HandoffLifting
public import Paper2.Elementary
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

def bipartiteSix : SimpleGraph (Fin 6 ⊕ Fin 6) where
  Adj x y := x.isLeft ≠ y.isLeft
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel bipartiteSix.Adj :=
  fun x y => inferInstanceAs (Decidable (x.isLeft ≠ y.isLeft))

private def bipartiteOwner (x : Fin 6 ⊕ Fin 6) : Fin 7 :=
  match x with
  | .inl i => Fin.castSucc i
  | .inr j => if j = 5 then 6 else Fin.castSucc j

private def bipartiteBag (i : Fin 7) : Set (Fin 6 ⊕ Fin 6) :=
  {x | bipartiteOwner x = i}

private theorem bipartiteOwner_surj : Function.Surjective bipartiteOwner := by decide

private theorem bipartiteOwner_adj :
    ∀ x y, bipartiteOwner x = bipartiteOwner y → x ≠ y → bipartiteSix.Adj x y := by decide

private theorem bipartiteBag_contact :
    ∀ i j : Fin 7, i ≠ j →
      ∃ x y, bipartiteOwner x = i ∧ bipartiteOwner y = j ∧ bipartiteSix.Adj x y := by decide

/-- Five cross-edges are contracted, leaving the two unmatched ends as singletons. -/
theorem k7_minor_of_bipartiteSix : IsMinor (clique 7) bipartiteSix := by
  refine ⟨{
    bag := bipartiteBag
    connected := ?_
    disjoint := fun _ _ h => Set.disjoint_left.2 (fun _ hx hy => h (hx.symm.trans hy))
    contact := ?_ }⟩
  · intro i
    obtain ⟨x, hx⟩ := bipartiteOwner_surj i
    apply (connected_iff_exists_forall_reachable _).2
    refine ⟨⟨x, hx⟩, ?_⟩
    intro ⟨y, hy⟩
    by_cases h : x = y
    · subst y
      exact Reachable.rfl
    · exact Adj.reachable (G := bipartiteSix.induce (bipartiteBag i))
        (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) (bipartiteOwner_adj x y (hx.trans hy.symm) h)
  · intro i j hij
    obtain ⟨x, y, hx, hy, hadj⟩ := bipartiteBag_contact i j hij.ne
    exact ⟨x, hx, y, hy, hadj⟩

/-- Six pairwise disjoint connected sets incident with the same six vertices
force a seven-clique minor, provided the contacts are outside those sets. -/
theorem k7_minor_of_six_common_contacts (v : Fin 6 → V) (hv : Function.Injective v)
    (B : Fin 6 → Set V) (hB : ∀ i, (G.induce (B i)).Connected)
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hout : ∀ i j, v i ∉ B j)
    (hcontact : ∀ i j, ∃ b ∈ B j, G.Adj (v i) b) :
    HasK7Minor G := by
  apply IsMinor.trans k7_minor_of_bipartiteSix
  let bag : Fin 6 ⊕ Fin 6 → Set V := Sum.elim (fun i => {v i}) B
  refine ⟨⟨bag, ?_, ?_, ?_⟩⟩
  · rintro (i | i)
    · let M := MinorModel.ofHom (H := (⊥ : SimpleGraph (Fin 6)))
        (⟨v, fun ha => ha.elim⟩ : (⊥ : SimpleGraph (Fin 6)) →g G) hv
      exact M.connected i
    · exact hB i
  · rintro (i | i) (j | j) h
    · exact Set.disjoint_left.2 (fun _ hi hj => h (congrArg Sum.inl (hv (hi.symm.trans hj))))
    · exact Set.disjoint_left.2 (fun x hx hy => hout i j (show v i ∈ B j by
        have e : x = v i := hx
        rwa [← e]))
    · exact Set.disjoint_left.2 (fun x hx hy => hout j i (show v j ∈ B i by
        have e : x = v j := hy
        rwa [← e]))
    · exact hdisj (fun e => h (congrArg Sum.inr e))
  · rintro (i | i) (j | j) hadj
    · exact (hadj rfl).elim
    · obtain ⟨x, hx, hix⟩ := hcontact i j
      exact ⟨v i, rfl, x, hx, hix⟩
    · obtain ⟨x, hx, hjx⟩ := hcontact j i
      exact ⟨x, hx, v j, rfl, hjx.symm⟩
    · exact (hadj rfl).elim

/-- A finite family of components outside one bag, with six marked contacts
per component, has size at most five times the number of possible marks. -/
theorem branch_bound {ι : Type} [Fintype ι] [DecidableEq V]
    (hfree : ¬ HasK7Minor G) (W : Finset V)
    (B : ι → Set V) (connected : ∀ i, (G.induce (B i)).Connected)
    (disjoint : Pairwise fun i j => Disjoint (B i) (B j))
    (outside : ∀ i, Disjoint (W : Set V) (B i))
    (marks : ι → Finset V) (hsub : ∀ i, marks i ⊆ W)
    (hsize : ∀ i, (marks i).card = 6)
    (adj : ∀ i x, x ∈ marks i → ∃ y ∈ B i, G.Adj x y) :
    Fintype.card ι ≤ 5 * W.card.choose 6 := by
  classical
  have mark_mem (i : ι) : marks i ∈ W.powersetCard 6 :=
    Finset.mem_powersetCard.2 ⟨hsub i, hsize i⟩
  have fiber_le (S : Finset V) (hS : S ∈ W.powersetCard 6) :
      (Finset.univ.filter fun i => marks i = S).card ≤ 5 := by
    by_contra! h
    let I : Finset ι := Finset.univ.filter fun i => marks i = S
    have hI : 6 ≤ I.card := by
      change 6 ≤ (Finset.univ.filter fun i => marks i = S).card
      omega
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hI
    have hs := (Finset.mem_powersetCard.1 hS).2
    let e : Fin 6 ≃ ↥J := Fintype.equivOfCardEq (by simp [hJ])
    let f : Fin 6 ≃ ↥S := Fintype.equivOfCardEq (by simp [hs])
    let owner (i : Fin 6) := (e i).1
    have he : Function.Injective owner := Subtype.val_injective.comp e.injective
    have hmark (i : Fin 6) : marks (owner i) = S :=
      (Finset.mem_filter.1 (hJI (e i).2)).2
    apply hfree (k7_minor_of_six_common_contacts (fun i => (f i).1)
      (Subtype.val_injective.comp f.injective) (B ∘ owner)
      (fun i => connected (owner i)) (fun _ _ hij => disjoint (he.ne hij)) ?_ ?_)
    · intro i j
      exact Set.disjoint_left.1 (outside (owner j))
        ((Finset.mem_powersetCard.1 hS).1 (f i).2)
    · intro i j
      exact adj (owner j) (f i).1 (by rw [hmark]; exact (f i).2)
  calc
    Fintype.card ι = ∑ S ∈ W.powersetCard 6, (Finset.univ.filter fun i => marks i = S).card := by
      simpa only [Finset.card_univ] using
        (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (fun i _ => mark_mem i))
    _ ≤ ∑ _ ∈ W.powersetCard 6, 5 := Finset.sum_le_sum fiber_le
    _ = 5 * W.card.choose 6 := by simp [Nat.mul_comm]

end Paper2
