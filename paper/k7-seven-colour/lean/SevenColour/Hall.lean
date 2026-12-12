import SevenColour.Incidence
import SevenColourHall
import Mathlib.Data.Finset.Sum

/-! Use the two-star inequality directly as a capacitated Hall condition. -/
namespace SevenColour
open C21 C21.Graph
variable {G : Graph} {X : Finset (Fin G.n)}

theorem low_symm {a b : Fin G.n} (h : Low G a b) : Low G b a :=
  ⟨h.1.symm, by rw [common,Finset.inter_comm]; exact h.2⟩

theorem mem_low {A : Finset (Fin G.n)} {b : Fin G.n} :
    b ∈ lowNeighbours G A ↔ ∃ u ∈ A, Low G u b := by
  classical
  simp [lowNeighbours]

/-- Extend the incidence bound from independent sets to every subset. -/
theorem hall_bound (crit : CriticalAt 7 G)
    (nine : ∀ u ∈ X, G.deg u = 9) (choices : ThreeChoices G X)
    (S : Finset (Fin G.n)) (sub : S ⊆ X) :
    let N := lowNeighbours G S
    S.card ≤ N.card + (N \ X).card + excess G / 3 := by
  intro N
  let A := S \ N
  let B := lowNeighbours G A
  have inside : A ⊆ S := Finset.sdiff_subset
  have avoid (a) (ha : a ∈ A) (v) (hv : v ∈ S) (e : Low G a v) : False :=
    (Finset.mem_sdiff.mp ha).2 (mem_low.mpr ⟨v,hv,low_symm e⟩)
  have ind : LowIndependent G A := fun a ha v hv => avoid a ha v (inside hv)
  have bsub : B ⊆ N \ S := by
    intro b hb
    obtain ⟨a,ha,e⟩ := mem_low.mp hb
    exact Finset.mem_sdiff.mpr
      ⟨mem_low.mpr ⟨a,inside ha,e⟩,fun h => avoid a ha b h e⟩
  have bsize := Finset.card_le_card bsub
  have xsize : (B \ X).card ≤ (N \ X).card := by
    apply Finset.card_le_card
    intro b hb
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hb
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (bsub h)).1,h'⟩
  have a := incidence crit nine choices (Finset.Subset.trans inside sub) ind
  change 3 * A.card ≤ 3 * B.card + (B \ X).card + excess G at a
  have s : A.card + (S ∩ N).card = S.card := Finset.card_sdiff_add_card_inter _ _
  have n := Finset.card_sdiff_add_card_inter N S
  rw [Finset.inter_comm N S] at n
  omega

abbrev Slot (G : Graph) := Fin G.n ⊕ Fin G.n ⊕ Fin (excess G / 3)

def AllowedSlot (G : Graph) (X : Finset (Fin G.n)) (u : Fin G.n) : Slot G → Prop
  | .inl v => Low G u v
  | .inr (.inl v) => Low G u v ∧ v ∉ X
  | .inr (.inr _) => True

def Assignment (G : Graph) (X : Finset (Fin G.n)) : Prop :=
  ∃ f : ↥X → Slot G, Function.Injective f ∧ ∀ x : ↥X, AllowedSlot G X x (f x)

theorem assign (crit : CriticalAt 7 G)
    (nine : ∀ u ∈ X, G.deg u = 9) (choices : ThreeChoices G X) : Assignment G X := by
  classical
  let t (u : ↥X) := Finset.univ.filter (AllowedSlot G X u)
  have h : ∀ W : Finset ↥X, W.card ≤ (W.biUnion t).card := by
    intro W
    by_cases empty : W = ∅
    · simp [empty]
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let S := W.image (fun x => x.val)
    have sub : S ⊆ X := by
      intro x hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
      exact u.property
    let N := lowNeighbours G S
    let slots : Finset (Slot G) := N.disjSum ((N \ X).disjSum Finset.univ)
    have cover : slots ⊆ W.biUnion t := by
      intro y hy
      apply Finset.mem_biUnion.mpr
      rcases y with b | b
      · obtain ⟨a,ha,e⟩ := mem_low.mp (Finset.inl_mem_disjSum.mp hy)
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
        exact ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
      · rcases b with b | i
        · obtain ⟨hb,bx⟩ := Finset.mem_sdiff.mp
            (Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp hy))
          obtain ⟨a,ha,e⟩ := mem_low.mp hb
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
          exact ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,bx⟩⟩
        · exact ⟨z,hz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,True.intro⟩⟩
    have size : S.card = W.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [←size]
    apply le_trans _ (Finset.card_le_card cover)
    simpa [slots,N,add_assoc] using hall_bound crit nine choices S sub
  obtain ⟨f,hf,good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp h
  exact ⟨f,hf,fun u => (Finset.mem_filter.mp (good u)).2⟩

end SevenColour
