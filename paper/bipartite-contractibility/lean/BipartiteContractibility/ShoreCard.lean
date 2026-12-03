import BipartiteContractibility.Projection
import BipartiteContractibility.GraphicRank

/-! Counting the colour classes and nonroots of a chosen shore. -/

namespace BipartiteContractibility

variable {T V : Type*} {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}

private abbrev ColourSide (c : EndpointColouring H G r) (s : T → Bool) (b : Bool) :=
  {x : V // s (c.colour x) = b}

private def leftClasses (c : EndpointColouring H G r) (s : T → Bool) :
    (Σ a : LeftShore s, ColourClass c a.val) ≃ ColourSide c s false where
  toFun := fun ⟨a, x⟩ => ⟨x, by rw [x.property]; exact a.property⟩
  invFun := fun x => ⟨⟨c.colour x, x.property⟩, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨a, _⟩, ⟨x, hx⟩⟩
    change c.colour x = a at hx
    subst a
    rfl
  right_inv := fun _ => rfl

private noncomputable def rightRoots (c : EndpointColouring H G r) (s : T → Bool) :
    RightShore s ≃ {x : ColourSide c s true // x.val ∈ Set.range r} :=
  Equiv.ofBijective
    (fun b => ⟨⟨r b, by rw [c.root_colour]; exact b.property⟩, ⟨b, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (r.injective (congrArg (fun x => x.val.val) h)), by
      rintro ⟨⟨x, hx⟩, b, hb⟩
      change r b = x at hb
      subst x
      exact ⟨⟨b, by simpa only [c.root_colour] using hx⟩, rfl⟩⟩

private def rightNonroots (c : EndpointColouring H G r) (s : T → Bool) :
    {x : ColourSide c s true // x.val ∉ Set.range r} ≃ Labels c s where
  toFun := fun x => ⟨x.val, x.val.property, x.property⟩
  invFun := fun x => ⟨⟨x, x.property.1⟩, x.property.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def leftNonroots (c : EndpointColouring H G r) (s : T → Bool) :
    (Σ a : LeftShore s, {x : ColourClass c a.val // x ≠ colourRoot c a.val}) ≃
      Labels c (fun t => !(s t)) where
  toFun := fun ⟨a, x⟩ => ⟨x.val, by
    refine ⟨?_, ?_⟩
    · change (!(s (c.colour x.val))) = true
      rw [x.val.property, a.property]
      rfl
    · rintro ⟨k, hk⟩
      have hka : k = a.val := (c.root_colour k).symm.trans
        ((congrArg c.colour hk).trans x.val.property)
      exact x.property (Subtype.ext (hk.symm.trans (congrArg r hka)))⟩
  invFun := fun x => ⟨⟨c.colour x, by simpa using x.property.1⟩, ⟨⟨x, rfl⟩, by
    intro he
    exact x.property.2 ⟨c.colour x, (congrArg Subtype.val he).symm⟩⟩⟩
  left_inv := by
    rintro ⟨⟨a, _⟩, ⟨⟨x, hx⟩, _⟩⟩
    change c.colour x = a at hx
    subst a
    rfl
  right_inv := fun _ => rfl

variable [Finite T] [Finite V]

/-- The host is partitioned into the left colour classes, right roots and labels. -/
theorem EndpointColouring.card_with_shore (c : EndpointColouring H G r) (s : T → Bool) :
    letI := Fintype.ofFinite (LeftShore s)
    Nat.card V = (∑ a : LeftShore s, Nat.card (ColourClass c a.val)) +
      Nat.card (RightShore s) + Nat.card (Labels c s) := by
  classical
  letI := Fintype.ofFinite (LeftShore s)
  let eRight : {x : V // ¬s (c.colour x) = false} ≃ ColourSide c s true :=
    Equiv.subtypeEquivRight fun x => by cases s (c.colour x) <;> simp
  calc
    Nat.card V = Nat.card (ColourSide c s false) + Nat.card (ColourSide c s true) := by
      rw [← Nat.card_congr (Equiv.sumCompl (fun x : V => s (c.colour x) = false)),
        Nat.card_sum, Nat.card_congr eRight]
    _ = _ := by
      rw [← Nat.card_congr (leftClasses c s), Nat.card_sigma,
        ← Nat.card_congr (Equiv.sumCompl (fun x : ColourSide c s true => x.val ∈ Set.range r)),
        Nat.card_sum, ← Nat.card_congr (rightRoots c s), Nat.card_congr (rightNonroots c s)]
      omega

/-- The number of left nonroots is the sum of the colour-class orders minus
one root in each class. -/
theorem EndpointColouring.card_left_labels (c : EndpointColouring H G r) (s : T → Bool) :
    letI := Fintype.ofFinite (LeftShore s)
    Nat.card (Labels c (fun t => !(s t))) =
      ∑ a : LeftShore s, (Nat.card (ColourClass c a.val) - 1) := by
  classical
  letI := Fintype.ofFinite (LeftShore s)
  rw [← Nat.card_congr (leftNonroots c s), Nat.card_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc := Nat.card_congr (Equiv.optionSubtypeNe (colourRoot c a.val))
  rw [Finite.card_option] at hc
  omega

/-- Every projected component count includes the component of its root. -/
theorem Projection.rank_sum_le_left_labels {c : EndpointColouring H G r} {s : T → Bool}
    (P : Projection c s) :
    letI := Fintype.ofFinite (LeftShore s)
    (∑ a : LeftShore s, (P.graph a).rank Set.univ) ≤ Nat.card (Labels c (fun t => !(s t))) := by
  classical
  letI := Fintype.ofFinite (LeftShore s)
  rw [c.card_left_labels]
  refine Finset.sum_le_sum fun a _ => ?_
  letI : Nonempty (Quotient ((P.graph a).componentSetoid Set.univ)) :=
    ⟨Quotient.mk _ (colourRoot c a.val)⟩
  exact Nat.sub_le_sub_left Nat.card_pos _

/-- With no unused left vertices, the sum of the projection ranks counts
exactly the nonroots on that shore. -/
theorem EndpointColouring.projection_rank_sum_eq_left_labels (c : EndpointColouring H G r)
    {s : T → Bool} (cross : Bipartition H s) (covers : c.CoveredOnShore s) :
    letI := Fintype.ofFinite (LeftShore s)
    (∑ a : LeftShore s, ((c.projection s cross).graph a).rank Set.univ) =
      Nat.card (Labels c (fun t => !(s t))) := by
  classical
  letI := Fintype.ofFinite (LeftShore s)
  rw [c.card_left_labels]
  refine Finset.sum_congr rfl fun a _ => ?_
  letI : Nonempty (ColourClass c a.val) := ⟨colourRoot c a.val⟩
  exact ((c.projection s cross).graph a).rank_of_connected (c.projection_connected cross covers a)

end BipartiteContractibility
