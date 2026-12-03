module

public import Paper2.HighTangle.TorsoExceptions
public import Paper2.HighTangle.TorsoNeighbourhood
public import Paper2.HighTangle.TorsoSingletonCover

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V X : Type} {G : SimpleGraph V} {F : SimpleGraph X} {marks : Set X}

/-- Exceptional anchors can be charged to the separator, discarded
components, reserved neighbours, or four genuine external labels.
Reserved vertices count as attachments of discarded components. -/
theorem AnchoredTorso.exists_bounded_exceptional_anchors_with_reservation [Finite V] [Finite X]
    (T : AnchoredTorso F marks) (inc : F ↪g G) (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (A Sep R : Finset V) (b : ℕ)
    (houtside : ∀ u : X, ∀ y ∉ range inc ∪ ((A : Set V) ∪ R), G.Adj (inc u) y → inc u ∈ Sep)
    (hR : {x ∈ range inc | ∃ y ∈ R, G.Adj x y}.ncard ≤ b)
    (hlarge : 4 ≤ (range (inc ∘ T.anchor) \ (Sep : Set V)).ncard) :
    ∃ E : Finset T.Vertex,
      E.card ≤ 4 * Sep.card + 291 * 2 ^ (((A : Set V) ∪ R) ∪ Sep).ncard + 97 * A.card.choose 4 + b ∧
      ∀ v ∉ E, F.neighborSet (T.anchor v) ⊆ range T.anchor ∧
        inc (T.anchor v) ∉ Sep ∧
        (∀ y ∈ R, ¬ G.Adj (inc (T.anchor v)) y) ∧
        7 ≤ degree T.graph v + {y ∈ (A : Set V) | G.Adj y (inc (T.anchor v))}.ncard ∧
        {y ∈ (A : Set V) | G.Adj y (inc (T.anchor v))}.ncard ≤ 3 := by
  classical
  let _ : Finite T.Vertex := T.finite
  let a : T.Vertex → V := inc ∘ T.anchor
  have ha : Function.Injective a := inc.injective.comp T.anchor.injective
  let K : Set X := range T.anchor
  let U : Set V := range a
  let I := (delete F K).ConnectedComponent
  let D (i : I) : Set V := inc '' componentVertices i
  have hConn (i : I) : (G.induce (D i)).Connected := by
    let f : F.induce (componentVertices i) →g G.induce (D i) :=
      ⟨fun u => ⟨inc u.val, u.val, u.2, rfl⟩, fun e => inc.toHom.map_adj e⟩
    exact (componentVertices_connected i).map f (by
      rintro ⟨_, u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩)
  have hdis : Pairwise fun i j => Disjoint (D i) (D j) := fun _ _ h =>
    disjoint_image_of_injective inc.injective (componentVertices_disjoint h)
  have hNot (i : I) {x : X} (hx : x ∈ componentVertices i) : x ∉ K := by
    rcases hx with ⟨x, _, rfl⟩
    exact x.2
  have hBdy (i : I) {x : X} (hx : inc x ∈ boundary G (D i)) : x ∈ boundary F (componentVertices i) := by
    obtain ⟨hn, _, ⟨v, hv, rfl⟩, e⟩ := hx
    exact ⟨fun h => hn ⟨x, h, rfl⟩, v, hv, inc.map_adj_iff.1 e⟩
  have hNo : Pairwise (fun i j => ∀ x ∈ D i, ∀ y ∈ D j, ¬ G.Adj x y) := by
    intro i j hij x hx y hy e
    rcases hy with ⟨v, hv, rfl⟩
    have hD : inc v ∉ D i := fun h => Set.disjoint_left.1 (hdis hij) h ⟨v, hv, rfl⟩
    exact hNot j hv (componentVertices_boundary_subset i (hBdy i ⟨hD, x, hx, e.symm⟩))
  have hApart (i : I) : Disjoint (D i) U := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw⟩
    exact hNot i hv ⟨w, inc.injective hw⟩
  have hOuter (i : I) (hi : Disjoint (D i) (Sep : Set V)) :
      boundary G (D i) ⊆ ((A : Set V) ∪ R) ∪ U := by
    intro x hx
    by_cases hinc : x ∈ range inc
    · obtain ⟨u, rfl⟩ := hinc
      obtain ⟨v, hv⟩ : u ∈ K := componentVertices_boundary_subset i (hBdy i hx)
      exact Or.inr ⟨v, congrArg inc hv⟩
    · by_cases hA : x ∈ (A : Set V) ∪ R
      · exact Or.inl hA
      · obtain ⟨_, _, ⟨v, hv, rfl⟩, e⟩ := hx
        exact (Set.disjoint_left.1 hi ⟨v, hv, rfl⟩
          (houtside v x (fun h => h.elim hinc hA) e.symm)).elim
  have hContact (i : I) : (boundary G (D i) ∩ U).ncard ≤ 3 := by
    have hsub : boundary G (D i) ∩ U ⊆ inc '' boundary F (componentVertices i) := by
      rintro _ ⟨hx, ⟨v, rfl⟩⟩
      exact ⟨T.anchor v, hBdy i hx, rfl⟩
    refine (ncard_le_ncard hsub).trans ?_
    rw [ncard_image_of_injective _ inc.injective]
    exact T.smallContacts i
  let bad₀ : Set V := (Sep : Set V) ∪ ⋃ i, boundary G (D i) ∩ U
  let bad₄ : Set V := {x | 4 ≤ {y ∈ (A : Set V) | G.Adj y x}.ncard}
  let badR : Set V := {x ∈ range inc | ∃ y ∈ R, G.Adj x y}
  have hb₀ : bad₀.ncard ≤ 4 * Sep.card + 291 * 2 ^ (((A : Set V) ∪ R) ∪ Sep).ncard := by
    simpa [bad₀] using discarded_component_contact_bound hc hfree ((A : Set V) ∪ R) U Sep hlarge
      D hConn hdis hNo hApart hOuter hContact
  have hb₄ : bad₄.ncard ≤ 97 * A.card.choose 4 := at_least_four_apex_neighbours_bound hc hfree A
  let E := (Set.toFinite (a ⁻¹' ((bad₀ ∪ bad₄) ∪ badR))).toFinset
  have hE : ∀ v ∉ E, a v ∉ bad₀ ∧ a v ∉ bad₄ ∧ a v ∉ badR := by
    intro v hv
    have h : a v ∉ (bad₀ ∪ bad₄) ∪ badR := fun h => hv ((Set.toFinite _).mem_toFinset.2 h)
    exact ⟨fun h' => h (Or.inl (Or.inl h')), fun h' => h (Or.inl (Or.inr h')), fun h' => h (Or.inr h')⟩
  refine ⟨E, ?_, ?_⟩
  · have hsub := ncard_le_ncard (Set.image_preimage_subset a ((bad₀ ∪ bad₄) ∪ badR))
    rw [ncard_image_of_injective _ ha, ncard_eq_toFinset_card] at hsub
    change E.card ≤ ((bad₀ ∪ bad₄) ∪ badR).ncard at hsub
    have hu := ncard_union_le bad₀ bad₄
    have hu' := ncard_union_le (bad₀ ∪ bad₄) badR
    change badR.ncard ≤ b at hR
    omega
  · intro v hv
    have havoidR : ∀ y ∈ R, ¬ G.Adj (a v) y := fun y hy e =>
      (hE v hv).2.2 ⟨mem_range_self (T.anchor v), y, hy, e⟩
    have hkeep : F.neighborSet (T.anchor v) ⊆ range T.anchor := by
      intro w e
      by_contra h
      let y : ↥Kᶜ := ⟨w, h⟩
      let i : I := (delete F K).connectedComponentMk y
      have hD : inc w ∈ D i := ⟨w, ⟨y, rfl, rfl⟩, rfl⟩
      have he : a v ∈ boundary G (D i) :=
        ⟨fun h => Set.disjoint_left.1 (hApart i) h (mem_range_self v), inc w, hD, inc.toHom.map_adj e⟩
      exact (hE v hv).1 (Or.inr (mem_iUnion.2 ⟨i, he, mem_range_self v⟩))
    have hsub : G.neighborSet (a v) ⊆ a '' T.graph.neighborSet v ∪ {y ∈ (A : Set V) | G.Adj y (a v)} := by
      intro w hw
      by_cases h : w ∈ range inc
      · obtain ⟨u, rfl⟩ := h
        have he : F.Adj (T.anchor v) u := inc.map_adj_iff.1 hw
        have hu : u ∈ T.anchor '' T.graph.neighborSet v :=
          (T.neighbourhood_of_retained_neighbours v hkeep).symm ▸ he
        obtain ⟨b, hb, he⟩ := hu
        exact Or.inl ⟨b, hb, congrArg inc he⟩
      · by_cases h' : w ∈ A
        · exact Or.inr ⟨h', hw.symm⟩
        · have h'' : w ∉ R := fun hwR => havoidR w hwR hw
          exact ((hE v hv).1 (Or.inl (houtside (T.anchor v) w
            (fun e => e.elim h (fun e' => e'.elim h' h'')) hw))).elim
    have hdeg := minDegree_of_connected hc (a v)
    have hle := (ncard_le_ncard hsub).trans (ncard_union_le _ _)
    rw [ncard_image_of_injective _ ha] at hle
    have h4 : ¬ 4 ≤ {y ∈ (A : Set V) | G.Adj y (a v)}.ncard := (hE v hv).2.1
    let labs := {y ∈ (A : Set V) | G.Adj y (a v)}
    change 7 ≤ (G.neighborSet (a v)).ncard at hdeg
    change (G.neighborSet (a v)).ncard ≤ (T.graph.neighborSet v).ncard + labs.ncard at hle
    change ¬ 4 ≤ labs.ncard at h4
    change _ ∧ _ ∧ _ ∧ (7 ≤ (T.graph.neighborSet v).ncard + labs.ncard) ∧ labs.ncard ≤ 3
    exact ⟨hkeep, fun hs => (hE v hv).1 (Or.inl hs), havoidR, by omega, by omega⟩

/-- The exceptional-anchor bound with no reserved vertices. -/
theorem AnchoredTorso.exists_bounded_exceptional_anchors [Finite V] [Finite X]
    (T : AnchoredTorso F marks) (inc : F ↪g G) (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (A Sep : Finset V)
    (houtside : ∀ u : X, ∀ y ∉ range inc ∪ (A : Set V), G.Adj (inc u) y → inc u ∈ Sep)
    (hlarge : 4 ≤ (range (inc ∘ T.anchor) \ (Sep : Set V)).ncard) :
    ∃ E : Finset T.Vertex,
      E.card ≤ 4 * Sep.card + 291 * 2 ^ ((A : Set V) ∪ Sep).ncard + 97 * A.card.choose 4 ∧
      ∀ v ∉ E, F.neighborSet (T.anchor v) ⊆ range T.anchor ∧
        7 ≤ degree T.graph v + {y ∈ (A : Set V) | G.Adj y (inc (T.anchor v))}.ncard ∧
        {y ∈ (A : Set V) | G.Adj y (inc (T.anchor v))}.ncard ≤ 3 := by
  obtain ⟨E, hE, hkeep⟩ := T.exists_bounded_exceptional_anchors_with_reservation inc hc hfree
    A Sep ∅ 0 (by simpa using houtside) (by simp) hlarge
  exact ⟨E, by simpa using hE, fun v hv => ⟨(hkeep v hv).1, (hkeep v hv).2.2.2⟩⟩

end Paper2.HighTangle
