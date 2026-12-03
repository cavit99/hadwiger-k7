module

public import Paper2.HighTangle.TorsoBramble

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A bramble retains its connected sets and hitting order when edges are added. -/
theorem HasBrambleOn.mono_graph {H : SimpleGraph V} {K : Set V} {k : ℕ}
    (h : HasBrambleOn H K k) (hle : H ≤ G) : HasBrambleOn G K k := by
  obtain ⟨F, pieces, touch, order⟩ := h
  refine ⟨F, fun U hU => ⟨(pieces U hU).1, (pieces U hU).2.mono ?_⟩,
    fun U hU W hW => (touch U hU W hW).mono ?_, order⟩
  · exact fun _ _ ha => hle ha
  · exact fun _ _ ha => hle ha

/-- Removing `R` costs at most `R.ncard` units of bramble order.
The surviving bramble is carried by the graph on the undeleted vertices. -/
theorem HasBrambleOn.delete_with_order {K R : Set V} {k : ℕ}
    (h : HasBrambleOn G K k) :
    HasBrambleOn (delete G R) (Subtype.val ⁻¹' K) (k - R.ncard) := by
  obtain ⟨F, pieces, touch, order⟩ := h
  let rel (U : Set V) : Set (↥Rᶜ) := Subtype.val ⁻¹' U
  have restrict {U : Set V} (hU : Disjoint R U) (hc : (G.induce U).Connected) :
      ((delete G R).induce (rel U)).Connected := by
    let f : G.induce U →g (delete G R).induce (rel U) :=
      ⟨fun u => ⟨⟨u.val, fun hu => Set.disjoint_left.1 hU hu u.2⟩, u.2⟩, fun e => e⟩
    exact hc.map f (by rintro ⟨⟨u, _⟩, hu⟩; exact ⟨⟨u, hu⟩, rfl⟩)
  refine ⟨rel '' {U ∈ F | Disjoint R U}, ?_, ?_, ?_⟩
  · rintro _ ⟨U, ⟨hU, hR⟩, rfl⟩
    exact ⟨preimage_mono (pieces U hU).1, restrict hR (pieces U hU).2⟩
  · rintro _ ⟨U, ⟨hU, hR⟩, rfl⟩ _ ⟨W, ⟨hW, hR'⟩, rfl⟩
    exact restrict (disjoint_union_right.2 ⟨hR, hR'⟩) (touch U hU W hW)
  · intro Z hZ
    have hsize := ncard_union_le (Subtype.val '' Z) R
    rw [ncard_image_of_injective _ Subtype.val_injective] at hsize
    obtain ⟨U, hU, hdis⟩ := order (Subtype.val '' Z ∪ R) (by omega)
    rw [disjoint_union_left] at hdis
    exact ⟨rel U, ⟨U, ⟨hU, hdis.2⟩, rfl⟩,
      Set.disjoint_left.2 fun z hz hu => Set.disjoint_left.1 hdis.1 ⟨z, hz, rfl⟩ hu⟩

/-- Seymour–Thomas (1993), theorem (1.4), from (vi) to (i).
The screen is expressed as a bramble of connected vertex sets. -/
def ST1993_1_4 : Prop :=
  ∀ {X : Type} [Finite X] (H : SimpleGraph X) (k : ℕ),
    1 ≤ k → (k : ℤ) - 1 ≤ Treewidth H → HasBrambleOn H univ k

/-- An anchored torso of the graph after the reservation retains at least
`n + 1` literal vertices of the specified high-treewidth subgraph. -/
theorem exists_anchored_torso_retaining_treewidth_marks [Finite V] (st : ST1993_1_4)
    (K R : Set V) (H : SimpleGraph K) (hH : H ≤ G.induce K) (n r : ℕ)
    (hn : 3 ≤ n) (hR : R.ncard ≤ r) (htw : (n : ℤ) + r ≤ Treewidth H) :
    ∃ L ⊆ (Subtype.val ⁻¹' K : Set (↥Rᶜ)), n + 1 ≤ L.ncard ∧
      Nonempty (AnchoredTorso (delete G R) L) := by
  have hB := st H (n + r + 1) (by omega) (by push_cast; omega)
  have hBK : HasBrambleOn G K (n + r + 1) := by
    have h := (hB.mono_graph hH).map_induced
    simpa only [image_univ, Subtype.range_val] using h
  obtain ⟨L, hL, hcard, hTorso⟩ := exists_anchored_torso_of_bramble
    (show 4 ≤ n + r + 1 - R.ncard by omega) (hBK.delete_with_order (R := R))
  exact ⟨L, hL, by omega, hTorso⟩

end Paper2.HighTangle
