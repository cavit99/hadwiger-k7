module

public import Paper2.ExtHT2018.Connectivity

/-! Escaping a face without using any of its three branch vertices. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {V : Type} [Finite V] {G : SimpleGraph V}

/-- A dense set of vertices, or a set with two vertices beyond the cut,
has a path to a disjoint two-vertex set avoiding a prescribed cut of size
at most three. The path meets the two sets only at its respective ends. -/
theorem WeaklyFourConnected.exists_escape (hG : WeaklyFourConnected G)
    {A B X : Set V} (hXA : X ⊆ A) (hd : Disjoint A B) (hcut : X.ncard ≤ 3)
    (hB : 1 < B.ncard)
    (hA : 5 ≤ edgeCount (G.induce A) ∨ 1 < (A \ X).ncard) :
    ∃ (a : V) (b : V), a ∈ A \ X ∧ b ∈ B ∧
      ∃ p : G.Walk a b, p.IsPath ∧
        (∀ z ∈ p.support, z ∉ X) ∧
        (∀ z ∈ p.support, z ∈ A → z = a) ∧
        ∀ z ∈ p.support, z ∈ B → z = b := by
  classical
  let H := delete G X
  have hBX : B ⊆ Xᶜ := fun z hz hx => Set.disjoint_left.mp hd (hXA hx) hz
  have hreach : ∃ a b : ↥(Xᶜ), a.val ∈ A ∧ b.val ∈ B ∧ H.Reachable a b := by
    by_contra hn
    let R : Set V := {x | ∃ b : ↥(Xᶜ), b.val = x ∧ ∃ a : ↥(Xᶜ), a.val ∈ A ∧ H.Reachable a b}
    have hRX : Disjoint R X := by
      rw [Set.disjoint_left]
      rintro x ⟨b, rfl, _⟩ hx
      exact b.property hx
    let L := R ∪ X
    let K := Rᶜ
    have hA' : A ⊆ L := by
      intro x hx
      by_cases hnX : x ∈ X
      · exact Or.inr hnX
      · exact Or.inl ⟨⟨x, hnX⟩, rfl, ⟨⟨x, hnX⟩, hx, Reachable.rfl⟩⟩
    have hB' : B ⊆ K \ L := by
      intro x hx
      have hR : x ∉ R := by
        rintro ⟨b, rfl, a, ha, h⟩
        exact hn ⟨a, b, ha, hx, h⟩
      exact ⟨hR, fun h => h.elim hR (hBX hx)⟩
    have hLK : L ∪ K = univ := by
      change R ∪ X ∪ Rᶜ = univ
      rw [union_right_comm, union_compl_self, univ_union]
    have hsep : (L ∩ K).ncard ≤ 3 := by
      have he : L ∩ K = X := by
        ext x
        change (x ∈ R ∨ x ∈ X) ∧ x ∉ R ↔ x ∈ X
        exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn,
          fun hx => ⟨Or.inr hx, fun hr => Set.disjoint_left.mp hRX hr hx⟩⟩
      exact he.symm ▸ hcut
    have hno : ∀ a ∈ L \ K, ∀ b ∈ K \ L, ¬ G.Adj a b := by
      intro a ha b hb hab
      have haR : a ∈ R := not_not.mp ha.2
      obtain ⟨a', rfl, u, hu, hur⟩ := haR
      have hbX : b ∉ X := fun h => hb.2 (Or.inr h)
      exact hb.1 ⟨⟨b, hbX⟩, rfl, u, hu, hur.trans (show H.Adj a' ⟨b, hbX⟩
        from hab).reachable⟩
    have hfar := hB.trans_le (Set.ncard_le_ncard hB')
    rcases hA with hDense | hMany
    · have hE : edgeCount (G.induce A) ≤ edgeCount (G.induce L) :=
        Nat.card_le_card_of_injective _ (G.induceHomOfLE hA').mapEdgeSet.injective
      have hsmall := hG.small_opposite_shore L K hLK hsep hno (hDense.trans hE)
      omega
    · have hsub : A \ X ⊆ L \ K := by
        intro x hx
        have hxL := hA' hx.1
        exact ⟨hxL, fun h => hxL.elim h hx.2⟩
      have hnear := hMany.trans_le (Set.ncard_le_ncard hsub)
      have hsmall := hG.small_strict_shore L K hLK hsep hno
      omega
  let P (n : ℕ) := ∃ a b : ↥(Xᶜ), a.val ∈ A ∧ b.val ∈ B ∧ ∃ p : H.Walk a b, p.length = n
  have hex : ∃ n, P n := by
    obtain ⟨a, b, ha, hb, ⟨p⟩⟩ := hreach
    exact ⟨p.length, a, b, ha, hb, p, rfl⟩
  obtain ⟨a, b, ha, hb, p, hp⟩ := Nat.find_spec hex
  obtain ⟨q, _, hpdist⟩ := p.reachable.exists_path_of_dist
  have hmin (q : H.Walk a b) : p.length ≤ q.length :=
    hp.symm ▸ Nat.find_min' hex ⟨a, b, ha, hb, q, rfl⟩
  have hi : p.IsPath := p.isPath_of_length_eq_dist
    (le_antisymm (hpdist ▸ hmin q) (dist_le p))
  let f : H →g G := (SimpleGraph.Embedding.induce Xᶜ).toHom
  let path : G.Walk a.val b.val := p.map f
  have hmap : path.support = p.support.map Subtype.val := p.support_map f
  refine ⟨a.val, b.val, ⟨ha, a.property⟩, hb, path,
    hi.map (show Function.Injective f from Subtype.val_injective), ?_, ?_, ?_⟩
  · intro z hz
    rw [hmap, List.mem_map] at hz
    obtain ⟨w, _, rfl⟩ := hz
    exact w.property
  · intro z hz hzA
    rw [hmap, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    by_contra hne
    have hwa : w ≠ a := fun h => hne (congrArg Subtype.val h)
    exact (not_lt_of_ge (hp.symm ▸ Nat.find_min' hex
      ⟨w, b, hzA, hb, p.dropUntil w hw, rfl⟩)) (Walk.length_dropUntil_lt_length hw hwa)
  · intro z hz hzB
    rw [hmap, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    by_contra hne
    have hwb : w ≠ b := fun h => hne (congrArg Subtype.val h)
    exact (not_lt_of_ge (hp.symm ▸ Nat.find_min' hex
      ⟨a, w, ha, hzB, p.takeUntil w hw, rfl⟩)) (Walk.length_takeUntil_lt_length hw hwb)

end Paper2.Surfaces
