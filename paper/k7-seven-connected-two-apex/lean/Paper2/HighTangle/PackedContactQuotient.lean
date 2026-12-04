module

public import Paper2.HighTangle.FanAnnulusRegistration
public import Paper2.HighTangle.FanRimAlignment

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- Contract the exact connected contacts of all the rerouted arms at
once. The resulting two cycles have consistently ordered feet, and each
original rail projects to a path with interior off both cycles. -/
theorem quotient_of_registered_annular_arms [Finite V] {ι : Type} [Fintype ι]
    (hsize : 3 ≤ Fintype.card ι) (φ : PlaneEmbedding G univ)
    {a b : ι → V} (P : ∀ i, G.Walk (a i) (b i))
    {x y : V} (C : G.Walk x x) (D : G.Walk y y) (hc : C.IsCycle) (hd : D.IsCycle)
    (hCD : Disjoint (walkVertices C) (walkVertices D)) (R : ∀ i, AnnularArm (P i) C D)
    (hApart : Pairwise fun k l : ι × Bool => Disjoint (walkVertices ((R k.1).contact k.2))
      (walkVertices ((R l.1).contact l.2)))
    (hOrder : ∀ i k j l,
      PairsCrossOn (φ.cycleImage C.support.dropLast) (φ.pt (R i).left) (φ.pt (R k).left)
        (φ.pt (R j).left) (φ.pt (R l).left) →
      PairsCrossOn (φ.cycleImage D.support.dropLast) (φ.pt (R i).right) (φ.pt (R k).right)
        (φ.pt (R j).right) (φ.pt (R l).right)) :
    ∃ (W : Type) (f : V → W) (block : (ι × Bool) ↪ W)
      (x' y' : V) (C₀ : G.Walk x' x') (C' : (quotientGraph G f).Walk (f x') (f x'))
      (D' : (quotientGraph G f).Walk (f y') (f y')) (r p q : ι → ℕ)
      (rail : ∀ i, (quotientGraph G f).Walk (f (R i).left) (f (R i).right)),
      Finite W ∧ (∀ w, (G.induce (f ⁻¹' {w})).Connected) ∧
      (∀ k, f ⁻¹' {block k} = walkVertices ((R k.1).contact k.2)) ∧
      (∀ v, (∀ k : ι × Bool, v ∉ walkVertices ((R k.1).contact k.2)) → f ⁻¹' {f v} = {v}) ∧
      C₀.IsCycle ∧ walkVertices C₀ = walkVertices C ∧
      φ.cycleImage C₀.support.dropLast = φ.cycleImage C.support.dropLast ∧
      C'.IsCycle ∧ D'.IsCycle ∧ walkVertices C' = f '' walkVertices C ∧ walkVertices D' = f '' walkVertices D ∧
      Disjoint (walkVertices C') (walkVertices D') ∧
      (∀ i, r i < C₀.length ∧ C₀.getVert (r i) = (R i).left) ∧
      (∀ i, p i < C'.length ∧ C'.getVert (p i) = f (R i).left) ∧
      (∀ i, q i < D'.length ∧ D'.getVert (q i) = f (R i).right) ∧
      (∀ i j, p i < p j ↔ r i < r j) ∧ (∀ i j, p i < p j → q i < q j) ∧
      (∀ i j : ℕ, i < j → j < C₀.length → f (C₀.getVert i) ≠ f (C₀.getVert j) →
        ∃ k l : ℕ, k < l ∧ l < C'.length ∧ C'.getVert k = f (C₀.getVert i) ∧ C'.getVert l = f (C₀.getVert j)) ∧
      ∀ i, (rail i).IsPath ∧ walkVertices (rail i) = f '' walkVertices (R i).rail ∧
        Disjoint (walkInterior (rail i)) (walkVertices C' ∪ walkVertices D') := by
  let B (k : ι × Bool) := walkVertices ((R k.1).contact k.2)
  have hB (k : ι × Bool) : B k ⊆ if k.2 then walkVertices D else walkVertices C := by
    rw [show B k = _ from (R k.1).contact_vertices k.2]
    exact inter_subset_right
  obtain ⟨W, f, block, onto, fibre, fixe, conn⟩ := exists_quotient_by_disjoint_blocks B
    (fun k => ((R k.1).contact k.2).connected_induce_support) hApart
  have hW : Finite W := Finite.of_surjective f onto
  let _ : Finite W := hW
  have fixed (v) (hv : v ∉ walkVertices C ∪ walkVertices D) : f ⁻¹' {f v} = {v} := by
    apply fixe v
    intro k hk
    have h := hB k hk
    cases h' : k.2
    · exact hv (Or.inl (by simpa only [h', Bool.false_eq_true, ite_false] using h))
    · exact hv (Or.inr (by simpa only [h', ite_true] using h))
  have hleft (i) : (R i).left ∈ walkVertices (R i).rail ∩ walkVertices C :=
    (R i).left_contact.symm ▸ mem_singleton _
  have hright (i) : (R i).right ∈ walkVertices (R i).rail ∩ walkVertices D :=
    (R i).right_contact.symm ▸ mem_singleton _
  have hl (i) : f (R i).left = block (i, false) := by
    change (R i).left ∈ f ⁻¹' {block (i, false)}
    rw [fibre]
    change (R i).left ∈ walkVertices ((R i).contact false)
    rw [(R i).contact_vertices false]
    exact ⟨(R i).rail_subset (hleft i).1, (hleft i).2⟩
  have hr (i) : f (R i).right = block (i, true) := by
    change (R i).right ∈ f ⁻¹' {block (i, true)}
    rw [fibre]
    change (R i).right ∈ walkVertices ((R i).contact true)
    rw [(R i).contact_vertices true]
    exact ⟨(R i).rail_subset (hright i).1, (hright i).2⟩
  have Bdis {v u : V} (hv : v ∈ walkVertices C) (hu : u ∈ walkVertices D) : f v ≠ f u := by
    intro he
    by_cases hm : ∃ k, v ∈ B k
    · obtain ⟨k, hk⟩ := hm
      have hvf : v ∈ f ⁻¹' {block k} := (fibre k).symm ▸ hk
      have huf : u ∈ f ⁻¹' {block k} := he.symm.trans (show f v = block k from hvf)
      have hk' : u ∈ B k := fibre k ▸ huf
      cases h' : k.2
      · exact (Set.disjoint_left.1 hCD) (by simpa only [h', Bool.false_eq_true, ite_false] using hB k hk') hu
      · exact (Set.disjoint_left.1 hCD) hv (by simpa only [h', ite_true] using hB k hk)
    · have hu' : u ∈ f ⁻¹' {f v} := he.symm
      rw [fixe v (fun k hk => hm ⟨k, hk⟩)] at hu'
      exact Set.disjoint_left.1 hCD hv ((mem_singleton_iff.1 hu') ▸ hu : v ∈ walkVertices D)
  have shareC (k : ι × Bool) (hk : (B k ∩ walkVertices C).Nonempty) :
      ∀ e ∈ ((R k.1).contact k.2).edges, e ∈ C.edges := by
    intro e he
    cases h' : k.2
    · simpa only [h', Bool.false_eq_true, ite_false] using ((R k.1).contact_edges k.2 e he).2
    · obtain ⟨v, hvB, hvC⟩ := hk
      exact (Set.disjoint_left.1 hCD hvC (by simpa only [h', ite_true] using hB k hvB)).elim
  have shareD (k : ι × Bool) (hk : (B k ∩ walkVertices D).Nonempty) :
      ∀ e ∈ ((R k.1).contact k.2).edges, e ∈ D.edges := by
    intro e he
    cases h' : k.2
    · obtain ⟨v, hvB, hvD⟩ := hk
      exact (Set.disjoint_left.1 hCD (by simpa only [h', Bool.false_eq_true, ite_false] using hB k hvB) hvD).elim
    · simpa only [h', ite_true] using ((R k.1).contact_edges k.2 e he).2
  obtain ⟨x', y', C₀, C', D', r, p, q, h₀, hC₀V, hGeom, hc', hd', hCV, hDV, hpos, hp, hq, hEq, hreg, hAll⟩ :=
    registered_feet_of_contact_quotient hsize φ f block B fibre fixe
      (fun k => (R k.1).start k.2) (fun k => (R k.1).finish k.2) (fun k => (R k.1).contact k.2)
      (fun _ => rfl) C D hc hd shareC shareD (fun i => (R i).left) (fun i => (R i).right)
      (fun i => (hleft i).2) (fun i => (hright i).2)
      (fun i j h => congrArg Prod.fst (block.injective ((hl i).symm.trans (h.trans (hl j)))))
      (fun i j h => congrArg Prod.fst (block.injective ((hr i).symm.trans (h.trans (hr j))))) hOrder
  have apart : Disjoint (walkVertices C') (walkVertices D') := by
    rw [hCV, hDV]
    exact Set.disjoint_left.2 (fun z ⟨v, hv, h'⟩ ⟨u, hu, h''⟩ => Bdis hv hu (h'.trans h''.symm))
  have lift (i) := (R i).project_rail f (Bdis (hleft i).2 (hright i).2) fixed
  choose rail hPath hRailV hOff using lift
  refine ⟨W, f, block, x', y', C₀, C', D', r, p, q, rail, hW, conn, fibre, fixe, h₀, hC₀V, hGeom,
    hc', hd', hCV, hDV, apart, hpos, hp, hq, hEq, hreg, hAll, fun i => ⟨hPath i, hRailV i, ?_⟩⟩
  rw [hCV, hDV, ← image_union]
  exact hOff i

end Paper2.HighTangle
