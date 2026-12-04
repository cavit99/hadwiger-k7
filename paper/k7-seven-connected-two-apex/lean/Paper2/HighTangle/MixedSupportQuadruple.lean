module

public import Paper2.HighTangle.RootedTriangle
public import Paper2.HighTangle.TorsoFaces
public import Paper2.HighTangle.AnnulusQuotient

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W}

/-- The support labels collapse exactly the specified disjoint supports.
Every vertex outside them keeps its own singleton fibre. -/
theorem exists_support_label_map {I : Type} (S : I → Set W) (hne : ∀ i, (S i).Nonempty)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) :
    let U := ⋃ i, S i
    let Z := I ⊕ ↥(Uᶜ : Set W)
    ∃ p : W → Z, Function.Surjective p ∧ (∀ i, p ⁻¹' ({Sum.inl i} : Set Z) = S i) ∧
      ∀ v : ↥(Uᶜ : Set W), p ⁻¹' ({Sum.inr v} : Set Z) = {v.val} := by
  classical
  let U : Set W := ⋃ i, S i
  let Z := I ⊕ ↥(Uᶜ : Set W)
  let p (v : W) : Z := if h : v ∈ U then Sum.inl (mem_iUnion.1 h).choose else Sum.inr ⟨v, h⟩
  have onSupport {i : I} {v : W} (hv : v ∈ S i) : p v = Sum.inl i := by
    have hm : v ∈ U := mem_iUnion.2 ⟨i, hv⟩
    have he : (mem_iUnion.1 hm).choose = i := by
      by_contra hn
      exact Set.disjoint_left.1 (hdis hn) (mem_iUnion.1 hm).choose_spec hv
    dsimp only [p]
    rw [dite_eq_left hm, he]
  have outside (v : ↥(Uᶜ : Set W)) : p v.val = Sum.inr v := by
    dsimp only [p]
    rw [dite_eq_right v.2]
  refine ⟨p, ?_, ?_, ?_⟩
  · rintro (i | v)
    · obtain ⟨v, hv⟩ := hne i
      exact ⟨v, onSupport hv⟩
    · exact ⟨v.val, outside v⟩
  · intro i
    ext v
    constructor
    · intro h
      have hx : p v = Sum.inl i := h
      by_cases hm : v ∈ U
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact Sum.inl_injective ((onSupport hj).symm.trans hx) ▸ hj
      · exact (Sum.inr_ne_inl ((outside ⟨v, hm⟩).symm.trans hx)).elim
    · exact onSupport
  · intro v
    ext y
    constructor
    · intro h
      have he : p y = Sum.inr v := h
      by_cases hm : y ∈ U
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact (Sum.inl_ne_inr ((onSupport hj).symm.trans he)).elim
      · exact congrArg Subtype.val (Sum.inr_injective ((outside ⟨y, hm⟩).symm.trans he))
    · rintro rfl
      exact outside v

/-- A quotient of a three-connected graph by connected pairs and
singletons is two-connected if it has at least three vertices. -/
theorem two_connected_quotient_of_small_fibres [Finite W] {J : Type} [Finite J]
    (hc : IsKConnected 3 B) (p : W → J) (hp : Function.Surjective p) (hord : 2 < order J)
    (hsmall : ∀ i, (p ⁻¹' ({i} : Set J)).ncard ≤ 2) : IsKConnected 2 (quotientGraph B p) := by
  refine ⟨hord, ?_⟩
  intro A B' hA hB hAB hsep
  have ha : (p ⁻¹' A).Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨v, rfl⟩ := hp a
    exact ⟨v, ha⟩
  have hb : (p ⁻¹' B').Nonempty := by
    obtain ⟨b, hb⟩ := hB
    obtain ⟨v, rfl⟩ := hp b
    exact ⟨v, hb⟩
  have hsep' : ∀ a ∈ p ⁻¹' A, ∀ b ∈ p ⁻¹' B', ¬ B.Adj a b := by
    intro a ha b hb e
    exact hsep (p a) ha (p b) hb ⟨fun h => Set.disjoint_left.1 hAB ha (h.symm ▸ hb), a, b, rfl, rfl, e⟩
  have h := hc.2 _ _ ha hb (Disjoint.preimage p hAB) hsep'
  change 3 ≤ (p ⁻¹' (A ∪ B')ᶜ).ncard at h
  by_contra! hn
  rcases (ncard_le_one_iff_eq (toFinite (A ∪ B')ᶜ)).1 (by omega) with he | ⟨i, hi⟩
  · rw [he, preimage_empty, ncard_empty] at h
    omega
  · rw [hi] at h
    exact (by have := hsmall i; omega)

/-- Three disjoint mixed supports seeing all four roots, together with
reserved private supports for the root clique, force a K₇ minor. -/
theorem k7_minor_of_three_disjoint_four_apex_supports [Finite W]
    (hc : IsKConnected 3 B) (S : Fin 3 → Set W)
    (hS : ∀ i, (B.induce (S i)).Connected) (hs : ∀ i, (S i).ncard ≤ 2)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (M : MinorModel B G) (anchor : W → V) (ha : ∀ v, anchor v ∈ M.bag v)
    (root : Fin 4 ↪ V) (R : Fin 3 → Set V)
    (hR : ∀ i, (G.induce (R i)).Connected) (hRd : Pairwise fun i j => Disjoint (R i) (R j))
    (hrootR : ∀ i j, root i ∉ R j) (hRM : ∀ i v, Disjoint (R i) (M.bag v))
    (hrootM : ∀ i v, root i ∉ M.bag v) (hRcontact : ∀ i j, ∃ v ∈ R j, G.Adj (root i) v)
    (hContact : ∀ i j, ∃ v ∈ S j, G.Adj (root i) (anchor v)) : HasK7Minor G := by
  classical
  let U : Set W := ⋃ i, S i
  let Z := Fin 3 ⊕ ↥(Uᶜ : Set W)
  let x : Fin 3 ↪ Z := ⟨Sum.inl, Sum.inl_injective⟩
  obtain ⟨p, hp, hmarked, houtside⟩ := exists_support_label_map S
    (fun i => nonempty_coe_sort.1 (hS i).nonempty) hdis
  have hsmall : ∀ j, (p ⁻¹' ({j} : Set Z)).ncard ≤ 2 := by
    rintro (i | v)
    · rw [hmarked]
      exact hs i
    · rw [houtside, ncard_singleton]
      decide
  have hconn : ∀ j, (B.induce (p ⁻¹' ({j} : Set Z))).Connected := by
    rintro (i | v)
    · rw [hmarked]
      exact hS i
    · rw [houtside, connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨v.val, rfl⟩⟩⟩
  have hord : 2 < order Z := by
    have h := Nat.card_le_card_of_injective x x.injective
    rw [Nat.card_fin] at h
    exact h
  have h₂ := two_connected_quotient_of_small_fibres hc p hp hord hsmall
  obtain ⟨N, hN⟩ := rooted_triangle_of_two_connected h₂ x
  let lift : MinorModel (quotientGraph B p) B := ⟨fun j => p ⁻¹' {j}, hconn,
    fun _ _ hn => Set.disjoint_left.2 (fun _ h h' => hn (h.symm.trans h')), by
      rintro a b ⟨_, s, t, hs, ht, hst⟩
      exact ⟨s, hs, t, ht, hst⟩⟩
  let C := (N.comp lift).comp M
  have hmodel (i : Fin 4) (j : Fin 3) : ∃ v ∈ C.bag j, G.Adj (root i) v := by
    obtain ⟨v, hv, he⟩ := hContact i j
    have hv' : v ∈ p ⁻¹' ({x j} : Set Z) := (hmarked j).symm ▸ hv
    exact ⟨anchor v, ⟨v, ⟨x j, hN j, hv'⟩, ha v⟩, he⟩
  exact clique_minor_of_common_contacts (s := 3) (t := 3) root R C hR hRd hrootR
    (fun i j => Set.disjoint_left.2 fun z hz ⟨v, _, hv⟩ => Set.disjoint_left.1 (hRM i v) hz hv)
    (fun i j ⟨v, _, hv⟩ => hrootM i v hv) hRcontact hmodel

/-- Four-label singleton or edge supports admit a transversal consisting
of at most four vertices of a maximal packing. -/
theorem transversal_of_reserved_mixed_quadruple [Finite W] [DecidableEq W]
    (hc : IsKConnected 3 B) (hfree : ¬ HasK7Minor G) (M : MinorModel B G) (anchor : W → V)
    (ha : ∀ v, anchor v ∈ M.bag v) (root : Fin 4 ↪ V) (R : Fin 3 → Set V)
    (hR : ∀ i, (G.induce (R i)).Connected) (hRd : Pairwise fun i j => Disjoint (R i) (R j))
    (hrootR : ∀ i j, root i ∉ R j) (hRM : ∀ i v, Disjoint (R i) (M.bag v))
    (hrootM : ∀ i v, root i ∉ M.bag v) (hRcontact : ∀ i j, ∃ v ∈ R j, G.Adj (root i) v)
    (U : Finset (Finset W)) (hU : ∀ A ∈ U, (B.induce (A : Set W)).Connected ∧ A.card ≤ 2)
    (hContact : ∀ A ∈ U, ∀ i, ∃ v ∈ A, G.Adj (root i) (anchor v)) :
    ∃ T : Finset W, T.card ≤ 4 ∧ (∀ v ∈ T, ∃ A ∈ U, v ∈ A) ∧ ∀ A ∈ U, (A ∩ T).Nonempty := by
  classical
  let separate (A B : Finset W) := Disjoint (A : Set W) (B : Set W)
  let admissible := U.powerset.filter (fun K : Finset (Finset W) => (K : Set (Finset W)).Pairwise separate)
  obtain ⟨K, hK, hmax⟩ := admissible.exists_max_image Finset.card ⟨∅, by simp [admissible]⟩
  have hKU : K ⊆ U := Finset.mem_powerset.1 (Finset.mem_filter.1 hK).1
  have hdis := (Finset.mem_filter.1 hK).2
  have hsmall : K.card ≤ 2 := by
    by_contra! hn
    obtain ⟨x, hx⟩ := Function.Embedding.exists_of_card_le_finset (show Fintype.card (Fin 3) ≤ K.card from by
      rw [Fintype.card_fin]; omega)
    have xu (i : Fin 3) : x i ∈ U := hKU (hx ⟨i, rfl⟩)
    exact hfree (k7_minor_of_three_disjoint_four_apex_supports hc (fun i => (x i : Set W))
      (fun i => (hU _ (xu i)).1) (fun i => by simpa using (hU _ (xu i)).2)
      (fun i j hn => hdis (hx ⟨i, rfl⟩) (hx ⟨j, rfl⟩) (x.injective.ne hn))
      M anchor ha root R hR hRd hrootR hRM hrootM hRcontact (fun i j => hContact _ (xu j) i))
  let T := K.biUnion id
  refine ⟨T, ?_, ?_, ?_⟩
  · calc
      T.card ≤ ∑ A ∈ K, A.card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ K, 2 := Finset.sum_le_sum (fun A hA => (hU A (hKU hA)).2)
      _ = K.card * 2 := by simp
      _ ≤ 4 := by omega
  · intro v hv
    obtain ⟨A, hA, hv⟩ := Finset.mem_biUnion.1 hv
    exact ⟨A, hKU hA, hv⟩
  · intro A hA
    by_contra hn
    have hAK : A ∉ K := by
      intro hAK
      obtain ⟨v⟩ := (hU A hA).1.nonempty
      exact hn ⟨v.val, Finset.mem_inter.2 ⟨v.2, Finset.mem_biUnion.2 ⟨A, hAK, v.2⟩⟩⟩
    have sep (D : Finset W) (hD : D ∈ K) : separate A D := by
      refine Set.disjoint_left.2 fun v hva hvd => ?_
      exact hn ⟨v, Finset.mem_inter.2 ⟨hva, Finset.mem_biUnion.2 ⟨D, hD, hvd⟩⟩⟩
    have hex : insert A K ∈ admissible := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hA hKU), ?_⟩
      intro C hC D hD hCD
      rcases Finset.mem_insert.1 hC with rfl | hc <;> rcases Finset.mem_insert.1 hD with rfl | hd
      · exact (hCD rfl).elim
      · exact sep _ hd
      · exact (sep _ hc).symm
      · exact hdis hc hd hCD
    have hm := hmax _ hex
    rw [Finset.card_insert_of_notMem hAK] at hm
    omega

end Paper2.HighTangle
