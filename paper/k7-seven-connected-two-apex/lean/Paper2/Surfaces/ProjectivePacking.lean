module

public import Paper2.Surfaces.ProjectiveDegree

/-! The two rooted clique completions controlling the apex neighbourhoods
in Proposition 3.6. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private theorem lifted_bag_iff {k : ℕ} (M : MinorModel (clique k) F) (f : F →g G)
    (hf : Function.Injective f) {i : Fin k} {v : V} :
    v ∈ (M.comp (MinorModel.ofHom f hf)).bag i ↔ v ∈ f '' M.bag i := by
  change (∃ u ∈ M.bag i, v = f u) ↔ ∃ u ∈ M.bag i, f u = v
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

/-- If every six pairwise distant vertices root a complete minor, an apex
outside the core has a neighbourhood covered by five metric balls. -/
theorem apex_neighbours_cover [Finite U] [Nonempty U] (f : F →g G)
    (hf : Function.Injective f) {a : V} (ha : a ∉ range f) (hFree : ¬ HasK7Minor G)
    (d : U → U → ℕ) (d₀ : ℕ) (hsymm : ∀ x y, d x y = d y x)
    (hZero : ∀ x, d x x = 0)
    (hRoot : ∀ r : Fin 6 ↪ U, (∀ i j, i ≠ j → d₀ ≤ d (r i) (r j)) →
      ∃ M : MinorModel (clique 6) F, ∀ i, r i ∈ M.bag i) :
    ∃ c : Fin 5 → U, ∀ x, G.Adj (f x) a → ∃ j, d x (c j) ≤ d₀ := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let eligible (s : Finset U) := (∀ x ∈ s, G.Adj (f x) a) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d₀ ≤ d x y
  let candidates := (Finset.univ : Finset (Finset U)).filter eligible
  have hEmpty : ∅ ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [eligible]⟩
  obtain ⟨s, hs, hMax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, hEmpty⟩
  have hs' := (Finset.mem_filter.mp hs).2
  have hCard : s.card ≤ 5 := by
    by_contra h
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (s := s) (show 6 ≤ s.card by omega)
    let e := (Finset.equivFinOfCardEq ht).symm
    let r : Fin 6 ↪ U := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    have hr i : r i ∈ s := hts (e i).property
    obtain ⟨M, hM⟩ := hRoot r (fun i j hij =>
      hs'.2 _ (hr i) _ (hr j) (fun h => hij (r.injective h)))
    exact hFree (k7_of_rooted_six (M.comp (MinorModel.ofHom f hf)) (fun i => f (r i)) a
      (fun i => lifted_bag_iff M f hf |>.2 ⟨r i, hM i, rfl⟩)
      (fun i h => let ⟨x, _, hx⟩ := (lifted_bag_iff M f hf).1 h; ha ⟨x, hx⟩)
      (fun i => hs'.1 _ (hr i)))
  let e := (Finset.equivFinOfCardEq (rfl : s.card = s.card)).symm
  let c (i : Fin 5) : U := if h : i.val < s.card then (e ⟨i.val, h⟩).val else Classical.arbitrary U
  have hCenters {v : U} (hv : v ∈ s) : ∃ i, c i = v := by
    let idx := e.symm ⟨v, hv⟩
    refine ⟨Fin.castLE hCard idx, ?_⟩
    change (if h : idx.val < s.card then (e ⟨idx.val, h⟩).val else Classical.arbitrary U) = v
    rw [dite_eq_left idx.isLt]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
  refine ⟨c, ?_⟩
  intro x hx
  by_contra hnone
  have hxs : x ∉ s := by
    intro hsx
    obtain ⟨i, hi⟩ := hCenters hsx
    exact hnone ⟨i, by rw [hi, hZero]; exact Nat.zero_le _⟩
  have hFar (y : U) (hy : y ∈ s) : d₀ ≤ d x y := by
    obtain ⟨i, hi⟩ := hCenters hy
    exact (lt_of_not_ge (fun h => hnone ⟨i, hi.symm ▸ h⟩)).le
  have hInsert : eligible (insert x s) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs'.1 y hy
    · intro y hy z hz hne
      rcases Finset.mem_insert.mp hy with hyx | hy
      · subst y
        rcases Finset.mem_insert.mp hz with hzx | hz
        · exact (hne hzx.symm).elim
        · exact hFar _ hz
      · rcases Finset.mem_insert.mp hz with hzx | hz
        · subst z
          rw [hsymm]
          exact hFar _ hy
        · exact hs'.2 _ hy _ hz hne
  have hle := hMax (insert x s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInsert⟩)
  rw [Finset.card_insert_of_notMem hxs] at hle
  omega

/-- A common-neighbour group cannot send six paths out of a zone in a
`K₇`-minor-free host once the rooted conclusion of Lemma 3.5 is available. -/
theorem no_six_common_neighbour_paths (f : F →g G) (hf : Function.Injective f)
    {a b : V} (hab : a ≠ b) (ha : a ∉ range f) (hb : b ∉ range f)
    (hFree : ¬ HasK7Minor G) {Y Z rim : Set U}
    (hY : ∀ x ∈ Y, G.Adj (f x) a ∧ G.Adj (f x) b)
    (hRoot : HasDisjointPaths (F.induce Z) (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' rim) 6 →
      ∃ (M : MinorModel (clique 5) F) (r : Fin 5 → U) (z : U), z ∈ Y ∧
        ∀ i, r i ∈ Y ∧ r i ∈ M.bag i ∧ z ∉ M.bag i) :
    ¬ HasDisjointPaths (F.induce Z) (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' rim) 6 := by
  intro hP
  obtain ⟨M, r, z, hz, hr⟩ := hRoot hP
  exact hFree (k7_of_rooted_five (M.comp (MinorModel.ofHom f hf)) (fun i => f (r i)) a b (f z)
    (fun i => (lifted_bag_iff M f hf).2 ⟨r i, (hr i).2.1, rfl⟩)
    (fun i => ⟨fun h => let ⟨x, _, hx⟩ := (lifted_bag_iff M f hf).1 h; ha ⟨x, hx⟩,
      fun h => let ⟨x, _, hx⟩ := (lifted_bag_iff M f hf).1 h; hb ⟨x, hx⟩,
      fun h => let ⟨x, hx, he⟩ := (lifted_bag_iff M f hf).1 h; (hr i).2.2 (hf he ▸ hx)⟩)
    (fun i => hY _ (hr i).1) (hY z hz).1.symm (hY z hz).2 hab)

/-- The projective core bound from its two rooted routing statements and
zones. This constructs the apex ball cover and the common-neighbour groups
with the counts in Proposition 3.6. -/
theorem projective_core_order_of_rooted_zones [Finite U] [Finite V]
    (hconn : F.Connected) (f : F →g G) (hf : Function.Injective f)
    (d : U → U → ℕ) (hzero : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    {u radius order d₀ : ℕ} (hRadius : d₀ ≤ radius)
    (hedge : ∀ ⦃x y : U⦄, F.Adj x y → d x y ≤ 4)
    (hfar : ∀ x, ∃ y, order ≤ d x y + 4)
    (A : Set V) (T : Set U) (hT : T.ncard ≤ u) (hA : Disjoint A (range f))
    (hMin : MinDegree G 7) (hFree : ¬ HasK7Minor G)
    (hout : ∀ x ∉ T, G.neighborSet (f x) ⊆
      f '' F.neighborSet x ∪ (G.neighborSet (f x) ∩ A))
    (hEuler : ∀ R : Set U, 2 * edgeCount (F.induce R) ≤ 6 * Paper2.order R)
    (hRoot : ∀ r : Fin 6 ↪ U, (∀ i j, i ≠ j → d₀ ≤ d (r i) (r j)) →
      ∃ M : MinorModel (clique 6) F, ∀ i, r i ∈ M.bag i)
    (hZones : ∀ (c : U) (Y : Set U), (∀ x ∈ Y, d x c ≤ d₀) →
      ∃ Z rim : Set U, Y ⊆ Z ∧
        (∀ x ∈ Z \ rim, ∀ y ∉ Z, ¬ F.Adj x y) ∧ (∀ x ∈ Z, d x c ≤ radius) ∧
        (HasDisjointPaths (F.induce Z) (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' rim) 6 →
          ∃ (M : MinorModel (clique 5) F) (r : Fin 5 → U) (z : U), z ∈ Y ∧
            ∀ i, r i ∈ Y ∧ r i ∈ M.bag i ∧ z ∉ M.bag i)) :
    order ≤ (5 * A.ncard + 7 * (u + 25 * A.ncard.choose 2) + 1) * (2 * radius + 4) + 4 := by
  classical
  let : Nonempty U := hconn.nonempty
  let : Fintype A := Fintype.ofFinite A
  let a := A.ncard
  let e : Fin a ≃ A := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard A)).symm
  have ha (i : Fin a) : (e i).val ∉ range f :=
    fun h => Set.disjoint_left.mp hA (e i).property h
  choose c hc using fun i : Fin a => apex_neighbours_cover f hf (ha i) hFree d d₀ hsymm hzero hRoot
  let pairs : Finset (Fin a × Fin a) := Finset.univ.filter fun p => p.1 < p.2
  have hpairs (p : pairs) : p.val.1 < p.val.2 := (Finset.mem_filter.mp p.property).2
  have hcard : pairs.card = a.choose 2 := by
    simpa [pairs] using (Fintype.card_product_filter_lt (α := Fin a))
  let Group := pairs × Fin 5
  let q : Group ≃ Fin (5 * a.choose 2) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hcard, Nat.mul_comm])
  let eCenter : (Fin a × Fin 5) ≃ Fin (5 * a) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm])
  let Y (p : Group) : Set U := {x | G.Adj (f x) (e p.1.val.1).val ∧
    G.Adj (f x) (e p.1.val.2).val ∧ d x (c p.1.val.1 p.2) ≤ d₀}
  choose Z rim hY hGuard hZone hRoute using
    fun p : Group => hZones (c p.1.val.1 p.2) (Y p) (fun _ hx => hx.2.2)
  let center (i : Fin (5 * a)) := c (eCenter.symm i).1 (eCenter.symm i).2
  have hCover x (i : Fin a) (j : Fin 5) (h : d x (c i j) ≤ radius) :
      ∃ k, d x (center k) ≤ radius := ⟨eCenter (i, j), by simpa [center] using h⟩
  let emb : U ↪ V := ⟨f, hf⟩
  refine projective_core_order_of_zones hconn emb d hzero hsymm htriangle hedge hfar A T hT
    hMin hout hEuler (Y ∘ q.symm) (Z ∘ q.symm) (rim ∘ q.symm) le_rfl ?_
    (fun i => hY (q.symm i)) (fun i => hGuard (q.symm i)) ?_ center ?_
  · intro x hx
    have hn : (G.neighborSet (f x) ∩ A).Nontrivial := Set.one_lt_ncard_iff_nontrivial.mp hx
    obtain ⟨v, ⟨hv, hva⟩, w, ⟨hw, hwa⟩, hvw⟩ := hn
    obtain ⟨i, hi⟩ := e.surjective ⟨v, hva⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨w, hwa⟩
    have hne : i ≠ j := fun h => hvw (congrArg Subtype.val (hi.symm.trans (h ▸ hj)))
    have hpair {i j : Fin a} (hij : i < j)
        (hi : G.Adj (f x) (e i).val) (hj : G.Adj (f x) (e j).val) :
        ∃ k, x ∈ (Y ∘ q.symm) k := by
      obtain ⟨k, hk⟩ := hc i x hi
      let p : Group := (⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩⟩, k)
      refine ⟨q p, ?_⟩
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        (show x ∈ Y p from ⟨hi, hj, hk⟩)
    have hvi : G.Adj (f x) (e i).val := hi.symm ▸ hv
    have hwj : G.Adj (f x) (e j).val := hj.symm ▸ hw
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hpair hij hvi hwj
    · exact hpair hji hwj hvi
  · intro i
    let p := q.symm i
    have hne : (e p.1.val.1).val ≠ (e p.1.val.2).val := fun h =>
      (hpairs p.1).ne (e.injective (Subtype.ext h))
    exact no_six_common_neighbour_paths f hf hne (ha _) (ha _) hFree
      (fun _ hx => ⟨hx.1, hx.2.1⟩) (hRoute p)
  · intro x hx
    rcases hx with ⟨i, hi⟩ | ⟨v, hv, hva⟩
    · exact hCover x _ _ (hZone (q.symm i) x hi)
    · obtain ⟨i, hi⟩ := e.surjective ⟨v, hva⟩
      obtain ⟨j, hj⟩ := hc i x (hi.symm ▸ hv)
      exact hCover x i j (hj.trans hRadius)

end Paper2.Surfaces
