module

public import Paper2.Elementary
public import Paper2.External
public import Paper2.Parameters

@[expose] public section

namespace Paper2

open SimpleGraph

theorem order_bound_minDegree_of_euler (euler : PlanarEulerBound) {n} {G : SimpleGraph (Fin n)}
    (hconn : IsSevenConnected G) (hdeg : MinDegree G 8) : ¬ IsTwoApex G := by
  rintro ⟨S, hS, hp⟩
  have hn : 7 < n := by simpa using hconn.1
  have ho : order ↥Sᶜ = n - S.ncard := by simpa using order_delete S
  have hmin : MinDegree (delete G S) 6 := by
    intro v
    have hG := hdeg v.1
    have hd := degree_delete_add (G := G) S v
    omega
  have hsum := edges_ge_of_minDegree hmin
  have hEuler := (euler (delete G S) (by omega) hp).1
  omega

theorem order_bound_minDegree (ext : ExternalInputs) {n} {G : SimpleGraph (Fin n)}
    (hconn : IsSevenConnected G) (hdeg : MinDegree G 8) : ¬ IsTwoApex G :=
  order_bound_minDegree_of_euler ext.Euler hconn hdeg

theorem not_one_apex_of_sevenConnected (euler : PlanarEulerBound) {n}
    {G : SimpleGraph (Fin n)} (hconn : IsSevenConnected G) : ¬ IsKApex 1 G := by
  rintro ⟨S, hS, hp⟩
  have hn : 7 < n := by simpa using hconn.1
  have ho : order ↥Sᶜ = n - S.ncard := by simpa using order_delete S
  have hmin : MinDegree (delete G S) 6 := by
    intro v
    have hG := hconn.minDegree v.1
    have hd := degree_delete_add (G := G) S v
    omega
  have hsum := edges_ge_of_minDegree hmin
  have hEuler := (euler (delete G S) (by omega) hp).1
  omega

/-- The degree-five vertices of a planar remainder give at least twelve
degree-seven vertices adjacent to both apices. -/
theorem twelve_deg_seven_of_twoApex (euler : PlanarEulerBound) {n}
    {G : SimpleGraph (Fin n)} (hconn : IsSevenConnected G) (h : IsTwoApex G) :
    ∃ a b : Fin n, a ≠ b ∧ IsPlanar (delete G {a, b}) ∧
      12 ≤ ({v | v ≠ a ∧ v ≠ b ∧ degree G v = 7 ∧ G.Adj v a ∧ G.Adj v b} : Set (Fin n)).ncard := by
  classical
  have hn : 7 < n := by simpa using hconn.1
  obtain ⟨S, hS, hp⟩ := h.exists_delete_eq (by simpa using (show 2 ≤ n by omega))
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hS
  let S : Set (Fin n) := {a, b}
  let H := delete G S
  let : Fintype ↥Sᶜ := Fintype.ofFinite _
  change S.ncard = 2 at hS
  have ho : order ↥Sᶜ = n - 2 := by rw [order_delete, hS]; simp
  have hEuler := (euler H (by omega) hp).1
  let D : Set ↥Sᶜ := {v | degree H v = 5}
  have hsum : 6 * order ↥Sᶜ ≤ 2 * edgeCount H + D.ncard := by
    rw [order, Nat.card_eq_fintype_card, ← sum_degree H, Set.ncard_eq_toFinset_card' D]
    calc
      6 * Fintype.card ↥Sᶜ = ∑ _ : ↥Sᶜ, 6 := by simp [Nat.mul_comm]
      _ ≤ ∑ v : ↥Sᶜ, (degree H v + if v ∈ D then 1 else 0) := by
        apply Finset.sum_le_sum
        intro v _
        have hG := hconn.minDegree v.1
        have hd : degree G v.1 ≤ degree H v + 2 := by
          simpa only [hS] using degree_delete_add (G := G) S v
        by_cases hv : degree H v = 5
        · simp [D, hv]
        · simpa [D, hv] using (show 6 ≤ degree H v by omega)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_boole,
        Set.filter_mem_univ_eq_toFinset, Nat.cast_id]
  refine ⟨a, b, hab, hp, (show 12 ≤ D.ncard by omega).trans ?_⟩
  rw [← Set.ncard_image_of_injective D Subtype.val_injective]
  apply Set.ncard_le_ncard (ht := Set.toFinite _)
  rintro _ ⟨v, hv, rfl⟩
  have hv₅ : degree H v = 5 := hv
  have hG := hconn.minDegree v.1
  let R := Subtype.val '' H.neighborSet v
  have hR : R.ncard = 5 := (Set.ncard_image_of_injective _ Subtype.val_injective).trans hv₅
  have hsub : G.neighborSet v.1 ⊆ R ∪ S := by
    intro w hw
    by_cases hs : w ∈ S
    · exact Or.inr hs
    · exact Or.inl ⟨⟨w, hs⟩, hw, rfl⟩
  have hbound : (R ∪ S).ncard ≤ 7 := (Set.ncard_union_le R S).trans_eq (by rw [hR, hS])
  have heq := Set.eq_of_subset_of_ncard_le hsub (hbound.trans hG)
  have hadj (w : Fin n) (hw : w ∈ S) : G.Adj v.1 w := by
    change w ∈ G.neighborSet v.1
    rw [heq]
    exact Or.inr hw
  have hvS : v.1 ≠ a ∧ v.1 ≠ b := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using
      (show v.1 ∉ ({a, b} : Set (Fin n)) from v.2)
  exact ⟨hvS.1, hvS.2, le_antisymm ((Set.ncard_le_ncard hsub).trans hbound) hG,
    hadj a (by simp [S]), hadj b (by simp [S])⟩

/-- Corollary 1.2, with the threshold shared by all three corollaries. -/
theorem corollary_1_2 (ext : ExternalInputs) {N₇ : ℕ}
    (main : ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G)
    {n} (G : SimpleGraph (Fin n))
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hdeg : MinDegree G 8) : n < N₇ :=
  Nat.lt_of_not_ge (fun hn => order_bound_minDegree ext hconn hdeg (main G hconn hfree hn))

/-- A finite family of representatives covers every graph of order less than
`N`, without a well-quasi-ordering argument. -/
theorem finite_representatives (N : ℕ) :
    ∃ S : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      ∀ {V : Type} [Finite V] (G : SimpleGraph V), order V < N →
        ∃ H ∈ S, Nonempty (H.2 ≃g G) := by
  classical
  let (n : ℕ) := Fintype.ofFinite (SimpleGraph (Fin n))
  let S := (Finset.range N).sigma (fun n => (Finset.univ : Finset (SimpleGraph (Fin n))))
  refine ⟨S, ?_⟩
  intro V _ G h
  let := Fintype.ofFinite V
  let e := (Fintype.equivFin V).symm
  exact ⟨⟨Fintype.card V, G.comap e⟩, by simpa [S, Nat.card_eq_fintype_card] using h,
    ⟨Iso.comap e G⟩⟩

theorem colourable_seven_of_minorMinimal {n} {G : SimpleGraph (Fin n)}
    (h : MinorMinimalNonSixColourable G) : G.Colorable 7 := by
  classical
  have hn : 0 < n := by
    by_contra! hh
    have he : n = 0 := by omega
    subst n
    exact h.1 (Colorable.of_isEmpty 6)
  let v : Fin n := ⟨0, hn⟩
  let S : Set (Fin n) := {v}
  let := Fintype.ofFinite ↥Sᶜ
  let e := (Fintype.equivFin ↥Sᶜ).symm
  let H := (delete G S).comap e
  let f : H →g G := ⟨fun x => (e x).1, fun ha => ha⟩
  have hm : IsMinor H G := ⟨MinorModel.ofHom f (Subtype.val_injective.comp e.injective)⟩
  have ho : Fintype.card ↥Sᶜ = n - 1 := by
    rw [← Nat.card_eq_fintype_card]
    change order ↥Sᶜ = _
    rw [order_delete S]
    simp [S]
  have hproper : IsEmpty (H ≃g G) := ⟨fun iso => by
    have hcard := Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_fin, ho] at hcard
    omega⟩
  have hc := (h.2 H hm hproper).of_hom (Iso.comap e (delete G S)).symm.toHom
  exact colour_extend hc (m := 1) (by simp [S])

/-- Corollary 1.3. The only colouring input is the Four Colour Theorem. -/
theorem corollary_1_3 (ext : ExternalInputs) {N₇ : ℕ}
    (main : ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G)
    {n} (G : SimpleGraph (Fin n)) (hfree : ¬ HasK7Minor G)
    (h : MinorMinimalNonSixColourable G) : n < N₇ := by
  have hclique : IsEmpty (G ≃g clique 7) :=
    ⟨fun e => hfree ⟨MinorModel.ofHom e.symm.toHom e.symm.injective⟩⟩
  have hconn := ext.Mader1968b G (colourable_seven_of_minorMinimal h) h hclique
  by_contra! hn
  obtain ⟨S, hS, hp⟩ := main G hconn hfree hn
  exact h.1 (colour_extend (ext.RSST1997 _ hp) hS)

end Paper2
