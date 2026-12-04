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
