module

public import Paper2.Surfaces.GraphArguments

/-! The host connectivity condition needed in Norin–Thomas (4.6). -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {V : Type} [Finite V] {G : SimpleGraph V}

private theorem five_le_edgeCount_of_two_vertices {A : Set V} {x y : V}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y)
    (hdeg : ∀ z, z = x ∨ z = y → 3 ≤ Paper2.degree G z)
    (hNbr : ∀ z, z = x ∨ z = y → G.neighborSet z ⊆ A) :
    5 ≤ edgeCount (G.induce A) := by
  classical
  let H := G.induce A
  let a : A := ⟨x, hx⟩
  let b : A := ⟨y, hy⟩
  have three (z : A) (hz : z.val = x ∨ z.val = y) : 3 ≤ (H.incidenceSet z).ncard := by
    let f (w : G.neighborSet z.val) : H.neighborSet z :=
      ⟨⟨w.val, hNbr _ hz w.property⟩, w.property⟩
    have hf : Function.Injective f := fun _ _ he =>
      Subtype.ext (congrArg (fun v : H.neighborSet z => v.val.val) he)
    have h := (hdeg z.val hz).trans (Nat.card_le_card_of_injective f hf)
    exact (Nat.card_congr (H.incidenceSetEquivNeighborSet z)).ge.trans' h
  have ha := three a (Or.inl rfl)
  have hb := three b (Or.inr rfl)
  have hne' : a ≠ b := fun he => hne (congrArg Subtype.val he)
  have hI := Set.ncard_le_ncard (H.incidenceSet_inter_incidenceSet_subset hne')
  rw [Set.ncard_singleton] at hI
  have hU := Set.ncard_union_add_ncard_inter (H.incidenceSet a) (H.incidenceSet b)
  have hE := Set.ncard_le_ncard
    (union_subset (H.incidenceSet_subset a) (H.incidenceSet_subset b))
  change _ ≤ edgeCount H at hE
  change 5 ≤ edgeCount H
  omega

private theorem small_strict_shore_of_few_edges (hG : WeaklyFourConnected G)
    (X Y : Set V) (hcover : X ∪ Y = univ)
    (hno : ∀ a ∈ X \ Y, ∀ b ∈ Y \ X, ¬ G.Adj a b)
    (h : edgeCount (G.induce X) ≤ 4) : (X \ Y).ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff_subsingleton]
  intro x hx y hy
  by_contra hne
  have hnbr (z : V) (hz : z ∈ X \ Y) : G.neighborSet z ⊆ X := by
    intro w hw
    by_contra hn
    have hw' : w ∈ X ∪ Y := hcover.symm ▸ mem_univ w
    exact hno z hz w ⟨hw'.resolve_left hn, hn⟩ hw
  have hfive := five_le_edgeCount_of_two_vertices hx.1 hy.1 hne
    (fun z _ => minDegree_of_connected hG.1 z)
    (fun z hz => hnbr z (hz.elim (fun he => he.symm ▸ hx) (fun he => he.symm ▸ hy)))
  omega

/-- A weakly four-connected graph is almost four-connected in the sense
of Norin–Thomas (4.6). In any separation of order at most three one strict
shore has at most one vertex. -/
theorem WeaklyFourConnected.small_strict_shore (hG : WeaklyFourConnected G)
    (A B : Set V) (hcover : A ∪ B = univ) (hsep : (A ∩ B).ncard ≤ 3)
    (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b) :
    (A \ B).ncard ≤ 1 ∨ (B \ A).ncard ≤ 1 := by
  rcases hG.2.2 A B hcover hsep hno with h | h
  · exact Or.inl (small_strict_shore_of_few_edges hG A B hcover hno h)
  · exact Or.inr (small_strict_shore_of_few_edges hG B A ((union_comm B A).trans hcover)
      (fun b hb a ha he => hno a ha b hb he.symm) h)

/-- A shore with at least five edges can only be cut off by at most three
vertices when the opposite strict shore has at most one vertex. -/
theorem WeaklyFourConnected.small_opposite_shore (hG : WeaklyFourConnected G)
    (A B : Set V) (hcover : A ∪ B = univ) (hsep : (A ∩ B).ncard ≤ 3)
    (hno : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b)
    (hA : 5 ≤ edgeCount (G.induce A)) : (B \ A).ncard ≤ 1 := by
  have h := (hG.2.2 A B hcover hsep hno).resolve_left (by omega)
  exact small_strict_shore_of_few_edges hG B A ((union_comm B A).trans hcover)
    (fun b hb a ha he => hno a ha b hb he.symm) h

end Paper2.Surfaces
