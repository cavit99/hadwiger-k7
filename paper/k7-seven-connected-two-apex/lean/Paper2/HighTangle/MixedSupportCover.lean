module

public import Paper2.HighTangle.TorsoSingletonCover
public import Paper2.HighTangle.MixedSupportDeletion
public import Paper2.HighTangle.MixedSupportFaces

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

variable {V W J : Type} {G : SimpleGraph V} {B : SimpleGraph W}

/-- Four disjoint supports with pairwise disjoint face incidences give a
rooted clique minor once their contraction is three-connected and pulls
facial incidences back through the original supports. The lift retains
every vertex of each support in its own branch set. -/
theorem rooted_four_minor_of_mixed_support_quotient [Finite J]
    (fmw : FMW2013_9) (d : PlaneEmbedding B univ) (p : W → J) (x : Fin 4 ↪ J)
    (hconn : ∀ j, (B.induce (p ⁻¹' {j})).Connected)
    (b : PlaneEmbedding (quotientGraph B p) univ) (hc : IsKConnected 3 (quotientGraph B p))
    (hexact : ∀ f ∈ b.faces, ∃ r ∈ d.faces, ∀ i,
      b.pt (x i) ∈ frontier f → ∃ v, p v = x i ∧ d.pt v ∈ frontier r)
    (hapart : ∀ r ∈ d.faces, ∀ i j : Fin 4, i ≠ j →
      ¬ ((∃ v, p v = x i ∧ d.pt v ∈ frontier r) ∧ (∃ v, p v = x j ∧ d.pt v ∈ frontier r))) :
    ∃ M : MinorModel (clique 4) B, ∀ i, p ⁻¹' {x i} ⊆ M.bag i := by
  rcases fmw b x hc with ⟨M, hM⟩ | ⟨f, hf, hfront⟩
  · let lift : MinorModel (quotientGraph B p) B := ⟨fun j => p ⁻¹' {j}, hconn,
      fun _ _ hn => Set.disjoint_left.2 (fun _ h h' => hn (h.symm.trans h')), by
        rintro a b' ⟨_, s, t, hs, ht, hst⟩
        exact ⟨s, hs, t, ht, hst⟩⟩
    exact ⟨M.comp lift, fun i v hv => ⟨x i, hM i, hv⟩⟩
  · obtain ⟨r, hr, h⟩ := hexact f hf
    exact (hapart r hr 0 1 (by decide) ⟨h 0 (hfront 0), h 1 (hfront 1)⟩).elim

/-- Mixed supports retain every apex contact when their rooted clique
model is lifted through the anchored torso. -/
theorem k7_minor_of_contracted_mixed_triple_supports [Finite J]
    (fmw : FMW2013_9) (d : PlaneEmbedding B univ) (p : W → J) (x : Fin 4 ↪ J)
    (hconn : ∀ j, (B.induce (p ⁻¹' {j})).Connected)
    (b : PlaneEmbedding (quotientGraph B p) univ) (hc : IsKConnected 3 (quotientGraph B p))
    (hexact : ∀ f ∈ b.faces, ∃ r ∈ d.faces, ∀ i,
      b.pt (x i) ∈ frontier f → ∃ v, p v = x i ∧ d.pt v ∈ frontier r)
    (hapart : ∀ r ∈ d.faces, ∀ i j : Fin 4, i ≠ j →
      ¬ ((∃ v, p v = x i ∧ d.pt v ∈ frontier r) ∧ (∃ v, p v = x j ∧ d.pt v ∈ frontier r)))
    (M : MinorModel B G) (anchor : W → V) (ha : ∀ v, anchor v ∈ M.bag v)
    (root : Fin 3 ↪ V) (R : Fin 2 → Set V)
    (hR : ∀ i, (G.induce (R i)).Connected)
    (hRd : Pairwise fun i j => Disjoint (R i) (R j))
    (hrootR : ∀ i j, root i ∉ R j) (hRM : ∀ i v, Disjoint (R i) (M.bag v))
    (hrootM : ∀ i v, root i ∉ M.bag v)
    (hRcontact : ∀ i j, ∃ v ∈ R j, G.Adj (root i) v)
    (hcontact : ∀ i j, ∃ v, p v = x j ∧ G.Adj (root i) (anchor v)) : HasK7Minor G := by
  obtain ⟨N, hN⟩ := rooted_four_minor_of_mixed_support_quotient fmw d p x hconn b hc hexact hapart
  have hmodel (i : Fin 3) (j : Fin 4) : ∃ v ∈ (N.comp M).bag j, G.Adj (root i) v := by
    obtain ⟨v, hv, he⟩ := hcontact i j
    exact ⟨anchor v, ⟨v, hN j hv, ha v⟩, he⟩
  exact clique_minor_of_common_contacts (s := 2) (t := 4) root R (N.comp M)
    hR hRd hrootR
    (fun i j => Set.disjoint_left.2 fun z hz ⟨v, _, hv⟩ => Set.disjoint_left.1 (hRM i v) hz hv)
    (fun i j ⟨v, _, hv⟩ => hrootM i v hv) hRcontact hmodel

end Paper2.HighTangle
