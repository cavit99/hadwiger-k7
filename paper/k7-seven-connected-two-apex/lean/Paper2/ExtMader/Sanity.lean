module

public import Paper2.Join
public import Paper2.ExtMader.Icosahedron
public import Paper2.ExtMader.RingArcs
import Paper2.ExtMader.PlanarMinor

@[expose] public section

namespace Paper2

open SimpleGraph Set

private theorem clique_connected {k n : ℕ} (h : k < n) : IsKConnected k (clique n) := by
  refine ⟨by simpa using h, ?_⟩
  rintro A B ⟨a, ha⟩ ⟨b, hb⟩ hAB hne
  exact (hne a ha b hb (fun he => Set.disjoint_left.1 hAB ha (he.symm ▸ hb))).elim

private theorem clique_minor {m n : ℕ} (h : m ≤ n) : IsMinor (clique m) (clique n) :=
  ⟨MinorModel.ofHom ⟨Fin.castLE h, fun hadj => Fin.castLE_injective h |>.ne hadj⟩
    (Fin.castLE_injective h)⟩

theorem sanity_K8 : IsSevenConnected (clique 8) ∧ HasK7Minor (clique 8) :=
  ⟨clique_connected (by decide), clique_minor (by decide)⟩

theorem sanity_K7 : ¬ IsSevenConnected (clique 7) ∧ HasK7Minor (clique 7) :=
  ⟨fun h => (Nat.lt_irrefl 7) (by simpa using h.1), clique_minor le_rfl⟩

theorem joinTwo_isTwoApex {V : Type} [Finite V] {H : SimpleGraph V} (h : IsPlanar H) :
    IsTwoApex (joinTwo H) := by
  let A : Set (Fin 2 ⊕ V) := range Sum.inl
  refine ⟨A, by simp [A, ncard_range_of_injective Sum.inl_injective], ?_⟩
  have onlyBase (v : ↥Aᶜ) : ∃ a : V, v.1 = Sum.inr a := by
    rcases v with ⟨v | v, hv⟩
    · exact (hv ⟨v, rfl⟩).elim
    · exact ⟨v, rfl⟩
  let base' (v : ↥Aᶜ) : V := (onlyBase v).choose
  have lift (v : ↥Aᶜ) : v.1 = Sum.inr (base' v) := (onlyBase v).choose_spec
  exact h.ofEmbedding ⟨⟨base', fun v w he => Subtype.ext (by rw [lift v, lift w, he])⟩,
    by
      intro v w
      change H.Adj (base' v) (base' w) ↔ (joinTwo H).Adj v.1 w.1
      rw [lift v, lift w, joinTwo_adj_inr_inr]⟩

theorem sanity_join_icosahedron :
    IsSevenConnected (joinTwo icosahedron) ∧ ¬ HasK7Minor (joinTwo icosahedron) ∧
      IsTwoApex (joinTwo icosahedron) ∧ edgeCount (joinTwo icosahedron) = 5 * 14 - 15 := by
  refine ⟨joinTwo_connected icosahedron_fiveConnected,
    planar_joinTwo_excludes_clique_seven icosahedron_planar,
    joinTwo_isTwoApex icosahedron_planar, ?_⟩
  norm_num [edgeCount_joinTwo, icosahedron_edgeCount]

/-- The join of an edge with a capped cylinder having `k + 2` pentagonal rings.
These witnesses have order `5k + 14` for every natural number `k`. -/
theorem sanity_infinite_family (k : ℕ) :
    let V := Fin 2 ⊕ (ExtMader.cappedRings k).Vertex
    let G := joinTwo (ExtMader.cappedRings k).graph
    IsSevenConnected G ∧ ¬ HasK7Minor G ∧ IsTwoApex G ∧
      order V = 5 * k + 14 ∧ edgeCount G = 5 * order V - 15 := by
  dsimp only
  let L := ExtMader.cappedRings_layout k
  have h := (ExtMader.RingDrawing.ringGraph_planar (k + 1)).ofEmbedding L.iso.toEmbedding
  refine ⟨ExtMader.cappedRings_join_sevenConnected k, planar_joinTwo_excludes_clique_seven h,
    joinTwo_isTwoApex h, ExtMader.cappedRings_join_order k, ?_⟩
  rw [edgeCount_joinTwo, edgeCount_iso L.iso, ExtMader.RingEdge.edgeCount_ringGraph,
    ExtMader.cappedRings_order, ExtMader.cappedRings_join_order]
  omega

end Paper2
