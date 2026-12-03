module

public import Paper2.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Contraction of one edge in a finite simple tree. -/

@[expose] public section

namespace Paper2.TreeContraction

open SimpleGraph Set

variable {V W : Type}

/-- The simple graph on the image of an edge-identification map. -/
def quotientGraph (G : SimpleGraph V) (f : V → W) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ u v, f u = x ∧ f v = y ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, huv⟩ => ⟨hne.symm, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ ho => ho.1 rfl⟩

theorem quotientGraph_adj {G : SimpleGraph V} {f : V → W} {u v : V}
    (h : G.Adj u v) (hne : f u ≠ f v) : (quotientGraph G f).Adj (f u) (f v) :=
  ⟨hne, u, v, rfl, rfl, h⟩

/-- Project a walk, omitting steps whose endpoints have the same image. -/
noncomputable def projectWalk (G : SimpleGraph V) (f : V → W) {u v : V}
    (p : G.Walk u v) : (quotientGraph G f).Walk (f u) (f v) := by
  classical
  induction p with
  | nil => exact .nil
  | @cons i j k hadj p q =>
    exact if h : f i = f j then q.copy h.symm rfl else .cons (quotientGraph_adj hadj h) q

/-- Each vertex of the projected walk is the image of a vertex of the
original walk. -/
theorem projectWalk_support (G : SimpleGraph V) (f : V → W) {u v : V}
    (p : G.Walk u v) {x : W} (hx : x ∈ (projectWalk G f p).support) :
    ∃ y ∈ p.support, f y = x := by
  classical
  induction p with
  | @nil t =>
    have ht : x = f t := by simpa [projectWalk] using hx
    exact ⟨t, by simp, ht.symm⟩
  | @cons i j k hadj p ih =>
    by_cases h : f i = f j
    · simp [projectWalk, h] at hx
      obtain ⟨y, hy, rfl⟩ := ih hx
      exact ⟨y, by simp [hy], rfl⟩
    · simp [projectWalk, h] at hx
      rcases hx with rfl | hx
      · exact ⟨i, by simp, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := ih hx
        exact ⟨y, by simp [hy], rfl⟩

theorem reachable_image (G : SimpleGraph V) (f : V → W) {u v : V}
    (h : G.Reachable u v) : (quotientGraph G f).Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  exact (projectWalk G f p).reachable

/-- No distinct vertices other than the two specified ends are identified. -/
def EdgeFibre (f : V → W) (a b : V) : Prop :=
  ∀ ⦃u v : V⦄, f u = f v → u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)

variable {G : SimpleGraph V} {f : V → W} {a b : V}

private theorem image_edge_ne (hfiber : EdgeFibre f a b) {u v : V}
    (he : s(u, v) ∈ G.edgeSet \ ({s(a, b)} : Set (Sym2 V))) : f u ≠ f v := by
  intro h
  rcases hfiber h with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (G.mem_edgeSet.mp he.1).ne e
  · exact he.2 rfl
  · exact he.2 (Sym2.eq_swap)

private theorem eq_of_common_neighbour (hT : G.IsTree) (hab : G.Adj a b)
    (hfiber : EdgeFibre f a b) {u v w : V} (huw : G.Adj u w) (hvw : G.Adj v w)
    (h : f u = f v) : u = v := by
  classical
  rcases hfiber h with e | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact e
  · exact (hT.isAcyclic.cliqueFree_three {a, b, w}
      (is3Clique_triple_iff.mpr ⟨hab, hu ▸ huw, hv ▸ hvw⟩)).elim
  · exact (hT.isAcyclic.cliqueFree_three {a, b, w}
      (is3Clique_triple_iff.mpr ⟨hab, hv ▸ hvw, hu ▸ huw⟩)).elim

private theorem common_image (hmerge : f a = f b) (hfiber : EdgeFibre f a b)
    {u v : V} (hne : u ≠ v) (h : f u = f v) : f u = f a := by
  rcases hfiber h with e | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact (hne e).elim
  · rfl
  · exact hmerge.symm

private theorem eq_of_ordered_images (hT : G.IsTree) (hab : G.Adj a b)
    (hmerge : f a = f b) (hfiber : EdgeFibre f a b) {u v x y : V}
    (huv : G.Adj u v) (hxy : G.Adj x y) (hne : f u ≠ f v)
    (hx : f u = f x) (hy : f v = f y) : s(u, v) = s(x, y) := by
  by_cases he : u = x
  · subst x
    have eq := eq_of_common_neighbour hT hab hfiber huv.symm hxy.symm hy
    subst y
    rfl
  · have hv : v = y := by
      by_contra hv
      exact hne ((common_image hmerge hfiber he hx).trans (common_image hmerge hfiber hv hy).symm)
    subst y
    exact (he (eq_of_common_neighbour hT hab hfiber huv hxy hx)).elim

/-- Every surviving edge has a unique preimage. Injectivity uses the absence
of a common neighbour of the two identified ends in a tree. -/
theorem map_edges_bijOn (hT : G.IsTree) (hab : G.Adj a b)
    (hmerge : f a = f b) (hfiber : EdgeFibre f a b) :
    Set.BijOn (Sym2.map f) (G.edgeSet \ ({s(a, b)} : Set (Sym2 V)))
      (quotientGraph G f).edgeSet := by
  refine ⟨?_, ?_, ?_⟩
  · refine Sym2.ind ?_
    intro u v he
    exact (quotientGraph G f).mem_edgeSet.mpr
      (quotientGraph_adj (G.mem_edgeSet.mp he.1) (image_edge_ne hfiber he))
  · intro e he e' he' heq
    induction e using Sym2.ind with
    | h u v =>
      induction e' using Sym2.ind with
      | h x y =>
        have hu := G.mem_edgeSet.mp he.1
        have hx := G.mem_edgeSet.mp he'.1
        have hne := image_edge_ne hfiber he
        rcases Sym2.eq_iff.mp heq with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
        · exact eq_of_ordered_images hT hab hmerge hfiber hu hx hne hux hvy
        · exact (eq_of_ordered_images hT hab hmerge hfiber hu hx.symm hne huy hvx).trans
            Sym2.eq_swap
  · refine Sym2.ind ?_
    intro x y hxy
    obtain ⟨hne, u, v, rfl, rfl, huv⟩ := (quotientGraph G f).mem_edgeSet.mp hxy
    refine ⟨s(u, v), ⟨G.mem_edgeSet.mpr huv, ?_⟩, rfl⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne hmerge
    · exact hne hmerge.symm

/-- Choosing the first end to represent the collapsed pair gives a bijection
from the old vertices other than the second end onto the new vertices. -/
theorem vertices_bijOn (hab : a ≠ b) (hf : Function.Surjective f)
    (hmerge : f a = f b) (hfiber : EdgeFibre f a b) :
    Set.BijOn f ({b}ᶜ : Set V) Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro u hu v hv he
    rcases hfiber he with eq | ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact eq
    · exact (hv rfl).elim
    · exact (hu rfl).elim
  · intro v _
    obtain ⟨u, rfl⟩ := hf v
    by_cases he : u = b
    · subst u
      exact ⟨a, hab, hmerge⟩
    · exact ⟨u, he, rfl⟩

theorem isTree_quotientGraph [Finite V] [Finite W] (hT : G.IsTree) (hab : G.Adj a b)
    (hf : Function.Surjective f) (hmerge : f a = f b) (hfiber : EdgeFibre f a b) :
    (quotientGraph G f).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  let : Nonempty W := hT.connected.nonempty.map f
  refine ⟨⟨?_⟩, ?_⟩
  · intro x y
    obtain ⟨u, rfl⟩ := hf x
    obtain ⟨v, rfl⟩ := hf y
    exact reachable_image G f (hT.connected u v)
  · have hV : Nat.card W + 1 = Nat.card V := by
      rw [← Set.ncard_univ W, ← (vertices_bijOn hab.ne hf hmerge hfiber).ncard_eq,
        ← Set.ncard_singleton b, Set.ncard_compl_add_ncard]
    have he := (map_edges_bijOn hT hab hmerge hfiber).ncard_eq
    rw [Set.ncard_sdiff_singleton_of_mem (G.mem_edgeSet.mpr hab)] at he
    change Nat.card G.edgeSet - 1 = Nat.card (quotientGraph G f).edgeSet at he
    let : Nonempty G.edgeSet := ⟨⟨s(a, b), G.mem_edgeSet.mpr hab⟩⟩
    have hpos : 0 < Nat.card G.edgeSet := Nat.card_pos
    have hTcard := (isTree_iff_connected_and_card.mp hT).2
    omega

end Paper2.TreeContraction
