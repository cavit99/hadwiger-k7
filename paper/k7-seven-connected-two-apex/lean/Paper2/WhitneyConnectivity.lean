module

public import Paper2.Basic
public import GraphMinor.GM14.WhitneyGraph

/-! The graph hypotheses for Whitney's face theorem, transported from the
vertex and edge incidence of a simple graph. -/

@[expose] public section

namespace Paper2.WhitneyConnectivity

open Set Graph GraphMinor.GM09 GraphMinor.GM14 GraphMinor.Surface

variable {α β V : Type} {J : SimpleGraph V} {H : Graph α β}

/-- The separation formulation of four-connectivity supplies each
three-connectivity hypothesis on the incidence graph. -/
theorem simple_three_connected [Finite V] (hJ : IsKConnected 4 J)
    (point : V ↪ α) (cover : range point = V(H))
    (adj : ∀ x y, J.Adj x y ↔ ∃ e, H.IsLink e (point x) (point y))
    (unique : ∀ e f u v, H.IsLink e u v → H.IsLink f u v → e = f) :
    IsSimpleThreeConnectedGraph H := by
  have vertex (x : V) : point x ∈ V(H) := cover ▸ mem_range_self x
  have card : V(H).ncard = order V := by
    rw [← cover, ← image_univ, ncard_image_of_injective _ point.injective, ncard_univ]
  refine ⟨⟨?_, fun e _ f _ u v => unique e f u v⟩, by rw [card]; have := hJ.1; omega, ?_⟩
  · intro e _ u h
    obtain ⟨x, rfl⟩ := mem_range.mp (cover.symm ▸ h.left_mem)
    exact J.irrefl ((adj x x).mpr ⟨e, h⟩)
  · intro H₁ H₂ sep small
    by_contra! both
    have vs : V(H₁) ∪ V(H₂) = V(H) := sep.2.2.1
    have es : E(H₁) ∪ E(H₂) = E(H) := sep.2.2.2.1
    let A : Set V := point ⁻¹' (V(H₁) \ V(H₂))
    let B : Set V := point ⁻¹' (V(H₂) \ V(H₁))
    have left : A.Nonempty := by
      have h : ¬ V(H) ⊆ V(H₂) := fun sub => both.2 (le_antisymm sep.2.1.vertexSet_mono sub)
      obtain ⟨u, hu, ho⟩ := not_subset.mp h
      obtain ⟨x, rfl⟩ := mem_range.mp (cover.symm ▸ hu)
      have hmem : point x ∈ V(H₁) ∪ V(H₂) := vs.symm ▸ hu
      exact ⟨x, hmem.resolve_right ho, ho⟩
    have right : B.Nonempty := by
      have h : ¬ V(H) ⊆ V(H₁) := fun sub => both.1 (le_antisymm sep.1.vertexSet_mono sub)
      obtain ⟨u, hu, ho⟩ := not_subset.mp h
      obtain ⟨x, rfl⟩ := mem_range.mp (cover.symm ▸ hu)
      have hmem : point x ∈ V(H₁) ∪ V(H₂) := vs.symm ▸ hu
      exact ⟨x, hmem.resolve_left ho, ho⟩
    have separate : ∀ x ∈ A, ∀ y ∈ B, ¬ J.Adj x y := by
      rintro x hx y hy hxy
      obtain ⟨e, he⟩ := (adj x y).mp hxy
      have edge : e ∈ E(H₁) ∪ E(H₂) := es.symm ▸ he.edge_mem
      rcases edge with edge | edge
      · have h : H₁.IsLink e (point x) (point y) := sep.1.isLink_iff'.mpr ⟨he, edge⟩
        exact hy.2 h.right_mem
      · have h : H₂.IsLink e (point x) (point y) := sep.2.1.isLink_iff'.mpr ⟨he, edge⟩
        exact hx.2 h.left_mem
    have cut : (A ∪ B)ᶜ = point ⁻¹' (V(H₁) ∩ V(H₂)) := by
      ext x
      have hx : point x ∈ V(H₁) ∪ V(H₂) := vs.symm ▸ vertex x
      change ¬ ((point x ∈ V(H₁) ∧ point x ∉ V(H₂)) ∨
          (point x ∈ V(H₂) ∧ point x ∉ V(H₁))) ↔ point x ∈ V(H₁) ∧ point x ∈ V(H₂)
      exact ⟨fun h => hx.elim (fun h₁ => ⟨h₁, by_contradiction fun h₂ => h (Or.inl ⟨h₁, h₂⟩)⟩)
        (fun h₂ => ⟨by_contradiction fun h₁ => h (Or.inr ⟨h₂, h₁⟩), h₂⟩),
        fun ⟨h₁, h₂⟩ => fun h => h.elim (fun hx => hx.2 h₂) fun hx => hx.2 h₁⟩
    have sub : V(H₁) ∩ V(H₂) ⊆ range point := by
      rw [cover]
      exact inter_subset_left.trans sep.1.vertexSet_mono
    have cardinal := hJ.2 A B left right (disjoint_left.mpr (fun _ hx hy => hx.2 hy.1)) separate
    rw [cut, ncard_preimage_of_injective_subset_range point.injective sub] at cardinal
    omega

/-- The trivial subdivision path for an edge consists of that edge and
its two endpoints. -/
def edgePath (H : Graph α β) (e : β) : Graph α β :=
  (H.induce {u | H.Inc e u}).restrict {e}

private theorem edgePath_le (H : Graph α β) (e : β) : edgePath H e ≤ H :=
  restrict_le.trans (induce_le (fun _ h => h.vertex_mem))

private theorem edgePath_vertices {e : β} {u v : α} (h : H.IsLink e u v) :
    V(edgePath H e) = {u, v} := by
  ext x
  change H.Inc e x ↔ x = u ∨ x = v
  constructor
  · rintro ⟨y, hy⟩
    exact H.eq_or_eq_of_isLink_of_isLink hy h
  · rintro (rfl | rfl)
    · exact ⟨v, h⟩
    · exact ⟨u, h.symm⟩

private theorem edgePath_edges {e : β} (he : e ∈ E(H)) : E(edgePath H e) = {e} := by
  unfold edgePath
  rw [edgeSet_restrict, inter_eq_right, singleton_subset_iff]
  obtain ⟨u, v, h⟩ := H.exists_isLink_of_mem_edgeSet he
  exact ⟨u, v, h, ⟨v, h⟩, ⟨u, h.symm⟩⟩

/-- A simple three-connected graph is a subdivision of itself, witnessed
by its individual edges. -/
theorem subdivision_self (hs : IsSimpleThreeConnectedGraph H) : Whitney.SubData H H (edgePath H) := by
  refine ⟨hs, subset_rfl, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨u, v, h⟩ := H.exists_isLink_of_mem_edgeSet he
    have huv : u ≠ v := by
      rintro rfl
      exact hs.1.1 e he u h
    have hl : (edgePath H e).IsLink e u v :=
      (edgePath_le H e).isLink_iff'.mpr ⟨h, edgePath_edges he ▸ mem_singleton e⟩
    let walk : GraphWalk (edgePath H e) u v := .cons hl (.nil hl.right_mem)
    refine ⟨u, v, h, ⟨edgePath_le H e, walk, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [walk, GraphWalk.IsSimple, GraphWalk.support, huv]
    · rw [edgePath_vertices h]
      ext x
      simp [walk, GraphWalk.support]
    · rw [edgePath_edges he]
      ext x
      simp [walk, GraphWalk.edges]
    · rw [edgePath_edges he]
      exact singleton_nonempty e
    · rw [inter_eq_left.mpr (edgePath_le H e).vertexSet_mono, edgePath_vertices h]
  · intro e he f hf ne
    refine ⟨?_, inter_subset_left.trans (edgePath_le H e).vertexSet_mono⟩
    rw [edgePath_edges he, edgePath_edges hf]
    exact disjoint_singleton.mpr ne
  · refine Subset.antisymm subset_union_left (union_subset subset_rfl ?_)
    intro u hu
    obtain ⟨e, _, he⟩ := mem_iUnion₂.mp hu
    exact (edgePath_le H e).vertexSet_mono he
  · ext e
    simp only [mem_iUnion]
    constructor
    · intro he
      exact ⟨e, he, edgePath_edges he ▸ mem_singleton e⟩
    · rintro ⟨f, hf, he⟩
      exact (edgePath_le H f).edgeSet_mono he

/-- The hypotheses for Whitney's face theorem, in terms of a faithful
vertex and edge correspondence with a four-connected simple graph. -/
theorem subdivision_of_incidence [Finite V] (hJ : IsKConnected 4 J)
    (point : V ↪ α) (cover : range point = V(H))
    (adj : ∀ x y, J.Adj x y ↔ ∃ e, H.IsLink e (point x) (point y))
    (unique : ∀ e f u v, H.IsLink e u v → H.IsLink f u v → e = f) :
    Whitney.SubData H H (edgePath H) :=
  subdivision_self (simple_three_connected hJ point cover adj unique)

end Paper2.WhitneyConnectivity
