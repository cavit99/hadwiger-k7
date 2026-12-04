module

public import Paper2.RuralStrip

/-! An embedded edge can enter an open sector only through its drawn boundary. -/

@[expose] public section

namespace Paper2.RuralStrip

open GraphMinor Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {R : Set V}

/-- The drawing of the vertices and edges supported on a set of boundary
vertices. Only the edges used to cover a frontier are needed. -/
def boundaryDrawing (φ : HP25.PlaneEmbedding G R) (B : Set V) : Set ℂ :=
  φ.pt '' (B ∩ R) ∪
    {z | ∃ u ∈ B ∩ R, ∃ v ∈ B ∩ R, G.Adj u v ∧ z ∈ φ.line u v}

private theorem edge_meets_frontier (φ : HP25.PlaneEmbedding G R)
    {U : Set ℂ} {x y : V} (hx : x ∈ R) (hy : y ∈ R) (e : G.Adj x y)
    (hOut : φ.pt x ∉ U) (hIn : φ.pt y ∈ U) :
    (φ.line x y ∩ frontier U).Nonempty := by
  obtain ⟨f, h₀, h₁⟩ := φ.isLine x hx y hy e
  let path : unitInterval → ℂ := fun t => (f t).val
  have hpath : Continuous path := continuous_subtype_val.comp f.continuous
  have hrange : range path = φ.line x y := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact (f t).property
    · intro hz
      exact ⟨f.symm ⟨z, hz⟩, congrArg Subtype.val (f.apply_symm_apply ⟨z, hz⟩)⟩
  have hConn : IsPreconnected (φ.line x y) := hrange ▸ isPreconnected_range hpath
  have hxl : φ.pt x ∈ φ.line x y := h₀ ▸ (f 0).property
  have hyl : φ.pt y ∈ φ.line x y := h₁ ▸ (f 1).property
  by_contra h
  have hsub : φ.line x y ⊆ interior U ∪ interior Uᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact fun z hz hzFront => h ⟨z, hz, hzFront⟩
  rcases hConn.subset_or_subset isOpen_interior isOpen_interior
    ((show Disjoint U Uᶜ from disjoint_compl_right).mono interior_subset interior_subset) hsub with hs | hs
  · exact hOut (interior_subset (hs hxl))
  · exact interior_subset (hs hyl) hIn

/-- If a drawn edge leaves the outside of an open region for its interior,
and the frontier is covered by drawn boundary vertices and edges, then
the exterior endpoint belongs to that boundary. -/
theorem edge_enters_through_boundary (φ : HP25.PlaneEmbedding G R)
    {U : Set ℂ} {B : Set V} (hOpen : IsOpen U)
    (hBoundary : frontier U ⊆ boundaryDrawing φ B)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) (e : G.Adj x y)
    (hOut : φ.pt x ∉ U) (hIn : φ.pt y ∈ U) : x ∈ B := by
  obtain ⟨z, hz, hzFront⟩ := edge_meets_frontier φ hx hy e hOut hIn
  have hNoY : z ≠ φ.pt y := by
    intro he
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hOpen)
      (he ▸ hzFront) hIn
  rcases hBoundary hzFront with h | ⟨a, ha, b, hb, e', hz'⟩
  · obtain ⟨a, ⟨haB, haR⟩, rfl⟩ := h
    rcases φ.avoid x hx y hy e a haR hz with rfl | rfl
    · exact haB
    · exact (hNoY rfl).elim
  · by_cases he : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha.1
      · exact hb.1
    · obtain ⟨v, ⟨hv, hv'⟩, rfl⟩ := φ.inter x hx y hy a ha.2 b hb.2 e e' he ⟨hz, hz'⟩
      have hvx : v = x := by
        rcases Set.mem_insert_iff.mp hv with h | h
        · exact h
        · exact (hNoY (congrArg φ.pt (Set.mem_singleton_iff.mp h))).elim
      subst v
      rcases Set.mem_insert_iff.mp hv' with rfl | h
      · exact ha.1
      · exact (Set.mem_singleton_iff.mp h).symm ▸ hb.1

/-- The graph-theoretic entry rule used to reroute anchors follows from
an open sector bounded by the two cycles and its side rungs. Entry at an
inner-cycle vertex is handled by the first-contact argument. -/
theorem sector_entry_of_frontier (φ : HP25.PlaneEmbedding G R)
    {U : Set ℂ} {F D walls bad : Set V} (hOpen : IsOpen U)
    (hBoundary : frontier U ⊆ boundaryDrawing φ (F ∪ D ∪ walls))
    (hOutside : ∀ z ∈ R, z ∉ bad → φ.pt z ∉ U)
    (hInside : ∀ z ∈ bad, z ∉ D → φ.pt z ∈ U)
    {x y : V} (hx : x ∈ R) (hy : y ∈ R) (e : G.Adj x y)
    (hxF : x ∉ F) (hxD : x ∉ D) (hyD : y ∉ D)
    (hxBad : x ∉ bad) (hyBad : y ∈ bad) : x ∈ walls := by
  have h := edge_enters_through_boundary φ hOpen hBoundary hx hy e
    (hOutside x hx hxBad) (hInside y hyBad hyD)
  rcases h with (h | h) | h
  · exact (hxF h).elim
  · exact (hxD h).elim
  · exact h

end Paper2.RuralStrip
