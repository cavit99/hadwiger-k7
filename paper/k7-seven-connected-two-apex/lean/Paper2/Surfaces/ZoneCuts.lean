module

public import Paper2.Surfaces.CoreSeparation
public import Paper2.Surfaces.ProjectiveCuts
public import GraphMinor.Menger.Basic

/-! Menger cuts within a zone, with the boundary of the zone protecting
the proof against edges to vertices outside it. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Hypergraph SimpleGraph Set

variable {V : Type} [Finite V] {F : SimpleGraph V}

private theorem skeleton_asHypergraph : (asHypergraph F).skeleton = F := by
  ext x y
  change (x ≠ y ∧ ∃ e, (asHypergraph F).Inc e x ∧ (asHypergraph F).Inc e y) ↔ F.Adj x y
  constructor
  · rintro ⟨hne, e, he, he'⟩
    obtain ⟨heG, hx⟩ := asHypergraph_incidence_iff.mp he
    obtain ⟨_, hy⟩ := asHypergraph_incidence_iff.mp he'
    have heq := (Sym2.mem_and_mem_iff hne).mp ⟨hx, hy⟩
    exact (show s(x, y) ∈ F.edgeSet from heq ▸ heG)
  · intro h
    exact ⟨h.ne, s(x, y), asHypergraph_incidence_iff.mpr ⟨h, Sym2.mem_mk_left x y⟩,
      asHypergraph_incidence_iff.mpr ⟨h, Sym2.mem_mk_right x y⟩⟩

private theorem no_edge_across {A B : Hypergraph V (Sym2 V)}
    (hsep : (asHypergraph F).IsSeparation A B)
    {v w : V} (hv : v ∈ A.vertexSet \ B.vertexSet)
    (hw : w ∈ B.vertexSet \ A.vertexSet) : ¬ F.Adj v w := by
  intro he
  have hiv : (asHypergraph F).Inc s(v, w) v :=
    asHypergraph_incidence_iff.mpr ⟨he, Sym2.mem_mk_left v w⟩
  have hiw : (asHypergraph F).Inc s(v, w) w :=
    asHypergraph_incidence_iff.mpr ⟨he, Sym2.mem_mk_right v w⟩
  have hBoth := hsep.union_eq.symm ▸ hiv
  change A.Inc s(v, w) v ∨ B.Inc s(v, w) v at hBoth
  have hA := hBoth.resolve_right (fun h => hv.2 (B.vertex_mem_of_inc h))
  have hh := hsep.left_le.ends_eq _ (A.edge_mem_of_inc hA)
  have hiwA : w ∈ A.ends s(v, w) := hh ▸ hiw
  exact hw.2 (A.vertex_mem_of_inc hiwA)

/-- If six vertex-disjoint paths to a zone boundary are impossible,
Menger's theorem cuts off the group behind at most five vertices.
The resulting boundary controls edges in the ambient graph. -/
theorem exists_commonNeighbourCut {Z Y rim : Set V} (hY : Y ⊆ Z)
    (hguard : ∀ x ∈ Z \ rim, ∀ y ∉ Z, ¬ F.Adj x y)
    (hPaths : ¬ HasDisjointPaths (F.induce Z) (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' rim) 6) :
    ∃ C : CommonNeighbourCut F Y, C.region ⊆ Z := by
  classical
  let K := F.induce Z
  let Y' : Set Z := Subtype.val ⁻¹' Y
  let B' : Set Z := Subtype.val ⁻¹' rim
  have hNo : ¬ (∀ A B, (asHypergraph K).IsSeparation A B →
      Y' ⊆ A.vertexSet → B' ⊆ B.vertexSet → 6 ≤ separationOrder A B) := by
    intro hall
    apply hPaths
    have hyes := (GraphMinor.menger (asHypergraph K) Y' B' (subset_univ _) (subset_univ _) 6).mp hall
    rwa [skeleton_asHypergraph] at hyes
  push Not at hNo
  obtain ⟨A, B, hsep, hA, hB, hsmall⟩ := hNo
  let R : Set V := (fun x : Z => x.val) '' (A.vertexSet \ B.vertexSet)
  let U : Set V := (fun x : Z => x.val) '' (A.vertexSet ∩ B.vertexSet)
  have hRZ : R ⊆ Z := by
    intro x hx
    obtain ⟨v, _, hv⟩ := hx
    change v.val = x at hv
    rw [← hv]
    exact v.property
  refine ⟨⟨R, U, ?_, ?_, ?_⟩, hRZ⟩
  · intro x hx
    let x' : Z := ⟨x, hY hx⟩
    have hxA : x' ∈ A.vertexSet := hA hx
    by_cases hxB : x' ∈ B.vertexSet
    · exact Or.inr ⟨x', ⟨hxA, hxB⟩, rfl⟩
    · exact Or.inl ⟨x', ⟨hxA, hxB⟩, rfl⟩
  · have he := Set.ncard_image_of_injective (A.vertexSet ∩ B.vertexSet) Subtype.val_injective
    have ht : U.ncard = separationOrder A B := he
    omega
  · rintro _ y ⟨x, hx, rfl⟩ hy hxy
    by_cases hyZ : y ∈ Z
    · let y' : Z := ⟨y, hyZ⟩
      have hu := congrArg Hypergraph.vertexSet hsep.union_eq
      change A.vertexSet ∪ B.vertexSet = univ at hu
      have hyAB : y' ∈ A.vertexSet ∪ B.vertexSet := hu.symm ▸ mem_univ y'
      have hyB : y' ∈ B.vertexSet := by
        by_contra hn
        exact hy ⟨y', ⟨hyAB.resolve_right hn, hn⟩, rfl⟩
      have hyA : y' ∈ A.vertexSet := by
        by_contra hn
        exact no_edge_across hsep hx ⟨hyB, hn⟩ hxy
      exact ⟨y', ⟨hyA, hyB⟩, rfl⟩
    · exact (hguard x.val ⟨x.property, fun he => hx.2 (hB he)⟩ y hyZ hxy).elim

end Paper2.Surfaces
