module

public import Paper2.Surfaces.Drawings

/-! Construct a labelled drawing from parametrised arcs with disjoint
interiors. The incidence and edge labels survive the construction. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Topology

/-- The parameter points strictly between the ends of a closed arc. -/
def arcInterior : Set unitInterval := {t | (0 : ℝ) < t.val ∧ t.val < 1}

private theorem parametrised_interior {X : Type} (γ : unitInterval → X) :
    γ '' arcInterior = (γ ∘ projIcc 0 1 zero_le_one) '' Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.val, ht, congrArg γ (projIcc_val zero_le_one t)⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht.1.le, ht.2.le⟩, ht, ?_⟩
    exact congrArg γ (projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩).symm

theorem closure_arcInterior_image {X : Type} [TopologicalSpace X] [T2Space X]
    {γ : unitInterval → X} (hγ : Continuous γ) :
    closure (γ '' arcInterior) = range γ := by
  apply subset_antisymm
    (closure_minimal (image_subset_range _ _) (isCompact_range hγ).isClosed)
  rw [parametrised_interior γ]
  rintro x ⟨t, rfl⟩
  have ht : t.val ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact t.property
  have hg : Continuous (γ ∘ projIcc 0 1 zero_le_one) := hγ.comp continuous_projIcc
  have hp := mem_closure_image (hg.continuousAt : ContinuousAt _ t.val) ht
  simpa only [Function.comp_apply, projIcc_val] using hp

private theorem arcInterior_image_pathConnected {X : Type} [TopologicalSpace X]
    {γ : unitInterval → X} (hγ : Continuous γ) : IsPathConnected (γ '' arcInterior) := by
  rw [parametrised_interior γ]
  exact ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩).image
    (hγ.comp continuous_projIcc)

/-- Parametrisations of the edges, given before taking components of the
drawn set. An arc's ends are its only vertices. -/
structure ArcLayout (s : SurfaceKind) {V E : Type} (inc : V → E → Prop) where
  point : V ↪ s.Space
  first : E → V
  last : E → V
  incident : ∀ v e, inc v e ↔ v = first e ∨ v = last e
  arc : E → unitInterval → s.Space
  continuous : ∀ e, Continuous (arc e)
  injective : ∀ e, Function.Injective (arc e)
  at_first : ∀ e, arc e 0 = point (first e)
  at_last : ∀ e, arc e 1 = point (last e)
  avoids_vertices : ∀ e, Disjoint (arc e '' arcInterior) (range point)
  disjoint : Pairwise fun e f => Disjoint (arc e '' arcInterior) (arc f '' arcInterior)

namespace ArcLayout

variable {s : SurfaceKind} {V E : Type} {inc : V → E → Prop} (A : ArcLayout s inc)

def openEdge (e : E) : Set s.Space := A.arc e '' arcInterior

def support : Set s.Space := range A.point ∪ ⋃ e, range (A.arc e)

private theorem endpoint_or_interior (t : unitInterval) : t = 0 ∨ t = 1 ∨ t ∈ arcInterior := by
  by_cases h0 : t = 0
  · exact Or.inl h0
  by_cases h1 : t = 1
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr ⟨lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))⟩)

theorem support_diff_vertices : A.support \ range A.point = ⋃ e, A.openEdge e := by
  ext x
  constructor
  · intro hx
    obtain ⟨e, t, rfl⟩ := mem_iUnion.mp (hx.1.resolve_left hx.2)
    rcases endpoint_or_interior t with rfl | rfl | ht
    · exact (hx.2 ⟨A.first e, (A.at_first e).symm⟩).elim
    · exact (hx.2 ⟨A.last e, (A.at_last e).symm⟩).elim
    · exact mem_iUnion.mpr ⟨e, t, ht, rfl⟩
  · intro hx
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact ⟨Or.inr (mem_iUnion.mpr ⟨e, t, rfl⟩),
      fun h => Set.disjoint_left.mp (A.avoids_vertices e) ⟨t, ht, rfl⟩ h⟩

private theorem range_diff_vertices (e : E) :
    range (A.arc e) \ range A.point = A.openEdge e := by
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, hn⟩
    rcases endpoint_or_interior t with rfl | rfl | ht
    · exact (hn ⟨A.first e, (A.at_first e).symm⟩).elim
    · exact (hn ⟨A.last e, (A.at_last e).symm⟩).elim
    · exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, fun h => Set.disjoint_left.mp (A.avoids_vertices e) ⟨t, ht, rfl⟩ h⟩

private theorem range_inter_vertices (e : E) :
    range (A.arc e) ∩ range A.point = {A.point (A.first e), A.point (A.last e)} := by
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, hx⟩
    rcases endpoint_or_interior t with rfl | rfl | ht
    · exact Or.inl (A.at_first e)
    · exact Or.inr (A.at_last e)
    · exact (Set.disjoint_left.mp (A.avoids_vertices e) ⟨t, ht, rfl⟩ hx).elim
  · rintro (rfl | rfl)
    · exact ⟨⟨0, A.at_first e⟩, ⟨_, rfl⟩⟩
    · exact ⟨⟨1, A.at_last e⟩, ⟨_, rfl⟩⟩

private theorem openEdge_connected (e : E) : IsPathConnected (A.openEdge e) :=
  arcInterior_image_pathConnected (A.continuous e)

variable [Finite E] [T2Space s.Space]

private theorem connected_subset_one_edge {C : Set s.Space} (hC : IsPreconnected C)
    (hsub : C ⊆ A.support \ range A.point) {e : E} {x : s.Space}
    (hx : x ∈ C) (he : x ∈ A.openEdge e) : C ⊆ A.openEdge e := by
  let rest := ⋃ f : {f : E // f ≠ e}, range (A.arc f.val)
  have hcl : IsClosed rest :=
    isClosed_iUnion_of_finite fun f => (isCompact_range (A.continuous f.val)).isClosed
  have hc : C ⊆ range (A.arc e) ∪ rest := by
    intro y hy
    have hs := hsub hy
    rw [A.support_diff_vertices] at hs
    obtain ⟨f, hf⟩ := mem_iUnion.mp hs
    by_cases h : f = e
    · exact Or.inl (h ▸ image_subset_range _ _ hf)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨f, h⟩, image_subset_range _ _ hf⟩)
  have hd : ¬ (C ∩ rest).Nonempty := by
    intro hn
    obtain ⟨y, hyC, hye, hyrest⟩ := isPreconnected_closed_iff.mp hC _ _
      (isCompact_range (A.continuous e)).isClosed hcl hc ⟨x, hx, image_subset_range _ _ he⟩ hn
    obtain ⟨f, hf⟩ := mem_iUnion.mp hyrest
    have hnv := (hsub hyC).2
    have hf' : y ∈ range (A.arc f.val) \ range A.point := ⟨hf, hnv⟩
    have he' : y ∈ range (A.arc e) \ range A.point := ⟨hye, hnv⟩
    rw [A.range_diff_vertices] at hf' he'
    exact Set.disjoint_left.mp (A.disjoint f.property) hf' he'
  intro y hy
  rw [← A.range_diff_vertices]
  exact ⟨(hc hy).resolve_right (fun h => hd ⟨y, hy, h⟩), (hsub hy).2⟩

theorem arcComponents_support : arcComponentsIn (A.support \ range A.point) = range A.openEdge := by
  ext C
  constructor
  · rintro ⟨⟨x, hx⟩, hsub, hconn, hmax⟩
    have hxe := hsub hx
    rw [A.support_diff_vertices] at hxe
    obtain ⟨e, he⟩ := mem_iUnion.mp hxe
    have hCe := A.connected_subset_one_edge hconn.isConnected.isPreconnected hsub hx he
    exact ⟨e, hmax _ (A.support_diff_vertices.symm ▸ subset_iUnion _ e) (A.openEdge_connected e) hCe⟩
  · rintro ⟨e, rfl⟩
    refine ⟨(A.openEdge_connected e).nonempty, A.support_diff_vertices.symm ▸ subset_iUnion _ e,
      A.openEdge_connected e, fun C hsub hconn hle => ?_⟩
    obtain ⟨x, hx⟩ := (A.openEdge_connected e).nonempty
    exact (A.connected_subset_one_edge hconn.isConnected.isPreconnected hsub (hle hx) hx).antisymm hle

variable [Finite V]

/-- Give the parametrised arcs the drawing structure used by GraphMinors XI. -/
def drawing : Surface.Drawing s.Space where
  U := A.support
  V := range A.point
  V_subset_U := subset_union_left
  isClosed_U := (finite_range _).isClosed.union
    (isClosed_iUnion_of_finite fun e => (isCompact_range (A.continuous e)).isClosed)
  finite_V := finite_range _
  finite_edges := by rw [A.arcComponents_support]; exact finite_range _
  edge_cond := by
    intro C hC
    rw [A.arcComponents_support] at hC
    obtain ⟨e, rfl⟩ := hC
    have hcl : closure (A.openEdge e) = range (A.arc e) := closure_arcInterior_image (A.continuous e)
    rw [hcl]
    refine Or.inl ⟨_, _, ?_, A.range_inter_vertices e, ?_⟩
    · intro he
      exact zero_ne_one
        (A.injective e ((A.at_first e).trans (he.trans (A.at_last e).symm)))
    · exact ⟨((A.continuous e).isClosedEmbedding (A.injective e)).isEmbedding.toHomeomorph,
        A.at_first e, A.at_last e⟩

/-- Regard the finite arc layout as a labelled drawing. -/
noncomputable def toLabelledDrawing : LabelledDrawing s inc where
  drawing := A.drawing
  vertex := Equiv.ofInjective A.point A.point.injective
  edge := Equiv.ofBijective
    (fun e => ⟨A.openEdge e, by
      change A.openEdge e ∈ arcComponentsIn (A.support \ range A.point)
      rw [A.arcComponents_support]
      exact ⟨e, rfl⟩⟩)
    ⟨by
      intro e f he
      by_contra h
      obtain ⟨x, hx⟩ := (A.openEdge_connected e).nonempty
      have he' : A.openEdge e = A.openEdge f := congrArg Subtype.val he
      have hf : x ∈ A.openEdge f := he' ▸ hx
      exact Set.disjoint_left.mp (A.disjoint h) hx hf,
     by
      intro C
      have hC := C.property
      change C.val ∈ arcComponentsIn (A.support \ range A.point) at hC
      rw [A.arcComponents_support] at hC
      obtain ⟨e, he⟩ := hC
      exact ⟨e, Subtype.ext he⟩⟩
  incident := by
    intro v e
    change A.point v ∈ closure (A.openEdge e) ↔ inc v e
    rw [show closure (A.openEdge e) = range (A.arc e) from closure_arcInterior_image (A.continuous e),
      A.incident]
    constructor
    · intro h
      have he : A.point v ∈ range (A.arc e) ∩ range A.point := ⟨h, ⟨v, rfl⟩⟩
      rw [A.range_inter_vertices] at he
      rcases he with he | he
      · exact Or.inl (A.point.injective he)
      · exact Or.inr (A.point.injective he)
    · rintro (rfl | rfl)
      · exact ⟨0, A.at_first e⟩
      · exact ⟨1, A.at_last e⟩

end ArcLayout

end Paper2.Surfaces
