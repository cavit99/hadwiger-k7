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

theorem endpoint_or_interior (t : unitInterval) : t = 0 ∨ t = 1 ∨ t ∈ arcInterior := by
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

namespace LabelledDrawing

variable {s : SurfaceKind} {V E : Type} {inc : V → E → Prop} (D : LabelledDrawing s inc)

/-- Recover a parametrisation of a loopless drawn edge, including its
original open edge and the incidence labels of its endpoints. -/
theorem exists_edge_parametrisation (e : E)
    (hloopless : ∃ u v, u ≠ v ∧ inc u e ∧ inc v e) :
    ∃ (u v : V) (γ : unitInterval → s.Space),
      Continuous γ ∧ Function.Injective γ ∧ γ 0 = (D.vertex u).val ∧
      γ 1 = (D.vertex v).val ∧ γ '' arcInterior = (D.edge e).val ∧
      ∀ w, inc w e ↔ w = u ∨ w = v := by
  let C := (D.edge e).val
  have hC : C ∈ D.drawing.E := (D.edge e).property
  rcases D.drawing.edge_cond C hC with ⟨a, b, _, hcap, f, h0, h1⟩ | ⟨a, ha, _⟩
  · have hav : a ∈ D.drawing.V := (show a ∈ closure C ∩ D.drawing.V by rw [hcap]; simp).2
    have hbv : b ∈ D.drawing.V := (show b ∈ closure C ∩ D.drawing.V by rw [hcap]; simp).2
    let u := D.vertex.symm ⟨a, hav⟩
    let v := D.vertex.symm ⟨b, hbv⟩
    have hu : (D.vertex u).val = a := congrArg Subtype.val (D.vertex.apply_symm_apply ⟨a, hav⟩)
    have hv : (D.vertex v).val = b := congrArg Subtype.val (D.vertex.apply_symm_apply ⟨b, hbv⟩)
    let γ := fun t => (f t).val
    have hc : Continuous γ := continuous_subtype_val.comp f.continuous
    have hi : Function.Injective γ := fun _ _ h => f.injective (Subtype.ext h)
    have image_eq : γ '' arcInterior = C := by
      rw [← D.drawing.closure_diff_V hC]
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(f t).property, ?_⟩
        intro hx
        have hend : γ t ∈ ({a,b} : Set s.Space) := hcap ▸ ⟨(f t).property, hx⟩
        rcases hend with he | he
        · have hz : t = 0 := hi (he.trans h0.symm)
          have hlt := ht.1
          rw [hz, show (0 : unitInterval).val = (0 : ℝ) from rfl] at hlt
          exact (lt_irrefl (0 : ℝ)) hlt
        · have ho : t = 1 := hi (he.trans h1.symm)
          have hlt := ht.2
          rw [ho, show (1 : unitInterval).val = (1 : ℝ) from rfl] at hlt
          exact (lt_irrefl (1 : ℝ)) hlt
      · intro hx
        let t := f.symm ⟨x, hx.1⟩
        have hEq : γ t = x := congrArg Subtype.val (f.apply_symm_apply ⟨x, hx.1⟩)
        refine ⟨t, ?_, hEq⟩
        rcases ArcLayout.endpoint_or_interior t with ht | ht | ht
        · have he : x = a := hEq.symm.trans (by rw [ht]; exact h0)
          exact (hx.2 (he.symm ▸ hav)).elim
        · have he : x = b := hEq.symm.trans (by rw [ht]; exact h1)
          exact (hx.2 (he.symm ▸ hbv)).elim
        · exact ht
    refine ⟨u, v, γ, hc, hi, h0.trans hu.symm, h1.trans hv.symm, image_eq, fun w => ?_⟩
    rw [← D.incident]
    constructor
    · intro hw
      have hw' : (D.vertex w).val ∈ ({a,b} : Set s.Space) :=
        hcap ▸ ⟨hw, (D.vertex w).property⟩
      exact hw'.imp (fun h => D.vertex.injective (Subtype.ext (h.trans hu.symm)))
        (fun h => D.vertex.injective (Subtype.ext (h.trans hv.symm)))
    · rintro (rfl | rfl)
      · exact (show (D.vertex u).val ∈ closure C ∩ D.drawing.V by rw [hcap, hu]; simp).1
      · exact (show (D.vertex v).val ∈ closure C ∩ D.drawing.V by rw [hcap, hv]; simp).1
  · obtain ⟨u, v, hne, hu, hv⟩ := hloopless
    have same (w : V) (hw : inc w e) : (D.vertex w).val = a := by
      have hmem : (D.vertex w).val ∈ closure C ∩ D.drawing.V :=
        ⟨(D.incident w e).2 hw, (D.vertex w).property⟩
      rw [ha] at hmem
      exact hmem
    exact (hne (D.vertex.injective (Subtype.ext ((same u hu).trans (same v hv).symm)))).elim

/-- Reparametrise all edges of a loopless drawing without moving any
vertex or open edge. -/
theorem exists_arcLayout (hloopless : ∀ e, ∃ u v, u ≠ v ∧ inc u e ∧ inc v e) :
    ∃ A : ArcLayout s inc, (∀ u, A.point u = (D.vertex u).val) ∧
      ∀ e, A.openEdge e = (D.edge e).val := by
  classical
  choose first last arc hc hi h0 h1 hImage hEnds using
    fun e => D.exists_edge_parametrisation e (hloopless e)
  let A : ArcLayout s inc := {
    point := D.vertex.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    first := first
    last := last
    incident := fun u e => hEnds e u
    arc := arc
    continuous := hc
    injective := hi
    at_first := h0
    at_last := h1
    avoids_vertices := by
      intro e
      rw [hImage e]
      exact Set.disjoint_left.2 (by
        rintro _ hx ⟨u, rfl⟩
        exact ((D.edge e).property.2.1 hx).2 (D.vertex u).property)
    disjoint := by
      intro e f hef
      rw [hImage e, hImage f]
      exact Set.disjoint_left.2 (fun _ he hf =>
        hef (D.edge.injective (Subtype.ext
          (D.drawing.edge_eq_of_mem (D.edge e).property (D.edge f).property he hf)))) }
  exact ⟨A, fun _ => rfl, hImage⟩

end LabelledDrawing

end Paper2.Surfaces
