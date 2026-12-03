module

public import Paper2.HighTangle.SubcubicLift
import GraphMinor.HP25.Embedding
import GraphMinor.LRPlanarity.PolygonalizationArrangementPaths
import GraphMinor.LRPlanarity.PolygonalizationSegmentGraph
import GraphMinor.Surface.TriPath

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.Surface GraphMinor.HP25 GraphMinor.LRPlanarity

private theorem segment_arrangement_path_on_line {Z : Set ℂ} {E : Set (Set ℂ)}
    (h : IsGraph Z E) (straight : ∀ e ∈ E, ∃ a b : ℂ, e = segment ℝ a b)
    {L : Set ℂ} {u v : Z} (hL : IsLineWithEnds L u.val v.val) (hne : u ≠ v)
    (sub : L ⊆ gr Z E) :
    ∃ P : (segmentArrangementGraph Z E).Walk u v, P.IsPath ∧
      ∀ w ∈ P.support, w.val ∈ L := by
  classical
  obtain ⟨Y, hY, hYL, hUnion, _, _, _, _⟩ :=
    h.exists_subdiv ((L ∩ Z).ncard) rfl hL (fun e => hne (Subtype.ext e)) u.2 v.2 sub
  let W := L ∩ Z
  have hW : IsGraph W Y := by
    refine ⟨h.fin.subset inter_subset_right, h.fine.subset hY, ?_, ?_⟩
    · intro e he
      obtain ⟨a, b, hne', hel, hends⟩ := h.edge _ (hY he)
      have hends' : e ∩ W = ({a, b} : Set ℂ) := by
        ext x
        constructor
        · intro hx
          exact hends ▸ ⟨hx.1, hx.2.2⟩
        · intro hx
          have hx' : x ∈ e ∩ Z := hends.symm ▸ hx
          exact ⟨hx'.1, hYL e he hx'.1, hx'.2⟩
      exact ⟨a, b, hne', hel, hends'⟩
    · intro e he f hf hne' x hx
      exact ⟨hYL e he hx.1, h.disj e (hY he) f (hY hf) hne' hx⟩
  have hcover : gr W Y = L := by
    change W ∪ ⋃₀ Y = L
    rw [hUnion]
    exact union_eq_right.2 inter_subset_left
  let f : segmentArrangementGraph W Y →g segmentArrangementGraph Z E :=
    ⟨fun x => ⟨x.val, x.2.2⟩, fun {x y} e =>
      ⟨fun hxy => e.1 (Subtype.ext (congrArg (fun z : Z => z.val) hxy)), hY e.2⟩⟩
  obtain ⟨T⟩ := segment_arrangement_reachable hW (fun e he => straight e (hY he))
    hL ⟨hL.left_mem, u.2⟩ ⟨hL.right_mem, v.2⟩ hcover.ge
  let Q : (segmentArrangementGraph Z E).Walk u v := T.map f
  refine ⟨Q.toPath.val, Q.toPath.property, fun w hw => ?_⟩
  have hQ := Q.support_toPath_subset_support hw
  change w ∈ (T.map f).support at hQ
  rw [Walk.support_map] at hQ
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hQ
  exact b.2.1

/-- Overlay a finite family of polygonal receiver templates. Subdivide
the union at its intersections and overlap ends. Every original edge
becomes a path on that edge's own line, so the overlay preserves all
vertex positions, including any prescribed boundary slots. -/
theorem receiver_overlay_polygonal_templates {I : Type} [Finite I] (U : I → Type)
    [∀ i, Finite (U i)] [∀ i, LinearOrder (U i)] (H : ∀ i, SimpleGraph (U i))
    (drawing : ∀ i, PlaneEmbedding (H i) univ) (A : Set ℂ)
    (contained : ∀ i, (drawing i).U ⊆ A)
    (polygonal : ∀ i u v, (H i).Adj u v →
      ∃ pieces : Finset (ℂ × ℂ), (drawing i).line u v = ⋃ p ∈ pieces, segment ℝ p.1 p.2) :
    ∃ (W : Set ℂ) (K : SimpleGraph W) (d : PlaneEmbedding K univ),
      W.Finite ∧ d.U ⊆ A ∧
      ∀ i, ∃ S : TemplateSubdivision (H i) K, ∀ u, d.pt (S.vertex u) = (drawing i).pt u := by
  classical
  let (i : I) : Finite (TemplateEdge (H i)) :=
    inferInstanceAs (Finite {e : U i × U i // e.1 < e.2 ∧ (H i).Adj e.1 e.2})
  choose pieces hpieces using fun i (e : TemplateEdge (H i)) => polygonal i
    e.val.1 e.val.2 e.2.2
  let points (i : I) : Set (ℂ × ℂ) := (fun u => ((drawing i).pt u, (drawing i).pt u)) '' univ
  let all : Set (ℂ × ℂ) := ⋃ i, (⋃ e, (pieces i e : Set (ℂ × ℂ))) ∪ points i
  have hfinite : all.Finite := finite_iUnion fun i =>
    (finite_iUnion fun e => (pieces i e).finite_toSet).union (finite_univ.image _)
  obtain ⟨W, E, h, hU, hends, straight⟩ := exists_straight_segment_arrangement hfinite.toFinset
  have hpoint (i : I) (u : U i) : (drawing i).pt u ∈ W :=
    (hends _ (hfinite.mem_toFinset.2
      (mem_iUnion.2 ⟨i, Or.inr (mem_image_of_mem _ (mem_univ u))⟩))).1
  let K := segmentArrangementGraph W E
  let d := segmentArrangementEmbedding h
  have hgr : gr W E ⊆ A := by
    rw [hU]
    apply iUnion₂_subset
    intro p hp
    have hpa : p ∈ all := hfinite.mem_toFinset.1 hp
    obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hpa
    · obtain ⟨e, he⟩ := mem_iUnion.1 hi
      have he' : segment ℝ p.1 p.2 ⊆ (drawing i).line e.val.1 e.val.2 := by
        rw [hpieces i e]
        exact subset_iUnion₂_of_subset p he Subset.rfl
      exact he'.trans (((drawing i).line_subset_U trivial trivial e.2.2).trans (contained i))
    · obtain ⟨u, _, rfl⟩ := hi
      rw [segment_same, singleton_subset_iff]
      exact contained i ((drawing i).pt_mem_U trivial)
  have hd : d.U ⊆ A := by
    rintro z (⟨v, _, rfl⟩ | hz)
    · exact hgr (Or.inl v.2)
    · obtain ⟨u, _, h₁⟩ := mem_iUnion₂.1 hz
      obtain ⟨v, _, h₂⟩ := mem_iUnion₂.1 h₁
      obtain ⟨e, he⟩ := mem_iUnion.1 h₂
      exact hgr (Or.inr ⟨segment ℝ u.val v.val, e.2, he⟩)
  refine ⟨W, K, d, h.fin, hd, fun i => ?_⟩
  let D := drawing i
  let vertex : U i ↪ W := ⟨fun u => ⟨D.pt u, hpoint i u⟩, fun _ _ e =>
    D.injOn trivial trivial (congrArg Subtype.val e)⟩
  have walks (e : TemplateEdge (H i)) :
      ∃ P : K.Walk (vertex e.val.1) (vertex e.val.2), P.IsPath ∧
        ∀ w ∈ P.support, w.val ∈ D.line e.val.1 e.val.2 := by
    have hsub : D.line e.val.1 e.val.2 ⊆ gr W E := by
      rw [hU, hpieces i e]
      apply iUnion₂_subset
      intro p hp
      have hpa : p ∈ all := mem_iUnion.2 ⟨i, Or.inl (mem_iUnion.2 ⟨e, hp⟩)⟩
      exact subset_iUnion₂_of_subset p (hfinite.mem_toFinset.2 hpa) Subset.rfl
    exact segment_arrangement_path_on_line h straight (D.isLine _ trivial _ trivial e.2.2)
      (vertex.injective.ne e.2.1.ne) hsub
  choose path simple within using walks
  refine ⟨⟨vertex, path, simple, ?_, ?_⟩, fun _ => rfl⟩
  · rintro e w hw ⟨u, rfl⟩
    exact (D.avoid _ trivial _ trivial e.2.2 _ trivial (within e _ hw)).imp
      (congrArg vertex) (congrArg vertex)
  · intro e f hne w he hf
    have hpair : s(e.val.1, e.val.2) ≠ s(f.val.1, f.val.2) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact hne (Subtype.ext (Prod.ext h₁ h₂))
      · exact e.2.1.asymm (h₁.symm ▸ h₂.symm ▸ f.2.1)
    obtain ⟨u, _, hu⟩ := D.inter _ trivial _ trivial _ trivial _ trivial e.2.2 f.2.2 hpair
      ⟨within e _ he, within f _ hf⟩
    exact ⟨u, Subtype.ext hu⟩

end Paper2.HighTangle
