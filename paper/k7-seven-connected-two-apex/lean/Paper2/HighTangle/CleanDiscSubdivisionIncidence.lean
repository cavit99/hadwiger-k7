module

public import Paper2.HighTangle.CleanDiscSubdivision
public import Paper2.HighTangle.CleanDiscWalks
import GraphMinor.GM11.Section6

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface SimpleGraph Set

variable {U V : Type} [LinearOrder U] {H : SimpleGraph U} {G : SimpleGraph V}

private theorem mem_replacement_edges (S : TemplateSubdivision H G) {x y : U} {g : Sym2 V}
    (h : H.Adj x y) : g ∈ (S.replacement h).edges ↔ g ∈ (S.path (templateEdgeIndex h)).edges := by
  unfold TemplateSubdivision.replacement
  split <;> rename_i ht
  · have he : templateEdgeIndex h = ⟨(x, y), ht, h⟩ := by
      apply Subtype.ext
      simp [templateEdgeIndex, ht]
    rw [he]
  · have he : templateEdgeIndex h = ⟨(y, x), lt_of_le_of_ne (le_of_not_gt ht) h.ne.symm, h.symm⟩ := by
      apply Subtype.ext
      simp [templateEdgeIndex, ht]
    rw [he, Walk.edges_reverse, List.mem_reverse]

private theorem liftWalk_edge_origin (S : TemplateSubdivision H G) {x y : U} (P : H.Walk x y)
    {g : Sym2 V} (hg : g ∈ (S.liftWalk P).edges) :
    ∃ e : TemplateEdge H, s(e.val.1, e.val.2) ∈ P.edges ∧ g ∈ (S.path e).edges := by
  induction P with
  | nil => exact (List.not_mem_nil hg).elim
  | cons h tail ih =>
    rw [TemplateSubdivision.liftWalk, Walk.edges_append, List.mem_append] at hg
    rcases hg with hg | hg
    · exact ⟨templateEdgeIndex h, by rw [templateEdgeIndex_pair]; exact List.mem_cons_self,
        (mem_replacement_edges S h).1 hg⟩
    · obtain ⟨e, he, hge⟩ := ih hg
      exact ⟨e, List.mem_cons_of_mem _ he, hge⟩

private theorem same_template_edge_of_shared_edge (S : TemplateSubdivision H G) (e f : TemplateEdge H)
    {g : Sym2 V} (h₁ : g ∈ (S.path e).edges) (h₂ : g ∈ (S.path f).edges) :
    s(e.val.1, e.val.2) = s(f.val.1, f.val.2) := by
  by_cases he : e = f
  · rw [he]
  · induction g using Sym2.inductionOn with
    | _ a b =>
      have hab : a ≠ b := (G.mem_edgeSet.1 ((S.path e).edges_subset_edgeSet h₁)).ne
      have ends (e : TemplateEdge H) (he : s(a, b) ∈ (S.path e).edges) :
          a ∈ (S.path e).support ∧ b ∈ (S.path e).support :=
        ⟨Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, he, Sym2.mem_mk_left _ _⟩),
          Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, he, Sym2.mem_mk_right _ _⟩)⟩
      obtain ⟨ha₁, hb₁⟩ := ends e h₁
      obtain ⟨ha₂, hb₂⟩ := ends f h₂
      have ha := S.disjoint e f he a ha₁ ha₂
      have hb := S.disjoint e f he b hb₁ hb₂
      have eqEnds (e : TemplateEdge H) (hae : a ∈ (S.path e).support) (hbe : b ∈ (S.path e).support) :
          Sym2.map S.vertex s(e.val.1, e.val.2) = s(a, b) :=
        (Sym2.mem_and_mem_iff hab).1 ⟨Sym2.mem_iff.2 (S.branches e a hae ha),
          Sym2.mem_iff.2 (S.branches e b hbe hb)⟩
      exact Sym2.map.injective S.vertex.injective ((eqEnds e ha₁ hb₁).trans (eqEnds f ha₂ hb₂).symm)

/-- Distinct template edges have replacement paths with no common edges. -/
theorem TemplateSubdivision.edgeDisjoint_liftWalks (S : TemplateSubdivision H G)
    {a b c d : U} (P : H.Walk a b) (Q : H.Walk c d) (hPQ : Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges}) :
    Disjoint {e | e ∈ (S.liftWalk P).edges} {e | e ∈ (S.liftWalk Q).edges} := by
  refine Set.disjoint_left.2 ?_
  intro g hgP hgQ
  obtain ⟨e, he, hge⟩ := liftWalk_edge_origin S P hgP
  obtain ⟨f, hf, hgf⟩ := liftWalk_edge_origin S Q hgQ
  have hf' : s(e.val.1, e.val.2) ∈ Q.edges := (same_template_edge_of_shared_edge S e f hge hgf).symm ▸ hf
  exact Set.disjoint_left.1 hPQ he hf'

/-- Two edge-disjoint template walks meet after subdivision exactly at their
common original vertices. -/
theorem TemplateSubdivision.inter_liftWalks (S : TemplateSubdivision H G)
    {a b c d : U} (P : H.Walk a b) (Q : H.Walk c d) (hPQ : Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges}) :
    walkVertices (S.liftWalk P) ∩ walkVertices (S.liftWalk Q) = S.vertex '' (walkVertices P ∩ walkVertices Q) := by
  ext x
  constructor
  · rintro ⟨hxP, hxQ⟩
    have hbranch : x ∈ range S.vertex := by
      by_contra hn
      have get {u v : U} (R : H.Walk u v) (hR : x ∈ walkVertices (S.liftWalk R)) :
          ∃ e : TemplateEdge H, s(e.val.1, e.val.2) ∈ R.edges ∧ x ∈ (S.path e).support := by
        rcases Walk.mem_support_iff_exists_mem_edges.1 hR with he | ⟨g, hg, hxg⟩
        · exact (hn ⟨v, he.symm⟩).elim
        · obtain ⟨e, he, hg'⟩ := liftWalk_edge_origin S R hg
          exact ⟨e, he, Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨g, hg', hxg⟩)⟩
      obtain ⟨e, he, hx₁⟩ := get P hxP
      obtain ⟨f, hf, hx₂⟩ := get Q hxQ
      have hne : e ≠ f := fun h => by
        have he' : s(f.val.1, f.val.2) ∈ P.edges := h ▸ he
        exact Set.disjoint_left.1 hPQ he' hf
      exact hn (S.disjoint e f hne x hx₁ hx₂)
    obtain ⟨v, rfl⟩ := hbranch
    exact ⟨v, ⟨(S.branch_mem_liftWalk P).1 hxP, (S.branch_mem_liftWalk Q).1 hxQ⟩, rfl⟩
  · rintro ⟨v, ⟨hvP, hvQ⟩, rfl⟩
    exact ⟨(S.branch_mem_liftWalk P).2 hvP, (S.branch_mem_liftWalk Q).2 hvQ⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- Drawn walk traces with no shared edge intersect precisely at the points of
their shared vertices. -/
theorem SurfaceGraphDrawing.walk_trace_inter (D : SurfaceGraphDrawing X G)
    {a b c d : V} (P : G.Walk a b) (Q : G.Walk c d)
    (hPQ : Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges}) :
    (GM11.walkDrawing D.drawing (D.walk P)).U ∩ (GM11.walkDrawing D.drawing (D.walk Q)).U =
      D.vertexPoint '' (walkVertices P ∩ walkVertices Q) := by
  have hE : Disjoint (GM11.walkDrawing D.drawing (D.walk P)).E (GM11.walkDrawing D.drawing (D.walk Q)).E := by
    rw [GM11.walkDrawing_E, GM11.walkDrawing_E, D.walk_edges, D.walk_edges]
    refine Set.disjoint_left.2 ?_
    intro f hf₁ hf₂
    obtain ⟨e₁, he₁, heq₁⟩ := List.mem_map.1 hf₁
    obtain ⟨e₂, he₂, heq₂⟩ := List.mem_map.1 hf₂
    have heq := heq₁.trans heq₂.symm
    simp only [SurfaceGraphDrawing.edgePoint, dite_eq_left (P.edges_subset_edgeSet he₁),
      dite_eq_left (Q.edges_subset_edgeSet he₂)] at heq
    have he : e₁ = e₂ := congrArg Subtype.val (D.edge.injective (Subtype.ext heq))
    exact Set.disjoint_left.1 hPQ he₁ (he.symm ▸ he₂)
  rw [GM11.U_inter_of_disjoint (GM11.walkDrawing_isSubdrawing _ _) (GM11.walkDrawing_isSubdrawing _ _) hE,
    GM11.walkDrawing_V, GM11.walkDrawing_V, D.walk_support, D.walk_support]
  ext x
  constructor
  · rintro ⟨hxP, hxQ⟩
    obtain ⟨u, hu, hux⟩ := List.mem_map.1 hxP
    obtain ⟨v, hv, hvx⟩ := List.mem_map.1 hxQ
    have huv := D.vertexPoint_injective (hux.trans hvx.symm)
    exact ⟨u, ⟨hu, huv.symm ▸ hv⟩, hux⟩
  · rintro ⟨v, ⟨hvP, hvQ⟩, rfl⟩
    exact ⟨List.mem_map.2 ⟨v, hvP, rfl⟩, List.mem_map.2 ⟨v, hvQ, rfl⟩⟩

/-- The drawings of two edge-disjoint walks through the planted subdivision
meet exactly at their common template vertices. -/
theorem TemplateSubdivision.drawn_liftWalks_inter (S : TemplateSubdivision H G) (D : SurfaceGraphDrawing X G)
    {a b c d : U} (P : H.Walk a b) (Q : H.Walk c d)
    (hPQ : Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges}) :
    (GM11.walkDrawing D.drawing (D.walk (S.liftWalk P))).U ∩
      (GM11.walkDrawing D.drawing (D.walk (S.liftWalk Q))).U =
        (D.vertexPoint ∘ S.vertex) '' (walkVertices P ∩ walkVertices Q) := by
  rw [D.walk_trace_inter _ _ (S.edgeDisjoint_liftWalks P Q hPQ), S.inter_liftWalks P Q hPQ, image_image]
  rfl

end Paper2.HighTangle
