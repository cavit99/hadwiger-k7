module

public import Paper2.PathSideArc
public import Paper2.RuralRegion

/-! Drawing concatenated walks and intersecting them along their common endpoints. -/

@[expose] public section

namespace Paper2.DrawnPath

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V} {X : Set V} {u v w a b : V}
variable (E : HP25.PlaneEmbedding G X)

theorem lines_eq_edges (p : G.Walk u v) :
    lines E p p.length = {z | ∃ x y, s(x, y) ∈ p.edgeSet ∧ z ∈ E.line x y} := by
  ext z
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact ⟨_, _, (p.mk_mem_edges_iff_exists).mpr ⟨i.val, i.isLt, rfl⟩, hi⟩
  · rintro ⟨x, y, h, hz⟩
    obtain ⟨i, hi, he⟩ := (p.mk_mem_edges_iff_exists).mp h
    apply mem_iUnion.mpr
    refine ⟨⟨i, hi⟩, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂]
    · rwa [h₁, h₂, E.line_comm]

theorem lines_append (p : G.Walk u v) (q : G.Walk v w) :
    lines E (p.append q) (p.append q).length = lines E p p.length ∪ lines E q q.length := by
  simp only [lines_eq_edges, Walk.edgeSet_append]
  ext z
  constructor
  · rintro ⟨x, y, h | h, hz⟩
    · exact Or.inl ⟨x, y, h, hz⟩
    · exact Or.inr ⟨x, y, h, hz⟩
  · rintro (⟨x, y, h, hz⟩ | ⟨x, y, h, hz⟩)
    · exact ⟨x, y, Or.inl h, hz⟩
    · exact ⟨x, y, Or.inr h, hz⟩

theorem lines_reverse (p : G.Walk u v) : lines E p.reverse p.reverse.length = lines E p p.length := by
  rw [lines_eq_edges, lines_eq_edges, Walk.edgeSet_reverse]

theorem lines_subset_drawing (p : G.Walk u v) (hp : walkVertices p ⊆ X) :
    lines E p p.length ⊆ E.U := by
  intro z hz
  obtain ⟨x, y, he, hz⟩ := lines_eq_edges E p ▸ hz
  apply Or.inr
  exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hp (p.fst_mem_support_of_mem_edges he), mem_iUnion.mpr
    ⟨y, mem_iUnion.mpr ⟨hp (p.snd_mem_support_of_mem_edges he), mem_iUnion.mpr ⟨p.adj_of_mem_edges he, hz⟩⟩⟩⟩⟩

theorem lines_subset_boundaryDrawing (p : G.Walk u v) {B : Set V}
    (hX : walkVertices p ⊆ X) (hB : walkVertices p ⊆ B) :
    lines E p p.length ⊆ RuralStrip.boundaryDrawing E B := by
  intro z hz
  obtain ⟨x, y, he, hz⟩ := lines_eq_edges E p ▸ hz
  have hx := p.fst_mem_support_of_mem_edges he
  have hy := p.snd_mem_support_of_mem_edges he
  exact Or.inr ⟨x, ⟨hB hx, hX hx⟩, y, ⟨hB hy, hX hy⟩, p.adj_of_mem_edges he, hz⟩

theorem lines_inter_of_edge_disjoint (p : G.Walk u v) (q : G.Walk a b)
    (hp : walkVertices p ⊆ X) (hq : walkVertices q ⊆ X) (he : Disjoint p.edgeSet q.edgeSet) :
    lines E p p.length ∩ lines E q q.length ⊆ E.pt '' (walkVertices p ∩ walkVertices q) := by
  rintro z ⟨hzp, hzq⟩
  obtain ⟨p₀, p₁, e₀, hpz⟩ := lines_eq_edges E p ▸ hzp
  obtain ⟨q₀, q₁, e₁, hqz⟩ := lines_eq_edges E q ▸ hzq
  have inP₀ := p.fst_mem_support_of_mem_edges e₀
  have inP₁ := p.snd_mem_support_of_mem_edges e₀
  have inQ₀ := q.fst_mem_support_of_mem_edges e₁
  have inQ₁ := q.snd_mem_support_of_mem_edges e₁
  have hne : s(p₀, p₁) ≠ s(q₀, q₁) := fun h => Set.disjoint_left.mp he e₀ (h.symm ▸ e₁)
  obtain ⟨x, ⟨hx, hy⟩, rfl⟩ := E.inter _ (hp inP₀) _ (hp inP₁) _ (hq inQ₀) _ (hq inQ₁)
    (p.adj_of_mem_edges e₀) (q.adj_of_mem_edges e₁) hne ⟨hpz, hqz⟩
  have left : x ∈ walkVertices p := by
    rcases mem_insert_iff.mp hx with rfl | he
    · exact inP₀
    · exact (mem_singleton_iff.mp he).symm ▸ inP₁
  have right : x ∈ walkVertices q := by
    rcases mem_insert_iff.mp hy with rfl | he
    · exact inQ₀
    · exact (mem_singleton_iff.mp he).symm ▸ inQ₁
  exact ⟨x, ⟨left, right⟩, rfl⟩

theorem lines_inter_single_vertex (p : G.Walk u v) (q : G.Walk a b)
    (hp : walkVertices p ⊆ X) (hq : walkVertices q ⊆ X)
    {x : V} (h : walkVertices p ∩ walkVertices q ⊆ {x}) :
    lines E p p.length ∩ lines E q q.length ⊆ {E.pt x} := by
  have he : Disjoint p.edgeSet q.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e h₁ h₂
    induction e using Sym2.ind with
    | h y z =>
      have hy := mem_singleton_iff.mp (h ⟨p.fst_mem_support_of_mem_edges h₁, q.fst_mem_support_of_mem_edges h₂⟩)
      have hz := mem_singleton_iff.mp (h ⟨p.snd_mem_support_of_mem_edges h₁, q.snd_mem_support_of_mem_edges h₂⟩)
      exact (p.adj_of_mem_edges h₁).ne (hy.trans hz.symm)
  intro z hz
  obtain ⟨y, hy, rfl⟩ := lines_inter_of_edge_disjoint E p q hp hq he hz
  exact congrArg E.pt (mem_singleton_iff.mp (h hy))

end Paper2.DrawnPath
