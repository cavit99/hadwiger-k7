module

public import Paper2.RuralFaceOrientation

/-! A path contained in a cycle can be made its first subwalk. -/

public section

namespace Paper2.RuralStrip

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V} {a b x : V}

private theorem orient_cycle_at_path_start (c : G.Walk x x) (hc : c.IsCycle)
    (p : G.Walk a b) (hn : ¬ p.Nil) (he : p.edgeSet ⊆ c.edgeSet) :
    ∃ d : G.Walk a a, d.IsCycle ∧ d.edgeSet = c.edgeSet ∧ p.snd = d.snd := by
  classical
  have e : s(a, p.snd) ∈ c.edgeSet := he (Walk.adj_toSubgraph_iff_mem_edges.mp (p.toSubgraph_adj_snd hn))
  have ha : a ∈ c.support := c.fst_mem_support_of_mem_edges e
  let d := c.rotate a ha
  have hd : d.IsCycle := hc.rotate ha
  have hEdge : d.edgeSet = c.edgeSet := by
    ext t
    change t ∈ (c.rotate a ha).edges ↔ t ∈ c.edges
    exact (c.rotate_edges a ha).perm.mem_iff
  have eD : s(a, p.snd) ∈ d.edgeSet := hEdge.symm ▸ e
  have first : p.snd ∈ d.toSubgraph.neighborSet a :=
    Walk.adj_toSubgraph_iff_mem_edges.mpr eD
  rw [hd.neighborSet_toSubgraph_endpoint] at first
  rcases mem_insert_iff.mp first with h | h
  · exact ⟨d, hd, hEdge, h⟩
  · have eq : p.snd = d.reverse.snd := (mem_singleton_iff.mp h).trans (d.snd_reverse).symm
    exact ⟨d.reverse, hd.reverse, (Walk.edgeSet_reverse _).trans hEdge, eq⟩

/-- Cycle and path agree until the end of the path when they
start in the same direction and every path edge belongs to the cycle. -/
private theorem cycle_follows_path (d : G.Walk a a) (hd : d.IsCycle)
    (p : G.Walk a b) (hp : p.IsPath) (he : p.edgeSet ⊆ d.edgeSet) (first : p.snd = d.snd)
    (length_le : p.length ≤ d.length) (k : ℕ) (hk : k ≤ p.length) : p.getVert k = d.getVert k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp
    | succ j =>
      by_cases h₀ : j = 0
      · subst j
        exact first
      have prev : p.getVert (j - 1) = d.getVert (j - 1) := ih _ (by omega) (by omega)
      have mid : p.getVert j = d.getVert j := ih _ (by omega) (by omega)
      have jp : j < p.length := by omega
      have jd : j < d.length := jp.trans_le length_le
      have edge : s(p.getVert j, p.getVert (j + 1)) ∈ d.edgeSet :=
        he ((p.mk_mem_edges_iff_exists).mpr ⟨j, jp, rfl⟩)
      have near : p.getVert (j + 1) ∈ d.toSubgraph.neighborSet (d.getVert j) :=
        mid ▸ Walk.adj_toSubgraph_iff_mem_edges.mpr edge
      rw [hd.neighborSet_toSubgraph_internal h₀ jd] at near
      rcases mem_insert_iff.mp near with hPrev | hNext
      · have eq : j + 1 = j - 1 := hp.getVert_injOn hk (show j - 1 ≤ p.length by omega)
          (hPrev.trans prev.symm)
        omega
      · exact mem_singleton_iff.mp hNext

/-- If the edges of a nontrivial simple path belong to a cycle, re-root
and direct the cycle so the literal path is its first subwalk. -/
theorem cycle_append_of_path_edges {c : G.Walk x x} (hc : c.IsCycle) {p : G.Walk a b}
    (hp : p.IsPath) (hn : ¬ p.Nil) (he : p.edgeSet ⊆ c.edgeSet) :
    ∃ back : G.Walk b a, (p.append back).IsCycle ∧ (p.append back).edgeSet = c.edgeSet := by
  obtain ⟨d, hd, hEdge, first⟩ := orient_cycle_at_path_start c hc p hn he
  have he' : p.edgeSet ⊆ d.edgeSet := hEdge.symm ▸ he
  have length_le : p.length ≤ d.length := by
    rw [← p.length_edges, ← d.length_edges]
    exact hp.isTrail.edges_nodup.length_le_of_subset he'
  have align := cycle_follows_path d hd p hp he' first length_le
  have hEnd : d.getVert p.length = b := (align p.length le_rfl).symm.trans p.getVert_length
  let back : G.Walk b a := (d.drop p.length).copy hEnd rfl
  have head : p = (d.take p.length).copy rfl hEnd := by
    apply Walk.ext_getVert_le_length
    · rw [Walk.length_copy, Walk.take_length, Nat.min_eq_left length_le]
    · intro k hk
      rw [Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hk]
      exact align k hk
  have whole : p.append back = d := by
    calc
      p.append back = ((d.take p.length).copy rfl hEnd).append back :=
        congrArg (fun q : G.Walk a b => q.append back) head
      _ = d := by
        change ((d.take p.length).copy rfl hEnd).append ((d.drop p.length).copy hEnd rfl) = d
        rw [Walk.append_copy_copy, Walk.append_take_drop_eq]
        rfl
  exact ⟨back, whole.symm ▸ hd, whole.symm ▸ hEdge⟩


/-- The edge set determines the vertices of a nontrivial walk. -/
theorem walkVertices_eq_of_edgeSet {u v w z : V} {p : G.Walk u v} {q : G.Walk w z}
    (hp : ¬ p.Nil) (hq : ¬ q.Nil) (he : p.edgeSet = q.edgeSet) :
    walkVertices p = walkVertices q := by
  have forward : p.toSubgraph ≤ q.toSubgraph :=
    (Walk.toSubgraph_le_iff hp).mpr (fun e h => q.mem_edges_toSubgraph.mpr (show e ∈ q.edgeSet from he ▸ h))
  have backward : q.toSubgraph ≤ p.toSubgraph :=
    (Walk.toSubgraph_le_iff hq).mpr (fun e h => p.mem_edges_toSubgraph.mpr (show e ∈ p.edgeSet from he.symm ▸ h))
  exact (p.verts_toSubgraph).symm.trans ((congrArg Subgraph.verts (le_antisymm forward backward)).trans q.verts_toSubgraph)

/-- Re-rooting as a literal path followed by its complementary arc
preserves the drawn cycle, edge for edge. -/
theorem drawn_cycle_append_of_path_edges {X : Set V} (E : HP25.PlaneEmbedding G X)
    {c : G.Walk x x} (hc : c.IsCycle) {p : G.Walk a b}
    (hp : p.IsPath) (hn : ¬ p.Nil) (he : p.edgeSet ⊆ c.edgeSet) :
    ∃ back : G.Walk b a, (p.append back).IsCycle ∧ walkVertices (p.append back) = walkVertices c ∧
      DrawnPath.lines E (p.append back) (p.append back).length = DrawnPath.lines E c c.length := by
  obtain ⟨back, cycle, edges⟩ := cycle_append_of_path_edges hc hp hn he
  refine ⟨back, cycle, walkVertices_eq_of_edgeSet cycle.not_nil hc.not_nil edges, ?_⟩
  rw [DrawnPath.lines_eq_edges, DrawnPath.lines_eq_edges, edges]

/-- Every edge of a drawn walk contained in the drawing of another walk
is an edge of the latter. An interior point of an edge distinguishes it
from all the other drawn edges. -/
theorem edgeSet_subset_of_drawn_lines_subset {X : Set V} (E : HP25.PlaneEmbedding G X)
    {x y : V} (p : G.Walk a b) (q : G.Walk x y)
    (hp : walkVertices p ⊆ X) (hq : walkVertices q ⊆ X)
    (h : DrawnPath.lines E p p.length ⊆ DrawnPath.lines E q q.length) :
    p.edgeSet ⊆ q.edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    have hu := hp (p.fst_mem_support_of_mem_edges he)
    have hv := hp (p.snd_mem_support_of_mem_edges he)
    have adj := p.adj_of_mem_edges he
    obtain ⟨f, f0, f1⟩ := E.isLine u hu v hv adj
    let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let z : ℂ := (f t).val
    have zd : z ∈ E.line u v := (f t).property
    have zu : z ≠ E.pt u := by
      intro hz
      have eq : t = 0 := f.injective (Subtype.ext (hz.trans f0.symm))
      have eq := congrArg Subtype.val eq
      norm_num [t] at eq
    have zv : z ≠ E.pt v := by
      intro hz
      have eq : t = 1 := f.injective (Subtype.ext (hz.trans f1.symm))
      have eq := congrArg Subtype.val eq
      norm_num [t] at eq
    have zp : z ∈ DrawnPath.lines E p p.length :=
      (DrawnPath.lines_eq_edges E p).symm ▸ ⟨u, v, he, zd⟩
    obtain ⟨s, t, hs, hz⟩ := DrawnPath.lines_eq_edges E q ▸ h zp
    by_cases eq : s(u, v) = s(s, t)
    · exact eq.symm ▸ hs
    have ht₀ := hq (q.fst_mem_support_of_mem_edges hs)
    have ht₁ := hq (q.snd_mem_support_of_mem_edges hs)
    obtain ⟨w, ⟨hw, _⟩, e⟩ := E.inter u hu v hv s ht₀ t ht₁ adj (q.adj_of_mem_edges hs) eq ⟨zd, hz⟩
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact (zu e.symm).elim
    · obtain rfl := mem_singleton_iff.mp hw
      exact (zv e.symm).elim

/-- A drawn marked rail that lies on the facial curve is literally the
first path of a walk describing the same facial cycle. -/
theorem drawn_cycle_append_of_drawn_path {X : Set V} (E : HP25.PlaneEmbedding G X)
    {c : G.Walk x x} (hc : c.IsCycle) {p : G.Walk a b} (hp : p.IsPath) (hn : ¬ p.Nil)
    (hX : walkVertices c ⊆ X) (hP : walkVertices p ⊆ X)
    (drawn : DrawnPath.lines E p p.length ⊆ DrawnPath.lines E c c.length) :
    ∃ back : G.Walk b a, (p.append back).IsCycle ∧ walkVertices (p.append back) = walkVertices c ∧
      DrawnPath.lines E (p.append back) (p.append back).length = DrawnPath.lines E c c.length :=
  drawn_cycle_append_of_path_edges E hc hp hn (edgeSet_subset_of_drawn_lines_subset E p c hP hX drawn)

end Paper2.RuralStrip
