module

public import Paper2.HighTangle.SubcubicLift
public import Paper2.HighTangle.CycleSplice

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {U V : Type} [LinearOrder U] {H : SimpleGraph U} {G : SimpleGraph V}

/-- The index of a template edge, using its increasing orientation. -/
def templateEdgeIndex {x y : U} (h : H.Adj x y) : TemplateEdge H :=
  if ht : x < y then ⟨(x, y), ht, h⟩
  else ⟨(y, x), lt_of_le_of_ne (le_of_not_gt ht) h.ne.symm, h.symm⟩

theorem templateEdgeIndex_pair {x y : U} (h : H.Adj x y) :
    s((templateEdgeIndex h).val.1, (templateEdgeIndex h).val.2) = s(x, y) := by
  by_cases ht : x < y
  · simp [templateEdgeIndex, ht]
  · simp [templateEdgeIndex, ht]

/-- Orient a replacement path in the direction in which the edge is used. -/
def TemplateSubdivision.replacement (S : TemplateSubdivision H G) {x y : U} (h : H.Adj x y) :
    G.Walk (S.vertex x) (S.vertex y) :=
  if ht : x < y then S.path ⟨(x, y), ht, h⟩
  else (S.path ⟨(y, x), lt_of_le_of_ne (le_of_not_gt ht) h.ne.symm, h.symm⟩).reverse

theorem TemplateSubdivision.replacement_isPath (S : TemplateSubdivision H G) {x y : U} (h : H.Adj x y) :
    (S.replacement h).IsPath := by
  unfold replacement
  split
  · exact S.simple _
  · exact (S.simple _).reverse

theorem TemplateSubdivision.mem_replacement (S : TemplateSubdivision H G) {x y : U} {z : V}
    (h : H.Adj x y) : z ∈ (S.replacement h).support ↔ z ∈ (S.path (templateEdgeIndex h)).support := by
  unfold replacement
  split <;> rename_i ht
  · have he : templateEdgeIndex h = ⟨(x, y), ht, h⟩ := by
      apply Subtype.ext
      simp [templateEdgeIndex, ht]
    rw [he]
  · have he : templateEdgeIndex h = ⟨(y, x), lt_of_le_of_ne (le_of_not_gt ht) h.ne.symm, h.symm⟩ := by
      apply Subtype.ext
      simp [templateEdgeIndex, ht]
    rw [he, Walk.support_reverse, List.mem_reverse]

theorem TemplateSubdivision.branch_mem_replacement (S : TemplateSubdivision H G) {x y u : U}
    (h : H.Adj x y) : S.vertex u ∈ (S.replacement h).support ↔ u = x ∨ u = y := by
  constructor
  · intro hz
    rcases S.branches _ _ ((S.mem_replacement h).1 hz) (mem_range_self u) with he | he
    · by_cases ht : x < y
      · exact Or.inl (S.vertex.injective (by simpa [templateEdgeIndex, ht] using he))
      · exact Or.inr (S.vertex.injective (by simpa [templateEdgeIndex, ht] using he))
    · by_cases ht : x < y
      · exact Or.inr (S.vertex.injective (by simpa [templateEdgeIndex, ht] using he))
      · exact Or.inl (S.vertex.injective (by simpa [templateEdgeIndex, ht] using he))
  · rintro (rfl | rfl)
    · exact (S.replacement h).start_mem_support
    · exact (S.replacement h).end_mem_support

/-- Replace each edge of a template walk by its prescribed path. -/
def TemplateSubdivision.liftWalk (S : TemplateSubdivision H G) {x y : U} :
    H.Walk x y → G.Walk (S.vertex x) (S.vertex y)
  | .nil => .nil
  | .cons h tail => (S.replacement h).append (S.liftWalk tail)

theorem TemplateSubdivision.branch_mem_liftWalk (S : TemplateSubdivision H G) {x y u : U} (P : H.Walk x y) :
    S.vertex u ∈ (S.liftWalk P).support ↔ u ∈ P.support := by
  induction P with
  | nil => simp [liftWalk, S.vertex.injective.eq_iff]
  | cons h tail ih =>
    simp only [liftWalk, Walk.mem_support_append_iff, S.branch_mem_replacement, ih,
      Walk.support_cons, List.mem_cons]
    exact ⟨fun hmem => hmem.elim (fun hmem => hmem.elim Or.inl (fun he => Or.inr (he.symm ▸ tail.start_mem_support))) Or.inr,
      fun hmem => hmem.elim (fun he => Or.inl (Or.inl he)) Or.inr⟩

theorem TemplateSubdivision.liftWalk_length (S : TemplateSubdivision H G) {x y : U} (P : H.Walk x y) :
    P.length ≤ (S.liftWalk P).length := by
  induction P with
  | nil => simp [liftWalk]
  | cons h tail ih =>
    have hne := S.vertex.injective.ne h.ne
    have hpos : 0 < (S.replacement h).length := by
      by_contra hlen
      have hz : (S.replacement h).length = 0 := by omega
      have he := (S.replacement h).getVert_length
      rw [hz, Walk.getVert_zero] at he
      exact hne he
    simp only [liftWalk, Walk.length_append, Walk.length_cons]
    omega

private theorem mem_liftWalk_edge_of_not_branch (S : TemplateSubdivision H G) {x y : U}
    (P : H.Walk x y) {z : V} (hz : z ∈ (S.liftWalk P).support) (hn : z ∉ range S.vertex) :
    ∃ e : TemplateEdge H, s(e.val.1, e.val.2) ∈ P.edges ∧ z ∈ (S.path e).support := by
  induction P with
  | @nil u =>
    have he : z = S.vertex u := by simpa [TemplateSubdivision.liftWalk] using hz
    exact (hn ⟨u, he.symm⟩).elim
  | cons h tail ih =>
    rw [TemplateSubdivision.liftWalk, Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact ⟨templateEdgeIndex h,
        by simp [templateEdgeIndex_pair, Walk.edges_cons], (S.mem_replacement h).1 hz⟩
    · obtain ⟨e, he, hze⟩ := ih hz
      exact ⟨e, List.mem_cons_of_mem _ he, hze⟩

private theorem replacement_inter_liftWalk (S : TemplateSubdivision H G) {a b x y : U}
    (h : H.Adj a b) (P : H.Walk x y) (hn : s(a, b) ∉ P.edges) {z : V}
    (hz₁ : z ∈ (S.replacement h).support) (hz₂ : z ∈ (S.liftWalk P).support) :
    z = S.vertex a ∨ z = S.vertex b := by
  by_cases hr : z ∈ range S.vertex
  · obtain ⟨u, rfl⟩ := hr
    exact ((S.branch_mem_replacement h).1 hz₁).imp (congrArg S.vertex) (congrArg S.vertex)
  · obtain ⟨e, he, hze⟩ := mem_liftWalk_edge_of_not_branch S P hz₂ hr
    have hne : templateEdgeIndex h ≠ e := fun heq => by
      have he' : s(e.val.1, e.val.2) = s(a, b) :=
        (congrArg (fun f : TemplateEdge H => s(f.val.1, f.val.2)) heq).symm.trans (templateEdgeIndex_pair h)
      exact hn (he' ▸ he)
    exact (hr (S.disjoint _ _ hne z ((S.mem_replacement h).1 hz₁) hze)).elim

/-- A path remains simple when its edges are replaced by the subdivision paths. -/
theorem TemplateSubdivision.liftWalk_isPath (S : TemplateSubdivision H G) {x y : U}
    {P : H.Walk x y} (hP : P.IsPath) : (S.liftWalk P).IsPath := by
  induction P with
  | nil => exact Walk.IsPath.nil
  | @cons a b c h tail ih =>
    have hN := hP.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hN
    have hne : s(a, b) ∉ tail.edges := fun hm =>
      hN.1 (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, hm, Sym2.mem_mk_left _ _⟩))
    apply append_isPath (S.replacement_isPath h) (ih ((Walk.isPath_def _).2 hN.2))
    intro z h₁ h₂
    rcases replacement_inter_liftWalk S h tail hne h₁ h₂ with rfl | rfl
    · exact (hN.1 ((S.branch_mem_liftWalk tail).1 h₂)).elim
    · rfl

/-- Replacing the edges of a cycle with the subdivision paths gives a cycle. -/
theorem TemplateSubdivision.liftWalk_isCycle (S : TemplateSubdivision H G) {x : U}
    {P : H.Walk x x} (hP : P.IsCycle) : (S.liftWalk P).IsCycle := by
  cases P with
  | nil => exact (hP.ne_nil rfl).elim
  | @cons _ _ _ h tail =>
    obtain ⟨htail, hn⟩ := (Walk.cons_isCycle_iff tail h).1 hP
    apply join_isCycle (S.replacement_isPath h) (S.liftWalk_isPath htail)
    · refine Set.disjoint_left.2 ?_
      rintro z ⟨hz₁, hnot⟩ ⟨hz₂, _⟩
      exact hnot (replacement_inter_liftWalk S h tail hn hz₁ hz₂)
    · have hlen := hP.three_le_length
      rw [Walk.length_cons] at hlen
      exact Or.inr (by have := S.liftWalk_length tail; omega)

end Paper2.HighTangle
