module

public import Paper2.HighTangle.CleanDiscSubdivision
public import Paper2.HighTangle.SubdivisionMinor

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {U W V : Type} [LinearOrder U] [LinearOrder W]
  {H : SimpleGraph U} {K : SimpleGraph W} {G : SimpleGraph V}

theorem templateEdgeIndex_symm {u v : U} (h : H.Adj u v) : templateEdgeIndex h = templateEdgeIndex h.symm := by
  apply Subtype.ext
  by_cases huv : u < v
  · simp [templateEdgeIndex, huv, huv.not_gt]
  · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) h.ne.symm
    simp [templateEdgeIndex, huv, hvu]

/-- Take the observed subdivision of a specified subgraph of the planted
template. Each selected vertex and replacement path keeps its label. -/
def TemplateSubdivision.restrict (S : TemplateSubdivision K G) (f : H →g K)
    (hf : Function.Injective f) : TemplateSubdivision H G where
  vertex := ⟨fun u => S.vertex (f u), S.vertex.injective.comp hf⟩
  path e := S.replacement (f.map_adj e.2.2)
  simple e := S.replacement_isPath (f.map_adj e.2.2)
  branches := by
    intro e v hv hvr
    obtain ⟨u, rfl⟩ := hvr
    exact (S.branch_mem_replacement (f.map_adj e.2.2)).1 hv |>.imp
      (congrArg S.vertex) (congrArg S.vertex)
  disjoint := by
    intro e₁ e₂ hne v hv₁ hv₂
    let a₁ := f.map_adj e₁.2.2
    let a₂ := f.map_adj e₂.2.2
    have different : templateEdgeIndex a₁ ≠ templateEdgeIndex a₂ := by
      intro he
      have h := (templateEdgeIndex_pair a₁).symm.trans
        ((congrArg (fun e : TemplateEdge K => s(e.val.1, e.val.2)) he).trans (templateEdgeIndex_pair a₂))
      have h' : s(e₁.val.1, e₁.val.2) = s(e₂.val.1, e₂.val.2) :=
        Sym2.map.injective hf h
      rcases Sym2.eq_iff.1 h' with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact hne (Subtype.ext (Prod.ext hl hr))
      · exact e₁.2.1.asymm (show e₁.val.2 < e₁.val.1 by rw [hr, hl]; exact e₂.2.1)
    obtain ⟨u, hu⟩ := S.disjoint _ _ different v
      ((S.mem_replacement a₁).1 hv₁) ((S.mem_replacement a₂).1 hv₂)
    rcases (S.branch_mem_replacement a₁).1 (hu.symm ▸ hv₁) with h | h
    · exact ⟨e₁.val.1, (congrArg S.vertex h).symm.trans hu⟩
    · exact ⟨e₁.val.2, (congrArg S.vertex h).symm.trans hu⟩

variable {V' : Type} {G' : SimpleGraph V'}

/-- Carry a subdivision through an injective graph homomorphism, including
the inclusion from a vertex-deleted graph to the host. -/
def TemplateSubdivision.map (S : TemplateSubdivision H G) (f : G →g G')
    (hf : Function.Injective f) : TemplateSubdivision H G' where
  vertex := ⟨fun u => f (S.vertex u), hf.comp S.vertex.injective⟩
  path e := (S.path e).map f
  simple e := (S.simple e).map hf
  branches := by
    intro e v hv hr
    rw [Walk.support_map] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    obtain ⟨u, hu⟩ := hr
    exact (S.branches e w hw ⟨u, hf hu⟩).imp (congrArg f) (congrArg f)
  disjoint := by
    intro e₁ e₂ hne v hv₁ hv₂
    rw [Walk.support_map] at hv₁ hv₂
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv₁
    obtain ⟨w', hw', he⟩ := List.mem_map.1 hv₂
    obtain ⟨u, hu⟩ := S.disjoint e₁ e₂ hne w hw (hf he ▸ hw')
    exact ⟨u, congrArg f hu⟩

end Paper2.HighTangle
