module

public import Paper2.HighTangle.SubcubicLift
public import Paper2.HandoffRouting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {U V : Type} [LinearOrder U] {H : SimpleGraph U} {G : SimpleGraph V}

/-- Contract each replacement path towards its increasing initial end.
Every template vertex remains in its own branch set. -/
def TemplateSubdivision.toRoutedModel (S : TemplateSubdivision H G) : RoutedModel H G where
  region u := {S.vertex u}
  connected u := by
    refine (connected_iff_exists_forall_reachable _).2 ⟨⟨S.vertex u, rfl⟩, ?_⟩
    rintro ⟨z, hz⟩
    have hz' : z = S.vertex u := hz
    subst z
    exact Reachable.rfl
  disjoint u v h := Set.disjoint_left.2 fun z hu hv =>
    h (S.vertex.injective
      ((show z = S.vertex u from hu).symm.trans (show z = S.vertex v from hv)))
  path {u v} huv h :=
    let e : TemplateEdge H := ⟨(u, v), huv, h⟩
    ⟨S.vertex u, S.vertex v, rfl, rfl, S.path e, S.simple e⟩
  clean {u v} huv h w := by
    refine Set.disjoint_left.2 ?_
    intro z hz hw
    let e : TemplateEdge H := ⟨(u, v), huv, h⟩
    change z ∈ (S.path e).support ∧ z ≠ S.vertex u ∧ z ≠ S.vertex v at hz
    have hw' : z ∈ range S.vertex := ⟨w, (show z = S.vertex w from hw).symm⟩
    exact (S.branches e z hz.1 hw').elim hz.2.1 hz.2.2
  independent {u v w y} huv hwy hu hw hne := by
    refine Set.disjoint_left.2 ?_
    intro z hz hz'
    let e : TemplateEdge H := ⟨(u, v), huv, hu⟩
    let f : TemplateEdge H := ⟨(w, y), hwy, hw⟩
    change z ∈ (S.path e).support ∧ z ≠ S.vertex u ∧ z ≠ S.vertex v at hz
    change z ∈ (S.path f).support ∧ z ≠ S.vertex w ∧ z ≠ S.vertex y at hz'
    have hef : e ≠ f := fun he => hne (congrArg (fun k : TemplateEdge H => k.val.1) he)
    exact (S.branches e z hz.1 (S.disjoint e f hef z hz.1 hz'.1)).elim hz.2.1 hz.2.2

/-- The points on the observed subdivision, including its named vertices. -/
def TemplateSubdivision.support (S : TemplateSubdivision H G) : Set V :=
  range S.vertex ∪ ⋃ e, {v | v ∈ (S.path e).support}

theorem TemplateSubdivision.vertex_mem_routedBag (S : TemplateSubdivision H G) (u : U) :
    S.vertex u ∈ S.toRoutedModel.toMinorModel.bag u :=
  Or.inl rfl

theorem TemplateSubdivision.routedBag_subset_support (S : TemplateSubdivision H G) (u : U) :
    S.toRoutedModel.toMinorModel.bag u ⊆ S.support := by
  rintro z (hz | ⟨v, huv, e, hz⟩)
  · exact Or.inl ⟨u, (show z = S.vertex u from hz).symm⟩
  · exact Or.inr (mem_iUnion.2 ⟨⟨(u, v), huv, e⟩, hz.1⟩)

end Paper2.HighTangle
