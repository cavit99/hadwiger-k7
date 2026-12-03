module

public import Paper2.Surfaces.KleinConforming

/-! Literal edge ownership in a vertex split. The new edge and the
old edge labels account for every edge of the split graph. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Split

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {v : V} (S : Split G v)

/-- The unordered pair of endpoints to which an original edge is sent. -/
noncomputable def liftEnds : Sym2 V → Sym2 (Option V) :=
  Sym2.lift ⟨fun a b => s(S.endpoint a b,S.endpoint b a), fun _ _ => Sym2.eq_swap ..⟩

@[simp] theorem liftEnds_mk (a b : V) :
    S.liftEnds s(a,b) = s(S.endpoint a b,S.endpoint b a) := rfl

theorem liftEnds_map (e : Sym2 V) :
    Sym2.map (fun w : Option V => w.getD v) (S.liftEnds e) = e := by
  induction e using Sym2.ind with
  | _ a b => rw [liftEnds_mk, Sym2.map_mk, project_endpoint, project_endpoint]

theorem liftEnds_mem (e : G.edgeSet) : S.liftEnds e.val ∈ S.graph.edgeSet := by
  obtain ⟨⟨a,b⟩,h⟩ := e
  rw [liftEnds_mk]
  exact S.adj_endpoint h

/-- The one edge whose endpoints are both labelled by the original
vertex when the split is contracted. -/
def newEdge : S.graph.edgeSet := by
  refine ⟨s(some v,none),?_⟩
  exact Or.inl (Or.inr ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩)

noncomputable def labelledEdge : Option G.edgeSet → S.graph.edgeSet
  | none => S.newEdge
  | some e => ⟨S.liftEnds e.val,S.liftEnds_mem e⟩

theorem labelledEdge_bijective : Function.Bijective S.labelledEdge := by
  have hOld (e : G.edgeSet) :
      Sym2.map (fun w : Option V => w.getD v) (S.labelledEdge (some e)).val = e.val :=
    S.liftEnds_map e.val
  have hNew : Sym2.map (fun w : Option V => w.getD v) (S.labelledEdge none).val = s(v,v) :=
    rfl
  have new_ne_old (e : G.edgeSet) : S.labelledEdge none ≠ S.labelledEdge (some e) := by
    intro h
    have he := congrArg (fun f : S.graph.edgeSet =>
      Sym2.map (fun w : Option V => w.getD v) f.val) h
    rw [hNew,hOld] at he
    exact (G.not_isDiag_of_mem_edgeSet e.property) (he ▸ Sym2.mk_isDiag_iff.mpr rfl)
  constructor
  · rintro (_ | e) (_ | f) he
    · rfl
    · exact (new_ne_old f he).elim
    · exact (new_ne_old e he.symm).elim
    · have he' := congrArg (fun f : S.graph.edgeSet =>
        Sym2.map (fun w : Option V => w.getD v) f.val) he
      rw [hOld,hOld] at he'
      exact congrArg some (Subtype.ext he')
  · rintro ⟨⟨a,b⟩,hab⟩
    change S.graph.Adj a b at hab
    rcases hab with (h | ⟨_,h | h⟩) | ⟨_,h | h⟩
    · exact h.elim
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨none,rfl⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨none,Subtype.ext (Sym2.eq_swap ..)⟩
    · obtain ⟨x,y,hxy,rfl,rfl⟩ := h
      exact ⟨some ⟨s(x,y),hxy⟩,rfl⟩
    · obtain ⟨x,y,hxy,rfl,rfl⟩ := h
      exact ⟨some ⟨s(x,y),hxy⟩,Subtype.ext (Sym2.eq_swap ..)⟩

/-- Edges of the split graph retain their original labels, with one
additional label for the split edge. -/
noncomputable def labelledEdgeEquiv : Option G.edgeSet ≃ S.graph.edgeSet :=
  Equiv.ofBijective S.labelledEdge S.labelledEdge_bijective

theorem labelledEdge_some_mem_lift (C : G.Subgraph) (e : G.edgeSet) :
    (S.labelledEdge (some e)).val ∈ (S.lift C).edgeSet ↔ e.val ∈ C.edgeSet := by
  obtain ⟨⟨x,y⟩,h⟩ := e
  change (S.lift C).Adj (S.endpoint x y) (S.endpoint y x) ↔ C.Adj x y
  refine ⟨?_,S.lift_adj_of_adj C⟩
  rintro (⟨a,b,hab,ha,hb⟩ | ⟨_,hNew⟩)
  · have ea : x = a := by
      simpa only [project_endpoint] using congrArg (fun z : Option V => z.getD v) ha
    have eb : y = b := by
      simpa only [project_endpoint] using congrArg (fun z : Option V => z.getD v) hb
    exact ea.symm ▸ eb.symm ▸ hab
  · have hneq : x ≠ y := (show G.Adj x y from h).ne
    rcases hNew with hBot | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩
    · exact hBot.elim
    all_goals
      have ea := congrArg (fun z : Option V => z.getD v) ha
      have eb := congrArg (fun z : Option V => z.getD v) hb
      simp only [project_endpoint, Option.getD_some, Option.getD_none] at ea eb
      exact (hneq (by grind)).elim

theorem labelledEdge_none_mem_lift (C : G.Subgraph) :
    (S.labelledEdge none).val ∈ (S.lift C).edgeSet ↔ S.Crosses C := by
  change (S.lift C).Adj (some v) none ↔ S.Crosses C
  constructor
  · rintro (⟨a,b,hab,ha,hb⟩ | ⟨h,_⟩)
    · have ea : v = a := by
        simpa only [project_endpoint, Option.getD_some] using
          congrArg (fun z : Option V => z.getD v) ha
      have eb : v = b := by
        simpa only [project_endpoint, Option.getD_none] using
          congrArg (fun z : Option V => z.getD v) hb
      exact ((C.adj_sub hab).ne (ea.symm.trans eb)).elim
    · exact h
  · intro h
    exact Or.inr ⟨h,Or.inr ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩⟩

end Paper2.Surfaces.HegdeThomas.Split
