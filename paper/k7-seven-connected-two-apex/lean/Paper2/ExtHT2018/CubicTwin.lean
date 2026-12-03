module

public import Paper2.ExtHT2018.Tripod
public import Paper2.ExtHT2018.TEdgeMinor

/-! The minor with two vertices joined to the same three neighbours,
with edges among the neighbours omitted as in Hegde–Thomas Lemma 6.2. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

def cubicTwin (F : SimpleGraph U) (v : U) : SimpleGraph (Option U) :=
  addTripod (F.deleteEdges {e | ∃ a ∈ F.neighborSet v, ∃ b ∈ F.neighborSet v, e = s(a,b)})
    (F.neighborSet v)

@[simp] theorem cubicTwin_adj_none_some (v a : U) :
    (cubicTwin F v).Adj none (some a) ↔ F.Adj v a :=
  addTripod_none_some _ _

theorem cubicTwin_adj_some_some (v a b : U) :
    (cubicTwin F v).Adj (some a) (some b) ↔ F.Adj a b ∧ ¬ (F.Adj v a ∧ F.Adj v b) := by
  rw [cubicTwin, addTripod_some_some, deleteEdges_adj]
  apply and_congr_right
  intro _
  constructor
  · intro h hn
    exact h ⟨a,hn.1,b,hn.2,rfl⟩
  · rintro h ⟨p,hp,q,hq,he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h ⟨hp,hq⟩
    · exact h ⟨hq,hp⟩

theorem cubicTwin_minor_addTripod (v : U) :
    IsMinor (cubicTwin F v) (addTripod F (F.neighborSet v)) := by
  let f : cubicTwin F v →g addTripod F (F.neighborSet v) := ⟨id, by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => exact (h.ne rfl).elim
      | some b => exact (addTripod_none_some _ _).mpr ((cubicTwin_adj_none_some _ _).mp h)
    | some a =>
      cases b with
      | none => exact ((addTripod_none_some _ _).mpr ((cubicTwin_adj_none_some _ _).mp h.symm)).symm
      | some b => exact (addTripod_some_some _ _ _).mpr ((cubicTwin_adj_some_some _ _ _).mp h).1⟩
  exact ⟨MinorModel.ofHom f Function.injective_id⟩

theorem cubicTwin_minor_tEdge {v a b u : U}
    (hn : F.neighborSet v = {a,b,u}) :
    IsMinor (cubicTwin F v) (addEdge (subdivideEdge F a b) none (some u)) := by
  have hf {x : U} (hx : F.Adj v x) :
      (addEdge (subdivideEdge F a b) none (some u)).Adj none (some x) := by
    have hx' : x ∈ ({a,b,u} : Set U) := hn ▸ hx
    rcases hx' with hx | hx | hx
    · exact Or.inl (subdivideEdge_adj_none.mpr (Or.inl hx))
    · exact Or.inl (subdivideEdge_adj_none.mpr (Or.inr hx))
    · subst x
      exact Or.inr ⟨fun e => Option.some_ne_none _ e.symm,Or.inl ⟨rfl,rfl⟩⟩
  let f : cubicTwin F v →g addEdge (subdivideEdge F a b) none (some u) := ⟨id, by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => exact (h.ne rfl).elim
      | some y => exact hf ((cubicTwin_adj_none_some _ _).mp h)
    | some x =>
      cases y with
      | none => exact (hf ((cubicTwin_adj_none_some _ _).mp h.symm)).symm
      | some y =>
        obtain ⟨hxy,hno⟩ := (cubicTwin_adj_some_some _ _ _).mp h
        have ha : F.Adj v a := by
          change a ∈ F.neighborSet v
          rw [hn]
          exact Or.inl rfl
        have hb : F.Adj v b := by
          change b ∈ F.neighborSet v
          rw [hn]
          exact Or.inr (Or.inl rfl)
        refine Or.inl (subdivideEdge_adj_some.mpr ⟨hxy,?_⟩)
        intro he
        rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hno ⟨ha,hb⟩
        · exact hno ⟨hb,ha⟩⟩
  exact ⟨MinorModel.ofHom f Function.injective_id⟩

end Paper2.Surfaces.HegdeThomas
