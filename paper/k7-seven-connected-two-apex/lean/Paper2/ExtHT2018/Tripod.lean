module

public import Paper2.ExtHT2018.ExpansionProjection

/-! A fresh vertex joined to prescribed vertices of an expansion. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

def addTripod (F : SimpleGraph U) (feet : Set U) : SimpleGraph (Option U) :=
  F.map some ⊔ fromRel (fun a b => a = none ∧ ∃ u ∈ feet, b = some u)

@[simp] theorem addTripod_some_some (feet : Set U) (a b : U) :
    (addTripod F feet).Adj (some a) (some b) ↔ F.Adj a b := by
  simp [addTripod, fromRel, SimpleGraph.map_adj']
  exact Adj.ne

@[simp] theorem addTripod_none_some (feet : Set U) (a : U) :
    (addTripod F feet).Adj none (some a) ↔ a ∈ feet := by
  simp [addTripod, fromRel, SimpleGraph.map_adj']

@[simp] theorem addTripod_some_none (feet : Set U) (a : U) :
    (addTripod F feet).Adj (some a) none ↔ a ∈ feet :=
  ⟨fun h => (addTripod_none_some feet a).mp h.symm,
    fun h => ((addTripod_none_some feet a).mpr h).symm⟩

/-- The extra vertex retains its contacts when the underlying vertex
trees are contracted. -/
theorem ExpansionProjection.addTripod_isMinor (P : ExpansionProjection F H) (feet : Set V) :
    IsMinor (addTripod F (P.project '' feet)) (addTripod H feet) := by
  let J := addTripod H feet
  let N := P.toMinorModel
  let bag : Option U → Set (Option V)
    | none => {none}
    | some a => some '' N.bag a
  have link {a : U} (ha : a ∈ P.project '' feet) :
      ∃ x ∈ bag none, ∃ y ∈ bag (some a), J.Adj x y := by
    obtain ⟨v,hv,rfl⟩ := ha
    exact ⟨none,rfl,some v,⟨v,rfl,rfl⟩,(addTripod_none_some feet v).mpr hv⟩
  refine ⟨{
    bag := bag
    connected := ?_
    disjoint := ?_
    contact := ?_ }⟩
  · intro a
    cases a with
    | none =>
      change (J.induce ({none} : Set (Option V))).Connected
      simp
    | some a =>
      have hf (x y : N.bag a) (h : (H.induce (N.bag a)).Adj x y) :
          J.Adj (some x.val) (some y.val) := (addTripod_some_some feet _ _).mpr h
      let f : H.induce (N.bag a) →g J.induce (bag (some a)) :=
        ⟨fun x => ⟨some x.val,⟨x.val,x.property,rfl⟩⟩,fun {_ _} h => hf _ _ h⟩
      exact (N.connected a).map f (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  · intro a b hab
    rw [Set.disjoint_left]
    intro x hx hy
    cases a with
    | none =>
      cases b with
      | none => exact hab rfl
      | some b =>
        obtain ⟨z,_,rfl⟩ := hy
        exact Option.some_ne_none z hx
    | some a =>
      obtain ⟨z,hz,rfl⟩ := hx
      cases b with
      | none => exact Option.some_ne_none z hy
      | some b =>
        obtain ⟨w,hw,h⟩ := hy
        exact Set.disjoint_left.mp (N.disjoint (fun h => hab (congrArg some h))) hz
          ((Option.some.inj h) ▸ hw)
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => exact (h.ne rfl).elim
      | some b => exact link ((addTripod_none_some _ _).mp h)
    | some a =>
      cases b with
      | none =>
        obtain ⟨x,hx,y,hy,he⟩ := link ((addTripod_some_none _ _).mp h)
        exact ⟨y,hy,x,hx,he.symm⟩
      | some b =>
        obtain ⟨x,hx,y,hy,he⟩ := N.contact ((addTripod_some_some _ _ _).mp h)
        exact ⟨some x,⟨x,hx,rfl⟩,some y,⟨y,hy,rfl⟩,(addTripod_some_some _ _ _).mpr he⟩

/-- Deleting an edge between two feet of a tripod leaves a weak T-edge. -/
theorem tEdge_minor_addTripod (a b u : U) :
    IsMinor (addEdge (subdivideEdge F a b) none (some u))
      (addTripod F ({a,b,u} : Set U)) := by
  let J := addTripod F ({a,b,u} : Set U)
  have hnone : ∀ x : U, (x = a ∨ x = b) → J.Adj none (some x) := by
    rintro _ (rfl | rfl) <;> simp [J]
  let f : addEdge (subdivideEdge F a b) none (some u) →g J := ⟨id, by
    rintro x y (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · rcases h with ⟨_,((⟨p,q,h,_,rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩) |
          (⟨p,q,h,_,rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩))⟩
      · exact (addTripod_some_some _ _ _).mpr h
      · exact hnone _ (Or.inl rfl)
      · exact hnone _ (Or.inr rfl)
      · exact (addTripod_some_some _ _ _).mpr h.symm
      · exact (hnone _ (Or.inl rfl)).symm
      · exact (hnone _ (Or.inr rfl)).symm
    · exact (addTripod_none_some _ _).mpr (Or.inr (Or.inr rfl))
    · exact (addTripod_some_none _ _).mpr (Or.inr (Or.inr rfl))⟩
  exact ⟨MinorModel.ofHom f fun _ _ h => h⟩

end Paper2.Surfaces.HegdeThomas
