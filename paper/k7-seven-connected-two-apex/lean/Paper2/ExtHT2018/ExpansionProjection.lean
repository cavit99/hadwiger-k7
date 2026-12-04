module

public import Paper2.ExtHT2018.NonconformingExpansion
public import Paper2.HandoffLifting

/-! Track the original vertices and edges through a sequence of splits. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

/-- A projection onto the original graph with connected fibres and
exactly one edge over each original edge between distinct fibres. -/
structure ExpansionProjection {U V : Type} (F : SimpleGraph U) (H : SimpleGraph V) where
  project : V → U
  connected : ∀ a, (H.induce {x | project x = a}).Connected
  adj_of_ne : ∀ ⦃x y⦄, H.Adj x y → project x ≠ project y → F.Adj (project x) (project y)
  contact : ∀ ⦃a b⦄, F.Adj a b → ∃ x y, project x = a ∧ project y = b ∧ H.Adj x y
  unique_contact : ∀ ⦃x y x' y'⦄, H.Adj x y → H.Adj x' y' →
    project x = project x' → project y = project y' → project x ≠ project y → x = x' ∧ y = y'

namespace ExpansionProjection

variable {U V W : Type} {F : SimpleGraph U} {H : SimpleGraph V} {G : SimpleGraph W}

def toMinorModel (P : ExpansionProjection F H) : MinorModel F H where
  bag a := {x | P.project x = a}
  connected := P.connected
  disjoint a b hab := Set.disjoint_left.mpr (fun _ h h' => hab (h.symm.trans h'))
  contact := by
    intro a b h
    obtain ⟨x,y,hx,hy,hxy⟩ := P.contact h
    exact ⟨x,hx,y,hy,hxy⟩

def refl (F : SimpleGraph U) : ExpansionProjection F F where
  project := id
  connected a := by
    have he : {x : U | id x = a} = ({a} : Set U) := rfl
    rw [he]
    simp
  adj_of_ne := fun {_ _} h _ => h
  contact := fun {a b} h => ⟨a,b,rfl,rfl,h⟩
  unique_contact := fun {_ _ _ _} _ _ hx hy _ => ⟨hx,hy⟩

def comp (P : ExpansionProjection F H) (Q : ExpansionProjection H G) : ExpansionProjection F G where
  project := P.project ∘ Q.project
  connected a := by
    let N := P.toMinorModel.comp Q.toMinorModel
    have h : N.bag a = {z | P.project (Q.project z) = a} := by
      ext z
      constructor
      · rintro ⟨x,hx,hz⟩
        change P.project x = a at hx
        change Q.project z = x at hz
        exact (congrArg P.project hz).trans hx
      · intro hz
        exact ⟨Q.project z,hz,Eq.refl _⟩
    exact h ▸ N.connected a
  adj_of_ne := fun {_ _} h hn => P.adj_of_ne (Q.adj_of_ne h (fun eq => hn (congrArg P.project eq))) hn
  contact := by
    intro u v h
    obtain ⟨a,b,ha,hb,hab⟩ := P.contact h
    obtain ⟨x,y,hx,hy,hxy⟩ := Q.contact hab
    exact ⟨x,y,(congrArg P.project hx).trans ha,(congrArg P.project hy).trans hb,hxy⟩
  unique_contact := by
    intro x y x' y' h h' hx hy hn
    have hn₁ : Q.project x ≠ Q.project y := fun eq => hn (congrArg P.project eq)
    have hn₂ : Q.project x' ≠ Q.project y' := fun eq =>
      hn (hx.trans ((congrArg P.project eq).trans hy.symm))
    obtain ⟨he,he'⟩ := P.unique_contact (Q.adj_of_ne h hn₁) (Q.adj_of_ne h' hn₂) hx hy hn
    exact Q.unique_contact h h' he he' hn₁

/-- A new adjacency with distinct projected ends survives contraction. -/
theorem addEdge_isMinor (P : ExpansionProjection F H) (x y : V) :
    IsMinor (addEdge F (P.project x) (P.project y)) (addEdge H x y) := by
  let N := P.toMinorModel
  have hx : x ∈ N.bag (P.project x) := Eq.refl _
  have hy : y ∈ N.bag (P.project y) := Eq.refl _
  refine ⟨{
    bag := N.bag
    connected := fun a => (N.connected a).mono (fun _ _ h => Or.inl h)
    disjoint := N.disjoint
    contact := ?_ }⟩
  intro a b h
  rcases h with h | ⟨hne,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · obtain ⟨x',hx',y',hy',h⟩ := N.contact h
    exact ⟨x',hx',y',hy',Or.inl h⟩
  · exact ⟨x,hx,y,hy,Or.inr ⟨fun h => hne (congrArg P.project h),Or.inl ⟨rfl,rfl⟩⟩⟩
  · exact ⟨y,hy,x,hx,Or.inr ⟨fun h => hne (congrArg P.project h),Or.inr ⟨rfl,rfl⟩⟩⟩

variable {v : U} (S : Split F v)

theorem projected_endpoint (x y : U) : (S.endpoint x y).getD v = x := by
  classical
  by_cases h : x = v ∧ y ∉ S.first <;> simp [Split.endpoint,h]

theorem descends_edge {x y : Option U} (h : S.graph.Adj x y)
    (hne : x.getD v ≠ y.getD v) :
    F.Adj (x.getD v) (y.getD v) ∧ x = S.endpoint (x.getD v) (y.getD v) ∧
      y = S.endpoint (y.getD v) (x.getD v) := by
  rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_,⟨a,b,h,rfl,rfl⟩ | ⟨a,b,h,rfl,rfl⟩⟩
  · exact h.elim
  · exact (hne rfl).elim
  · exact (hne rfl).elim
  · simp only [projected_endpoint, h, and_self]
  · simp only [projected_endpoint, h.symm, and_self]

/-- A single split contracts back to the vertex from which its two
copies were formed. -/
def ofSplit : ExpansionProjection F S.graph where
  project x := x.getD v
  connected a := by
    classical
    by_cases ha : a = v
    · subst a
      have h : ({x : Option U | x.getD v = v} : Set _) = {some v} ∪ {none} := by
        ext z
        cases z <;> simp [or_comm]
      rw [h]
      have hlink : S.graph.Adj (some v) none :=
        Or.inl (Or.inr ⟨Option.some_ne_none _,Or.inl ⟨rfl,rfl⟩⟩)
      exact connected_induce_union (by simp) (by simp) rfl rfl hlink
    · have h : ({x : Option U | x.getD v = a} : Set _) = {some a} := by
        ext z
        cases z <;> simp [Ne.symm ha]
      rw [h]
      simp
  adj_of_ne := fun {_ _} h he => (descends_edge S h he).1
  contact := fun {a b} h => ⟨_,_,projected_endpoint S a b,projected_endpoint S b a,S.adj_endpoint h⟩
  unique_contact := by
    intro x y x' y' h h' hx hy hn
    have h₁ := (descends_edge S h hn).2
    have h₂ := (descends_edge S h' (fun e => hn (hx.trans (e.trans hy.symm)))).2
    rw [← hx, ← hy] at h₂
    exact ⟨h₁.1.trans h₂.1.symm,h₁.2.trans h₂.2.symm⟩

end ExpansionProjection

/-- Every conforming expansion carries a projection to its original graph. -/
theorem exists_expansionProjection {A B : GraphWithDisks}
    (h : Relation.ReflTransGen ConformingStep A B) : Nonempty (ExpansionProjection A.graph B.graph) := by
  induction h with
  | refl => exact ⟨ExpansionProjection.refl _⟩
  | tail _ h ih =>
    obtain ⟨v,S,_,rfl⟩ := h
    obtain ⟨P⟩ := ih
    exact ⟨P.comp (ExpansionProjection.ofSplit S)⟩

end Paper2.Surfaces.HegdeThomas
