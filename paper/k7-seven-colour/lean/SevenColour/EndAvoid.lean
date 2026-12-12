import SevenColour.EndSide

/-! An end misses every separator of order seven. The crossing argument
uses submodularity of the size of the external vertex boundary. -/

namespace SevenColour.EndCount

open C21 C21.Graph Finset

variable {G : Graph} {A U E : Finset (Fin G.n)}

noncomputable def closed (G : Graph) (A : Finset (Fin G.n)) := A ∪ G.boundary A

noncomputable def opposite (G : Graph) (A : Finset (Fin G.n)) := (closed G A)ᶜ

theorem mem_closed {x : Fin G.n} :
    x ∈ closed G A ↔ x ∈ A ∨ ∃ a ∈ A, G.graph.Adj a x := by
  rw [closed, mem_union,mem_vertexBoundary]
  by_cases h : x ∈ A <;> simp [h]

theorem boundary_submodular (G : Graph) (A U : Finset (Fin G.n)) :
    (G.boundary (A ∪ U)).card + (G.boundary (A ∩ U)).card ≤
      (G.boundary A).card + (G.boundary U).card := by
  have count (S : Finset (Fin G.n)) : (closed G S).card = S.card + (G.boundary S).card :=
    card_union_of_disjoint (disjoint_left.mpr fun x a b =>
      ((mem_vertexBoundary _ _ _).mp b).1 a)
  have mono {S T : Finset (Fin G.n)} (h : S ⊆ T) : closed G S ⊆ closed G T := by
    intro x hx
    rw [mem_closed] at hx ⊢
    rcases hx with a | ⟨y,hy,e⟩
    · exact Or.inl (h a)
    exact Or.inr ⟨y,h hy,e⟩
  have i : closed G (A ∩ U) ⊆ closed G A ∩ closed G U :=
    subset_inter (mono inter_subset_left) (mono inter_subset_right)
  have u : closed G (A ∪ U) ⊆ closed G A ∪ closed G U := by
    intro x hx
    rw [mem_closed] at hx
    rw [mem_union,mem_closed,mem_closed]
    rcases hx with a | ⟨y,hy,e⟩
    · exact (mem_union.mp a).imp Or.inl Or.inl
    · rcases mem_union.mp hy with h | h
      · exact Or.inl (Or.inr ⟨y,h,e⟩)
      exact Or.inr (Or.inr ⟨y,h,e⟩)
  have bound := Nat.add_le_add (card_le_card u) (card_le_card i)
  rw [card_union_add_card_inter, count, count, count, count] at bound
  have := card_union_add_card_inter A U
  omega

theorem sep_opposite (G : Graph) (A : Finset (Fin G.n)) : G.Separated A (opposite G A) := by
  constructor
  · exact disjoint_left.mpr fun x a o => mem_compl.mp o (mem_union_left _ a)
  intro x hx y hy e
  exact mem_compl.mp hy (mem_closed.mpr (Or.inr ⟨x,hx,e⟩))

theorem opposite_side (conn : KConnected 7 G) (s : SevenSide G A) :
    SevenSide G (opposite G A) ∧ G.boundary (opposite G A) = G.boundary A := by
  obtain ⟨B,⟨y,hy⟩,sep⟩ := s.opposite
  have ne : (opposite G A).Nonempty := by
    refine ⟨y,mem_compl.mpr ?_⟩
    intro m
    rcases mem_closed.mp m with a | ⟨x,hx,e⟩
    · exact disjoint_left.mp sep.1 a hy
    exact sep.2 x hx y hy e
  have other : G.Separated (opposite G A) A :=
    ⟨(sep_opposite G A).1.symm,fun x hx y hy e => (sep_opposite G A).2 y hy x hx e.symm⟩
  have incl : G.boundary (opposite G A) ⊆ G.boundary A := by
    intro x hx
    obtain ⟨out,y,hy,adj⟩ := (mem_vertexBoundary _ _ _).mp hx
    have m : x ∈ closed G A := by_contra fun n => out (mem_compl.mpr n)
    exact (mem_union.mp m).resolve_left fun a => other.2 y hy x a adj
  have eq := eq_of_subset_of_card_le incl (s.order.le.trans (conn.2 _ _ ne s.nonempty other))
  exact ⟨⟨ne,by rw [eq,s.order],A,s.nonempty,other⟩,eq⟩

private theorem boundary_lower (conn : KConnected 7 G) (s : SevenSide G A)
    (sub : U ⊆ A) (ne : U.Nonempty) : 7 ≤ (G.boundary U).card := by
  obtain ⟨B,nb,sep⟩ := s.opposite
  exact conn.2 U B ne nb ⟨sep.1.mono_left sub,fun x hx => sep.2 x (sub hx)⟩

/-- If A were the entire boundary of U, then U would have to contain
the entire boundary of A. Apply this also on the other side of U. -/
private theorem forced_inclusion (conn : KConnected 7 G) (facts : LocalBounds G)
    (s : SevenSide G A) (u : SevenSide G U) (eq : G.boundary U = A) :
    G.boundary A ⊆ U := by
  rcases (U \ G.boundary A).eq_empty_or_nonempty with empty | nonempty
  · have sub := sdiff_eq_empty_iff_subset.mp empty
    rw [eq_of_subset_of_card_le sub (s.order.le.trans (side_size facts u))]
  let D := U \ G.boundary A
  have incl : G.boundary D ⊆ G.boundary A ∩ U := by
    intro x hx
    obtain ⟨out,y,hy,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    obtain ⟨yu,yb⟩ := mem_sdiff.mp hy
    have xu : x ∈ U := by
      apply Classical.byContradiction
      intro absent
      have xa : x ∈ A := eq ▸ (mem_vertexBoundary G.graph U x).mpr ⟨absent,y,yu,e⟩
      have ya : y ∉ A := fun m => ((mem_vertexBoundary _ _ _).mp (eq.symm ▸ m)).1 yu
      exact yb ((mem_vertexBoundary _ _ _).mpr ⟨ya,x,xa,e.symm⟩)
    have b : x ∈ G.boundary A := by
      exact Classical.byContradiction fun absent => out (mem_sdiff.mpr ⟨xu,absent⟩)
    exact mem_inter.mpr ⟨b,xu⟩
  have lo := boundary_lower conn u sdiff_subset nonempty
  have equal := eq_of_subset_of_card_le (show G.boundary A ∩ U ⊆ G.boundary A from
    inter_subset_left) (s.order.le.trans (lo.trans (card_le_card incl)))
  rw [← equal]
  exact inter_subset_right

theorem side_not_in_separator (conn : KConnected 7 G) (facts : LocalBounds G)
    (s : SevenSide G A) (u : SevenSide G U) : ¬ A ⊆ G.boundary U := by
  intro sub
  have eq := (eq_of_subset_of_card_le sub (u.order.le.trans (side_size facts s))).symm
  obtain ⟨v,veq⟩ := opposite_side conn u
  have left := forced_inclusion conn facts s u eq
  have right := forced_inclusion conn facts s v (veq.trans eq)
  have ne : (G.boundary A).Nonempty := card_pos.mp (by rw [s.order]; decide)
  obtain ⟨x,hx⟩ := ne
  exact disjoint_left.mp (sep_opposite G U).1 (left hx) (right hx)

/-- Opposite nonempty corners force equality in the submodular inequality. -/
theorem corner (conn : KConnected 7 G) (h : IsEnd G E) (u : SevenSide G U)
    (meet : (E ∩ U).Nonempty) (opp : (opposite G E ∩ opposite G U).Nonempty) :
    E ⊆ U := by
  obtain ⟨x,hx⟩ := opp
  obtain ⟨xe,xu⟩ := mem_inter.mp hx
  have sep : G.Separated (E ∪ U) {x} := by
    constructor
    · apply disjoint_singleton_right.mpr
      intro m
      rcases mem_union.mp m with a | a
      · exact disjoint_left.mp (sep_opposite G E).1 a xe
      exact disjoint_left.mp (sep_opposite G U).1 a xu
    intro y hy z hz e
    obtain rfl := mem_singleton.mp hz
    rcases mem_union.mp hy with a | a
    · exact (sep_opposite G E).2 y a z xe e
    exact (sep_opposite G U).2 y a z xu e
  have unionBound := conn.2 _ _ (h.nonempty.mono subset_union_left) (singleton_nonempty x) sep
  have interBound := boundary_lower conn h.toSevenSide inter_subset_left meet
  have subm := boundary_submodular G E U
  rw [h.order,u.order] at subm
  have small : (G.boundary (E ∩ U)).card = 7 := by omega
  obtain ⟨W,ne,p⟩ := h.opposite
  have side : SevenSide G (E ∩ U) :=
    ⟨meet,small,W,ne,p.1.mono_left inter_subset_left,fun y hy => p.2 y (mem_inter.mp hy).1⟩
  rw [← h.minimal _ inter_subset_left side]
  exact inter_subset_right

private theorem opposite_twice (conn : KConnected 7 G) (s : SevenSide G A) :
    opposite G (opposite G A) = A := by
  ext x
  rw [opposite,mem_compl,closed,(opposite_side conn s).2,mem_union,opposite,mem_compl,
    closed,mem_union]
  by_cases a : x ∈ A
  · have n : x ∉ G.boundary A := fun b => ((mem_vertexBoundary _ _ _).mp b).1 a
    simp [a,n]
  simp [a]

/-- Each row and each column has a nonempty outside cell. -/
private theorem either_meet (conn : KConnected 7 G) (facts : LocalBounds G)
    (s : SevenSide G A) (u : SevenSide G U) :
    (A ∩ U).Nonempty ∨ (A ∩ opposite G U).Nonempty := by
  obtain ⟨x,hx,n⟩ := not_subset.mp (side_not_in_separator conn facts s u)
  by_cases xu : x ∈ U
  · exact Or.inl ⟨x,mem_inter.mpr ⟨hx,xu⟩⟩
  exact Or.inr ⟨x,mem_inter.mpr ⟨hx,mem_compl.mpr fun m =>
    n ((mem_union.mp m).resolve_left xu)⟩⟩

theorem end_avoids (conn : KConnected 7 G) (facts : LocalBounds G)
    (h : IsEnd G E) (u : SevenSide G U) : Disjoint E (G.boundary U) := by
  obtain ⟨v,eq⟩ := opposite_side conn u
  have row := either_meet conn facts h.toSevenSide u
  have other := either_meet conn facts (opposite_side conn h.toSevenSide).1 u
  have col := either_meet conn facts u h.toSevenSide
  have last := either_meet conn facts v h.toSevenSide
  rw [inter_comm U E,inter_comm U (opposite G E)] at col
  rw [inter_comm (opposite G U) E,inter_comm (opposite G U) (opposite G E)] at last
  have diag : ((E ∩ U).Nonempty ∧ (opposite G E ∩ opposite G U).Nonempty) ∨
      ((E ∩ opposite G U).Nonempty ∧ (opposite G E ∩ U).Nonempty) := by
    rcases row with a | b
    · rcases last with b | d
      · exact other.elim (fun c => Or.inr ⟨b,c⟩) (fun d => Or.inl ⟨a,d⟩)
      exact Or.inl ⟨a,d⟩
    rcases col with a | c
    · exact other.elim (fun c => Or.inr ⟨b,c⟩) (fun d => Or.inl ⟨a,d⟩)
    exact Or.inr ⟨b,c⟩
  apply disjoint_left.mpr
  intro x ex bx
  rcases diag with ⟨a,d⟩ | ⟨b,c⟩
  · exact ((mem_vertexBoundary _ _ _).mp bx).1 (corner conn h u a d ex)
  · have inside := corner conn h v b (by rw [opposite_twice conn u]; exact c) ex
    exact mem_compl.mp inside (mem_union_right _ bx)

#print axioms end_avoids

end SevenColour.EndCount
