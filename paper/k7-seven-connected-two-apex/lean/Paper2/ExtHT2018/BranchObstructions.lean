module

public import Paper2.ExtHT2018.Subdivision

/-! Realising obstructions whose contacts are subdivision branch vertices. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- Retain the old bags and contract a walk prefix into its initial bag. -/
theorem exists_minorModel_addEdgeAlong_exact (N : MinorModel F G) {u v : U} {a b : V}
    (ha : a ∈ N.bag u) (hb : b ∈ N.bag v) (hab : a ≠ b) (p : G.Walk a b)
    (havoid : ∀ i, i ≠ u → Disjoint {x | x ∈ p.dropLast.support} (N.bag i)) :
    ∃ N' : MinorModel (addEdge F u v) G, N'.bag u = N.bag u ∪ {x | x ∈ p.dropLast.support} ∧
      ∀ i, i ≠ u → N'.bag i = N.bag i := by
  classical
  let P : Set V := {x | x ∈ p.dropLast.support}
  let bag (i : U) := if i = u then N.bag i ∪ P else N.bag i
  have grow (i : U) : N.bag i ⊆ bag i := by
    by_cases h : i = u <;> simp [bag, h, subset_union_left]
  have hp : ¬ p.Nil := fun h => hab h.eq
  have contact : ∃ x ∈ bag u, ∃ y ∈ bag v, G.Adj x y :=
    ⟨p.penultimate, by simp [bag, P],
      b, grow v hb, p.adj_penultimate hp⟩
  refine ⟨{
    bag := bag
    connected := ?_
    disjoint := ?_
    contact := ?_ }, by simp [bag,P], fun i hi => by simp [bag,hi]⟩
  · intro i
    by_cases h : i = u
    · subst i
      rw [show bag u = N.bag u ∪ P by simp [bag]]
      exact induce_union_connected (N.connected u).preconnected
        p.dropLast.connected_induce_support.preconnected ⟨a, ha, p.dropLast.start_mem_support⟩
    · rw [show bag i = N.bag i by simp [bag, h]]
      exact N.connected i
  · intro i j hij
    by_cases hi : i = u
    · subst i
      simpa [bag, hij.symm] using (N.disjoint hij).union_left (havoid j hij.symm)
    · by_cases hj : j = u
      · subst j
        simpa [bag, hi] using (N.disjoint hij).union_right (havoid i hi).symm
      · simpa [bag, hi, hj] using N.disjoint hij
  · intro i j h
    rcases h with h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := N.contact h
      exact ⟨x, grow i hx, y, grow j hy, hxy⟩
    · exact contact
    · obtain ⟨x, hx, y, hy, hxy⟩ := contact
      exact ⟨y, hy, x, hx, hxy.symm⟩

/-- Adding the walk contact retains all old bags, with new vertices only
on the walk. -/
theorem exists_minorModel_addEdgeAlong (N : MinorModel F G) {u v : U} {a b : V}
    (ha : a ∈ N.bag u) (hb : b ∈ N.bag v) (hab : a ≠ b) (p : G.Walk a b)
    (havoid : ∀ i, i ≠ u → Disjoint {x | x ∈ p.dropLast.support} (N.bag i)) :
    ∃ N' : MinorModel (addEdge F u v) G, ∀ i, N.bag i ⊆ N'.bag i ∧
      N'.bag i ⊆ N.bag i ∪ {x | x ∈ p.support} := by
  obtain ⟨N',hu,hother⟩ := exists_minorModel_addEdgeAlong_exact N ha hb hab p havoid
  refine ⟨N',fun i => ?_⟩
  by_cases h : i = u
  · subst i
    rw [hu]
    refine ⟨subset_union_left,union_subset_union_right _ (fun x hx => ?_)⟩
    change x ∈ p.support
    rw [← p.support_dropLast_concat (Walk.not_nil_of_ne hab),List.mem_append]
    exact Or.inl hx
  · rw [hother i h]
    exact ⟨subset_rfl,subset_union_left⟩

namespace Subdivision

/-- A host walk between branch vertices which meets the subdivision only
at its endpoints. Only its prefix is contracted, so repetition within the
walk does not affect the minor construction. -/
structure BranchRoute (M : Subdivision F G) (u v : U) where
  walk : G.Walk (M.branch u) (M.branch v)
  meets : ∀ x ∈ walk.dropLast.support, x ∈ (M.image ⊤).verts → x = M.branch u

private theorem BranchRoute.exists_model_addEdge
    {M : Subdivision F G} {u v : U} (p : M.BranchRoute u v) (hne : u ≠ v)
    (N : MinorModel F G) (hN : ∀ w, M.branch w ∈ N.bag w ∧ N.bag w ⊆ (M.image ⊤).verts) :
    ∃ N' : MinorModel (addEdge F u v) G, ∀ w, M.branch w ∈ N'.bag w ∧
      N'.bag w ⊆ (M.image ⊤).verts ∪ {x | x ∈ p.walk.support} := by
  have havoid (w : U) (hw : w ≠ u) :
      Disjoint {x | x ∈ p.walk.dropLast.support} (N.bag w) := by
    rw [Set.disjoint_left]
    intro x hx hbag
    have he := p.meets x hx ((hN w).2 hbag)
    exact Set.disjoint_left.mp (N.disjoint hw) (he ▸ hbag) (hN u).1
  obtain ⟨N', hN'⟩ := exists_minorModel_addEdgeAlong N (hN u).1 (hN v).1
    (M.branch.injective.ne hne) p.walk havoid
  exact ⟨N', fun w => ⟨(hN' w).1 (hN w).1, (hN' w).2.trans
    (union_subset_union_left _ (hN w).2)⟩⟩

/-- Subdivision paths plus a route between two branch vertices realise an
edge addition on the base graph. -/
theorem BranchRoute.isMinor_addEdge [Finite U] {M : Subdivision F G}
    {u v : U} (p : M.BranchRoute u v) (hne : u ≠ v) : IsMinor (addEdge F u v) G := by
  obtain ⟨N, hN⟩ := M.exists_minorModel
  obtain ⟨N', _⟩ := p.exists_model_addEdge hne N hN
  exact ⟨N'⟩

/-- The branch-vertex case of the jump conclusion in Theorem 3.1, on the
base graph itself. -/
theorem enlargement_of_branch_jump [Finite U] {D : Disks F} {M : Subdivision F G} {u v : U}
    (p : M.BranchRoute u v) (hne : u ≠ v) (hD : ¬ Confluent D u v) :
    ∃ (W : Type) (E : SimpleGraph W), Enlargement D E ∧ IsMinor E G :=
  ⟨U, addEdge F u v, .jump u v hne hD, p.isMinor_addEdge hne⟩

/-- The branch-vertex case of the cross conclusion in Theorem 3.1, on the
base graph itself. -/
theorem enlargement_of_branch_cross [Finite U] {D : Disks F} {M : Subdivision F G}
    {C : F.Subgraph} {a b c d : U} (hC : C ∈ D) (hcyc : CyclicFour C a b c d)
    (hac : a ≠ c) (hbd : b ≠ d) (p : M.BranchRoute a c) (q : M.BranchRoute b d)
    (hd : Disjoint {x | x ∈ p.walk.support} {x | x ∈ q.walk.support}) :
    ∃ (W : Type) (E : SimpleGraph W), Enlargement D E ∧ IsMinor E G := by
  obtain ⟨N, hN⟩ := M.exists_minorModel
  obtain ⟨N', hN'⟩ := p.exists_model_addEdge hac N hN
  have hq : ¬ q.walk.Nil := fun h => hbd (M.branch.injective h.eq)
  have havoid (i : U) (hi : i ≠ b) :
      Disjoint {x | x ∈ q.walk.dropLast.support} (N'.bag i) := by
    rw [Set.disjoint_left]
    intro x hx hbag
    rcases (hN' i).2 hbag with hbase | hp
    · have he := q.meets x hx hbase
      exact Set.disjoint_left.mp (N'.disjoint hi) (he ▸ hbag) (hN' b).1
    · apply Set.disjoint_left.mp hd hp
      change x ∈ q.walk.support
      rw [← q.walk.support_dropLast_concat hq, List.mem_append]
      exact Or.inl hx
  obtain ⟨N'', _⟩ := exists_minorModel_addEdgeAlong N' (hN' b).1 (hN' d).1
    (M.branch.injective.ne hbd) q.walk havoid
  exact ⟨U, _, .cross C a b c d hC hcyc, ⟨N''⟩⟩

end Subdivision

end Paper2.Surfaces.HegdeThomas
