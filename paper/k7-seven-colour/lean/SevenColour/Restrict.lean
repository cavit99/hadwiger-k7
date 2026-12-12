import SevenColour.Bridge

/-! Use the five-root theorem after omitting cut vertices. Keep the original
vertex type, isolating the vertices outside the chosen closed side. -/
namespace SevenColour
open C21 C21.Graph C21.Graph.RootedSeparation

abbrev restrictTo (G : Graph) (S : Finset (Fin G.n)) : Graph where
  n := G.n
  graph := {
    Adj := fun u v => G.graph.Adj u v ∧ u ∈ S ∧ v ∈ S
    symm := by rintro u v ⟨e,h,k⟩; exact ⟨e.symm,k,h⟩
    loopless := fun _ h => h.1.ne rfl
  }

variable {G : Graph} {S A : Finset (Fin G.n)} {r : Fin 5 ↪ Fin G.n}

theorem restrictWithin {B : Fin G.n → Prop} {x y : Fin G.n}
    (w : Within (restrictTo G S).graph B x y) : Within G.graph B x y := by
  induction w with
  | refl h => exact .refl h
  | step _ e h ih => exact .step ih e.1 h

def liftRestricted {H : SimpleGraph (Fin 5)}
    (M : RootedModel H (restrictTo G S) r A id) : RootedModel H G r A id where
  bag := M.bag
  inhabited := M.inhabited
  exclusive := M.exclusive
  connected := fun a b => restrictWithin (M.connected a b)
  contact := by
    intro i j e
    obtain ⟨x,y,hx,hy,h⟩ := M.contact e
    exact ⟨x,y,hx,hy,h.1⟩
  rooted := M.rooted
  support := M.support

theorem restrictedSide (disj : Disjoint A (rootSet r)) :
    Side (restrictTo G (A ∪ rootSet r)) r A := by
  refine ⟨disj,?_⟩
  intro x hx
  obtain ⟨out,_,_,h⟩ := (mem_vertexBoundary _ _ _).mp hx
  exact (Finset.mem_union.mp h.2.2).resolve_left out

/-- A nonempty subset loses neighbours only among the omitted boundary vertices. -/
theorem restrictedLight {k : ℕ} (omitted : (G.boundary A \ rootSet r).card ≤ k)
    (expand : ∀ Z ⊆ A, Z.Nonempty → 5 + k ≤ (G.boundary Z).card) :
    Light (restrictTo G (A ∪ rootSet r)) A := by
  classical
  intro Z za small
  by_cases empty : Z = ∅
  · subst Z
    simp [density,Graph.incident,incidentCount,incidentEdges]
  let J := restrictTo G (A ∪ rootSet r)
  have cover : G.boundary Z ⊆ J.boundary Z ∪ (G.boundary A \ rootSet r) := by
    intro x hx
    obtain ⟨out,a,ha,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    by_cases keep : x ∈ A ∪ rootSet r
    · exact Finset.mem_union_left _ ((mem_vertexBoundary _ _ _).mpr
        ⟨out,a,ha,e,Finset.mem_union_left _ (za ha),keep⟩)
    · simp only [Finset.mem_union,not_or] at keep
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨(mem_vertexBoundary _ _ _).mpr ⟨keep.1,a,za ha,e⟩,keep.2⟩)
  have lower := expand Z za (Finset.nonempty_iff_ne_empty.mpr empty)
  have upper := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  change (J.boundary Z).card ≤ 4 at small
  omega

/-- For k = 2 and k = 3 this handles the five chosen terminals on a seven-
or eight-cut whenever the side satisfies the stated expansion bound. -/
theorem contacts_after_omission (targets : RootedTargets) {k : ℕ}
    (disj : Disjoint A (rootSet r)) (omitted : (G.boundary A \ rootSet r).card ≤ k)
    (expand : ∀ Z ⊆ A, Z.Nonempty → 5 + k ≤ (G.boundary Z).card)
    (H : SimpleGraph (Fin 5))
    (ok : Allowed (density (restrictTo G (A ∪ rootSet r)) A) H) :
    Nonempty (RootedModel H G r A id) := by
  obtain ⟨M⟩ := targets (restrictTo G (A ∪ rootSet r)) r A
    (restrictedSide disj) (restrictedLight omitted expand) H ok
  exact ⟨liftRestricted M⟩

/-- Root-root edges must be subtracted exactly once. -/
theorem edge_partition (G : Graph) {A R : Finset (Fin G.n)} (disj : Disjoint A R) :
    (restrictTo G (A ∪ R)).edges =
      (restrictTo G (A ∪ R)).incident A + (restrictTo G R).edges := by
  classical
  let J := restrictTo G (A ∪ R)
  let D := restrictTo G R
  have decomp : J.graph.edgeFinset = incidentEdges J.graph A ∪ D.graph.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp only [SimpleGraph.mem_edgeFinset,Finset.mem_union,mem_incidentEdges]
      constructor
      · rintro ⟨edge,hi,hj⟩
        rcases Finset.mem_union.mp hi with a | a
        · exact .inl ⟨⟨edge,hi,hj⟩,i,a,Sym2.mem_mk_left _ _⟩
        rcases Finset.mem_union.mp hj with b | b
        · exact .inl ⟨⟨edge,hi,hj⟩,j,b,Sym2.mem_mk_right _ _⟩
        · exact .inr ⟨edge,a,b⟩
      · rintro (⟨e,_⟩ | ⟨edge,a,b⟩)
        · exact e
        · exact ⟨edge,Finset.mem_union_right _ a,Finset.mem_union_right _ b⟩
  have sep : Disjoint (incidentEdges J.graph A) D.graph.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      intro h h'
      obtain ⟨_,z,hz,m⟩ := (mem_incidentEdges _ _ _).mp h
      obtain ⟨_,hi,hj⟩ := SimpleGraph.mem_edgeFinset.mp h'
      rcases Sym2.mem_iff.mp m with rfl | rfl
      · exact Finset.disjoint_left.mp disj hz hi
      · exact Finset.disjoint_left.mp disj hz hj
  have h := (congrArg Finset.card decomp).trans (Finset.card_union_of_disjoint sep)
  have count (K : Graph) : K.edges = Nat.card K.graph.edgeSet := by
    rw [Nat.card_eq_fintype_card]
    exact K.graph.edgeFinset_card
  rw [J.graph.edgeFinset_card,D.graph.edgeFinset_card,←Nat.card_eq_fintype_card,
    ←Nat.card_eq_fintype_card,←count J,←count D] at h
  exact h

theorem eight_after_omission (targets : RootedTargets) {k : ℕ}
    (disj : Disjoint A (rootSet r)) (omitted : (G.boundary A \ rootSet r).card ≤ k)
    (expand : ∀ Z ⊆ A, Z.Nonempty → 5 + k ≤ (G.boundary Z).card)
    (bound : 4 * A.card + (restrictTo G (rootSet r)).edges + 5 ≤
      (restrictTo G (A ∪ rootSet r)).edges)
    (H : SimpleGraph (Fin 5)) (size : edgeCount H ≤ 8) :
    Nonempty (RootedModel H G r A id) := by
  apply contacts_after_omission targets disj omitted expand
  rw [edge_partition G disj] at bound
  have lower : 5 ≤ density (restrictTo G (A ∪ rootSet r)) A := by
    unfold density
    omega
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lower,size⟩)))))

#print axioms contacts_after_omission
#print axioms eight_after_omission
end SevenColour
