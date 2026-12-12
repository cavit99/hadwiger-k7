import SevenColour.EndBoundary
import SevenColour.Restrict
import C21.LowSide

/-! Connect the local end calculation to the labelled models of Paper 1.
The support condition matters here. The name of the absorbed vertex is
isolated in the merged graph, and no old bag may use it. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation Finset

section Walk

variable {V : Type*} {G : SimpleGraph V} {v z : V} {B : V → Prop}

/-- Give the absorbed vertex to the bag of the retained vertex. -/
def expandBag (v z : V) (B : V → Prop) (x : V) := B x ∨ (x = z ∧ B v)

theorem expandWalk (adj : G.Adj v z) {x y : V}
    (w : Within (merge G v z) B x y) :
    Within G (expandBag v z B) x y := by
  induction w with
  | refl h => exact .refl (.inl h)
  | step p e h ih =>
    rcases e.2.2.2 with old | ⟨eq,newEdge⟩ | ⟨eq,newEdge⟩
    · exact ih.step old (.inl h)
    · have bv : B v := eq ▸ p.finish
      exact (ih.step (eq.symm ▸ adj : G.Adj _ z) (.inr ⟨rfl,bv⟩)).step newEdge (.inl h)
    · have bv : B v := eq ▸ h
      exact (ih.step newEdge.symm (.inr ⟨rfl,bv⟩)).step (eq.symm ▸ adj.symm) (.inl h)

private theorem reachOld (adj : G.Adj v z) {x : V} (hx : expandBag v z B x) :
    ∃ a, B a ∧ Within G (expandBag v z B) x a := by
  rcases hx with old | ⟨rfl,atV⟩
  · exact ⟨x,old,.refl (.inl old)⟩
  · exact ⟨v,atV,(Within.refl (.inr ⟨rfl,atV⟩)).step adj.symm (.inl atV)⟩

end Walk

/-- The retained root keeps its original name. -/
abbrev mergedGraph (G : Graph) (v z : Fin G.n) : Graph :=
  ⟨G.n,merge G.graph v z⟩

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}
  {v z : Fin G.n} {I : Type} {H : SimpleGraph I} {slot : Fin 5 → I}

/-- Lift a labelled model, allowing extra helper bags as well as roots. -/
def liftMerge (adj : G.graph.Adj v z) (hz : z ∈ A) (nz : z ∉ rootSet r)
    (M : RootedModel H (mergedGraph G v z) r (A.erase z) slot) :
    RootedModel H G r A slot where
  bag i := expandBag v z (M.bag i)
  inhabited i := by
    obtain ⟨x,hx⟩ := M.inhabited i
    exact ⟨x,.inl hx⟩
  exclusive := by
    have absent (i) : ¬ M.bag i z := by
      intro a
      rcases M.support i z a with m | m
      · exact (mem_erase.mp m).1 rfl
      exact nz m
    rintro i j x (a | ⟨rfl,a⟩) (b | ⟨e,b⟩)
    · exact M.exclusive a b
    · exact (absent i (e ▸ a)).elim
    · exact (absent j b).elim
    · exact M.exclusive a b
  connected := by
    intro i x y hx hy
    obtain ⟨a,ha,pa⟩ := reachOld adj hx
    obtain ⟨b,hb,pb⟩ := reachOld adj hy
    exact (pa.trans (expandWalk adj (M.connected ha hb))).trans pb.reverse
  contact := by
    intro i j hij
    obtain ⟨x,y,hx,hy,e⟩ := M.contact hij
    rcases e.2.2.2 with old | ⟨eq,newEdge⟩ | ⟨eq,newEdge⟩
    · exact ⟨x,y,.inl hx,.inl hy,old⟩
    · exact ⟨z,y,.inr ⟨rfl,(congrArg (M.bag i) eq).mp hx⟩,.inl hy,newEdge⟩
    · exact ⟨x,z,.inl hx,.inr ⟨rfl,(congrArg (M.bag j) eq).mp hy⟩,newEdge.symm⟩
  rooted i := .inl (M.rooted i)
  support := by
    rintro i x (a | ⟨rfl,_⟩)
    · exact (M.support i x a).imp_left fun m => (mem_erase.mp m).2
    · exact .inl hz

/-- Translate the doubled count of §2 into Paper 1's signed density.
Restriction makes the external neighbours of an interior vertex precisely
its neighbours among the roots. -/
theorem density_restrict (G : Graph) (A K : Finset (Fin G.n)) (sep : Disjoint A K) :
    twiceDensity G.graph A K = 2 * density (restrictTo G (A ∪ K)) A := by
  classical
  let J := restrictTo G (A ∪ K)
  have term (x) (hx : x ∈ A) : J.deg x + (J.neighbours x \ A).card =
      (nbr G.graph A x).card + ((nbr G.graph K x).card + (nbr G.graph K x).card) := by
    have total : J.neighbours x = nbr G.graph A x ∪ nbr G.graph K x := by
      ext y
      rw [mem_neighbours]
      change (G.graph.Adj x y ∧ x ∈ A ∪ K ∧ y ∈ A ∪ K) ↔ _
      simp only [mem_union,nbr,mem_filter]
      constructor
      · rintro ⟨e,_,a | k⟩
        · exact Or.inl ⟨a,e⟩
        · exact Or.inr ⟨k,e⟩
      · rintro (⟨a,e⟩ | ⟨k,e⟩)
        · exact ⟨e,Or.inl hx,Or.inl a⟩
        · exact ⟨e,Or.inl hx,Or.inr k⟩
    have extn : J.neighbours x \ A = nbr G.graph K x := by
      ext y
      rw [total,mem_sdiff,mem_union]
      constructor
      · rintro ⟨a | k,n⟩
        · exact (n (mem_filter.mp a).1).elim
        exact k
      · intro k
        exact ⟨Or.inr k,fun a => disjoint_left.mp sep a (mem_filter.mp k).1⟩
    have dis : Disjoint (nbr G.graph A x) (nbr G.graph K x) :=
      sep.mono (filter_subset _ _) (filter_subset _ _)
    rw [extn, ← card_neighbours, total, card_union_of_disjoint dis, Nat.add_assoc]
  have count := LowSide.double_incident J A
  rw [sum_congr rfl term, sum_add_distrib, sum_add_distrib, swap_count G.graph A K] at count
  change twiceDensity G.graph A K = 2 * density J A
  unfold twiceDensity density
  omega

private theorem boundary_lower {V : Type*} (L : SimpleGraph V) (E K : Finset V)
    (five : FiveOutside L E K) (Z W : Finset V) (sub : Z ⊆ E) (ne : Z.Nonempty)
    (cover : ∀ x, (x ∈ E ∨ x ∈ K) → x ∉ Z → (∃ y ∈ Z, L.Adj y x) → x ∈ W) :
    5 ≤ W.card := by
  classical
  apply (five Z sub ne).trans
  apply card_le_card
  intro x hx
  obtain ⟨m,a⟩ := mem_filter.mp hx
  obtain ⟨inside,out⟩ := mem_sdiff.mp m
  exact cover x (mem_union.mp inside) out a

/-- Expansion in the reduced side is sufficient for the 4-lightness input. -/
theorem light_of_five (G : Graph) (A K : Finset (Fin G.n))
    (five : FiveOutside G.graph A K) : Light (restrictTo G (A ∪ K)) A := by
  intro Z sub small
  by_cases empty : Z = ∅
  · subst Z
    simp [density, Graph.incident, incidentCount, incidentEdges]
  have enough := boundary_lower G.graph A K five Z ((restrictTo G (A ∪ K)).boundary Z)
    sub (nonempty_iff_ne_empty.mpr empty) (by
      rintro x inside out ⟨y,hy,e⟩
      exact (mem_vertexBoundary _ _ _).mpr
        ⟨out,y,hy,e,mem_union_left _ (sub hy),mem_union.mpr inside⟩)
  exact (Nat.not_succ_le_self 4 (enough.trans small)).elim

theorem eight_of_five (targets : RootedTargets) (sep : Disjoint A (rootSet r))
    (five : FiveOutside G.graph A (rootSet r)) (d : 10 ≤ twiceDensity G.graph A (rootSet r))
    (T : SimpleGraph (Fin 5)) (size : edgeCount T ≤ 8) :
    Nonempty (RootedModel T G r A id) := by
  rw [density_restrict G A _ sep] at d
  obtain ⟨M⟩ := eight_contacts targets (restrictTo G (A ∪ rootSet r)) r A
    (restrictedSide sep) (light_of_five G A _ five) (by omega) T size
  exact ⟨liftRestricted M⟩

/-- Under the end hypotheses, any eight specified pairs of the five terminals
can be supplied in the original graph. The five-root theorem is explicit. -/
theorem eight_on_end (targets : RootedTargets) (G : Graph) (r : Fin 5 ↪ Fin G.n)
    (E : Finset (Fin G.n)) (a b : Fin G.n) (sep : Disjoint E (rootSet r))
    (ab : a ≠ b) (ae : a ∉ E) (be : b ∉ E) (ak : a ∉ rootSet r) (bk : b ∉ rootSet r)
    (large : 6 ≤ E.card) (bound : EndBoundary G.graph E (rootSet r ∪ {a,b}))
    (eight : ∀ x ∈ E, 8 ≤ (nbr G.graph (E ∪ rootSet r ∪ {a,b}) x).card)
    (degrees : ∃ w, ∀ c ∈ E, c ≠ w → 9 ≤ (nbr G.graph (E ∪ rootSet r ∪ {a,b}) c).card)
    (cap : ∀ c ∈ E, ∀ d ∈ E, G.graph.Adj c d →
      ∀ S : Finset (Fin G.n), (∀ x ∈ S, G.graph.Adj c x ∧ G.graph.Adj d x) → S.card ≤ 4)
    (limit : TripleLimit G.graph E a b)
    (T : SimpleGraph (Fin 5)) (size : edgeCount T ≤ 8) :
    Nonempty (RootedModel T G r E id) := by
  have ready := prepare_end G.graph E (rootSet r) a b (roots_card r) sep ab ae be ak bk large
  have eq : (fun x y : Fin G.n => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin G.n)) := Subsingleton.elim _ _
  simp only [eq] at ready
  rcases ready bound eight degrees cap limit with ⟨five,d⟩ | ⟨u,_,x,hx,edge,five,d⟩
  · exact eight_of_five targets sep five d T size
  · obtain ⟨M⟩ := eight_of_five (G := mergedGraph G u x) (r := r)
      targets (sep.mono_left (erase_subset x E)) five d T size
    exact ⟨liftMerge edge hx (disjoint_left.mp sep hx) M⟩

#print axioms liftMerge
#print axioms density_restrict
#print axioms eight_on_end

end SevenColour.EndCount
