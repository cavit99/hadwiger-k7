import SevenColour.CutDensity

/-! Glue two labelled models along common terminals. All requested
contacts and original edges can be combined in one clique minor. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation Finset

variable {G : Graph} {A B S : Finset (Fin G.n)}
  {r s : Fin 5 ↪ Fin G.n} {T U : SimpleGraph (Fin 5)}

def supplied {V : Type} (r : Fin 5 ↪ V) (T : SimpleGraph (Fin 5)) (x y : V) : Prop :=
  ∃ i j, r i = x ∧ r j = y ∧ T.Adj i j

theorem supplied.symm {V : Type} {r : Fin 5 ↪ V} {x y : V} (h : supplied r T x y) :
    supplied r T y x := by
  obtain ⟨i,j,a,b,e⟩ := h
  exact ⟨j,i,b,a,e.symm⟩

private def part (M : RootedModel T G r A id) (x z : Fin G.n) : Prop :=
  ∃ i, r i = x ∧ M.bag i z

private theorem own (M : RootedModel T G r A id) {x z} (p : part M x z) :
    z ∈ A ∨ z = x := by
  obtain ⟨i,rfl,m⟩ := p
  rcases M.support _ _ m with a | k
  · exact Or.inl a
  obtain ⟨j,rfl⟩ := (mem_roots _ _).mp k
  exact Or.inr (congrArg r (M.exclusive (M.rooted j) m))

private theorem same (M : RootedModel T G r A id) {x y z} (p : part M x z) (q : part M y z) :
    x = y := by
  obtain ⟨i,rfl,m⟩ := p
  obtain ⟨j,rfl,n⟩ := q
  exact congrArg r (M.exclusive m n)

private theorem to_base (M : RootedModel T G r A id) {x z} (p : part M x z) :
    Within G.graph (part M x) z x := by
  obtain ⟨i,rfl,m⟩ := p
  exact (M.connected m (M.rooted i)).mono fun _ h => ⟨i,rfl,h⟩

private theorem hit_parts (M : RootedModel T G r A id) {x y} (p : supplied r T x y) :
    ∃ u v, part M x u ∧ part M y v ∧ G.graph.Adj u v := by
  obtain ⟨i,j,rfl,rfl,e⟩ := p
  obtain ⟨u,v,a,b,adj⟩ := M.contact e
  exact ⟨u,v,⟨i,rfl,a⟩,⟨j,rfl,b⟩,adj⟩

theorem glue_labels (M : RootedModel T G r A id) (N : RootedModel U G s B id)
    (size : S.card = 7) (ab : Disjoint A B) (aa : Disjoint A S) (bb : Disjoint B S)
    (cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.graph.Adj x y ∨ supplied r T x y ∨ supplied s U x y) :
    IsMinor K7 G.graph := by
  let e : Fin 7 ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using size : Fintype.card ↥S = 7)).symm
  let f (i : Fin 7) := (e i).val
  have fs (i) : f i ∈ S := (e i).property
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let P (i : Fin 7) (x : Fin G.n) := x = f i ∨ part M (f i) x ∨ part N (f i) x
  have root (i) : P i (f i) := .inl rfl
  have base (i) (x) (p : P i x) : Within G.graph (P i) x (f i) := by
    rcases p with rfl | a | b
    · exact .refl (root i)
    · exact (to_base M a).mono fun _ t => .inr (.inl t)
    exact (to_base N b).mono fun _ t => .inr (.inr t)
  have atLabel (i) (x) (p : P i x) (xs : x ∈ S) : x = f i := by
    rcases p with h | a | b
    · exact h
    · exact (own M a).resolve_left fun m => disjoint_left.mp aa m xs
    exact (own N b).resolve_left fun m => disjoint_left.mp bb m xs
  refine ⟨{
    bag := P
    inhabited := fun i => ⟨f i,root i⟩
    exclusive := ?_
    connected := ?_
    contact := ?_ }⟩
  · intro i j x p q
    apply inj
    by_cases xs : x ∈ S
    · exact (atLabel _ _ p xs).symm.trans (atLabel _ _ q xs)
    have neq (k) : x ≠ f k := ne_of_mem_of_not_mem (fs k) xs |>.symm
    rcases Or.resolve_left p (neq i) with a | a <;>
      rcases Or.resolve_left q (neq j) with b | b
    · exact same M a b
    · exact (disjoint_left.mp ab ((own M a).resolve_right (neq i))
        ((own N b).resolve_right (neq j))).elim
    · exact (disjoint_left.mp ab ((own M b).resolve_right (neq j))
        ((own N a).resolve_right (neq i))).elim
    exact same N a b
  · intro i x y a b
    exact (base i x a).trans (base i y b).reverse
  · intro i j ij
    rcases cover _ (fs i) _ (fs j) (inj.ne ij) with edge | a | b
    · exact ⟨f i,f j,root i,root j,edge⟩
    · obtain ⟨x,y,p,q,adj⟩ := hit_parts M a
      exact ⟨x,y,.inr (.inl p),.inr (.inl q),adj⟩
    obtain ⟨x,y,p,q,adj⟩ := hit_parts N b
    exact ⟨x,y,.inr (.inr p),.inr (.inr q),adj⟩

/-- Request all seven pairs incident with either of the two exclusive
labels. The bound by eight uses two stars and permits their overlap. -/
def doubleStar (i j : Fin 5) : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u = i ∨ v = i ∨ u = j ∨ v = j)
  symm := by
    rintro u v ⟨n,p⟩
    refine ⟨n.symm,?_⟩
    rcases p with a | a | a | a
    · exact .inr (.inl a)
    · exact .inl a
    · exact .inr (.inr (.inr a))
    exact .inr (.inr (.inl a))
  loopless := fun _ h => h.1 rfl

theorem doubleStar_size (i j : Fin 5) : edgeCount (doubleStar i j) ≤ 8 := by
  classical
  let star (a : Fin 5) := (univ.erase a).image fun b => s(a,b)
  have small (a) : (star a).card ≤ 4 := by
    apply le_trans card_image_le
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have incl : (doubleStar i j).edgeFinset ⊆ star i ∪ star j := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro m
      obtain ⟨n,p⟩ := SimpleGraph.mem_edgeFinset.mp m
      have xy : s(y,x) = s(x,y) := Sym2.eq_swap
      rcases p with rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_image.mpr ⟨y,mem_erase.mpr ⟨n.symm,mem_univ _⟩,rfl⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨n,mem_univ _⟩,xy⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨y,mem_erase.mpr ⟨n.symm,mem_univ _⟩,rfl⟩)
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨n,mem_univ _⟩,xy⟩)
  unfold edgeCount
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  exact ((card_le_card incl).trans (card_union_le _ _)).trans (Nat.add_le_add (small i) (small j))

theorem labels_for {V : Type} (K : Finset V) (size : K.card = 5) :
    ∃ r : Fin 5 ↪ V, ∀ x, x ∈ K ↔ ∃ i, r i = x := by
  let e : Fin 5 ≃ ↥K := (Fintype.equivFinOfCardEq (by simpa using size : Fintype.card ↥K = 5)).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype (· ∈ K)),?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  rintro ⟨i,rfl⟩
  exact (e i).property

theorem label_set (G : Graph) (K : Finset (Fin G.n)) (size : K.card = 5) :
    ∃ r : Fin 5 ↪ Fin G.n, rootSet (G := G) r = K := by
  obtain ⟨r,all⟩ := labels_for K size
  exact ⟨r,Finset.ext fun x => (mem_roots r x).trans (all x).symm⟩

#print axioms glue_labels
#print axioms doubleStar_size

end SevenColour.EndCount
