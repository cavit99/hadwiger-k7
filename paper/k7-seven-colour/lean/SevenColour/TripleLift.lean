import SevenColour.TripleCompletion

/-! Realise each filled clique through the removed interior. The isolated
names left by a completion have empty replacement bags. All vertices used
for an actual contact have nonempty replacement bags. -/

namespace SevenColour.Triple

open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

section Replacement

variable {V : Type} {J H : SimpleGraph V}

/-- A minor map that may omit isolated vertices of its domain. -/
structure Replacement (J H : SimpleGraph V) where
  bag : V → V → Prop
  exclusive : ∀ {u v x}, bag u x → bag v x → u = v
  connected : ∀ {u x y}, bag u x → bag u y → Within H (bag u) x y
  contact : ∀ {u v}, J.Adj u v → ∃ x y, bag u x ∧ bag v y ∧ H.Adj x y

private theorem Replacement.walk (M : Replacement J H) {S : V → Prop} {u v : V}
    (p : Within J S u v) {a b} (ha : M.bag u a) (hb : M.bag v b) :
    Within H (fun x => ∃ j, S j ∧ M.bag j x) a b := by
  induction p generalizing a b with
  | refl h => exact (M.connected ha hb).mono (fun _ m => ⟨_,h,m⟩)
  | step _ e h ih =>
    obtain ⟨x,y,hx,hy,edge⟩ := M.contact e
    exact ((ih ha hx).step edge ⟨_,h,hy⟩).trans
      ((M.connected hy hb).mono fun _ m => ⟨_,h,m⟩)

theorem Replacement.lift (M : Replacement J H) (model : IsMinor K7 J) : IsMinor K7 H := by
  obtain ⟨N⟩ := model
  let B (i : Fin 7) (x : V) := ∃ j, N.bag i j ∧ M.bag j x
  have contact (i j) (e : K7.Adj i j) : ∃ x y, B i x ∧ B j y ∧ H.Adj x y := by
    obtain ⟨a,b,ma,mb,edge⟩ := N.contact e
    obtain ⟨x,y,hx,hy,c⟩ := M.contact edge
    exact ⟨x,y,⟨a,ma,hx⟩,⟨b,mb,hy⟩,c⟩
  refine ⟨{
    bag := B
    inhabited := ?_
    exclusive := ?_
    connected := ?_
    contact := fun {i j} e => contact i j e }⟩
  · intro i
    have someEdge : ∃ j, K7.Adj i j := by
      by_cases h : i = 0
      · subst i; exact ⟨1,by decide⟩
      exact ⟨0,h⟩
    obtain ⟨j,e⟩ := someEdge
    obtain ⟨x,_,hx,_⟩ := contact i j e
    exact ⟨x,hx⟩
  · rintro i j x ⟨a,ma,hx⟩ ⟨b,mb,hy⟩
    exact N.exclusive ma ((M.exclusive hx hy).symm ▸ mb)
  · rintro i x y ⟨a,ma,hx⟩ ⟨b,mb,hy⟩
    exact M.walk (N.connected ma mb) hx hy

end Replacement

/-- A four-clique on all but the dummy label. -/
def fourLabels (k : Fin 5) : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ i ≠ k ∧ j ≠ k
  symm := fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := fun _ h => h.1 rfl

theorem four_size (k : Fin 5) : edgeCount (fourLabels k) ≤ 8 := by
  classical
  let T := fourLabels k
  have zero : T.degree k = 0 := by
    rw [SimpleGraph.degree_eq_zero_iff_not_mem_support]
    rintro ⟨x,h⟩
    exact h.2.1 rfl
  have few (i) (_ : i ∈ (univ : Finset (Fin 5)).erase k) : T.degree i ≤ 4 := by
    have b := T.degree_lt_card_verts i
    rw [Fintype.card_fin] at b
    omega
  have b := sum_le_sum few
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  have count := T.sum_degrees_eq_twice_card_edges
  rw [← sum_erase_add _ _ (mem_univ k),zero] at count
  change Nat.card T.edgeSet ≤ 8
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  omega

private theorem walk_kept {V : Type} {G H : SimpleGraph V} {B C : V → Prop}
    {x y : V} (w : Within G B x y) (sub : ∀ a, B a → C a)
    (keep : ∀ u, B u → ∀ v, B v → G.Adj u v → H.Adj u v) :
    Within H C x y := by
  induction w with
  | refl h => exact .refl (sub _ h)
  | step p e m ih => exact ih.step (keep _ p.finish _ m e) (sub _ m)

variable {G : Graph} {A D : Finset (Fin G.n)}

private theorem nonDummy {r : Fin 5 ↪ Fin G.n} {k : Fin 5}
    (M : RootedModel (fourLabels k) G r A id) (i) {x} (m : M.bag i x) :
    x ∈ A ∨ x = r i := by
  rcases M.support _ _ m with a | b
  · exact Or.inl a
  obtain ⟨j,rfl⟩ := (mem_roots _ _).mp b
  exact Or.inr (congrArg r (M.exclusive (M.rooted j) m))

/-- A model for R in the original graph still works if intervening
completions have kept all edges between available vertices. -/
theorem realize (J : SimpleGraph (Fin G.n)) (a : A ⊆ Dᶜ)
    (kept : ∀ x ∉ D, ∀ y ∉ D, G.graph.Adj x y → J.Adj x y)
    (r : Fin 5 ↪ Fin G.n) (k : Fin 5)
    (labels : ∀ u, u ∈ (Graph.mk G.n J).boundary A \ D ↔ ∃ i, r i = u ∧ i ≠ k)
    (M : RootedModel (fourLabels k) G r A id) :
    Nonempty (Replacement (completeAt ⟨G.n,J⟩ D A).graph J) := by
  let B (u x : Fin G.n) := u ∉ A ∧ (x = u ∨ ∃ i, r i = u ∧ i ≠ k ∧ M.bag i x)
  have root (u) (ua : u ∉ A) : B u u := ⟨ua,Or.inl rfl⟩
  have loc (u x) (h : B u x) : x ∈ A ∨ x = u := by
    rcases h.2 with eq | ⟨i,rfl,_,m⟩
    · exact Or.inr eq
    exact nonDummy M i m
  have alive (i) (ik : i ≠ k) (x) (m : M.bag i x) : x ∉ D := by
    rcases nonDummy M i m with t | rfl
    · exact mem_compl.mp (a t)
    exact (mem_sdiff.mp ((labels _).mpr ⟨i,rfl,ik⟩)).2
  have link (u x) (h : B u x) : Within J (B u) x u := by
    obtain ⟨outside,eq | ⟨i,rfl,ik,m⟩⟩ := h
    · rw [eq]; exact .refl (root _ outside)
    apply walk_kept (M.connected m (M.rooted i))
    · exact fun z hz => ⟨outside,Or.inr ⟨i,rfl,ik,hz⟩⟩
    exact fun y hy z hz => kept y (alive i ik y hy) z (alive i ik z hz)
  refine ⟨{
    bag := B
    exclusive := ?_
    connected := ?_
    contact := ?_ }⟩
  · intro u v x h g
    by_cases xa : x ∈ A
    · have pick (t) (b : B t x) : ∃ i, r i = t ∧ i ≠ k ∧ M.bag i x :=
        b.2.resolve_left (ne_of_mem_of_not_mem xa b.1)
      obtain ⟨i,rfl,_,m⟩ := pick u h
      obtain ⟨j,rfl,_,n⟩ := pick v g
      exact congrArg r (M.exclusive m n)
    exact ((loc _ _ h).resolve_left xa).symm.trans ((loc _ _ g).resolve_left xa)
  · intro u x y h g
    exact (link u x h).trans (link u y g).reverse
  · rintro u v ⟨ua,va,e | ⟨ru,rv,ne⟩⟩
    · exact ⟨u,v,root u ua,root v va,e⟩
    obtain ⟨i,rfl,ik⟩ := (labels _).mp ru
    obtain ⟨j,rfl,jk⟩ := (labels _).mp rv
    obtain ⟨x,y,hx,hy,edge⟩ := M.contact (show (fourLabels k).Adj i j from
      ⟨fun eq => ne (congrArg r eq),ik,jk⟩)
    exact ⟨x,y,⟨ua,Or.inr ⟨i,rfl,ik,hx⟩⟩,⟨va,Or.inr ⟨j,rfl,jk,hy⟩⟩,
      kept x (alive i ik x hx) y (alive j jk y hy) edge⟩

theorem Completions.append {n : ℕ} {J L H : SimpleGraph (Fin n)} {S F U Z : Finset (Fin n)}
    (past : Completions Z J S L F) (next : Completions Z L F H U) :
    Completions Z J S H U := by
  induction past with
  | stop => exact next
  | more p _ ih => exact .more p (ih next)

theorem Completions.survive {n : ℕ} {J H : SimpleGraph (Fin n)} {S F Z : Finset (Fin n)}
    (steps : Completions Z J S H F) :
    S ⊆ F ∧ ∀ x ∉ F, ∀ y ∉ F, J.Adj x y → H.Adj x y := by
  induction steps with
  | stop => exact ⟨Subset.refl _,fun _ _ _ _ e => e⟩
  | more p _ ih =>
    obtain ⟨sub,keep⟩ := ih
    refine ⟨subset_union_left.trans sub,?_⟩
    intro x hx y hy e
    exact keep _ hx _ hy ⟨fun a => hx (sub (mem_union_right _ a)),
      fun a => hy (sub (mem_union_right _ a)),Or.inl e⟩

variable {W F : Finset (Fin G.n)} {J : SimpleGraph (Fin G.n)}

theorem realize_next (facts : SevenCutFacts G) (d : D.card = 3) (w : W.card = 5)
    (wd : W ⊆ Dᶜ) (past : Completions W G.graph D J F)
    (p : MaximalPiece ⟨G.n,J⟩ F W A) :
    Nonempty (Replacement (completeAt ⟨G.n,J⟩ F A).graph J) := by
  obtain ⟨original,eq,_⟩ := past.original p.toPiece
  obtain ⟨side,sub,four⟩ := original.seven facts.conn d w wd
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < D.card by omega)
  let R := G.boundary A \ D
  have ur : u ∉ R := fun m => (mem_sdiff.mp m).2 hu
  have five : (insert u R).card = 5 := by rw [card_insert_of_not_mem ur]; exact congrArg Nat.succ four
  obtain ⟨r,kr⟩ := label_set G (insert u R) five
  have root : u ∈ rootSet r := by rw [kr]; exact mem_insert_self _ _
  obtain ⟨k,hk⟩ := (mem_roots _ _).mp root
  have labels : ∀ t, t ∈ (Graph.mk G.n J).boundary A \ F ↔ ∃ i, r i = t ∧ i ≠ k := by
    intro t
    rw [eq]
    change t ∈ R ↔ _
    constructor
    · intro m
      have tr : t ∈ rootSet r := by rw [kr]; exact mem_insert_of_mem m
      obtain ⟨i,hi⟩ := (mem_roots _ _).mp tr
      refine ⟨i,hi,?_⟩
      intro same
      subst i
      exact ur ((hi.symm.trans hk) ▸ m)
    rintro ⟨i,rfl,ik⟩
    have m : r i ∈ rootSet r := (mem_roots _ _).mpr ⟨i,rfl⟩
    rw [kr] at m
    exact (mem_insert.mp m).resolve_left fun e => ik (r.injective (e.trans hk.symm))
  have rs : rootSet r ⊆ G.boundary A := by
    rw [kr]
    exact insert_subset (sub hu) sdiff_subset
  obtain ⟨M⟩ := facts.contacts A side r rs (fourLabels k) (four_size k)
  exact realize J (p.allowed.trans sdiff_subset) past.survive.2 r k labels M

/-- Any finite sequence of maximal completions preserves K₇ exclusion.
The five-root model at each stage is obtained in the original graph. -/
theorem free_after (facts : SevenCutFacts G) (free : ¬IsMinor K7 G.graph)
    (d : D.card = 3) (w : W.card = 5) (wd : W ⊆ Dᶜ)
    (steps : Completions W G.graph D J F) : ¬ IsMinor K7 J := by
  suffices ∀ (L : SimpleGraph (Fin G.n)) S (H : SimpleGraph (Fin G.n)) U,
      Completions W L S H U → Completions W G.graph D L S →
      ¬ IsMinor K7 L → ¬ IsMinor K7 H from
    this _ _ _ _ steps (.stop _ _) free
  intro L S H U rest
  induction rest with
  | stop => exact fun _ f => f
  | more p tail ih =>
    intro past ex
    obtain ⟨M⟩ := realize_next facts d w wd past p
    exact ih (past.append (.more p (.stop _ _))) (fun m => ex (M.lift m))

#print axioms free_after

end SevenColour.Triple
