import SevenColour.OpponentDummy

namespace SevenColour.Opponents
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Triple Finset

variable {n : ℕ} {H L : SimpleGraph (Fin n)} {D M F A W : Finset (Fin n)}

def Whole (H : SimpleGraph (Fin n)) (D M : Finset (Fin n)) :=
  ∀ X ⊆ (D ∪ M)ᶜ, X.Nonempty →
    (∀ x ∈ X, ∀ y ∈ (D ∪ M)ᶜ, H.Adj x y → y ∈ X) → (D ∪ M)ᶜ ⊆ X

/-- Completing the whole boundary preserves connectivity off any
reserved set of roots. -/
theorem Whole.step (whole : Whole H D M) (allowed : A ⊆ (D ∪ M)ᶜ) :
    Whole (completeAt ⟨n,H⟩ D A).graph (D ∪ A) M := by
  intro X sub ne closed
  have split (y) : y ∈ (D ∪ A ∪ M)ᶜ ↔ y ∈ (D ∪ M)ᶜ ∧ y ∉ A := by
    simp only [mem_compl,mem_union,not_or]; tauto
  have old : X ⊆ (D ∪ M)ᶜ := fun _ h => ((split _).mp (sub h)).1
  have avoid (x) (m : x ∈ X) := ((split _).mp (sub m)).2
  have keep (x) (m : x ∈ X) (y) (t : y ∈ (D ∪ M)ᶜ) (a : y ∉ A) (e : H.Adj x y) :
      y ∈ X := closed _ m _ ((split _).mpr ⟨t,a⟩) ⟨avoid x m,a,Or.inl e⟩
  by_cases meets : ∃ x ∈ X, ∃ a ∈ A, H.Adj x a
  · obtain ⟨x,m,a,ma,xa⟩ := meets
    have rim (u) (t : u ∈ (D ∪ M)ᶜ) (out : u ∉ A) (v) (mv : v ∈ A) (e : H.Adj u v) :
        u ∈ (Graph.mk n H).boundary A \ D :=
      mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨out,v,mv,e.symm⟩,
        fun d => mem_compl.mp t (mem_union_left _ d)⟩
    have cover : (D ∪ M)ᶜ ⊆ X ∪ A := by
      apply whole _ (union_subset old allowed) (ne.mono subset_union_left)
      intro u mu y t e
      by_cases ya : y ∈ A
      · exact mem_union_right _ ya
      apply mem_union_left
      rcases mem_union.mp mu with b | b
      · exact keep _ b _ t ya e
      by_cases eq : x = y
      · exact eq ▸ m
      exact closed x m y ((split _).mpr ⟨t,ya⟩) ⟨avoid x m,ya,Or.inr
        ⟨rim x (old m) (avoid x m) a ma xa,rim y t ya u b e.symm,eq⟩⟩
    intro y t
    obtain ⟨o,b⟩ := (split _).mp t
    exact (mem_union.mp (cover o)).resolve_right b
  have cover := whole X old ne (fun x m y t e =>
    keep x m y t (fun a => meets ⟨x,m,y,a,e⟩) e)
  exact fun _ m => cover ((split _).mp m).1

theorem whole_after (past : Completions W H D L F) (sub : M ⊆ W) (whole : Whole H D M) :
    Whole L F M := by
  induction past with
  | stop => exact whole
  | more p _ ih =>
    apply ih
    apply whole.step
    intro x m
    obtain ⟨a,b⟩ := mem_sdiff.mp (p.allowed m)
    exact mem_compl.mpr fun t => (mem_union.mp t).elim (mem_compl.mp a) (fun n => b (sub n))

variable {G : Graph} {e : Pair G} {T : Finset (Pair G)} {J : SimpleGraph (Fin G.n)}

theorem Situation.whole (s : Situation G e T J) : Whole J (removed G e T) (heads G T) := by
  unfold Whole
  rw [← zone_eq]
  intro X sub ne closed
  have dis : Disjoint X (zone G e T) := disjoint_left.mpr fun _ a => mem_compl.mp (sub a)
  have bd : G.boundary X ⊆ zone G e T := by
    intro y m
    obtain ⟨out,x,mx,xy⟩ := (mem_vertexBoundary _ _ _).mp m
    by_contra b
    have xn : x ∉ tips G T := fun h => disjoint_left.mp dis mx (mem_union_right _ h)
    have yn : y ∉ tips G T := fun h => b (mem_union_right _ h)
    exact out (closed x mx y (mem_compl.mpr b) ((s.fold.same xn yn).mpr xy))
  exact (s.connected X dis ne bd).ge

#print axioms whole_after
#print axioms Situation.whole

structure Stage (G : Graph) (e : Pair G) (T : Finset (Pair G)) (J L : SimpleGraph (Fin G.n))
    (F : Finset (Fin G.n)) : Prop where
  past : Completions (roots G e T) J (removed G e T) L F
  free : ¬IsMinor K7 L
  base : (4 * Fᶜ.card ≤ (restrictTo ⟨G.n,L⟩ Fᶜ).edges + 10) ∨
    (∀ x ∈ heads G T, ∀ y ∈ heads G T, x ≠ y → L.Adj x y)
  history : ∀ v ∈ (F ∪ heads G T)ᶜ,
    (∀ w ∈ (removed G e T)ᶜ, J.Adj v w → w ∈ Fᶜ) ∨
    ((∀ w ∈ heads G T, L.Adj v w) ∧
      ∀ B, Piece ⟨G.n,L⟩ F (roots G e T) B → v ∉ B)

section
variable {K : SimpleGraph (Fin G.n)} {S B : Finset (Fin G.n)}

theorem Situation.start (s : Situation G e T J) : Stage G e T J J (removed G e T) :=
  ⟨.stop _ _,s.fold.free,Or.inl (s.fan.initial_total s.three s.fold s.facts),
    fun _ _ => Or.inl fun _ m _ => m⟩

theorem Situation.step (s : Situation G e T J) (st : Stage G e T J K S)
    (p : MaximalPiece ⟨G.n,K⟩ S (roots G e T) B) (two : 2 ≤ B.card) :
    Stage G e T J (completeAt ⟨G.n,K⟩ S B).graph (S ∪ B) := by
  obtain ⟨old,eq,_⟩ := st.past.original p.toPiece
  obtain ⟨u,_,bd⟩ := s.piece B old
  let R := (Graph.mk G.n K).boundary B \ S
  have inc : heads G T ⊆ R := by unfold R; rw [eq,bd]; exact subset_insert _ _
  have out (w) (m : w ∈ R) := ((mem_vertexBoundary _ _ _).mp (mem_sdiff.mp m).1).1
  have fresh (v) (a : v ∈ R) (w) (b : w ∈ R) (ne : v ≠ w) :
      (completeAt ⟨G.n,K⟩ S B).graph.Adj v w := ⟨out _ a,out _ b,Or.inr ⟨a,b,ne⟩⟩
  obtain ⟨lift⟩ := s.replace st.past p.toPiece two
  refine ⟨st.past.append (.more p (.stop _ _)),fun k => st.free (lift.lift k),
    Or.inr (fun _ a _ b => fresh _ (inc a) _ (inc b)),?_⟩
  intro v mv
  have clean := not_or.mp (mt mem_union.mpr (mem_compl.mp mv))
  have vn := not_or.mp (mt mem_union.mpr clean.1)
  by_cases t : v ∈ R
  · exact Or.inr ⟨fun w m => fresh v t w (inc m) (ne_of_mem_of_not_mem m clean.2).symm,
      fun _ q h => disjoint_left.mp (avoid_completed p q) h t⟩
  have prior : v ∈ (S ∪ heads G T)ᶜ :=
    mem_compl.mpr fun m => (mem_union.mp m).elim vn.1 clean.2
  rcases st.history v prior with keep | ⟨see,avoid⟩
  · left
    intro w mw vw
    have ws := mem_compl.mp (keep w mw vw)
    apply mem_compl.mpr
    intro m
    have wb := (mem_union.mp m).resolve_left ws
    have edge := st.past.survive.2 _ vn.1 _ ws vw
    exact t (mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨vn.2,w,wb,edge.symm⟩,vn.1⟩)
  exact Or.inr ⟨fun w m => ⟨vn.2,out _ (inc m),Or.inl (see w m)⟩,
    fun _ q => avoid _ (pull_piece p q).1⟩

theorem Situation.terminal (s : Situation G e T J) :
    ∃ K S, Stage G e T J K S ∧ ∀ B, Piece ⟨G.n,K⟩ S (roots G e T) B → B.card ≤ 1 := by
  classical
  let sizes := univ.filter fun D : Finset (Fin G.n) => ∃ H, Stage G e T J H D
  have start : (removed G e T) ∈ sizes := mem_filter.mpr ⟨mem_univ _,J,s.start⟩
  obtain ⟨S,m,maxi⟩ := sizes.exists_max_image card ⟨_,start⟩
  obtain ⟨K,st⟩ := (mem_filter.mp m).2
  refine ⟨K,S,st,?_⟩
  intro B q
  by_contra! big
  let pieces := univ.filter fun X => Piece ⟨G.n,K⟩ S (roots G e T) X ∧ B ⊆ X
  have b : B ∈ pieces := mem_filter.mpr ⟨mem_univ _,q,Subset.refl _⟩
  obtain ⟨A,ma,large⟩ := pieces.exists_max_image card ⟨_,b⟩
  obtain ⟨a,sub⟩ := (mem_filter.mp ma).2
  have p : MaximalPiece ⟨G.n,K⟩ S (roots G e T) A :=
    ⟨a,fun U u au => (eq_of_subset_of_card_le au
      (large _ (mem_filter.mpr ⟨mem_univ _,u,sub.trans au⟩))).symm⟩
  have two : 2 ≤ A.card := big.trans_le (card_le_card sub)
  have next := s.step st p two
  have le := maxi (S ∪ A) (mem_filter.mpr ⟨mem_univ _,_,next⟩)
  have dis : Disjoint S A := disjoint_left.mpr fun _ x y => mem_compl.mp (mem_sdiff.mp (a.allowed y)).1 x
  rw [card_union_of_disjoint dis] at le
  omega
end

#print axioms Situation.terminal
end SevenColour.Opponents
