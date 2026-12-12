import SevenColour.CutGlue

/-! A seven-cut contains no four-cycle. Fix a diagonal P to omit.
One side supplies all ten pairs on S minus P. The other supplies only
the seven pairs incident with P on S minus the other diagonal Q. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation Finset

variable {G : Graph} {A B S P Q : Finset (Fin G.n)}

private theorem square_glue {r s : Fin 5 ↪ Fin G.n} {i j : Fin 5}
    (M : RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id)
    (N : RootedModel (doubleStar i j) G s B id)
    (size : S.card = 7) (ab : Disjoint A B) (aa : Disjoint A S) (bb : Disjoint B S)
    (kr : rootSet r = S \ P) (ks : rootSet s = S \ Q)
    (labels : P = {s i,s j}) (dis : Disjoint P Q)
    (cross : ∀ x ∈ P, ∀ y ∈ Q, G.graph.Adj x y) : IsMinor K7 G.graph := by
  have star (x) (hx : x ∈ S) (xp : x ∈ P) (y) (hy : y ∈ S) (ne : x ≠ y) :
      G.graph.Adj x y ∨ supplied s (doubleStar i j) x y := by
    by_cases yq : y ∈ Q
    · exact Or.inl (cross x xp y yq)
    have a : x ∈ rootSet s := ks.symm ▸ mem_sdiff.mpr ⟨hx,disjoint_left.mp dis xp⟩
    have b : y ∈ rootSet s := ks.symm ▸ mem_sdiff.mpr ⟨hy,yq⟩
    obtain ⟨u,rfl⟩ := (mem_roots _ _).mp a
    obtain ⟨v,rfl⟩ := (mem_roots _ _).mp b
    rw [labels,mem_insert,mem_singleton] at xp
    refine Or.inr ⟨u,v,rfl,rfl,fun eq => ne (congrArg s eq),?_⟩
    exact xp.elim (fun e => Or.inl (s.injective e))
      (fun e => Or.inr (Or.inr (Or.inl (s.injective e))))
  apply glue_labels M N size ab aa bb
  intro x hx y hy ne
  by_cases xp : x ∈ P
  · exact (star x hx xp y hy ne).imp_right Or.inr
  by_cases yp : y ∈ P
  · rcases star y hy yp x hx ne.symm with adj | m
    · exact .inl adj.symm
    exact .inr (.inr m.symm)
  have a : x ∈ rootSet r := kr.symm ▸ mem_sdiff.mpr ⟨hx,xp⟩
  have c : y ∈ rootSet r := kr.symm ▸ mem_sdiff.mpr ⟨hy,yp⟩
  obtain ⟨u,rfl⟩ := (mem_roots _ _).mp a
  obtain ⟨v,rfl⟩ := (mem_roots _ _).mp c
  exact .inr (.inl ⟨u,v,rfl,rfl,show u ≠ v from fun eq => ne (congrArg r eq)⟩)

/-- The diagonals P and Q are disjoint pairs. They need not be independent. -/
theorem no_square_on_seven_cut (targets : RootedTargets) (conn : KConnected 7 G)
    (b : InitialBounds G) (free : ¬ IsMinor K7 G.graph)
    (side : SevenSide G A) (ps : P ⊆ G.boundary A) (qs : Q ⊆ G.boundary A)
    (p : P.card = 2) (q : Q.card = 2) (dis : Disjoint P Q)
    (cross : ∀ x ∈ P, ∀ y ∈ Q, G.graph.Adj x y) : False := by
  let S := G.boundary A
  let B := opposite G A
  obtain ⟨other,eq⟩ := opposite_side conn side
  obtain ⟨r,kr⟩ := label_set G (S \ P) (by unfold S; rw [card_sdiff ps,side.order,p])
  obtain ⟨s,ks⟩ := label_set G (S \ Q) (by unfold S; rw [card_sdiff qs,side.order,q])
  have rs : rootSet r ⊆ S := by rw [kr]; exact sdiff_subset
  have ss : rootSet s ⊆ S := by rw [ks]; exact sdiff_subset
  have pair : P ⊆ rootSet s := by
    rw [ks]
    exact fun x m => mem_sdiff.mpr ⟨ps m,disjoint_left.mp dis m⟩
  obtain ⟨x,y,_,xy⟩ := card_eq_two.mp p
  have xp : x ∈ P := by rw [xy]; simp
  have yp : y ∈ P := by rw [xy]; simp
  obtain ⟨i,rfl⟩ := (mem_roots _ _).mp (pair xp)
  obtain ⟨j,rfl⟩ := (mem_roots _ _).mp (pair yp)
  have ab : Disjoint A B := (sep_opposite G A).1
  have aa : Disjoint A S := disjoint_boundary (Subset.refl _)
  have bb : Disjoint B S := disjoint_boundary (G := G) (A := B) (by unfold B S; rw [eq])
  have dense := dense_of_targets targets
  apply free
  rcases one_clique targets conn b side r rs with ⟨⟨M⟩⟩ | ⟨⟨M⟩⟩
  · obtain ⟨N⟩ := seven_cut_contacts targets dense conn b free B other s
      (by unfold B; rw [eq]; exact ss) _ (doubleStar_size i j)
    exact square_glue M N side.order ab aa bb kr ks xy dis cross
  · obtain ⟨N⟩ := seven_cut_contacts targets dense conn b free A side s ss _ (doubleStar_size i j)
    exact square_glue M N side.order ab.symm bb aa kr ks xy dis cross

/-- The other conclusion of §2 with the same external inputs. -/
theorem eight_contacts_on_seven_cut (targets : RootedTargets) (conn : KConnected 7 G)
    (b : InitialBounds G) (free : ¬ IsMinor K7 G.graph)
    (side : SevenSide G A) (r : Fin 5 ↪ Fin G.n) (rs : rootSet r ⊆ G.boundary A)
    (T : SimpleGraph (Fin 5)) (size : edgeCount T ≤ 8) :
    Nonempty (RootedModel T G r A id) :=
  seven_cut_contacts targets (dense_of_targets targets) conn b free A side r rs T size

#print axioms no_square_on_seven_cut
#print axioms eight_contacts_on_seven_cut

end SevenColour.EndCount
