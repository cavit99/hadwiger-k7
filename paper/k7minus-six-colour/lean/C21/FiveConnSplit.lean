import C21.FiveConnBase

namespace C21.Graph.FiveConn

open private makeFold Fold Fold.same Fold.n Fold.q Fold.rep Fold.rep_q Fold.fold Fold.section_q Fold.order from C21.EdgeContraction
open private SplitException.forward from C21.SplitException

/-- The first six labels enumerate three pairs, label 6 is the mate of the
merged vertex, and both split ends project to the remaining octahedral label. -/
private def project (i : Fin 9) : Fin 4 × Bool :=
  if h : i.val < 6 then (⟨i.val / 2,by omega⟩,i.val % 2 == 1)
  else (3,decide (i.val ≥ 7))

private theorem project_fibre : ∀ i j : Fin 9, project i = project j →
    i = j ∨ (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) := by decide

/-- A graph whose actual edge contraction is octahedral is a vertex split
in the labels used by the inverse-split theorem. -/
theorem splitOfContraction {G : Graph} {x y : Fin G.n} (edge : G.graph.Adj x y)
    (iso : (edgeContraction edge).graph ≃g crossPolytope) :
    SplitException.IsSplitOfCrossPolytope G := by
  classical
  let F := makeFold G edge.ne
  let m := iso ((Fold.q F) y)
  let auto : (Fin 4 × Bool) ≃ (Fin 4 × Bool) :=
    Equiv.prodCongr (Equiv.swap 3 m.1) (Equiv.swap true m.2)
  have recenter : auto (3,true) = m := by simp [auto]
  let q (i : Fin 9) := iso.symm (auto (project i))
  have q7 : q 7 = (Fold.q F) y := by
    change iso.symm (auto (3,true)) = (Fold.q F) y
    rw [recenter]; exact iso.symm_apply_apply _
  have q8 : q 8 = (Fold.q F) y := q7
  have equal {i j : Fin 9} (eq : q i = q j) :
      i = j ∨ (i = 7 ∧ j = 8) ∨ (i = 8 ∧ j = 7) :=
    project_fibre _ _ (auto.injective (iso.symm.injective eq))
  let f (i : Fin 9) : Fin G.n := if i = 7 then x else (Fold.rep F) (q i)
  have f7 : f 7 = x := by simp [f]
  have f8 : f 8 = y := by simp [f,q8,(Fold.rep_q F) edge.ne.symm]
  have qf (i : Fin 9) : (Fold.q F) (f i) = q i := by
    by_cases h : i = 7
    · subst i; rw [f7,(Fold.fold F),q7]
    · simp [f,h,(Fold.section_q F)]
  have inj : Function.Injective f := by
    intro i j eq
    rcases equal ((qf i).symm.trans ((congrArg (Fold.q F) eq).trans (qf j))) with same|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact same
    · exact (edge.ne (f7.symm.trans (eq.trans f8))).elim
    · exact (edge.ne (f7.symm.trans (eq.symm.trans f8))).elim
  have card : 9 = G.n := by
    have n := Fintype.card_congr iso.toEquiv
    change Fintype.card (Fin (Fold.n F)) = Fintype.card (Fin 4 × Bool) at n
    simp at n
    have := (Fold.order F)
    omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simpa using card⟩)
  have oct {i j : Fin 9} : (edgeContraction edge).graph.Adj (q i) (q j) ↔
      (project i).1 ≠ (project j).1 := by
    rw [← iso.map_rel_iff]
    change (iso (iso.symm _)).1 ≠ (iso (iso.symm _)).1 ↔ _
    simp only [RelIso.apply_symm_apply]
    exact (Equiv.swap 3 m.1).injective.ne_iff
  have outside {i : Fin 9} (hi : i.val < 7) : q i ≠ (Fold.q F) y := by
    intro h
    rcases equal (h.trans q7.symm) with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have unique {i : Fin 9} (hi : i.val < 7) {z : Fin G.n} (hz : (Fold.q F) z = q i) :
      z = f i := by
    rcases (Fold.same F) (hz.trans (qf i).symm) with h | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact h
    · exact (outside hi (hz.symm.trans (Fold.fold F))).elim
    · exact (outside hi hz.symm).elim
  have usual {i j : Fin 9} (hi : i.val < 7) (hj : j.val < 7) :
      G.graph.Adj (f i) (f j) ↔ (project i).1 ≠ (project j).1 := by
    rw [← oct]
    constructor
    · intro adj
      refine ⟨?_,f i,f j,qf i,qf j,adj⟩
      intro eq
      exact adj.ne ((unique hj ((qf i).trans eq)))
    · rintro ⟨_,u,v,hu,hv,uv⟩
      rwa [unique hi hu,unique hj hv] at uv
  have sees {i : Fin 9} (hi : i.val < 7) :
      (G.graph.Adj (f i) x ∨ G.graph.Adj (f i) y) ↔ (project i).1 ≠ (3 : Fin 4) := by
    change _ ↔ (project i).1 ≠ (project 7).1
    rw [← oct,q7]
    constructor
    · rintro (hx|hy)
      · exact ⟨outside hi,f i,x,qf i,(Fold.fold F),hx⟩
      · exact ⟨outside hi,f i,y,qf i,rfl,hy⟩
    · rintro ⟨_,u,v,hu,hv,uv⟩
      rw [unique hi hu] at uv
      rcases (Fold.same F) hv with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact .inr uv
      · exact .inl uv
      · exact .inr uv
  let small (k : Fin 6) : Fin 9 := k.castLE (by decide)
  let X := Finset.univ.filter (fun k : Fin 6 => G.graph.Adj (f (small k)) x)
  let Y := Finset.univ.filter (fun k : Fin 6 => G.graph.Adj (f (small k)) y)
  have first (k : Fin 6) : (project (small k)).1 ≠ (3 : Fin 4) := by
    have hk := k.isLt
    simp [project,small,hk,Fin.ext_iff]
    omega
  have cover : X ∪ Y = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro k
    simpa [X,Y] using (sees (i := small k) (by have := k.isLt; exact Nat.lt_trans this (by decide))).mpr (first k)
  have mate := sees (i := 6) (by decide)
  have nx : ¬G.graph.Adj (f 6) x := fun h => (mate.mp (.inl h)) rfl
  have ny : ¬G.graph.Adj (f 6) y := fun h => (mate.mp (.inr h)) rfl
  have n6 : ¬(6 : Fin 9).val < 6 := by decide
  have n7 : ¬(7 : Fin 9).val < 6 := by decide
  have n8 : ¬(8 : Fin 9).val < 6 := by decide
  have old (i j : Fin 9) (hi : i.val < 7) (hj : j.val < 7) :
      (SplitException.graph X Y).Adj i j ↔ (project i).1 ≠ (project j).1 := by
    change i ≠ j ∧ (SplitException.forward X Y i j ∨ SplitException.forward X Y j i) ↔ _
    by_cases ai : i.val < 6 <;> by_cases aj : j.val < 6
    · simp [SplitException.forward,project,ai,aj,and_iff_right_of_imp,ne_comm]
      exact fun h eq => h (congrArg (fun z : Fin 9 => z.val / 2) eq)
    · have eq : j = 6 := Fin.ext (by omega)
      subst j
      have ne : i ≠ 6 := fun h => by subst i; omega
      simp [SplitException.forward,n6,n7,n8,project,ai,ne,Fin.ext_iff]
      omega
    · have eq : i = 6 := Fin.ext (by omega)
      subst i
      have ne : (6 : Fin 9) ≠ j := fun h => by subst j; omega
      simp [SplitException.forward,n6,n7,n8,project,aj,ne,Fin.ext_iff]
      omega
    · have eq : i = j := Fin.ext (by omega)
      subst j; simp
  have left (i : Fin 9) (hi : i.val < 7) :
      (SplitException.graph X Y).Adj i 7 ↔ G.graph.Adj (f i) x := by
    by_cases ai : i.val < 6
    · have ne : i ≠ 7 := fun h => by subst i; omega
      change i ≠ 7 ∧ (SplitException.forward X Y i 7 ∨ SplitException.forward X Y 7 i) ↔ _
      have ne8 : i ≠ 8 := fun h => by subst i; omega
      simp [SplitException.forward,n7,ai,ne,ne8,X,small]
    · have eq : i = 6 := Fin.ext (by omega)
      subst i; simpa [SplitException.graph,SplitException.forward,n6,n7,n8] using nx
  have right (i : Fin 9) (hi : i.val < 7) :
      (SplitException.graph X Y).Adj i 8 ↔ G.graph.Adj (f i) y := by
    by_cases ai : i.val < 6
    · have ne : i ≠ 8 := fun h => by subst i; omega
      change i ≠ 8 ∧ (SplitException.forward X Y i 8 ∨ SplitException.forward X Y 8 i) ↔ _
      simp [SplitException.forward,n8,ai,ne,Y,small]
    · have eq : i = 6 := Fin.ext (by omega)
      subst i; simpa [SplitException.graph,SplitException.forward,n6,n7,n8] using ny
  have last : (SplitException.graph X Y).Adj 7 8 :=
    ⟨by decide,.inl ⟨rfl,rfl⟩⟩
  refine ⟨X,Y,cover,⟨{toEquiv := e, map_rel_iff' := ?_}⟩⟩
  intro i j
  change G.graph.Adj (f i) (f j) ↔ (SplitException.graph X Y).Adj i j
  have types (i : Fin 9) : i.val < 7 ∨ i = 7 ∨ i = 8 := by
    by_cases h : i.val < 7
    · exact .inl h
    · have := i.isLt
      by_cases k : i.val = 7
      · exact .inr (.inl (Fin.ext k))
      · exact .inr (.inr (Fin.ext (by omega)))
  rcases types i with hi|rfl|rfl <;> rcases types j with hj|rfl|rfl
  · exact (usual hi hj).trans (old i j hi hj).symm
  · rw [f7]; exact (left i hi).symm
  · rw [f8]; exact (right i hi).symm
  · rw [G.graph.adj_comm,(SplitException.graph X Y).adj_comm,f7]; exact (left j hj).symm
  · simp
  · simp [f7,f8,last,edge]
  · rw [G.graph.adj_comm,(SplitException.graph X Y).adj_comm,f8]; exact (right j hj).symm
  · simp [f7,f8,last.symm,edge.symm]
  · simp

theorem notFive {G : Graph} (h : Minimal G) {x y : Fin G.n} (edge : G.graph.Adj x y)
    (few : G.trianglesOn x y ≤ 3) : ¬ KConnected 5 (edgeContraction edge) := by
  obtain ⟨H,rfl,ord,minor,_,count,_⟩ := contractEdgeWithCutLift edge h.five
  intro conn
  have den := h.dense
  rcases h.smaller _ (by omega) conn (by omega) with model | exc
  · exact h.free (model.trans minor)
  · obtain ⟨e⟩ := exc
    exact h.free (SplitException.inverseSplitOfCrossPolytope G (splitOfContraction edge e) h.five den)

theorem edgeCut {G : Graph} (h : Minimal G) : SixConnectivity.EdgeInFiveBoundary G := by
  classical
  intro x y edge few
  obtain ⟨H,rfl,ord,_,_,_,lift⟩ := contractEdgeWithCutLift edge h.five
  have notConn := notFive h edge few
  unfold KConnected at notConn
  have size := order h
  push_neg at notConn
  obtain ⟨A,B,ha,hb,sep,small⟩ := notConn (by omega)
  obtain ⟨U,V,cu,cv,apart,bound,ux,uy⟩ := lift A B ha hb sep (by omega)
  exact ⟨U,⟨Finset.card_pos.mp ((Finset.card_pos.mpr ha).trans_le cu),bound,V,
    Finset.card_pos.mp ((Finset.card_pos.mpr hb).trans_le cv),apart⟩,ux,uy⟩

end C21.Graph.FiveConn
