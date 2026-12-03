module

public import Paper2.ExtMader.LengthTwoContraction
public import Paper2.ExtMader.RootedKempe
public import Paper2.HandoffLifting

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph TreeContraction

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

abbrev FourRoots := Bool × Bool

/-- Two edges within the rows and a two-colour path between every pair of
roots in different rows. -/
structure FourMatchingPaths (G : SimpleGraph V) (r : FourRoots → V) (c : G.Coloring (Fin k)) where
  inj : Function.Injective (c ∘ r)
  edge (b : Bool) : G.Adj (r (b,false)) (r (b,true))
  path (i j : Bool) : G.Path (r (false,i)) (r (true,j))
  palette (i j : Bool) (x : V) : x ∈ vertices (path i j).1 →
    c x = c (r (false,i)) ∨ c x = c (r (true,j))

namespace FourMatchingPaths

variable {r : FourRoots → V} {c : G.Coloring (Fin k)} (L : FourMatchingPaths G r c)

include L in
private theorem root_ne {a b : FourRoots} (h : a ≠ b) : r a ≠ r b :=
  fun he => h (L.inj (congrArg c he))

include L in
private theorem colour_ne {a b : FourRoots} (h : a ≠ b) : c (r a) ≠ c (r b) :=
  L.inj.ne h

private theorem path_nontrivial (i j : Bool) : ¬ (L.path i j).1.Nil :=
  fun h => L.root_ne (fun he => Bool.false_ne_true (congrArg Prod.fst he)) h.eq

private def first (i j : Bool) : V := (L.path i j).1.snd

private theorem first_adj (i j : Bool) : G.Adj (r (false,i)) (L.first i j) :=
  ((L.path i j).1.toSubgraph_adj_snd (L.path_nontrivial i j)).adj_sub

private theorem first_colour (i j : Bool) : c (L.first i j) = c (r (true,j)) := by
  have hmem : (L.path i j).1.snd ∈ (L.path i j).1.support :=
    List.mem_of_mem_tail ((L.path i j).1.snd_mem_tail_support (L.path_nontrivial i j))
  exact (L.palette i j _ hmem).resolve_left (c.valid (L.first_adj i j)).symm

private theorem first_not_on_other_column {i j l m : Bool} (hne : j ≠ m) :
    L.first i j ∉ vertices (L.path l m).1 := by
  intro h
  rcases L.palette l m _ h with h | h
  · exact L.colour_ne (a := (true,j)) (b := (false,l)) (fun he => Bool.false_ne_true (congrArg Prod.fst he.symm))
      ((L.first_colour i j).symm.trans h)
  · exact L.colour_ne (a := (true,j)) (b := (true,m))
      (fun he => hne (congrArg Prod.snd he)) ((L.first_colour i j).symm.trans h)

private theorem first_private {i j : Bool} (h : L.first i j ∉ vertices (L.path (!i) j).1)
    {a b : Bool} (hne : (i,j) ≠ (a,b)) : L.first i j ∉ vertices (L.path a b).1 := by
  by_cases hb : j = b
  · subst b
    have ha : a = !i := by cases i <;> cases a <;> simp_all
    subst a
    exact h
  · exact L.first_not_on_other_column hb

private theorem first_ne_root {i j : Bool} (h : L.first i j ∉ vertices (L.path (!i) j).1) (v : FourRoots) :
    L.first i j ≠ r v := by
  intro he
  have hv : v = (true,j) := L.inj ((congrArg c he).symm.trans (L.first_colour i j))
  subst v
  exact h (he.symm ▸ (L.path (!i) j).1.end_mem_support)

private def rowContact (r : FourRoots → V) (u v : V) : Prop :=
  ∃ b : Bool, (u = r (b,false) ∧ v = r (b,true)) ∨ (u = r (b,true) ∧ v = r (b,false))

private def pathGraph : SimpleGraph V where
  Adj u v := rowContact r u v ∨ ∃ i j, (L.path i j).1.toSubgraph.Adj u v
  symm := ⟨fun _ _ h => h.elim (fun ⟨b,h⟩ => Or.inl ⟨b,h.elim (fun ⟨h₁,h₂⟩ =>
    Or.inr ⟨h₂,h₁⟩) (fun ⟨h₁,h₂⟩ => Or.inl ⟨h₂,h₁⟩)⟩)
    (fun ⟨i,j,h⟩ => Or.inr ⟨i,j,h.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim
    (fun ⟨b,h⟩ => h.elim (fun ⟨h₁,h₂⟩ => (L.edge b).ne (h₁.symm.trans h₂))
      (fun ⟨h₁,h₂⟩ => (L.edge b).ne (h₂.symm.trans h₁)))
    (fun ⟨_,_,h⟩ => h.adj_sub.ne rfl)⟩

private theorem pathGraph_le : L.pathGraph ≤ G := by
  intro u v h
  rcases h with ⟨b,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨i,j,h⟩
  · exact L.edge b
  · exact (L.edge b).symm
  · exact h.adj_sub

private theorem pathGraph_edge (b : Bool) : L.pathGraph.Adj (r (b,false)) (r (b,true)) :=
  Or.inl ⟨b,Or.inl ⟨rfl,rfl⟩⟩

private theorem pathGraph_step {i j : Bool} {x y : V} (h : (L.path i j).1.toSubgraph.Adj x y) :
    L.pathGraph.Adj x y := Or.inr ⟨i,j,h⟩

private theorem pathGraph_walk (i j : Bool) :
    ∃ p : L.pathGraph.Walk (r (false,i)) (r (true,j)), p.support = (L.path i j).1.support := by
  let q := (L.path i j).1
  let inc : q.toSubgraph.coe →g L.pathGraph := ⟨Subtype.val, fun h => L.pathGraph_step h⟩
  let lift : L.pathGraph →g G := ⟨id,fun h => L.pathGraph_le h⟩
  let p := q.mapToSubgraph.map inc
  have h : p.map lift = q := by
    change (q.mapToSubgraph.map inc).map lift = q
    rw [Walk.map_map]
    exact q.map_mapToSubgraph_hom
  refine ⟨p,?_⟩
  have hh := congrArg Walk.support h
  rw [Walk.support_map] at hh
  change List.map id p.support = q.support at hh
  simpa only [List.map_id] using hh

private theorem neighbour_private {i j : Bool}
    (hprivate : L.first i j ∉ vertices (L.path (!i) j).1)
    (hd : L.first i j ≠ r (true,j)) :
    let p := (L.path i j).1
    let d := p.getVert 2
    L.pathGraph.Adj (r (false,i)) (L.first i j) ∧ L.pathGraph.Adj (L.first i j) d ∧
      r (false,i) ≠ d ∧ c (r (false,i)) = c d ∧
      ∀ y, L.pathGraph.Adj (L.first i j) y → y = r (false,i) ∨ y = d := by
  dsimp only
  let p := (L.path i j).1
  have hp : p.IsPath := (L.path i j).2
  have hp₁ : 1 < p.length := by
    have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (L.path_nontrivial i j)
    by_contra! hn
    have he : p.length = 1 := by omega
    apply hd
    change p.getVert 1 = _
    rw [← he, Walk.getVert_length]
  have hsnd : p.getVert 1 = L.first i j := rfl
  have hstep := p.toSubgraph_adj_getVert hp₁
  have hdmem : p.getVert 2 ∈ vertices p := p.getVert_mem_support 2
  have hne : r (false,i) ≠ p.getVert 2 := by
    intro he
    have hn := hp.getVert_injOn (show 0 ∈ {n | n ≤ p.length} by simp)
      (show 2 ∈ {n | n ≤ p.length} by exact Nat.succ_le_iff.mpr hp₁)
      (by simpa only [Walk.getVert_zero] using he)
    omega
  have hc : c (r (false,i)) = c (p.getVert 2) := by
    apply Eq.symm
    apply (L.palette i j _ hdmem).resolve_right
    exact (c.valid hstep.adj_sub).symm.comp (fun he => he.trans (L.first_colour i j).symm)
  refine ⟨L.pathGraph_step ((L.path i j).1.toSubgraph_adj_snd (L.path_nontrivial i j)),
    L.pathGraph_step hstep,hne,hc,?_⟩
  intro y hy
  rcases hy with ⟨row,⟨he,_⟩ | ⟨he,_⟩⟩ | ⟨a,b,he⟩
  · exact (L.first_ne_root hprivate (row,false) he).elim
  · exact (L.first_ne_root hprivate (row,true) he).elim
  · by_cases h : (i,j) = (a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hp' := hp.neighborSet_toSubgraph_internal (i := 1) (by decide) hp₁
      have hy : y ∈ p.toSubgraph.neighborSet (p.getVert 1) := he
      rw [hp'] at hy
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.sub_self, Walk.getVert_zero] using hy
    · exact (L.first_private hprivate h (Walk.mem_support_of_adj_toSubgraph he)).elim

private theorem shrink [Finite V] {i j : Bool}
    (hprivate : L.first i j ∉ vertices (L.path (!i) j).1) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (r' : FourRoots → W)
      (c' : H.Coloring (Fin k)), order W < order V ∧ Nonempty (FourMatchingPaths H r' c') ∧
      ∃ M : MinorModel H G, ∀ v, r v ∈ M.bag (r' v) := by
  classical
  let J := L.pathGraph
  let cJ : J.Coloring (Fin k) := ⟨c,fun {_ _} h => c.valid (L.pathGraph_le h)⟩
  obtain ⟨hab,hbd,had,hcd,hn⟩ := L.neighbour_private hprivate (L.first_ne_root hprivate _)
  obtain ⟨W,hW,q,cq,hlt,hconn,hcq,hcqB,_⟩ := suppress_two_edges cJ hab hbd had hcd hn
  let _ := hW
  let H := quotientGraph J q
  let r' := q ∘ r
  have hqR (v : FourRoots) : cq (r' v) = c (r v) := hcq _ (L.first_ne_root hprivate v).symm
  have hinj : Function.Injective (cq ∘ r') := by
    intro u v h
    exact L.inj ((hqR u).symm.trans (h.trans (hqR v)))
  have hrinj : Function.Injective r' := fun _ _ h => hinj (congrArg cq h)
  have hpaths (a b : Bool) : ∃ p : H.Path (r' (false,a)) (r' (true,b)),
      ∀ x ∈ vertices p.1, cq x = cq (r' (false,a)) ∨ cq x = cq (r' (true,b)) := by
    obtain ⟨p,hp⟩ := L.pathGraph_walk a b
    let t := projectWalk J q p
    refine ⟨t.toPath,?_⟩
    intro x hx
    have hx' := t.support_bypass_subset_support hx
    obtain ⟨y,hy,rfl⟩ := projectWalk_support J q p hx'
    rw [hp] at hy
    by_cases hn : y = L.first i j
    · subst y
      by_cases hab : (i,j) = (a,b)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hab
        exact Or.inl (hcqB.trans (hqR _).symm)
      · exact (L.first_private hprivate hab hy).elim
    · rw [hcq y hn,hqR,hqR]
      exact L.palette a b y hy
  choose p hp using hpaths
  let M : MinorModel H G := {
    bag := fun w => q ⁻¹' {w}
    connected := fun w => (hconn w).map ⟨id,fun h => L.pathGraph_le h⟩ Function.surjective_id
    disjoint := fun _ _ hn => Set.disjoint_left.mpr (fun _ hx hy => hn (hx.symm.trans hy))
    contact := by
      intro w w' h
      obtain ⟨_,u,v,hu,hv,he⟩ := h
      exact ⟨u,hu,v,hv,L.pathGraph_le he⟩ }
  have hrow (b : Bool) : H.Adj (r' (b,false)) (r' (b,true)) :=
    quotientGraph_adj (L.pathGraph_edge b) (hrinj.ne (fun he => Bool.false_ne_true (congrArg Prod.snd he)))
  exact ⟨W,hW,H,r',cq,hlt,⟨⟨hinj,hrow,p,hp⟩⟩,
    M,fun _ => rfl⟩

private theorem roots_minor_of_shared_first (h : ∀ i : Bool,
    L.first (!i) i ∈ vertices (L.path i i).1) :
    ∃ M : MinorModel (⊤ : SimpleGraph FourRoots) G, ∀ v, r v ∈ M.bag v := by
  classical
  have hsplit (i : Bool) :
      ∃ A B : Set V, r (false,i) ∈ A ∧ r (true,i) ∈ B ∧ L.first (!i) i ∈ B ∧
        A ⊆ vertices (L.path i i).1 ∧ B ⊆ vertices (L.path i i).1 ∧ Disjoint A B ∧
        (G.induce A).Connected ∧ (G.induce B).Connected ∧ HasContact G A B := by
    have hne : r (false,i) ≠ L.first (!i) i := by
      intro he
      exact L.colour_ne (a := (false,i)) (b := (true,i)) (fun he => Bool.false_ne_true (congrArg Prod.fst he))
        ((congrArg c he).trans (L.first_colour _ _))
    obtain ⟨A,B,ha,hb,_,hmark,hA,hB,hd,hca,hcb,he⟩ :=
      split_at (L.path i i).1 (L.path i i).2 (h i) hne ((L.path i i).1.takeUntil _ (h i)).start_mem_support
    exact ⟨A,B,ha,hb,hmark,hA,hB,hd,hca,hcb,he⟩
  choose A B ha hb hm hAsub hBsub hAB hA hB hab using hsplit
  let bag (v : FourRoots) : Set V := if v.1 then B v.2 else A v.2
  have hroot (v : FourRoots) : r v ∈ bag v := by
    obtain ⟨b,i⟩ := v
    cases b
    · exact ha i
    · exact hb i
  have hconn (v : FourRoots) : (G.induce (bag v)).Connected := by
    obtain ⟨b,i⟩ := v
    cases b
    · exact hA i
    · exact hB i
  have hsub (v : FourRoots) : bag v ⊆ vertices (L.path v.2 v.2).1 := by
    obtain ⟨b,i⟩ := v
    cases b
    · exact hAsub i
    · exact hBsub i
  have hdisrail {i j : Bool} (hij : i ≠ j) :
      Disjoint (vertices (L.path i i).1) (vertices (L.path j j).1) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases L.palette i i x hx with h | h <;> rcases L.palette j j x hy with h' | h'
    all_goals exact hij (congrArg Prod.snd (L.inj (h.symm.trans h')))
  have hdis : Pairwise (fun v w => Disjoint (bag v) (bag w)) := by
    intro v w hn
    by_cases hc : v.2 = w.2
    · obtain ⟨b,i⟩ := v
      obtain ⟨b',j⟩ := w
      change i = j at hc
      subst j
      cases b <;> cases b'
      · exact (hn rfl).elim
      · exact hAB i
      · exact (hAB i).symm
      · exact (hn rfl).elim
    · exact (hdisrail hc).mono (hsub v) (hsub w)
  have hrows (b : Bool) : HasContact G (bag (b,false)) (bag (b,true)) :=
    ⟨_,hroot (b,false),_,hroot (b,true),L.edge b⟩
  have hcols (i : Bool) : HasContact G (bag (false,i)) (bag (true,i)) := hab i
  have hdiag (i : Bool) : HasContact G (bag (false,i)) (bag (true,!i)) := by
    refine ⟨_,hroot (false,i),_,?_,L.first_adj i (!i)⟩
    change L.first i (!i) ∈ B (!i)
    cases i
    · exact hm true
    · exact hm false
  refine ⟨⟨bag,hconn,hdis,?_⟩,hroot⟩
  intro v w hn
  have hne : v ≠ w := hn
  obtain ⟨b,i⟩ := v
  obtain ⟨b',j⟩ := w
  cases b <;> cases b' <;> cases i <;> cases j
  all_goals first | exact (hne rfl).elim | exact hrows false | exact hrows true |
    exact (hrows false).symm | exact (hrows true).symm | exact hcols false | exact hcols true |
    exact (hcols false).symm | exact (hcols true).symm | exact hdiag false | exact hdiag true |
    exact (hdiag false).symm | exact (hdiag true).symm

include L in
/-- The four alternating paths and the two row edges give a rooted
clique minor. A private first step can be contracted together with its
successor while preserving the paths and roots. -/
theorem rooted_minor [Finite V] :
    ∃ M : MinorModel (⊤ : SimpleGraph FourRoots) G, ∀ v, r v ∈ M.bag v := by
  have aux (n : ℕ) : ∀ {W : Type} [Finite W] {H : SimpleGraph W} {r : FourRoots → W}
      {c : H.Coloring (Fin k)}, FourMatchingPaths H r c → order W = n →
        ∃ M : MinorModel (⊤ : SimpleGraph FourRoots) H, ∀ v, r v ∈ M.bag v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H r c L hn
      classical
      by_cases h : ∀ i : Bool, L.first (!i) i ∈ vertices (L.path i i).1
      · exact L.roots_minor_of_shared_first h
      · push Not at h
        obtain ⟨i,hi⟩ := h
        have hi' : L.first (!i) i ∉ vertices (L.path (!(!i)) i).1 := by cases i <;> exact hi
        obtain ⟨W,hW,H',r',c',hlt,⟨L'⟩,N,hN⟩ := L.shrink hi'
        let _ := hW
        obtain ⟨M,hM⟩ := ih (order W) (hlt.trans_eq hn) L' rfl
        exact ⟨M.comp N,fun v => ⟨r' v,hM v,hN v⟩⟩
  exact aux (order V) L rfl

end FourMatchingPaths

end Paper2.ExtMader
