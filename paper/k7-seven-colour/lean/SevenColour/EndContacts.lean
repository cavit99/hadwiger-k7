import SevenColour.EndDelete

/-! Add a singleton and a neighbouring connected set to a rooted clique.
This single argument gives both the codegree bound and the end triples. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation Finset

variable {G : Graph} {D : Finset (Fin G.n)}

/-- The five singleton labels on the target index set are followed by
two more indices. Here each of the two new bags is kept outside the model. -/
theorem add_two {r : Fin 5 ↪ Fin G.n}
    (M : RootedModel (⊤ : SimpleGraph (Fin 5)) G r (Dᶜ \ rootSet r) id)
    (rs : rootSet r ⊆ Dᶜ) (B : Bool → Fin G.n → Prop)
    (nonempty : ∀ i, ∃ x, B i x) (inside : ∀ i x, B i x → x ∈ D)
    (apart : ∀ i j x, B i x → B j x → i = j)
    (connected : ∀ i x y, B i x → B i y → Within G.graph (B i) x y)
    (touch : ∀ i j, i ≠ j → ∃ x y, B i x ∧ B j y ∧ G.graph.Adj x y)
    (hits : ∀ i j, ∃ x, B i x ∧ G.graph.Adj x (r j)) :
    IsMinor K7 G.graph := by
  have out (i x) (m : M.bag i x) : x ∉ D :=
    mem_compl.mp ((M.support i x m).elim (fun a => (mem_sdiff.mp a).1) (fun a => rs a))
  let e : (Fin 5 ⊕ Bool) ≃ Fin 7 := Fintype.equivFinOfCardEq (by simp)
  have lift : IsMinor K7 (⊤ : SimpleGraph (Fin 5 ⊕ Bool)) :=
    ⟨Model.ofInjectiveHom e.symm e.symm.injective fun a => e.symm.injective.ne a⟩
  apply lift.trans
  refine ⟨{
    bag := Sum.elim M.bag B
    inhabited := ?_
    exclusive := ?_
    connected := ?_
    contact := ?_ }⟩
  · rintro (i | i)
    · exact M.inhabited i
    exact nonempty i
  · rintro (i | i) (j | j) x a b
    · exact congrArg Sum.inl (M.exclusive a b)
    · exact (out i x a (inside j x b)).elim
    · exact (out j x b (inside i x a)).elim
    exact congrArg Sum.inr (apart i j x a b)
  · rintro (i | i) x y a b
    · exact M.connected a b
    exact connected i x y a b
  · rintro (i | i) (j | j) h
    · exact M.contact (show i ≠ j from fun eq => h (congrArg Sum.inl eq))
    · obtain ⟨x,a,edge⟩ := hits j i
      exact ⟨r i,x,M.rooted i,a,edge.symm⟩
    · obtain ⟨x,a,edge⟩ := hits i j
      exact ⟨x,r j,a,M.rooted j,edge⟩
    exact touch i j (fun eq => h (congrArg Sum.inr eq))

/-- If a and C touch, any five distinct exterior vertices seeing a and
meeting C can be used as the prescribed roots. -/
theorem contact_bound (dense : DenseFiveRoots) (b : InitialBounds G)
    (free : ¬ IsMinor K7 G.graph) (a : Fin G.n) (C X : Finset (Fin G.n))
    (ac : a ∉ C) (touch : ∃ c ∈ C, G.graph.Adj a c)
    (paths : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (· ∈ C) x y)
    (small : (insert a C).card ≤ 3)
    (conn : FiveConnectedOn G (insert a C)ᶜ)
    (all : ∀ x ∈ X, x ∉ insert a C ∧ G.graph.Adj a x ∧ ∃ c ∈ C, G.graph.Adj c x) :
    X.card ≤ 4 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨r,hr⟩ := label_five X (by omega)
  have rs : rootSet (G := G) r ⊆ (insert a C)ᶜ := by
    intro x hx
    obtain ⟨i,rfl⟩ := (mem_roots _ _).mp hx
    exact mem_compl.mpr (all _ (hr i)).1
  obtain ⟨M⟩ := dense G _ conn (deletion_density b _ small) r rs
  obtain ⟨c,hc,adj⟩ := touch
  let B : Bool → Fin G.n → Prop := fun i x => if i then x ∈ C else x = a
  apply free
  apply add_two M rs B
  · rintro (_ | _)
    · exact ⟨a,rfl⟩
    exact ⟨c,hc⟩
  · rintro (_ | _) x hx
    · exact mem_insert.mpr (Or.inl hx)
    exact mem_insert.mpr (Or.inr hx)
  · rintro (_ | _) (_ | _) x hx hy
    · rfl
    · exact (ac ((show x = a from hx) ▸ (show x ∈ C from hy))).elim
    · exact (ac ((show x = a from hy) ▸ (show x ∈ C from hx))).elim
    rfl
  · rintro (_ | _) x y hx hy
    · have eq : x = y := (show x = a from hx).trans (show y = a from hy).symm
      rw [← eq]
      exact .refl hx
    exact paths x hx y hy
  · rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact ⟨a,c,rfl,hc,adj⟩
    · exact ⟨c,a,hc,rfl,adj.symm⟩
    exact (h rfl).elim
  · rintro (_ | _) i
    · exact ⟨a,rfl,(all _ (hr i)).2.1⟩
    exact (all _ (hr i)).2.2

theorem edge_codegree (dense : DenseFiveRoots) (b : InitialBounds G)
    (free : ¬ IsMinor K7 G.graph) (conn : KConnected 7 G) :
    ∀ x y, G.graph.Adj x y → (G.neighbours x ∩ G.neighbours y).card ≤ 4 := by
  intro x y e
  have size : ({x,y} : Finset (Fin G.n)).card ≤ 2 := by
    simpa using card_insert_le x ({y} : Finset (Fin G.n))
  refine contact_bound dense b free x {y} _
    (fun m => e.ne (mem_singleton.mp m)) ⟨y,mem_singleton_self _,e⟩ ?_ (by omega)
    (deletion_connected conn b _ (by omega) (by intro h; omega)) ?_
  · intro u hu v hv
    rw [mem_singleton.mp hu,mem_singleton.mp hv]
    exact .refl (mem_singleton_self _)
  intro z hz
  obtain ⟨p,q⟩ := mem_inter.mp hz
  have xz := (mem_neighbours _ _ _).mp p
  have yz := (mem_neighbours _ _ _).mp q
  exact ⟨by simp [xz.ne.symm,yz.ne.symm],xz,y,mem_singleton_self _,yz⟩

/-- A form of (4) with the deletion connectivity hypothesis exposed.
It also applies to triples beyond ends in §3. -/
theorem triple_contacts (dense : DenseFiveRoots) (b : InitialBounds G)
    (free : ¬ IsMinor K7 G.graph) (a c t : Fin G.n)
    (ac : G.graph.Adj a c) (ct : G.graph.Adj c t) (at' : a ≠ t)
    (five : FiveConnectedOn G ({a,c,t} : Finset (Fin G.n))ᶜ)
    (X : Finset (Fin G.n))
    (all : ∀ x ∈ X, x ∉ ({a,c,t} : Finset (Fin G.n)) ∧ G.graph.Adj x a ∧
      (G.graph.Adj x t ∨ G.graph.Adj c x)) : X.card ≤ 4 := by
  have size : ({a,c,t} : Finset (Fin G.n)).card ≤ 3 := by
    rw [card_insert_of_not_mem (by simp [ac.ne,at']),card_insert_of_not_mem (by simp [ct.ne])]
    simp
  refine contact_bound dense b free a {c,t} X (by simp [ac.ne,at'])
    ⟨c,mem_insert_self _ _,ac⟩ ?_ size five ?_
  · intro u hu v hv
    simp only [mem_insert,mem_singleton] at hu hv
    have m : c ∈ ({c,t} : Finset (Fin G.n)) := mem_insert_self _ _
    have n : t ∈ ({c,t} : Finset (Fin G.n)) := by simp
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact .refl m
    · exact (Within.refl m).step ct n
    · exact (Within.refl n).step ct.symm m
    exact .refl n
  intro x hx
  obtain ⟨out,e,other⟩ := all x hx
  refine ⟨out,e.symm,?_⟩
  rcases other with t' | c'
  · exact ⟨t,by simp,t'.symm⟩
  exact ⟨c,mem_insert_self _ _,c'⟩

theorem triple_at_end (dense : DenseFiveRoots) (b : InitialBounds G)
    (free : ¬ IsMinor K7 G.graph) (conn : KConnected 7 G) (E) (h : IsEnd G E)
    (a) (ha : a ∈ G.boundary E) (t) (ht : t ∈ G.boundary E) (at' : a ≠ t) :
    TripleLimit G.graph E a t := by
  classical
  have bounds : LocalBounds G := ⟨b.eight,b.high,edge_codegree dense b free conn⟩
  intro c hc X sub out contacts
  obtain ⟨ec,ca,ct⟩ := mem_filter.mp hc
  have one (u v) (hu : u ∈ G.boundary E) (hv : v ∈ G.boundary E)
      (uv : u ≠ v) (cu : G.graph.Adj c u) (cv : G.graph.Adj c v)
      (hit : ∀ x ∈ X, G.graph.Adj x u ∧ (G.graph.Adj x v ∨ G.graph.Adj c x)) :
      X.card ≤ 4 := by
    have size : ({u,c,v} : Finset (Fin G.n)).card ≤ 3 := by
      rw [card_insert_of_not_mem (by simp [cu.ne.symm,uv]),
        card_insert_of_not_mem (by simp [cv.ne])]
      simp
    have connected := deletion_connected conn b {u,c,v} size (by
      intro _ A side contained
      exact disjoint_left.mp (end_avoids conn bounds h side) ec (contained (by simp)))
    apply triple_contacts dense b free u c v cu.symm cv uv connected X
    intro x hx
    have xu : x ≠ u := ne_of_mem_of_not_mem (sub hx) ((mem_vertexBoundary _ _ _).mp hu).1
    have xv : x ≠ v := ne_of_mem_of_not_mem (sub hx) ((mem_vertexBoundary _ _ _).mp hv).1
    have xc : x ≠ c := ne_of_mem_of_not_mem hx out
    exact ⟨by simp [xu,xv,xc],hit x hx⟩
  rcases contacts with left | right
  · exact one a t ha ht at' ca ct left
  exact one t a ht ha at'.symm ct ca right

/-- The prescribed eight-contact conclusion of §2. All local end,
triangle, support and transfer conditions have been discharged. -/
theorem seven_cut_contacts (targets : RootedTargets) (dense : DenseFiveRoots)
    (conn : KConnected 7 G) (b : InitialBounds G) (free : ¬ IsMinor K7 G.graph)
    (A : Finset (Fin G.n)) (side : SevenSide G A)
    (r : Fin 5 ↪ Fin G.n) (rs : rootSet r ⊆ G.boundary A)
    (T : SimpleGraph (Fin 5)) (size : edgeCount T ≤ 8) :
    Nonempty (RootedModel T G r A id) :=
  eight_on_side targets conn ⟨b.eight,b.high,edge_codegree dense b free conn⟩
    (triple_at_end dense b free conn) side r rs T size

#print axioms seven_cut_contacts

end SevenColour.EndCount
