import SevenColour.TripleSingle
import SevenColour.Supported

namespace SevenColour.Triple
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

variable {G : Graph} {A D W : Finset (Fin G.n)} {x y z : Fin G.n}

theorem fill_five (r : Fin 5 ↪ Fin G.n)
    (labels : rootSet (G := G) r = G.boundary A \ D)
    (M : RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id) :
    Nonempty (Replacement (completeAt G D A).graph G.graph) := by
  let B (u x : Fin G.n) := u ∉ A ∧ (x = u ∨ ∃ i, r i = u ∧ M.bag i x)
  have root (u) (ua : u ∉ A) : B u u := ⟨ua,Or.inl rfl⟩
  have loc (u x) (h : B u x) : x ∈ A ∨ x = u := by
    rcases h.2 with eq | ⟨i,rfl,m⟩
    · exact Or.inr eq
    rcases M.support _ _ m with a | b
    · exact Or.inl a
    obtain ⟨j,rfl⟩ := (mem_roots _ _).mp b
    exact Or.inr (congrArg r (M.exclusive (M.rooted j) m))
  have link (u x) (h : B u x) : Within G.graph (B u) x u := by
    obtain ⟨outside,eq | ⟨i,rfl,m⟩⟩ := h
    · rw [eq]; exact .refl (root _ outside)
    exact (M.connected m (M.rooted i)).mono fun _ hz => ⟨outside,Or.inr ⟨i,rfl,hz⟩⟩
  refine ⟨{ bag := B, exclusive := ?_, connected := ?_, contact := ?_ }⟩
  · intro u v w h g
    by_cases wa : w ∈ A
    · have pick (t) (b : B t w) : ∃ i, r i = t ∧ M.bag i w :=
        b.2.resolve_left (ne_of_mem_of_not_mem wa b.1)
      obtain ⟨i,rfl,m⟩ := pick u h
      obtain ⟨j,rfl,n⟩ := pick v g
      exact congrArg r (M.exclusive m n)
    exact ((loc _ _ h).resolve_left wa).symm.trans ((loc _ _ g).resolve_left wa)
  · intro u a b h g
    exact (link u a h).trans (link u b g).reverse
  · rintro u v ⟨ua,va,e | ⟨ru,rv,ne⟩⟩
    · exact ⟨u,v,root u ua,root v va,e⟩
    rw [← labels] at ru rv
    obtain ⟨i,rfl⟩ := (mem_roots _ _).mp ru
    obtain ⟨j,rfl⟩ := (mem_roots _ _).mp rv
    obtain ⟨a,b,ma,mb,e⟩ := M.contact (show (⊤ : SimpleGraph (Fin 5)).Adj i j from
      fun eq => ne (congrArg r eq))
    exact ⟨a,b,⟨ua,Or.inr ⟨i,rfl,ma⟩⟩,⟨va,Or.inr ⟨j,rfl,mb⟩⟩,e⟩

theorem fold_pair (e : G.graph.Adj x y) :
    Nonempty (Replacement (merge G.graph x y) G.graph) := by
  let B (u a : Fin G.n) := u ≠ y ∧ (a = u ∨ (u = x ∧ a = y))
  have root (u) (n : u ≠ y) : B u u := ⟨n,Or.inl rfl⟩
  have other : B x y := ⟨e.ne,Or.inr ⟨rfl,rfl⟩⟩
  have link (u a) (h : B u a) : Within G.graph (B u) u a := by
    rcases h with ⟨n,rfl | ⟨rfl,rfl⟩⟩
    · exact .refl (root _ n)
    exact (Within.refl (root _ n)).step e other
  refine ⟨{ bag := B, exclusive := ?_, connected := ?_, contact := ?_ }⟩
  · intro u v a h g
    rcases h with ⟨nu,au | ⟨ux,ay⟩⟩ <;> rcases g with ⟨nv,av | ⟨vx,by'⟩⟩
    · exact au.symm.trans av
    · exact (nu (au.symm.trans by')).elim
    · exact (nv (av.symm.trans ay)).elim
    exact ux.trans vx.symm
  · intro u a b h g
    exact (link u a h).reverse.trans (link u b g)
  · rintro u v ⟨nu,nv,_,edge | ⟨rfl,edge⟩ | ⟨rfl,edge⟩⟩
    · exact ⟨u,v,root u nu,root v nv,edge⟩
    · exact ⟨y,v,other,root v nv,edge⟩
    exact ⟨u,y,root u nu,other,edge.symm⟩

#print axioms fill_five
#print axioms fold_pair

/-- Add a star to an isolated name. -/
abbrev star (H : Graph) (v : Fin H.n) (S : Finset (Fin H.n)) : Graph where
  n := H.n
  graph := {
    Adj := fun a b => H.graph.Adj a b ∨ (a ≠ b ∧ ((a = v ∧ b ∈ S) ∨ (b = v ∧ a ∈ S)))
    symm := by
      rintro a b (h | ⟨ne,e⟩)
      · exact Or.inl h.symm
      exact Or.inr ⟨ne.symm,e.symm⟩
    loopless := by
      rintro a (e | h)
      · exact e.ne rfl
      exact h.1 rfl }

theorem star_size {H : Graph} {v : Fin H.n} {U S : Finset (Fin H.n)}
    (s : Supported H U) (sub : S ⊆ U) (out : v ∉ U) :
    Supported (star H v S) (insert v U) ∧
    (star H v S).edges = H.edges + S.card := by
  classical
  let J := star H v S
  have outside (a) (m : a ∈ S) : v ≠ a := fun eq => out (eq.symm ▸ sub m)
  have nbrs : J.neighbours v = S := by
    ext a
    rw [mem_neighbours]
    constructor
    · rintro (e | ⟨ne,t | t⟩)
      · exact (out (s e)).elim
      · exact t.2
      exact (ne t.1.symm).elim
    exact fun m => Or.inr ⟨outside _ m,Or.inl ⟨rfl,m⟩⟩
  have old : restrictTo J ({v} : Finset (Fin H.n))ᶜ = H := by
    have eq : (restrictTo J ({v} : Finset (Fin H.n))ᶜ).graph = H.graph := by
      ext a b
      constructor
      · rintro ⟨e | ⟨_,t | t⟩,m,n⟩
        · exact e
        · exact (mem_compl.mp m (mem_singleton.mpr t.1)).elim
        exact (mem_compl.mp n (mem_singleton.mpr t.1)).elim
      intro e
      exact ⟨Or.inl e,mem_compl.mpr (fun m => out ((mem_singleton.mp m) ▸ s e)),
        mem_compl.mpr (fun m => out ((mem_singleton.mp m) ▸ s e.symm))⟩
    exact congrArg (Graph.mk H.n) eq
  constructor
  · rintro a b (e | ⟨_,t | t⟩)
    · exact mem_insert_of_mem (s e)
    · exact mem_insert.mpr (Or.inl t.1)
    exact mem_insert_of_mem (sub t.2)
  have part := edge_partition J (disjoint_compl_right (a := {v}))
  rw [union_compl] at part
  have full : restrictTo J univ = J := by
    have eq : (restrictTo J univ).graph = J.graph := by
      ext a b
      exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _,mem_univ _⟩⟩
    exact congrArg (Graph.mk J.n) eq
  have fn : (restrictTo J univ).neighbours v = J.neighbours v := by
    ext a
    rw [mem_neighbours,mem_neighbours]
    exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _,mem_univ _⟩⟩
  rw [BilightGlobal.incident_singleton_eq,← card_neighbours,fn,congrArg Graph.edges full,congrArg Graph.edges old,nbrs,add_comm] at part
  exact part

noncomputable abbrev retained (G : Graph) (A : Finset (Fin G.n)) (x y z : Fin G.n) : Graph :=
  let D : Finset (Fin G.n) := {x,y,z}
  let B := opposite G A
  let H := restrictTo (completeAt G D A) (D ∪ A)ᶜ
  star (star H z (G.neighbours z ∩ B)) x
    (insert z ((G.boundary A \ D) ∪ ((G.neighbours x ∪ G.neighbours y) ∩ B)))

theorem retained_free (h : Witness G x y z W) (free : ¬ IsMinor K7 G.graph)
    (sub : ({x,y,z} : Finset (Fin G.n)) ⊆ G.boundary A)
    (r : Fin 5 ↪ Fin G.n) (labels : rootSet (G := G) r = insert y (G.boundary A \ {x,y,z}))
    (M : RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id) :
    ¬ IsMinor K7 (retained G A x y z).graph := by
  let D : Finset (Fin G.n) := {x,y,z}
  let J := completeAt G {x,z} A
  have xa := ((mem_vertexBoundary _ _ _).mp (sub (show x ∈ D by simp [D]))).1
  have ya := ((mem_vertexBoundary _ _ _).mp (sub (show y ∈ D by simp [D]))).1
  have za := ((mem_vertexBoundary _ _ _).mp (sub (show z ∈ D by simp [D]))).1
  have yr : y ∈ G.boundary A \ {x,z} :=
    mem_sdiff.mpr ⟨sub (by simp),by simp [h.xy.ne.symm,h.yz]⟩
  have inc : G.boundary A \ D ⊆ G.boundary A \ {x,z} :=
    sdiff_subset_sdiff (Subset.refl _) (by intro a ha; simp [D] at *; tauto)
  have eq : rootSet (G := G) r = G.boundary A \ {x,z} := by
    rw [labels]
    refine Subset.antisymm (insert_subset yr inc) ?_
    intro u m
    by_cases n : u = y
    · exact mem_insert.mpr (Or.inl n)
    have q := mem_sdiff.mp m
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨q.1,by simp_all only [mem_insert,mem_singleton]; tauto⟩)
  obtain ⟨F⟩ := fill_five r eq M
  obtain ⟨L⟩ := fold_pair (G := J) (x := x) (y := y) ⟨xa,ya,Or.inl h.xy⟩
  have away (b) (m : b ∈ opposite G A) : b ∉ A ∧ b ≠ y := by
    exact ⟨fun a => mem_compl.mp m (mem_union_left _ a),fun e =>
      mem_compl.mp m (mem_union_right _ (e.symm ▸ (mem_sdiff.mp yr).1))⟩
  have old {a b} (ay : a ≠ y) (by' : b ≠ y) (e : J.graph.Adj a b) :
      (merge J.graph x y).Adj a b := ⟨ay,by',e.ne,Or.inl e⟩
  have arm (b) (n : x ≠ b) (m : b ∈ insert z ((G.boundary A \ D) ∪
      ((G.neighbours x ∪ G.neighbours y) ∩ opposite G A))) :
      (merge J.graph x y).Adj x b := by
    rcases mem_insert.mp m with rfl | a
    · exact old h.xy.ne h.yz.symm ⟨xa,za,Or.inl h.xz⟩
    rcases mem_union.mp a with rb | nb
    · have ny : b ≠ y := fun e => (mem_sdiff.mp rb).2 (by simp [D,e])
      have ba := ((mem_vertexBoundary _ _ _).mp (mem_sdiff.mp rb).1).1
      exact ⟨h.xy.ne,ny,n,Or.inr (Or.inl ⟨rfl,ya,ba,Or.inr ⟨yr,inc rb,ny.symm⟩⟩)⟩
    obtain ⟨c,o⟩ := mem_inter.mp nb
    obtain ⟨ba,ny⟩ := away _ o
    rcases mem_union.mp c with xb | yb
    · exact old h.xy.ne ny ⟨xa,ba,Or.inl ((mem_neighbours _ _ _).mp xb)⟩
    exact ⟨h.xy.ne,ny,n,Or.inr (Or.inl ⟨rfl,ya,ba,Or.inl ((mem_neighbours _ _ _).mp yb)⟩)⟩
  have zarm (b) (m : b ∈ G.neighbours z ∩ opposite G A) :
      (merge J.graph x y).Adj z b :=
    old h.yz.symm (away _ (mem_inter.mp m).2).2
      ⟨za,(away _ (mem_inter.mp m).2).1,Or.inl ((mem_neighbours _ _ _).mp (mem_inter.mp m).1)⟩
  have incl : (retained G A x y z).graph ≤ merge J.graph x y := by
    have ny (a) (m : a ∈ (D ∪ A)ᶜ) : a ≠ y := fun e =>
      mem_compl.mp m (mem_union_left _ (by simp [D,e]))
    rintro a b ((⟨⟨aa,ba,c⟩,au,bu⟩ | ⟨_,⟨az,m⟩ | ⟨bz,m⟩⟩) | ⟨n,⟨ax,m⟩ | ⟨bx,m⟩⟩)
    · apply old (ny _ au) (ny _ bu)
      exact ⟨aa,ba,c.imp_right fun t => ⟨inc t.1,inc t.2.1,t.2.2⟩⟩
    · subst a; exact zarm _ m
    · subst b; exact (zarm _ m).symm
    · subst a; exact arm _ n m
    subst b; exact (arm _ n.symm m).symm
  intro k
  exact free (F.lift (L.lift (IsMinor.trans k
    ⟨Model.ofInjectiveHom id Function.injective_id (fun e => incl e)⟩)))

#print axioms star_size
#print axioms retained_free

end SevenColour.Triple
