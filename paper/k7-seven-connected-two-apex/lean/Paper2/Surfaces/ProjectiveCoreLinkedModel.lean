module

public import Paper2.Surfaces.ProjectiveCoreConformality

/-! The natural linked-cell model retains the cell of each representative
edge, including in a drawing with parallel edges. -/

public section

namespace Paper2.Surfaces.ApexSegregation

open Set SimpleGraph GraphMinor Surface Hypergraph

variable {V I : Type} [Finite V] {G : SimpleGraph V} {A : Set V}
    {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind}

/-- The rooted models in the ordinary cells combine to provide one
connected branch set per boundary label and a distinct representative
edge in the owner of each drawn edge. -/
theorem LinkedDrawing.exists_linked_cell_representatives (P : S.LinkedDrawing ordinary s)
    (hLinked : ∀ i ∈ ordinary, ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i))
        (S.society i).coe,
      ∀ x : S.boundary i,
        (⟨x.val,S.boundary_subset i x.property⟩ : (S.society i).verts) ∈ M.bag x) :
    ∃ M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A) P.drawing.drawing,
      (∀ x : P.vertices, x.val ∈ M.bag (P.drawing.vertex x)) ∧
      (∀ e : P.Edge, M.edge (P.drawing.edge e) ∈ (S.society (P.owner e)).edgeSet) ∧
      Function.Injective M.edge := by
  classical
  let H := (asHypergraph G).deleteVertices A
  choose L hRoot using fun i : ordinary => hLinked i.val i.property
  let X (i : ordinary) (x : P.vertices) (h : x.val ∈ S.boundary i.val) :
      (S.society i.val).verts := ⟨x.val,S.boundary_subset i.val h⟩
  let B (x : P.vertices) : Set V :=
    {p | ∃ (i : ordinary) (h : x.val ∈ S.boundary i.val),
      p ∈ Subtype.val '' (L i).bag ⟨x.val,h⟩}
  have hPart (i : ordinary) (x : P.vertices) (hx : x.val ∈ S.boundary i.val) :
      X i x hx ∈ (L i).bag ⟨x.val,hx⟩ := hRoot i ⟨x.val,hx⟩
  have hSelf (x : P.vertices) : x.val ∈ B x := by
    obtain ⟨i,hi,hx⟩ := (P.vertex_mem x.val).mp x.property
    exact ⟨⟨i,hi⟩,hx,X ⟨i,hi⟩ x hx,hPart ⟨i,hi⟩ x hx,rfl⟩
  have hInside (x : P.vertices) : B x ⊆ H.vertexSet := by
    rintro p ⟨i,_,q,_,rfl⟩
    exact ⟨mem_univ _,fun h => Set.disjoint_left.mp (S.verts_outside i.val) q.property h⟩
  have hInc {x y : V} (hx : x ∉ A) (hy : y ∉ A) (hxy : G.Adj x y) :
      H.Inc s(x,y) x ∧ H.Inc s(x,y) y := by
    have hEnds : ∀ p ∈ A, ¬ (asHypergraph G).Inc s(x,y) p := by
      intro p hp hp'
      rcases Sym2.mem_iff.mp (asHypergraph_incidence_iff.mp hp').2 with rfl | rfl
      · exact hx hp
      · exact hy hp
    exact ⟨⟨asHypergraph_incidence_iff.mpr ⟨hxy,Sym2.mem_mk_left x y⟩,hEnds⟩,
      ⟨asHypergraph_incidence_iff.mpr ⟨hxy,Sym2.mem_mk_right x y⟩,hEnds⟩⟩
  have hConnected (x : P.vertices) : (H.skeleton.induce (B x)).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x.val,hSelf x⟩,?_⟩
    rintro ⟨p,⟨i,hx,u,hu,rfl⟩⟩
    let r := X i x hx
    let U := (L i).bag ⟨x.val,hx⟩
    have hMap (u : U) : u.val.val ∈ B x := ⟨i,hx,u.val,u.property,rfl⟩
    let f : ((S.society i.val).coe.induce U) →g H.skeleton.induce (B x) :=
      ⟨fun u => ⟨u.val.val,hMap u⟩,fun {a b} h => by
        have he := hInc (hInside x (hMap a)).2 (hInside x (hMap b)).2 ((S.society i.val).adj_sub h)
        exact ⟨(show G.Adj a.val.val b.val.val from (S.society i.val).adj_sub h).ne,_,he⟩⟩
    exact ((L i).connected ⟨x.val,hx⟩).preconnected ⟨r,hPart i x hx⟩ ⟨u,hu⟩ |>.map f
  have hDisjoint : Pairwise fun x y => Disjoint (B x) (B y) := by
    intro x y hxy
    apply Set.disjoint_left.mpr
    rintro p ⟨i,hxi,u,hu,hup⟩ ⟨j,hyj,v,hv,hvp⟩
    by_cases hij : i = j
    · subst j
      have hne : (⟨x.val,hxi⟩ : S.boundary i.val) ≠ ⟨y.val,hyj⟩ :=
        fun h => hxy (Subtype.ext (congrArg (fun z : S.boundary i.val => z.val) h))
      have huv : u = v := Subtype.ext (hup.trans hvp.symm)
      exact Set.disjoint_left.mp ((L i).disjoint hne) hu (huv.symm ▸ hv)
    · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      have hpi : p ∈ (S.society i.val).verts := hup ▸ u.property
      have hpj : p ∈ (S.society j.val).verts := hvp ▸ v.property
      have hp : p ∈ S.boundary i.val ∩ S.boundary j.val :=
        ⟨S.shared hne ⟨hpi,hpj⟩,S.shared hne.symm ⟨hpj,hpi⟩⟩
      have hxiom : x.val = p := by
        by_contra h
        have hn : (⟨x.val,hxi⟩ : S.boundary i.val) ≠ ⟨p,hp.1⟩ :=
          fun he => h (congrArg Subtype.val he)
        have heq : u = ⟨p,S.boundary_subset i.val hp.1⟩ := Subtype.ext hup
        exact Set.disjoint_left.mp ((L i).disjoint hn) (heq ▸ hu) (hRoot i ⟨p,hp.1⟩)
      have hyiom : y.val = p := by
        by_contra h
        have hn : (⟨y.val,hyj⟩ : S.boundary j.val) ≠ ⟨p,hp.2⟩ :=
          fun he => h (congrArg Subtype.val he)
        have heq : v = ⟨p,S.boundary_subset j.val hp.2⟩ := Subtype.ext hvp
        exact Set.disjoint_left.mp ((L j).disjoint hn) (heq ▸ hv) (hRoot j ⟨p,hp.2⟩)
      exact hxy (Subtype.ext (hxiom.trans hyiom.symm))
  let own (e : P.Edge) : ordinary := ⟨P.owner e,P.ordinary_owner e⟩
  have hChoices (e : P.Edge) :
      ∃ u v : (S.society (P.owner e)).verts,
      u ∈ (L (own e)).bag ⟨(P.graph.left e).val,(P.ends e).1⟩ ∧
      v ∈ (L (own e)).bag ⟨(P.graph.right e).val,(P.ends e).2⟩ ∧
      (S.society (P.owner e)).Adj u.val v.val := by
    let a : S.boundary (P.owner e) := ⟨(P.graph.left e).val,(P.ends e).1⟩
    let b : S.boundary (P.owner e) := ⟨(P.graph.right e).val,(P.ends e).2⟩
    have hAdj : (⊤ : SimpleGraph (S.boundary (P.owner e))).Adj a b :=
      fun h => P.graph.loopless e
        (Subtype.ext (congrArg (fun z : S.boundary (P.owner e) => z.val) h))
    obtain ⟨u,hu,v,hv,h⟩ := (L (own e)).contact hAdj
    exact ⟨u,v,hu,hv,h⟩
  choose u v hU hV hUV using hChoices
  let rep (e : P.Edge) := s((u e).val,(v e).val)
  have hRepSides (e : P.Edge) : H.Inc (rep e) (u e).val ∧ H.Inc (rep e) (v e).val :=
    hInc (fun h => Set.disjoint_left.mp (S.verts_outside (P.owner e)) (u e).property h)
      (fun h => Set.disjoint_left.mp (S.verts_outside (P.owner e)) (v e).property h)
      ((S.society (P.owner e)).adj_sub (hUV e))
  let inv := P.drawing.vertex.symm
  let invE := P.drawing.edge.symm
  let M : HostDrawingRepresentatives H P.drawing.drawing :=
    { bag := fun p => B (inv p)
      bag_inside := fun p => hInside (inv p)
      connected := fun p => hConnected (inv p)
      disjoint := fun _ _ h => hDisjoint (inv.injective.ne h)
      edge := fun e => rep (invE e)
      mem_edges := fun e => H.edge_mem_of_inc (hRepSides (invE e)).1
      incidence := by
        intro e p hp
        let f := invE e
        have hf : P.drawing.edge f = e := P.drawing.edge.apply_symm_apply e
        have hp' : P.drawing.vertex (inv p) = p := P.drawing.vertex.apply_symm_apply p
        have hEnds := (P.drawing.incident (inv p) f).mp (by rwa [hf,hp'])
        rcases hEnds with he | he
        · refine ⟨(u f).val,?_,(hRepSides f).1⟩
          rw [he]
          exact ⟨own f,(P.ends f).1,u f,hU f,rfl⟩
        · refine ⟨(v f).val,?_,(hRepSides f).2⟩
          rw [he]
          exact ⟨own f,(P.ends f).2,v f,hV f,rfl⟩ }
  refine ⟨M,fun x => ?_,fun e => ?_,?_⟩
  · change x.val ∈ B (inv (P.drawing.vertex x))
    rw [Equiv.symm_apply_apply]
    exact hSelf x
  · change rep (invE (P.drawing.edge e)) ∈ _
    rw [Equiv.symm_apply_apply]
    exact hUV e
  · intro e f h
    let e' := invE e
    let f' := invE f
    change rep e' = rep f' at h
    have hEnds : s(P.graph.left e',P.graph.right e') = s(P.graph.left f',P.graph.right f') := by
      have hB₁ (k : P.Edge) : (u k).val ∈ B (P.graph.left k) :=
        ⟨own k,(P.ends k).1,u k,hU k,rfl⟩
      have hB₂ (k : P.Edge) : (v k).val ∈ B (P.graph.right k) :=
        ⟨own k,(P.ends k).2,v k,hV k,rfl⟩
      have sameBag {x y : P.vertices} {p q : V} (hp : p ∈ B x) (hq : q ∈ B y) (he : p = q) :
          x = y := by
        by_contra hn
        exact Set.disjoint_left.mp (hDisjoint hn) hp (he.symm ▸ hq)
      rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨sameBag (hB₁ e') (hB₁ f') h₁,sameBag (hB₂ e') (hB₂ f') h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨sameBag (hB₁ e') (hB₂ f') h₁,sameBag (hB₂ e') (hB₁ f') h₂⟩)
    have hOwn : P.owner e' = P.owner f' := by
      rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact S.unique (by simpa only [h₁,h₂] using hUV e') (hUV f')
      · exact S.unique (by simpa only [h₁,h₂] using hUV e') ((S.society (P.owner f')).symm.symm _ _ (hUV f'))
    obtain ⟨k,_,hUnique⟩ := P.each_pair (P.graph.left f') (P.graph.right f')
      (P.ordinary_owner f') (P.ends f').1 (P.ends f').2 (P.graph.loopless f')
    exact invE.injective ((hUnique e' ⟨hOwn,hEnds⟩).trans (hUnique f' ⟨rfl,rfl⟩).symm)

/-- The linked-cell representative model for a placed segregation. -/
theorem Placed.exists_linked_cell_representatives (P : S.Placed ordinary s) :
    ∃ M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A) P.drawing.drawing,
      (∀ x : P.vertices, x.val ∈ M.bag (P.drawing.vertex x)) ∧
      (∀ e : P.Edge, M.edge (P.drawing.edge e) ∈ (S.society (P.owner e)).edgeSet) ∧
      Function.Injective M.edge :=
  P.toLinkedDrawing.exists_linked_cell_representatives P.linked

end Paper2.Surfaces.ApexSegregation
