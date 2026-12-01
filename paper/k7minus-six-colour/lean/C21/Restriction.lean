import C21.SixConnectivity

/-! Induced subgraphs and the minor obtained by filling one missing edge through a connected set. -/

namespace C21.Graph.BilightGlobal

open RootedSeparation FragmentEnd

variable {G : Graph}

/-- Pack an induced subgraph on an arbitrary finite vertex set back into the
finite-order graph type used by the small-order and minimality theorems. -/
noncomputable def label (U : Finset (Fin G.n)) : Fin U.card ≃ ↥U :=
  Fintype.equivOfCardEq (by simp)

noncomputable def restriction (G : Graph) (U : Finset (Fin G.n)) : Graph :=
  ⟨U.card, G.graph.comap (fun i => (label U i).val)⟩

theorem restriction_minor (U : Finset (Fin G.n)) : (restriction G U).Minor G :=
  ⟨Model.ofInjectiveHom _ (Subtype.val_injective.comp (label U).injective) (fun h => h)⟩

theorem incident_singleton_eq (v : Fin G.n) : G.incident {v} = G.deg v := by
  classical
  have eq : incidentEdges G.graph {v} = G.graph.incidenceFinset v := by
    ext e
    simp only [mem_incidentEdges,Finset.mem_singleton,exists_eq_left,
      SimpleGraph.mem_incidenceFinset,SimpleGraph.incidenceSet,Set.mem_setOf_eq]
  exact (congrArg Finset.card eq).trans (G.graph.card_incidenceFinset_eq_degree _)

/-- Deleting a vertex set loses exactly its incident edges. -/
theorem restriction_count (B : Finset (Fin G.n)) :
    (restriction G Bᶜ).edges + G.incident B = G.edges := by
  classical
  let U := Bᶜ
  let H := restriction G U
  let f (i : Fin H.n) : Fin G.n := (label U i).val
  let E := H.graph.edgeFinset.image (Sym2.map f)
  have im : E = G.graph.edgeFinset \ incidentEdges G.graph B := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      constructor
      · intro h
        obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp h
        induction t using Sym2.inductionOn with
        | _ i j =>
          have adj : G.graph.Adj (f i) (f j) := SimpleGraph.mem_edgeFinset.mp ht
          have outside (k : Fin H.n) : f k ∉ B := Finset.mem_compl.mp (label U k).property
          change s(f i,f j) = s(a,b) at eq
          rw [← eq]
          apply Finset.mem_sdiff.mpr
          refine ⟨SimpleGraph.mem_edgeFinset.mpr adj,?_⟩
          intro he
          obtain ⟨_,v,hv,ends⟩ := (mem_incidentEdges _ _ _).mp he
          rcases Sym2.mem_iff.mp ends with e | e
          · exact outside i (e ▸ hv)
          · exact outside j (e ▸ hv)
      · intro h
        obtain ⟨edge,miss⟩ := Finset.mem_sdiff.mp h
        have out (v : Fin G.n) (hv : v ∈ s(a,b)) : v ∈ U := by
          apply Finset.mem_compl.mpr
          intro inB
          exact miss ((mem_incidentEdges _ _ _).mpr ⟨SimpleGraph.mem_edgeFinset.mp edge,v,inB,hv⟩)
        obtain ⟨i,hi⟩ := (label U).surjective ⟨a,out a (Sym2.mem_mk_left _ _)⟩
        obtain ⟨j,hj⟩ := (label U).surjective ⟨b,out b (Sym2.mem_mk_right _ _)⟩
        have ei : f i = a := congrArg Subtype.val hi
        have ej : f j = b := congrArg Subtype.val hj
        exact Finset.mem_image.mpr ⟨s(i,j),SimpleGraph.mem_edgeFinset.mpr
          (show G.graph.Adj (f i) (f j) by simpa [ei,ej] using SimpleGraph.mem_edgeFinset.mp edge),
          by change s(f i,f j) = s(a,b); rw [ei,ej]⟩
  have inj : Function.Injective f := Subtype.val_injective.comp (label U).injective
  have count := congrArg Finset.card im
  change (H.graph.edgeFinset.image _).card = _ at count
  rw [Finset.card_image_of_injective _ (Sym2.map.injective inj)] at count
  change H.graph.edgeFinset.card + _ = _
  rw [count]
  apply Finset.card_sdiff_add_card_eq_card
  intro e he
  exact SimpleGraph.mem_edgeFinset.mpr ((mem_incidentEdges _ _ _).mp he).1

/-- A nonempty connected component of one shore of a minimum cut meets
every separator vertex. The component is kept in the original graph. -/
theorem fullComponent {k : ℕ} (conn : KConnected k G)
    {A B S : Finset (Fin G.n)} (sep : G.Separated A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (bound : G.boundary A ⊆ S) (size : S.card ≤ k) :
    ∃ D ⊆ A, D.Nonempty ∧ G.boundary D = S ∧
      ∀ x ∈ D, ∀ y ∈ D, Within G.graph (· ∈ D) x y := by
  classical
  obtain ⟨a,ha⟩ := ha
  let D := Finset.univ.filter (fun x => Within G.graph (· ∈ A) a x)
  have mem (v : Fin G.n) : v ∈ D ↔ Within G.graph (· ∈ A) a v := by simp [D]
  have sub : D ⊆ A := fun x hx => ((mem _).mp hx).finish
  have ne : D.Nonempty := ⟨a,(mem _).mpr (.refl ha)⟩
  have lower := conn.2 D B ne hb ⟨sep.1.mono_left sub,fun x hx => sep.2 x (sub hx)⟩
  have upper : G.boundary D ⊆ S := by
    intro x hx
    obtain ⟨out,y,hy,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    exact bound ((mem_vertexBoundary _ _ _).mpr
      ⟨fun inA => out ((mem _).mpr (((mem _).mp hy).step e inA)),y,sub hy,e⟩)
  refine ⟨D,sub,ne,Finset.eq_of_subset_of_card_le upper (size.trans lower),?_⟩
  intro x hx y hy
  exact ((((mem _).mp hx).inComponent.reverse.trans ((mem _).mp hy).inComponent).mono
    (fun _ h => (mem _).mpr h))

/-- In the retained graph, add one missing edge whose two ends both touch a
connected deleted set. Absorbing that set into the first end witnesses the minor. -/
theorem fillMissingEdgeLabelled (U D : Finset (Fin G.n)) (dis : Disjoint D U)
    (conn : ∀ v ∈ D, ∀ w ∈ D, Within G.graph (· ∈ D) v w)
    {x y : Fin G.n} (hx : x ∈ U) (hy : y ∈ U)
    (bx : x ∈ G.boundary D) (by' : y ∈ G.boundary D) (ne : x ≠ y) (no : ¬G.graph.Adj x y) :
    ∃ J : Graph, ∃ e : Fin J.n ≃ ↥U, J.n = U.card ∧ (restriction G U).edges + 1 = J.edges ∧
      J.Minor G ∧ ∀ i j, J.graph.Adj i j ↔ G.graph.Adj (e i).val (e j).val ∨
        s((e i).val,(e j).val) = s(x,y) := by
  classical
  let H := restriction G U
  let f (i : Fin H.n) : Fin G.n := (label U i).val
  have inj : Function.Injective f := Subtype.val_injective.comp (label U).injective
  obtain ⟨s,hs⟩ := (label U).surjective ⟨x,hx⟩
  obtain ⟨t,ht⟩ := (label U).surjective ⟨y,hy⟩
  have sx : f s = x := congrArg Subtype.val hs
  have ty : f t = y := congrArg Subtype.val ht
  have st : s ≠ t := fun h => ne (sx.symm.trans ((congrArg f h).trans ty))
  have miss : ¬H.graph.Adj s t := by
    change ¬G.graph.Adj (f s) (f t)
    rwa [sx,ty]
  let J : Graph := ⟨H.n,H.graph ⊔ SimpleGraph.fromEdgeSet {s(s,t)}⟩
  have adj (i j : Fin H.n) : J.graph.Adj i j ↔ H.graph.Adj i j ∨ s(i,j) = s(s,t) := by
    change H.graph.Adj i j ∨ (s(i,j) ∈ ({s(s,t)} : Set _) ∧ i ≠ j) ↔ _
    simp only [Set.mem_singleton_iff]
    have distinct (e : s(i,j) = s(s,t)) : i ≠ j := by
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact st | exact st.symm
    tauto
  have added : J.graph.edgeFinset = insert s(s,t) H.graph.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j => simp only [Finset.mem_insert,SimpleGraph.mem_edgeFinset]; exact (adj i j).trans or_comm
  have counted := congrArg Finset.card added
  rw [Finset.card_insert_of_not_mem (fun h => miss (SimpleGraph.mem_edgeFinset.mp h))] at counted
  have count : H.edges + 1 = J.edges := by
    simpa only [edges,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card] using counted.symm
  let bag (i : Fin H.n) (z : Fin G.n) := z = f i ∨ i = s ∧ z ∈ D
  obtain ⟨_,u,ud,ux⟩ := (mem_vertexBoundary _ _ _).mp bx
  obtain ⟨_,v,vd,vy⟩ := (mem_vertexBoundary _ _ _).mp by'
  have reach {i z} (h : bag i z) : Within G.graph (bag i) z (f i) := by
    rcases h with h | ⟨rfl,inD⟩
    · subst z; exact .refl (.inl rfl)
    · exact ((conn z inD u ud).mono (fun w hw => Or.inr ⟨rfl,hw⟩)).step (sx ▸ ux) (.inl rfl)
  refine ⟨J,label U,rfl,count,?_,?_⟩
  swap
  · intro i j
    rw [adj]
    refine or_congr Iff.rfl ?_
    change s(i,j) = s(s,t) ↔ Sym2.map f s(i,j) = s(x,y)
    rw [← sx,← ty]
    exact (Sym2.map.injective inj).eq_iff.symm
  refine ⟨{ bag := bag
            inhabited := fun i => ⟨f i,.inl rfl⟩
            exclusive := ?_
            connected := fun hi hj => (reach hi).trans (reach hj).reverse
            contact := ?_ }⟩
  · intro i j z hi hj
    rcases hi with h | ⟨hi,h⟩ <;> rcases hj with q | ⟨hj,q⟩
    · exact inj (h.symm.trans q)
    · exact (Finset.disjoint_left.mp dis q (show z ∈ U by rw [h]; exact (label U i).property)).elim
    · exact (Finset.disjoint_left.mp dis h (show z ∈ U by rw [q]; exact (label U j).property)).elim
    · exact hi.trans hj.symm
  · intro i j he
    rcases (adj i j).mp he with e | eq
    · exact ⟨f i,f j,.inl rfl,.inl rfl,e⟩
    · rcases Sym2.eq_iff.mp eq with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> rw [hi,hj]
      · exact ⟨v,f _,.inr ⟨rfl,vd⟩,.inl rfl,ty ▸ vy⟩
      · exact ⟨f _,v,.inl rfl,.inr ⟨rfl,vd⟩,ty ▸ vy.symm⟩

end C21.Graph.BilightGlobal
