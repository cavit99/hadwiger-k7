import C21.Reduction
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! A single edge contraction, with a branch model, its connectivity loss and edge count. -/
namespace C21.Graph

noncomputable def deg (G : Graph) (v : Fin G.n) : ℕ := by classical exact G.graph.degree v

noncomputable def trianglesOn (G : Graph) (v w : Fin G.n) : ℕ := by
  classical exact (Finset.univ.filter (fun x => G.graph.Adj v x ∧ G.graph.Adj w x)).card

theorem degree_of_connected {G : Graph} {k : ℕ} (hc : KConnected k G) (v : Fin G.n) :
    k ≤ G.deg v := by
  classical
  let N := G.graph.neighborFinset v
  have eq : G.boundary {v} = N := by
    ext w
    rw [mem_vertexBoundary]
    simp [N, SimpleGraph.mem_neighborFinset, and_iff_right_of_imp (fun h : G.graph.Adj v w => h.ne.symm)]
  by_cases h : ∃ w, w ≠ v ∧ ¬G.graph.Adj v w
  · obtain ⟨w,hne,hno⟩ := h
    have sep : G.Separated {v} {w} := by simpa [Separated,anticompletePair] using And.intro hne.symm hno
    have lb := hc.2 {v} {w} (Finset.singleton_nonempty v) (Finset.singleton_nonempty w) sep
    rw [eq] at lb
    exact lb
  · have all : N = Finset.univ.erase v := by
      ext w
      simp only [N,SimpleGraph.mem_neighborFinset,Finset.mem_erase,Finset.mem_univ,and_true]
      exact ⟨fun edge => edge.ne.symm,fun ne => by_contra fun no => h ⟨w,ne,no⟩⟩
    have count := Finset.card_erase_add_one (Finset.mem_univ v)
    rw [← all] at count
    have lt := hc.1
    change k ≤ N.card
    simp only [Finset.card_univ,Fintype.card_fin] at count
    omega

/-- A surjection that folds x onto y and is one-to-one on the remaining vertices. -/
structure Fold (G : Graph) (x y : Fin G.n) where
  distinct : x ≠ y
  n : ℕ
  order : n + 1 = G.n
  q : Fin G.n → Fin n
  rep : Fin n → Fin G.n
  section_q : ∀ i, q (rep i) = i
  rep_ne : ∀ i, rep i ≠ x
  fold : q x = q y
  rep_q : ∀ {z}, z ≠ x → rep (q z) = z

noncomputable def makeFold (G : Graph) {x y : Fin G.n} (ne : x ≠ y) : Fold G x y := by
  classical
  let W := {z : Fin G.n // z ≠ x}
  let lab := Fintype.equivFin W
  let rep (i : Fin (Fintype.card W)) := (lab.symm i).val
  let q (z : Fin G.n) := if h : z = x then lab ⟨y,ne.symm⟩ else lab ⟨z,h⟩
  refine ⟨ne,Fintype.card W,?_,q,rep,?_,?_,?_,?_⟩
  · have h : Fintype.card W = G.n - 1 := by simp [W]
    have hn := x.isLt
    omega
  · intro i
    have h := (lab.symm i).property
    simp [q,rep,h]
  · exact fun i => (lab.symm i).property
  · simp [q,ne.symm]
  · intro z hz
    simp [rep,q,hz]

private def Fold.host {G : Graph} {x y : Fin G.n} (F : Fold G x y) : Graph where
  n := F.n
  graph := {
    Adj := fun i j => i ≠ j ∧ ∃ a b, F.q a = i ∧ F.q b = j ∧ G.graph.Adj a b
    symm := by constructor; rintro i j ⟨n,a,b,ha,hb,e⟩; exact ⟨n.symm,b,a,hb,ha,e.symm⟩
    loopless := by constructor; exact fun i h => h.1 rfl }

/-- The labelled quotient graph obtained by identifying x with y. Its
vertices are the surviving vertices, enumerated by a finite equivalence;
distinct labels are adjacent exactly when their fibres have an edge. -/
noncomputable def edgeContraction {G : Graph} {x y : Fin G.n} (edge : G.graph.Adj x y) : Graph :=
  (makeFold G edge.ne).host

theorem Fold.same {G : Graph} {x y a b : Fin G.n} (F : Fold G x y)
    (h : F.q a = F.q b) : a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  by_cases ha : a = x
  · subst a
    by_cases hb : b = x
    · exact .inl hb.symm
    · exact .inr (.inl ⟨rfl,(F.rep_q hb).symm.trans ((congrArg F.rep (h.symm.trans F.fold)).trans (F.rep_q F.distinct.symm))⟩)
  · by_cases hb : b = x
    · subst b
      exact .inr (.inr ⟨(F.rep_q ha).symm.trans ((congrArg F.rep (h.trans F.fold)).trans (F.rep_q F.distinct.symm)),rfl⟩)
    · exact .inl ((F.rep_q ha).symm.trans ((congrArg F.rep h).trans (F.rep_q hb)))

private theorem Fold.minor {G : Graph} {x y : Fin G.n} (F : Fold G x y)
    (edge : G.graph.Adj x y) : F.host.Minor G := by
  refine ⟨{ bag := fun i z => F.q z = i
            inhabited := fun i => ⟨F.rep i,F.section_q i⟩
            exclusive := fun a b => a.symm.trans b
            connected := ?_
            contact := ?_ }⟩
  · intro i a b ha hb
    rcases F.same (ha.trans hb.symm) with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · subst b; exact .refl ha
    · exact .step (.refl ha) edge hb
    · exact .step (.refl ha) edge.symm hb
  · rintro i j ⟨_,a,b,ha,hb,adj⟩
    exact ⟨a,b,ha,hb,adj⟩

private noncomputable def Fold.pre {G : Graph} {x y : Fin G.n} (F : Fold G x y)
    (A : Finset (Fin F.n)) : Finset (Fin G.n) := by
  classical exact Finset.univ.filter (fun z => F.q z ∈ A)

private theorem Fold.mem_pre {G : Graph} {x y : Fin G.n} (F : Fold G x y)
    (A : Finset (Fin F.n)) (z : Fin G.n) : z ∈ F.pre A ↔ F.q z ∈ A := by simp [Fold.pre]

private theorem Fold.card_pre_le {G : Graph} {x y : Fin G.n} (F : Fold G x y)
    (A : Finset (Fin F.n)) : (F.pre A).card ≤ A.card + 1 := by
  classical
  have sub : F.pre A ⊆ insert x (A.image F.rep) := by
    intro z hz
    by_cases h : z = x
    · simp [h]
    · have qmem : F.q z ∈ A := by simpa [Fold.pre] using hz
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨F.q z,qmem,F.rep_q h⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by
    have := Finset.card_image_le (f := F.rep) (s := A)
    omega))

private theorem Fold.liftSeparated {G : Graph} {x y : Fin G.n} (F : Fold G x y)
    {A B : Finset (Fin F.n)} (ha : A.Nonempty) (hb : B.Nonempty) (sep : F.host.Separated A B) :
    (F.pre A).Nonempty ∧ (F.pre B).Nonempty ∧ G.Separated (F.pre A) (F.pre B) ∧
      G.boundary (F.pre A) ⊆ F.pre (F.host.boundary A) := by
  classical
  have pre_mem (C : Finset (Fin F.n)) (z : Fin G.n) : z ∈ F.pre C ↔ F.q z ∈ C := by simp [Fold.pre]
  have nonempty (C : Finset (Fin F.n)) (h : C.Nonempty) : (F.pre C).Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨F.rep i,(pre_mem _ _).mpr (by rwa [F.section_q])⟩
  have sep' : G.Separated (F.pre A) (F.pre B) := by
    refine ⟨Finset.disjoint_left.mpr (fun {_} ha hb => Finset.disjoint_left.mp sep.1
      ((pre_mem _ _).mp ha) ((pre_mem _ _).mp hb)),?_⟩
    intro a ha' b hb' adj
    have qa := (pre_mem _ _).mp ha'
    have qb := (pre_mem _ _).mp hb'
    exact sep.2 _ qa _ qb ⟨fun h => Finset.disjoint_left.mp sep.1 (h ▸ qa) qb,a,b,rfl,rfl,adj⟩
  have sub : G.boundary (F.pre A) ⊆ F.pre (F.host.boundary A) := by
    intro z hz
    obtain ⟨out,a,ha',adj⟩ := (mem_vertexBoundary _ _ _).mp hz
    have qa := (pre_mem _ _).mp ha'
    have qz : F.q z ∉ A := fun h => out ((pre_mem _ _).mpr h)
    exact (pre_mem _ _).mpr ((mem_vertexBoundary _ _ _).mpr
      ⟨qz,F.q a,qa,fun h => qz (h ▸ qa),a,z,rfl,rfl,adj⟩)
  exact ⟨nonempty A ha,nonempty B hb,sep',sub⟩

private theorem Fold.connected {G : Graph} {x y : Fin G.n} (F : Fold G x y)
    {k : ℕ} (conn : KConnected (k+1) G) : KConnected k F.host := by
  classical
  refine ⟨by change k < F.n; have := conn.1; have := F.order; omega,?_⟩
  intro A B ha hb sep
  obtain ⟨ha',hb',sep',sub⟩ := F.liftSeparated ha hb sep
  have lower := conn.2 _ _ ha' hb' sep'
  have bound := (Finset.card_le_card sub).trans (F.card_pre_le _)
  exact Nat.le_of_succ_le_succ (lower.trans bound)

/-- Retain all old edges except xy and one edge xz for each common neighbour z.
Projection is injective on precisely this retained set. -/
private theorem Fold.count {G : Graph} {x y : Fin G.n} (F : Fold G x y) :
    G.edges ≤ F.host.edges + 1 + G.trianglesOn x y := by
  classical
  let common := Finset.univ.filter (fun z => G.graph.Adj x z ∧ G.graph.Adj y z)
  let removed := insert s(x,y) (common.image (fun z => s(x,z)))
  let kept := G.graph.edgeFinset \ removed
  have adjacent {a b} (h : s(a,b) ∈ kept) : G.graph.Adj a b :=
    SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp h).1
  have mainRemoved : s(x,y) ∉ kept := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have duplicate {z} (h : s(x,z) ∈ kept) (other : G.graph.Adj y z) : False := by
    have hz : z ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjacent h,other⟩
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  have conflict {b d} (hb : s(x,b) ∈ kept) (hd : s(y,d) ∈ kept) (same : F.q b = F.q d) : False := by
    rcases F.same same with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact duplicate hb (adjacent hd)
    · exact (adjacent hb).ne rfl
    · exact mainRemoved hb
  have aligned {a b c d} (h : s(a,b) ∈ kept) (h' : s(c,d) ∈ kept)
      (ac : F.q a = F.q c) (bd : F.q b = F.q d) : a = c := by
    rcases F.same ac with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact (conflict h h' bd).elim
    · exact (conflict h' h bd.symm).elim
  have ordered {a b c d} (h : s(a,b) ∈ kept) (h' : s(c,d) ∈ kept)
      (ac : F.q a = F.q c) (bd : F.q b = F.q d) : s(a,b) = s(c,d) := by
    refine Sym2.eq_iff.mpr (.inl ⟨aligned h h' ac bd,?_⟩)
    exact aligned (Sym2.eq_swap ▸ h) (Sym2.eq_swap ▸ h') bd ac
  have map_into : ∀ e ∈ kept, Sym2.map F.q e ∈ F.host.graph.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      apply SimpleGraph.mem_edgeFinset.mpr
      have ne : F.q a ≠ F.q b := by
        intro eq
        rcases F.same eq with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (adjacent h).ne rfl
        · exact mainRemoved h
        · exact mainRemoved (Sym2.eq_swap ▸ h)
      exact ⟨ne,a,b,rfl,rfl,adjacent h⟩
  have inj : (kept : Set (Sym2 (Fin G.n))).InjOn (Sym2.map F.q) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h f
      induction f using Sym2.ind with
      | _ c d =>
        intro h' eq
        rcases Sym2.eq_iff.mp eq with ⟨ac,bd⟩ | ⟨ad,bc⟩
        · exact ordered h h' ac bd
        · exact (ordered h (Sym2.eq_swap ▸ h') ad bc).trans Sym2.eq_swap
  have injection := Finset.card_le_card_of_injOn _ map_into inj
  have oldEdges : G.graph.edgeFinset ⊆ kept ∪ removed := by
    intro e he
    by_cases h : e ∈ removed
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,h⟩)
  have count := (Finset.card_le_card oldEdges).trans (Finset.card_union_le _ _)
  have discarded := Finset.card_insert_le s(x,y) (common.image (fun z => s(x,z)))
  have commonBound := Finset.card_image_le (s := common) (f := fun z => s(x,z))
  change G.graph.edgeFinset.card ≤ F.host.graph.edgeFinset.card + 1 + common.card
  change removed.card ≤ _ at discarded
  omega

/-- Contracting an edge drops the order by one, loses at most one unit of
vertex connectivity, and loses at most one edge plus the edge's triangle count. -/
theorem contractEdge {G : Graph} {x y : Fin G.n} (edge : G.graph.Adj x y)
    {k : ℕ} (conn : KConnected (k+1) G) : ∃ H : Graph, H.n + 1 = G.n ∧
    H.Minor G ∧ KConnected k H ∧ G.edges ≤ H.edges + 1 + G.trianglesOn x y := by
  let F := makeFold G edge.ne
  exact ⟨F.host,F.order,F.minor edge,F.connected conn,F.count⟩

/-- Every incident edge in the quotient has a lift incident to the preimage
shore. If w belongs to the shore and sees both contracted ends, the edge xw
can be omitted from the lifts: yw has the same image. -/
private theorem Fold.incident_lift {G : Graph} {x y : Fin G.n} (F : Fold G x y)
    (A : Finset (Fin F.n)) : F.host.incident A ≤ G.incident (F.pre A) ∧
    ∀ w ∈ F.pre A, G.graph.Adj x w → G.graph.Adj y w →
      F.host.incident A < G.incident (F.pre A) := by
  classical
  let I := incidentEdges G.graph (F.pre A)
  let J := incidentEdges F.host.graph A
  have image_le (K : Finset (Sym2 (Fin G.n)))
      (surj : ∀ i j, F.host.graph.Adj i j → i ∈ A ∨ j ∈ A →
        ∃ e ∈ K, Sym2.map F.q e = s(i,j)) : J.card ≤ K.card := by
    have sub : J ⊆ K.image (Sym2.map F.q) := by
      intro e
      induction e using Sym2.inductionOn with
      | _ i j =>
        intro he
        obtain ⟨edge,z,hz,hit⟩ := (mem_incidentEdges _ _ _).mp he
        rcases Sym2.mem_iff.mp hit with rfl | rfl
        · exact Finset.mem_image.mpr (surj _ _ edge (.inl hz))
        · exact Finset.mem_image.mpr (surj _ _ edge (.inr hz))
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have lifted {i j : Fin F.n} (h : F.host.graph.Adj i j) (touch : i ∈ A ∨ j ∈ A) :
      ∃ e ∈ I, Sym2.map F.q e = s(i,j) := by
    obtain ⟨_,a,b,rfl,rfl,edge⟩ := h
    refine ⟨s(a,b),(mem_incidentEdges _ _ _).mpr ⟨edge,?_⟩,rfl⟩
    rcases touch with h | h
    · exact ⟨a,by simpa [Fold.pre] using h,Sym2.mem_mk_left _ _⟩
    · exact ⟨b,by simpa [Fold.pre] using h,Sym2.mem_mk_right _ _⟩
  refine ⟨image_le I (fun _ _ => lifted),?_⟩
  intro w hw xw yw
  have present : s(x,w) ∈ I := (mem_incidentEdges _ _ _).mpr ⟨xw,w,hw,Sym2.mem_mk_right _ _⟩
  have bound := image_le (I.erase s(x,w)) (by
    intro i j edge touch
    obtain ⟨e,he,eq⟩ := lifted edge touch
    by_cases erased : e = s(x,w)
    · subst e
      have different : s(y,w) ≠ s(x,w) := by
        intro h
        rcases Sym2.eq_iff.mp h with h | h
        · exact F.distinct h.1.symm
        · exact yw.ne h.1
      have inside : s(y,w) ∈ I := (mem_incidentEdges _ _ _).mpr ⟨yw,w,hw,Sym2.mem_mk_right _ _⟩
      exact ⟨s(y,w),Finset.mem_erase.mpr ⟨different,inside⟩,
        (show s(F.q y,F.q w) = s(F.q x,F.q w) by rw [F.fold]).trans eq⟩
    · exact ⟨e,Finset.mem_erase.mpr ⟨erased,he⟩,eq⟩)
  have card := Finset.card_erase_add_one present
  change J.card < I.card
  omega

/-- One contraction and one preimage operation for all its shores. A small
boundary in the quotient lifts to five vertices including both contracted
ends. The shore keeps its order and all incident edges, with a strict gain
if it contains any common neighbour of the ends. -/
theorem contractEdgeWithShoreLift {G : Graph} {x y : Fin G.n}
    (edge : G.graph.Adj x y) (conn : KConnected 5 G) :
    ∃ (H : Graph) (pre : Finset (Fin H.n) → Finset (Fin G.n)),
      H = edgeContraction edge ∧ H.n + 1 = G.n ∧ H.Minor G ∧ KConnected 4 H ∧
      G.edges ≤ H.edges + 1 + G.trianglesOn x y ∧
      ∀ A B, A.Nonempty → B.Nonempty → H.Separated A B → (H.boundary A).card ≤ 4 →
        (pre A).card = A.card ∧ B.card ≤ (pre B).card ∧ G.Separated (pre A) (pre B) ∧
        (G.boundary (pre A)).card = 5 ∧ x ∈ G.boundary (pre A) ∧ y ∈ G.boundary (pre A) ∧
        H.incident A ≤ G.incident (pre A) ∧
        ∀ w ∈ pre A, G.graph.Adj x w → G.graph.Adj y w → H.incident A < G.incident (pre A) := by
  classical
  let F := makeFold G edge.ne
  refine ⟨F.host,F.pre,rfl,F.order,F.minor edge,F.connected conn,F.count,?_⟩
  intro A B ha hb sep small
  obtain ⟨ha',hb',sep',sub⟩ := F.liftSeparated ha hb sep
  let S := G.boundary (F.pre A)
  have lower : 5 ≤ S.card := conn.2 _ _ ha' hb' sep'
  have upper : S.card ≤ (F.host.boundary A).card + 1 :=
    (Finset.card_le_card sub).trans (F.card_pre_le _)
  have both : x ∈ S ∧ y ∈ S := by
    by_contra missing
    have injective : (S : Set (Fin G.n)).InjOn F.q := by
      intro u hu v hv eq
      rcases F.same eq with same | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact same
      · exact (missing ⟨hu,hv⟩).elim
      · exact (missing ⟨hv,hu⟩).elim
    have maps {a : Fin G.n} (mem : a ∈ S) : F.q a ∈ F.host.boundary A := by
      exact (F.mem_pre _ a).mp (sub mem)
    have bound : S.card ≤ (F.host.boundary A).card :=
      Finset.card_le_card_of_injOn F.q (fun _ hz => maps hz) injective
    omega
  have card_le (C : Finset (Fin F.n)) : C.card ≤ (F.pre C).card := by
    exact Finset.card_le_card_of_injOn F.rep
      (fun i hi => by simpa [Fold.pre,F.section_q] using hi)
      (fun i _ j _ h => by simpa [F.section_q] using congrArg F.q h)
  have outside := ((mem_vertexBoundary _ _ _).mp both.1).1
  have card_upper : (F.pre A).card ≤ A.card := Finset.card_le_card_of_injOn F.q
    (fun u hu => (F.mem_pre A u).mp hu) (by
      intro u hu v hv eq
      rcases F.same eq with same | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact same
      · exact (outside hu).elim
      · exact (outside hv).elim)
  exact ⟨Nat.le_antisymm card_upper (card_le A),card_le B,sep',by change S.card = 5; omega,
    both.1,both.2,F.incident_lift A⟩

/-- The actual edge contraction, with simultaneous preimages of both sides
of every separation whose first shore has boundary at most four. Five-connectivity
forces both ends of the edge onto the five-vertex boundary of that preimage. -/
theorem contractEdgeWithCutLift {G : Graph} {x y : Fin G.n}
    (edge : G.graph.Adj x y) (conn : KConnected 5 G) :
    ∃ H : Graph, H = edgeContraction edge ∧ H.n + 1 = G.n ∧ H.Minor G ∧ KConnected 4 H ∧
      G.edges ≤ H.edges + 1 + G.trianglesOn x y ∧
      ∀ A B : Finset (Fin H.n), A.Nonempty → B.Nonempty → H.Separated A B →
        (H.boundary A).card ≤ 4 →
        ∃ U V : Finset (Fin G.n), A.card ≤ U.card ∧ B.card ≤ V.card ∧
          G.Separated U V ∧ (G.boundary U).card = 5 ∧
          x ∈ G.boundary U ∧ y ∈ G.boundary U := by
  obtain ⟨H,pre,heq,order,minor,four,count,lift⟩ := contractEdgeWithShoreLift edge conn
  refine ⟨H,heq,order,minor,four,count,?_⟩
  intro A B ha hb sep small
  obtain ⟨ca,cb,s,bd,hx,hy,_⟩ := lift A B ha hb sep small
  exact ⟨pre A,pre B,ca.ge,cb,s,bd,hx,hy⟩

/-- If an edge contraction in a five-connected graph fails bilightness,
the preimage of a witnessing shore has boundary exactly five. Both ends
of the prescribed edge occur on that very boundary. -/
theorem contractEdgeBilightOrBoundary {G : Graph} {x y : Fin G.n}
    (edge : G.graph.Adj x y) (conn : KConnected 5 G) :
    (∃ H : Graph, H.n + 1 = G.n ∧ H.Minor G ∧ H.Bilight ∧
      G.edges ≤ H.edges + 1 + G.trianglesOn x y) ∨
    ∃ A B : Finset (Fin G.n), A.Nonempty ∧ B.Nonempty ∧ G.Separated A B ∧
      (G.boundary A).card = 5 ∧ x ∈ G.boundary A ∧ y ∈ G.boundary A := by
  classical
  obtain ⟨H,_,order,minor,_,count,lift⟩ := contractEdgeWithCutLift edge conn
  by_cases hil : H.Bilight
  · exact Or.inl ⟨H,order,minor,hil,count⟩
  right
  by_contra no
  apply hil
  intro A B ha hb sep small _ _ _
  obtain ⟨U,V,cu,cv,apart,bound,ends⟩ := lift A B ha hb sep small
  exact no ⟨U,V,Finset.card_pos.mp ((Finset.card_pos.mpr ha).trans_le cu),
    Finset.card_pos.mp ((Finset.card_pos.mpr hb).trans_le cv),apart,bound,ends⟩

/-- Deleting an edge in a six-connected host cannot create two anticomplete
nonempty sets with boundary at most four. This gives the same-order step
in the minimum-counterexample argument directly from six-connectivity. -/
theorem deleteEdgeBilight {G : Graph} {x y : Fin G.n} (edge : G.graph.Adj x y)
    (six : KConnected 6 G) :
    ∃ H : Graph, H.n = G.n ∧ H.edges + 1 = G.edges ∧ H.Minor G ∧ H.Bilight := by
  classical
  let E : Finset (Sym2 (Fin G.n)) := {s(x,y)}
  let H : Graph := ⟨G.n,G.graph.deleteEdges (E : Set _)⟩
  have adj (a b : Fin G.n) : H.graph.Adj a b ↔ G.graph.Adj a b ∧ s(a,b) ≠ s(x,y) := by
    simp [H,E]
  have guard (A : Finset (Fin G.n)) : ∃ t : Fin G.n,
      G.boundary A ⊆ insert t (H.boundary A) := by
    refine ⟨if x ∈ A then y else x,?_⟩
    intro w hw
    obtain ⟨away,a,ha,aw⟩ := (mem_vertexBoundary _ _ _).mp hw
    by_cases eq : s(a,w) = s(x,y)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [ha]
      · simp [away]
    · exact Finset.mem_insert_of_mem ((mem_vertexBoundary _ _ _).mpr ⟨away,a,ha,(adj a w).mpr ⟨aw,eq⟩⟩)
  have bound (A : Finset (Fin G.n)) : (G.boundary A).card ≤ (H.boundary A).card + 1 := by
    obtain ⟨t,ht⟩ := guard A
    exact (Finset.card_le_card ht).trans (Finset.card_insert_le _ _)
  have count : H.edges + 1 = G.edges := by
    unfold edges
    dsimp only [H]
    rw [SimpleGraph.edgeFinset_deleteEdges]
    simpa [E,Finset.sdiff_singleton_eq_erase] using
      (Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr edge : s(x,y) ∈ G.graph.edgeFinset))
  refine ⟨H,rfl,count,⟨Model.ofInjectiveHom id Function.injective_id (fun {a b} h => ((adj a b).mp h).1)⟩,?_⟩
  intro A B ha hb sep smallA smallB _ _
  obtain ⟨t,cover⟩ := guard A
  have unique (b : Fin G.n) (h : b ∈ B) : b = t := by
    by_contra other
    have out : b ∉ A := fun ha => Finset.disjoint_left.mp sep.1 ha h
    have notAdj (a : Fin G.n) (aA : a ∈ A) (e : G.graph.Adj a b) : False := by
      have inside := cover ((mem_vertexBoundary _ _ _).mpr ⟨out,a,aA,e⟩)
      rcases Finset.mem_insert.mp inside with eq | h'
      · exact other eq
      · obtain ⟨_,z,hz,hzb⟩ := (mem_vertexBoundary _ _ _).mp h'
        exact sep.2 z hz b h hzb
    have apart : G.Separated A {b} := by
      refine ⟨Finset.disjoint_singleton_right.mpr out,?_⟩
      intro a hA z hz e
      have := Finset.mem_singleton.mp hz
      exact notAdj a hA (this ▸ e)
    have large := six.2 A {b} ha (Finset.singleton_nonempty b) apart
    have up := bound A
    change (H.boundary A).card ≤ 4 at smallA
    omega
  obtain ⟨b,hb'⟩ := hb
  have one : B = {t} := by
    ext z
    constructor
    · exact fun hz => Finset.mem_singleton.mpr (unique z hz)
    · intro hz
      rw [Finset.mem_singleton.mp hz,← unique b hb']
      exact hb'
  have eqBoundary : G.boundary {t} = G.graph.neighborFinset t := by
    ext w
    rw [mem_vertexBoundary]
    simp [SimpleGraph.mem_neighborFinset,and_iff_right_of_imp (fun h : G.graph.Adj t w => h.ne.symm)]
  have high := degree_of_connected six t
  have atMost := bound B
  rw [one,eqBoundary] at atMost
  rw [one] at smallB
  change 6 ≤ (G.graph.neighborFinset t).card at high
  change (H.boundary {t}).card ≤ 4 at smallB
  omega

end C21.Graph
