module

public import Paper2.ExtHT2018.TEdgeDescent
public import Paper2.ExtHT2018.Tripod
public import Paper2.ExtHT2018.GenericFreeCross

/-! A fourth contact outside a facial triangle creates a weak T-edge. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

theorem addTripod_minor_of_subset {U : Type} {F : SimpleGraph U} {S T : Set U}
    (h : S ⊆ T) : IsMinor (addTripod F S) (addTripod F T) := by
  let f : addTripod F S →g addTripod F T := ⟨id,by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => exact (he.ne rfl).elim
      | some y => exact (addTripod_none_some T y).mpr (h ((addTripod_none_some S y).mp he))
    | some x =>
      cases y with
      | none => exact (addTripod_some_none T x).mpr (h ((addTripod_some_none S x).mp he))
      | some y => exact (addTripod_some_some T x y).mpr ((addTripod_some_some S x y).mp he)⟩
  exact ⟨MinorModel.ofHom f Function.injective_id⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- Three triangle contacts and a fourth contact outside the face
force a weak T-edge in the same expansion. -/
theorem fixed_mesh_tEdge_of_triangle_and_fourth {V : Type} {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    {C : A.graph.Subgraph} (hC : C ∈ A.disks) {a b c t : A.Vertex}
    (hab : C.Adj a b) (hbc : C.Adj b c) (hca : C.Adj c a) (ht : t ∉ C.verts)
    (hm : IsMinor (addTripod A.graph ({a,b,c,t} : Set A.Vertex)) G) :
    ∃ x y, A.graph.Adj x y ∧ t ≠ x ∧ t ≠ y ∧
      (∀ P ∈ A.disks, P.Adj x y → t ∉ P.verts) ∧
      IsMinor (addEdge (subdivideEdge A.graph x y) none (some t)) G := by
  classical
  obtain ⟨hfinite,_⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  have hmeet := diskIntersections_of_expansion hexp triangular_diskIntersections
  have hta : t ≠ a := fun h => ht (h.symm ▸ hab.fst_mem)
  have htb : t ≠ b := fun h => ht (h.symm ▸ hbc.fst_mem)
  have htc : t ≠ c := fun h => ht (h.symm ▸ hca.fst_mem)
  have hcase : (∀ P ∈ A.disks, P.Adj a b → t ∉ P.verts) ∨
      (∀ P ∈ A.disks, P.Adj b c → t ∉ P.verts) ∨
      (∀ P ∈ A.disks, P.Adj c a → t ∉ P.verts) := by
    by_contra! h
    obtain ⟨⟨P,hP,habP,htP⟩,⟨Q,hQ,hbcQ,htQ⟩,R,hR,hcaR,htR⟩ := h
    have no_three {P : A.graph.Subgraph} (hP : P ∈ A.disks) (htP : t ∈ P.verts)
        (haP : a ∈ P.verts) (hbP : b ∈ P.verts) (hcP : c ∈ P.verts) : False := by
      have hne : C ≠ P := fun h => ht (h.symm ▸ htP)
      exact ((hmeet hC hP hne hab.ne ⟨hab.fst_mem,haP⟩ ⟨hab.snd_mem,hbP⟩).2.2 c
        ⟨hca.fst_mem,hcP⟩).elim hca.ne hbc.ne.symm
    have hPQ : P ≠ Q := fun e =>
      no_three hP htP habP.fst_mem habP.snd_mem (e.symm ▸ hbcQ.snd_mem)
    have hQR : Q ≠ R := fun e =>
      no_three hQ htQ (e.symm ▸ hcaR.snd_mem) hbcQ.fst_mem hbcQ.snd_mem
    have hRP : R ≠ P := fun e =>
      no_three hR htR hcaR.snd_mem (e.symm ▸ habP.snd_mem) hcaR.fst_mem
    have hAt := R.adj_sub (hmeet hR hP hRP hta.symm
      ⟨hcaR.snd_mem,habP.fst_mem⟩ ⟨htR,htP⟩).1
    have hBt := P.adj_sub (hmeet hP hQ hPQ htb.symm
      ⟨habP.snd_mem,hbcQ.fst_mem⟩ ⟨htP,htQ⟩).1
    have hCt := Q.adj_sub (hmeet hQ hR hQR htc.symm
      ⟨hbcQ.snd_mem,hcaR.fst_mem⟩ ⟨htQ,htR⟩).1
    have hClique : A.graph.IsClique ({a,b,c,t} : Set A.Vertex) := by
      rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) hn
      all_goals first
        | exact (hn rfl).elim
        | exact C.adj_sub hab | exact C.adj_sub hab.symm
        | exact C.adj_sub hbc | exact C.adj_sub hbc.symm
        | exact C.adj_sub hca | exact C.adj_sub hca.symm
        | exact hAt | exact hAt.symm | exact hBt | exact hBt.symm | exact hCt | exact hCt.symm
    have hN := fixed_mesh_expansion_clique_le_three hexp hClique
    rw [Set.ncard_insert_of_notMem (by simp [hab.ne,hca.ne.symm,hta.symm]),
      Set.ncard_insert_of_notMem (by simp [hbc.ne,htb.symm]),Set.ncard_pair htc.symm] at hN
    omega
  have make_obstruction {x y : A.Vertex} (hxy : A.graph.Adj x y) (htx : t ≠ x) (hty : t ≠ y)
      (hFace : ∀ P ∈ A.disks, P.Adj x y → t ∉ P.verts)
      (hSub : ({x,y,t} : Set A.Vertex) ⊆ {a,b,c,t}) :
      ∃ x y, A.graph.Adj x y ∧ t ≠ x ∧ t ≠ y ∧
        (∀ P ∈ A.disks, P.Adj x y → t ∉ P.verts) ∧
        IsMinor (addEdge (subdivideEdge A.graph x y) none (some t)) G :=
    ⟨x,y,hxy,htx,hty,hFace,(tEdge_minor_addTripod x y t).trans ((addTripod_minor_of_subset hSub).trans hm)⟩
  rcases hcase with h | h | h
  · exact make_obstruction (C.adj_sub hab) hta htb h (by rintro _ (rfl | rfl | rfl) <;> simp)
  · exact make_obstruction (C.adj_sub hbc) htb htc h (by rintro _ (rfl | rfl | rfl) <;> simp)
  · exact make_obstruction (C.adj_sub hca) htc hta h (by rintro _ (rfl | rfl | rfl) <;> simp)

/-- A free cross in a triangular patch of a conforming expansion
forces a weak T-edge on that expansion. -/
theorem fixed_mesh_tEdge_of_free_expansion_triangle {V : Type} [Finite V]
    {G : SimpleGraph V} (hG : WeaklyFourConnected G) {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (M : Subdivision A.graph G) {a b c : A.Vertex}
    (hab : A.graph.Adj a b) (hbc : A.graph.Adj b c) (hca : A.graph.Adj c a)
    (hFace : inducedSubgraph A.graph {a,b,c} ∈ A.disks) {K : G.Subgraph}
    (hCK : M.image (inducedSubgraph A.graph {a,b,c}) ≤ K)
    (hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image (inducedSubgraph A.graph {a,b,c})).verts)
    (hown : ∀ x ∈ K.verts \ (M.image (inducedSubgraph A.graph {a,b,c})).verts,
      ∀ y, G.Adj x y → K.Adj x y)
    (hFree : IsFreeCrossed K.spanningCoe
      (((M.path hab).append (M.path hbc)).append (M.path hca)).support.dropLast
      (triangularSegments M hab hbc hca)) :
    ∃ x y t, A.graph.Adj x y ∧ t ≠ x ∧ t ≠ y ∧
      (∀ P ∈ A.disks, P.Adj x y → t ∉ P.verts) ∧
      IsMinor (addEdge (subdivideEdge A.graph x y) none (some t)) G := by
  classical
  obtain ⟨hfinite,_⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  let C := inducedSubgraph A.graph ({a,b,c} : Set A.Vertex)
  have hC : C ∈ TriangularDisks A.graph := triangle_on hab hbc hca
  obtain ⟨P⟩ := exists_expansionProjection hexp
  have size : Nat.card (Vertex 4) ≤ Nat.card A.Vertex := minor_card_le P.toMinorModel
  have size₀ : 5 ≤ Nat.card (Vertex 4) := by simp [Vertex]
  have nh : 1 < C.vertsᶜ.ncard := by
    rw [Set.ncard_compl,hC.2.1]
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := (Set.one_lt_ncard (s := C.vertsᶜ)).mp nh
  have outside (z : A.Vertex) (hz : z ∉ C.verts) :
      M.branch z ∈ (M.image ⊤).verts \ (M.image C).verts :=
    ⟨(M.branch_mem_image_iff _ _).mpr trivial,fun h => hz ((M.branch_mem_image_iff _ _).mp h)⟩
  have houtside : 1 < ((M.image ⊤).verts \ (M.image C).verts).ncard :=
    (Set.one_lt_ncard (s := (M.image ⊤).verts \ (M.image C).verts)).mpr
      ⟨M.branch x,outside x hx,M.branch y,outside y hy,
      M.branch.injective.ne hxy⟩
  obtain ⟨t,ht,hm⟩ := exists_tetrapod_of_free_triangular_patch M hab hbc hca hG hCK hkiss hown houtside hFree
  have hmarks : insert t ({a,b,c} : Set A.Vertex) = {a,b,c,t} := by
    ext z
    simp [or_left_comm,or_comm]
  rw [hmarks] at hm
  obtain ⟨p,q,hp,hne₁,hne₂,hno,hM⟩ := fixed_mesh_tEdge_of_triangle_and_fourth hexp hFace
    (show C.Adj a b from ⟨Or.inl rfl,Or.inr (Or.inl rfl),hab⟩)
    (show C.Adj b c from ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl),hbc⟩)
    (show C.Adj c a from ⟨Or.inr (Or.inr rfl),Or.inl rfl,hca⟩) ht hm
  exact ⟨p,q,t,hp,hne₁,hne₂,hno,hM⟩

end Paper2.Surfaces.KleinSquareMesh
