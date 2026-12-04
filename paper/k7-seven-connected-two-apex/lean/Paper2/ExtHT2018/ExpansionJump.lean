module

public import Paper2.ExtHT2018.CutContacts
public import Paper2.ExtHT2018.SameFibreJump

/-! Descend jumps that leave the two lifted faces through their projected
edge on one side of a cut. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {H : SimpleGraph V}

/-- A jump between adjacent original fibres yields a complete minor of
order seven whenever one end misses the lifts of both original disks
through the projected edge. -/
theorem fixed_mesh_K7_of_jump_outside_edge_faces [Finite V]
    (P : ExpansionProjection (kleinMesh 4) H) (hdeg : MinDegree H 3)
    (htree : ∀ a, (H.induce {z | P.project z = a}).IsTree)
    (face : TriangularDisks (kleinMesh 4) → H.Subgraph)
    (hface : ∀ C, P.Tracks C.val (face C))
    {a b : Vertex 4} (hab : (kleinMesh 4).Adj a b)
    {x y : V} (hx : P.project x = a) (hy : P.project y = b)
    (hout : ∀ C : TriangularDisks (kleinMesh 4), C.val.Adj a b → x ∉ (face C).verts) :
    HasK7Minor (addEdge H x y) := by
  classical
  obtain ⟨p,q,hpa,hqb,hpq⟩ := P.contact hab
  let Z := {z : V | P.project z = a}
  let T := H.induce Z
  let p' : Z := ⟨p,hpa⟩
  let core : Set Z := {z | ∃ C : TriangularDisks (kleinMesh 4),
      C.val.Adj a b ∧ z.val ∈ (face C).verts}
  have hadj (C : TriangularDisks (kleinMesh 4)) (hC : C.val.Adj a b) :
      (face C).Adj p q :=
    ((hface C).adj_project_iff hpq (by rw [hpa,hqb]; exact hab.ne)).mpr (hpa.symm ▸ hqb.symm ▸ hC)
  have hp' : p' ∈ core := by
    have hc := (triangular_disks (j := 4) le_rfl).2.1 s(a,b) hab
    obtain ⟨C,D,_,hCD⟩ := Set.ncard_eq_two.mp hc
    have hC : C ∈ {E ∈ TriangularDisks (kleinMesh 4) | s(a,b) ∈ E.edgeSet} := by
      rw [hCD]
      exact Or.inl rfl
    exact ⟨⟨C,hC.1⟩,hC.2,(hadj ⟨C,hC.1⟩ hC.2).fst_mem⟩
  have hcore : (T.induce core).Connected := by
    rw [connected_iff]
    refine ⟨?_,⟨⟨p',hp'⟩⟩⟩
    have reach (z : core) : (T.induce core).Reachable ⟨p',hp'⟩ z := by
      obtain ⟨C,hC,hz⟩ := z.property
      have hc := (hface C).connected_trace hC.fst_mem
      have hpC : p'.val ∈ (face C).verts := (hadj C hC).fst_mem
      have hs : {t : Z | t.val ∈ (face C).verts} ⊆ core := fun _ h => ⟨C,hC,h⟩
      let f := (T.induceHomOfLE hs).toHom
      exact (hc.preconnected ⟨p',hpC⟩ ⟨z.val,hz⟩).map f
    exact fun z w => (reach z).symm.trans (reach w)
  let x' : Z := ⟨x,hx⟩
  have hx' : x' ∉ core := by
    rintro ⟨C,hC,h⟩
    exact hout C hC h
  obtain ⟨A,hA,hxA,hAc,hBc,u,hu,v,hv,huv,honly⟩ :=
    exists_tree_cut (htree a) hcore hx'
  let L : Set V := Subtype.val '' A
  let R : Set V := Z \ L
  have hLR : (Subtype.val : Z → V) '' Aᶜ = R := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w.property,?_⟩
      rintro ⟨t,ht,he⟩
      exact hw ((Subtype.ext he : t = w) ▸ ht)
    · rintro ⟨hz,h⟩
      exact ⟨⟨z,hz⟩,fun hn => h ⟨_,hn,rfl⟩,rfl⟩
  have hTL (B : Set Z) (hc : (T.induce B).Connected) :
      (H.induce ((Subtype.val : Z → V) '' B)).IsTree := by
    let e : T.induce B ≃g H.induce ((Subtype.val : Z → V) '' B) :=
      ⟨Equiv.Set.image Subtype.val B Subtype.val_injective,fun {_ _} => Iff.rfl⟩
    exact e.isTree_iff.mp ⟨hc,(htree a).2.induce B⟩
  have hL := hTL A hAc
  have hR : (H.induce R).IsTree := hLR ▸ hTL Aᶜ hBc
  have hsL : L ⊆ Z := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have hsR : R ⊆ Z := fun _ h => h.1
  have huL : u.val ∈ L := ⟨u,hu,rfl⟩
  have hvR : v.val ∈ R := hLR ▸ (show v.val ∈ (Subtype.val : Z → V) '' Aᶜ from ⟨v,hv,rfl⟩)
  have hR' : Z \ R = L := by
    ext z
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,fun h => ⟨hsL h,fun hh => hh.2 h⟩⟩
  have hlink : ∀ ⦃s t : V⦄, s ∈ L → t ∈ R → H.Adj s t → s = u.val ∧ t = v.val := by
    rintro s t ⟨s',hs,rfl⟩ ht he
    have ht' : t ∈ (Subtype.val : Z → V) '' Aᶜ := hLR.symm ▸ ht
    obtain ⟨t',htA,rfl⟩ := ht'
    obtain ⟨he₁,he₂⟩ := honly hs htA he
    exact ⟨congrArg Subtype.val he₁,congrArg Subtype.val he₂⟩
  have hLn := P.two_contacts_of_cutSide hdeg huL hsL hL hlink
  have hRn := P.two_contacts_of_cutSide hdeg hvR hsR hR (v := u.val) (by
    intro s t hs ht he
    have ht' : t ∈ L := hR' ▸ ht
    exact (hlink ht' hs he.symm).symm)
  rw [P.contactSet_otherSide a L hsL] at hRn
  apply fixed_mesh_K7_of_face_separating_cut P hab L hsL hL.1 hR.1
    ⟨u.val,huL,v.val,hvR,huv⟩ hLn hRn _ (x := x) (y := y) _ hy
  · intro C hC hCab c hCac
    have hh := C.adj_sub hCac
    obtain ⟨s,t,hs,ht,he⟩ := P.contact hh
    let s' : Z := ⟨s,hs⟩
    have hlift : (face ⟨C,hC⟩).Adj s t :=
      ((hface ⟨C,hC⟩).adj_project_iff he (by rw [hs,ht]; exact hh.ne)).mpr
        (hs.symm ▸ ht.symm ▸ hCac)
    exact ⟨hh,s,⟨s',hA ⟨⟨C,hC⟩,hCab,hlift.fst_mem⟩,rfl⟩,t,ht,he⟩
  · refine ⟨hx,?_⟩
    rintro ⟨z,hz,he⟩
    exact hxA ((Subtype.ext he : z = x') ▸ hz)

/-- In an arbitrary conforming expansion of the fixed mesh, a branch
jump that avoids producing a complete minor of order seven has ends
on opposite lifted disks of the same original edge. -/
theorem fixed_mesh_expansion_jump_cases {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A) :
    ∃ (P : ExpansionProjection (kleinMesh 4) A.graph)
      (face : TriangularDisks (kleinMesh 4) → A.disks),
      (∀ a, (A.graph.induce {z | P.project z = a}).IsTree) ∧
      (∀ C, P.Tracks C.val (face C).val) ∧
      ∀ x y, x ≠ y → ¬ Confluent A.disks x y → ¬ HasK7Minor (addEdge A.graph x y) →
        ∃ C D : TriangularDisks (kleinMesh 4), C ≠ D ∧
          C.val.Adj (P.project x) (P.project y) ∧
          D.val.Adj (P.project x) (P.project y) ∧
          x ∈ (face C).val.verts ∧ y ∈ (face D).val.verts := by
  classical
  obtain ⟨hC,hCover,_,_⟩ := triangular_disks (j := 4) le_rfl
  obtain ⟨hCircuits,hCover'⟩ := circuit_double_cover_of_expansion hexp hC hCover
  obtain ⟨P,face,htree,hsurj,hface,_⟩ :=
    exists_expansionProjection_disks hexp (fun C hC' _ => (hC C hC').incident)
  have hmin : MinDegree (kleinMesh 4) 3 :=
    fun a => Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) a)
  obtain ⟨hfinite,hdeg⟩ := finite_minDegree_of_expansion hexp hmin
  refine ⟨P,face,htree,hface,?_⟩
  intro x y hne hjump hfree
  by_cases he : P.project x = P.project y
  · exact (hfree (fixed_mesh_K7_of_jump_inside_fibre P hdeg hCircuits hCover' face hsurj hface
      (htree (P.project y)) he rfl hne hjump)).elim
  · have hxy : (kleinMesh 4).Adj (P.project x) (P.project y) := by
      by_contra hn
      exact hfree ((fixed_mesh_jump_hasK7Minor _ _ he hn).trans (P.addEdge_isMinor x y))
    have hx : ∃ C : TriangularDisks (kleinMesh 4),
        C.val.Adj (P.project x) (P.project y) ∧ x ∈ (face C).val.verts := by
      by_contra! h
      exact hfree (fixed_mesh_K7_of_jump_outside_edge_faces P hdeg htree (fun C => (face C).val)
        hface hxy rfl rfl h)
    have hy : ∃ D : TriangularDisks (kleinMesh 4),
        D.val.Adj (P.project x) (P.project y) ∧ y ∈ (face D).val.verts := by
      by_contra! h
      have hK := fixed_mesh_K7_of_jump_outside_edge_faces P hdeg htree (fun C => (face C).val)
        hface hxy.symm rfl rfl (fun C hC => h C hC.symm)
      exact hfree ((addEdge_comm A.graph y x) ▸ hK)
    obtain ⟨C,hC,hx⟩ := hx
    obtain ⟨D,hD,hy⟩ := hy
    refine ⟨C,D,?_,hC,hD,hx,hy⟩
    rintro rfl
    exact hjump ⟨(face C).val,(face C).property,hx,hy⟩

end Paper2.Surfaces.KleinSquareMesh
