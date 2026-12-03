module

public import Paper2.ExtHT2018.ExpansionJump
public import Paper2.ExtHT2018.MinorContacts

/-! Descend a branch jump between opposite lifted faces of one original edge. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {H : SimpleGraph V}

private structure FaceCut (P : ExpansionProjection (kleinMesh 4) H) (a : Vertex 4) where
  side : Set V
  inside : side ⊆ {z | P.project z = a}
  first : (H.induce side).Connected
  second : (H.induce ({z | P.project z = a} \ side)).Connected
  link : ∃ u ∈ side, ∃ v ∈ {z | P.project z = a} \ side, H.Adj u v
  first_size : 2 ≤ (P.contactSet a side).ncard
  second_size : 2 ≤ ((kleinMesh 4).neighborSet a \ P.contactSet a side).ncard

private def FaceCut.split {P : ExpansionProjection (kleinMesh 4) H} {a : Vertex 4}
    (K : FaceCut P a) : Split (kleinMesh 4) a :=
  P.splitOfCut a K.side K.first_size K.second_size

private theorem FaceCut.model {P : ExpansionProjection (kleinMesh 4) H} {a : Vertex 4} (K : FaceCut P a) :
    ∃ N : MinorModel K.split.graph H,
      N.bag none = {z | P.project z = a} \ K.side ∧ N.bag (some a) = K.side ∧
      ∀ b, b ≠ a → N.bag (some b) = {z | P.project z = b} :=
  P.exists_minorModel_splitOfCut a K.side K.inside K.first K.second K.link K.first_size K.second_size

private theorem exists_faceCut [Finite V] (P : ExpansionProjection (kleinMesh 4) H)
    (hmin : MinDegree H 3)
    {a b : Vertex 4} (hT : (H.induce {z | P.project z = a}).IsTree)
    {C D : (kleinMesh 4).Subgraph} {C' D' : H.Subgraph}
    (hC : P.Tracks C C') (hD : P.Tracks D D') (hC' : IsCircuit C')
    (hCab : C.Adj a b) (hDab : D.Adj a b)
    {x : V} (hx : P.project x = a) (hxC : x ∈ C'.verts) (hxD : x ∉ D'.verts) :
    ∃ K : FaceCut P a, x ∉ K.side ∧ b ∈ K.split.first ∧ K.split.Crosses C := by
  classical
  let Z := {z : V | P.project z = a}
  let T := H.induce Z
  let f : Z → V := Subtype.val
  let core : Set Z := {z | z.val ∈ D'.verts}
  have hcore : (T.induce core).Connected := hD.connected_trace hDab.fst_mem
  obtain ⟨A,hA,hxA,hcA,hcB,u,hu,v,hv,huv,honly⟩ :=
    exists_tree_cut hT hcore (x := ⟨x,hx⟩) hxD
  let L : Set V := f '' A
  let R : Set V := Z \ L
  have hLR : f '' Aᶜ = R := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w.property,?_⟩
      rintro ⟨t,ht,he⟩
      exact hw ((Subtype.ext he : t = w) ▸ ht)
    · rintro ⟨hz,h⟩
      exact ⟨⟨z,hz⟩,fun hn => h ⟨_,hn,rfl⟩,rfl⟩
  have hTL (B : Set Z) (hc : (T.induce B).Connected) : (H.induce (f '' B)).IsTree :=
    (show T.induce B ≃g H.induce (f '' B) from
      ⟨Equiv.Set.image f B Subtype.val_injective,fun {_ _} => Iff.rfl⟩).isTree_iff.mp
        ⟨hc,hT.2.induce B⟩
  have hL := hTL A hcA
  have hR : (H.induce R).IsTree := hLR ▸ hTL Aᶜ hcB
  have hsL : L ⊆ Z := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have huL : u.val ∈ L := ⟨u,hu,rfl⟩
  have hvR : v.val ∈ R := hLR ▸ (show v.val ∈ f '' Aᶜ from ⟨v,hv,rfl⟩)
  have hR' : Z \ R = L := by
    ext z
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,fun h => ⟨hsL h,fun hh => hh.2 h⟩⟩
  have hlink : ∀ ⦃s t : V⦄, s ∈ L → t ∈ R → H.Adj s t → s = u.val ∧ t = v.val := by
    rintro s t ⟨s',hs,rfl⟩ ht he
    have ht' : t ∈ f '' Aᶜ := hLR.symm ▸ ht
    obtain ⟨t',htA,rfl⟩ := ht'
    exact (honly hs htA he).imp (congrArg f) (congrArg f)
  have hLn := P.two_contacts_of_cutSide hmin huL hsL hL hlink
  have hRn := P.two_contacts_of_cutSide hmin hvR (fun _ h => h.1) hR (v := u.val) (by
    intro s t hs ht he
    have ht' : t ∈ L := hR' ▸ ht
    exact (hlink ht' hs he.symm).symm)
  rw [P.contactSet_otherSide a L hsL] at hRn
  have hab := D.adj_sub hDab
  obtain ⟨p,q,hp,hq,hpq⟩ := P.contact hab
  have hpd : D'.Adj p q := ((hD.adj_project_iff hpq (by rw [hp,hq]; exact hab.ne)).mpr
    (hp.symm ▸ hq.symm ▸ hDab))
  have hpc : C'.Adj p q := ((hC.adj_project_iff hpq (by rw [hp,hq]; exact hab.ne)).mpr
    (hp.symm ▸ hq.symm ▸ hCab))
  have hpA : (⟨p,hp⟩ : Z) ∈ A := hA hpd.fst_mem
  have hb : b ∈ P.contactSet a L := ⟨hab,p,⟨⟨p,hp⟩,hpA,rfl⟩,q,hq,hpq⟩
  have hface_edge : C'.Adj u.val v.val := by
    let Y := {z : C'.verts | P.project z.val = a}
    obtain ⟨Q,hQ⟩ := hC
    let a' : C.verts := ⟨a,hCab.fst_mem⟩
    let Y' := {z : C'.verts | Q.project z = a'}
    have he : Y' = Y := by
      ext z
      exact ⟨fun h => (hQ z).symm.trans (congrArg Subtype.val h),fun h => Subtype.ext ((hQ z).trans h)⟩
    have hconn : (C'.coe.induce Y).Connected := he ▸ Q.connected a'
    let g : C'.coe.induce Y →g T := ⟨fun z => ⟨z.val.val,z.property⟩,fun {_ _} h => C'.adj_sub h⟩
    obtain ⟨w⟩ := hconn.preconnected ⟨⟨x,hxC⟩,hx⟩ ⟨⟨p,hpc.fst_mem⟩,hp⟩
    obtain ⟨s,hs,t,ht,_,he⟩ := crossing_edge_of_walk (w.map g) hxA hpA
    rw [Walk.edges_map] at he
    obtain ⟨e,he,heq⟩ := List.mem_map.mp he
    induction e using Sym2.inductionOn with
    | _ l m =>
      have hAdj : C'.Adj l.val.val m.val.val := w.adj_of_mem_edges he
      change s(g l,g m) = s(s,t) at heq
      have hxy : C'.Adj s.val t.val := by
        rcases Sym2.eq_iff.mp heq with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · have ha' : l.val.val = s.val := congrArg f ha
          have hb' : m.val.val = t.val := congrArg f hb
          rwa [← ha',← hb']
        · have ha' : l.val.val = t.val := congrArg f ha
          have hb' : m.val.val = s.val := congrArg f hb
          rw [← ha',← hb']
          exact hAdj.symm
      obtain ⟨h₁,h₂⟩ := honly ht hs (C'.adj_sub hxy.symm)
      have h₁' : t.val = u.val := congrArg f h₁
      have h₂' : s.val = v.val := congrArg f h₂
      rw [← h₁',← h₂']
      exact hxy.symm
  have hports := ExpansionProjection.exists_disk_ports_across_fibreCut hC' huL hvR hface_edge
    (fun {_ _} hs ht he => by
      obtain ⟨rfl,rfl⟩ := hlink hs ht (C'.adj_sub he)
      rfl)
  obtain ⟨⟨l,hl,z,hz,hlz⟩,r,hr,w,hw,hrw⟩ := hports
  have hcz : C.Adj a (P.project z) := (hsL hl) ▸
    (hC.adj_project_iff (C'.adj_sub hlz) (fun e => hz (e.symm.trans (hsL hl)))).mp hlz
  have hcw : C.Adj a (P.project w) := hr.1 ▸
    (hC.adj_project_iff (C'.adj_sub hrw) (fun e => hw (e.symm.trans hr.1))).mp hrw
  have hm : P.project w ∉ P.contactSet a L := by
    have he : P.project w ∈ P.contactSet a R := ⟨C.adj_sub hcw,r,hr,w,rfl,C'.adj_sub hrw⟩
    have he' : P.project w ∈ (kleinMesh 4).neighborSet a \ P.contactSet a L :=
      P.contactSet_otherSide a L hsL ▸ he
    exact he'.2
  refine ⟨⟨L,hsL,hL.1,hR.1,⟨_,huL,_,hvR,huv⟩,hLn,hRn⟩,?_,hb,
    ⟨P.project z,⟨C.adj_sub hcz,l,hl,z,rfl,C'.adj_sub hlz⟩,P.project w,hm,hcz,hcw⟩⟩
  rintro ⟨s,hs,he⟩
  exact hxA ((Subtype.ext he : s = ⟨x,hx⟩) ▸ hs)

private theorem addEdge_of_minorModel {U : Type} {F : SimpleGraph U}
    (M : MinorModel F H) {u v : U} {x y : V} (hx : x ∈ M.bag u) (hy : y ∈ M.bag v)
    (hne : x ≠ y) : IsMinor (addEdge F u v) (addEdge H x y) := by
  have hxy : (addEdge H x y).Adj x y := Or.inr ⟨hne,Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨{
    bag := M.bag
    connected := fun u => (M.connected u).mono (fun _ _ h => Or.inl h)
    disjoint := M.disjoint
    contact := ?_ }⟩
  intro a b h
  rcases h with h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · obtain ⟨s,hs,t,ht,he⟩ := M.contact h
    exact ⟨s,hs,t,ht,Or.inl he⟩
  · exact ⟨x,hx,y,hy,hxy⟩
  · exact ⟨y,hy,x,hx,hxy.symm⟩

/-- A jump between opposite lifts of the disks covering one original edge
descends to a double-split jump, or already has a nonconforming split minor. -/
theorem fixed_mesh_K7_of_opposite_face_jump [Finite V]
    (P : ExpansionProjection (kleinMesh 4) H) (hmin : MinDegree H 3)
    (htree : ∀ a, (H.induce {z | P.project z = a}).IsTree)
    {C D : (kleinMesh 4).Subgraph} {C' D' : H.Subgraph}
    (hC : C ∈ TriangularDisks (kleinMesh 4)) (hD : D ∈ TriangularDisks (kleinMesh 4))
    (hCD : C ≠ D) (hPC : P.Tracks C C') (hPD : P.Tracks D D')
    (hc : IsCircuit C') (hd : IsCircuit D')
    {a b : Vertex 4} (hCab : C.Adj a b) (hDab : D.Adj a b)
    {x y : V} (hx : P.project x = a) (hy : P.project y = b)
    (hxC : x ∈ C'.verts) (hxD : x ∉ D'.verts)
    (hyD : y ∈ D'.verts) (hyC : y ∉ C'.verts) :
    HasK7Minor (addEdge H x y) := by
  classical
  obtain ⟨K,hxK,hbK,hcrossC⟩ := exists_faceCut P hmin (htree a) hPC hPD hc hCab hDab hx hxC hxD
  obtain ⟨L,hyL,haL,hcrossD⟩ :=
    exists_faceCut P hmin (htree b) hPD hPC hd hDab.symm hCab.symm hy hyD hyC
  let S := K.split
  obtain ⟨N,hNnone,hNa,hN⟩ := K.model
  have hab : (kleinMesh 4).Adj a b := C.adj_sub hCab
  have hba : b ≠ a := hab.ne.symm
  have hne : x ≠ y := fun h => hab.ne (hx.symm.trans ((congrArg P.project h).trans hy))
  have hadd : IsMinor H (addEdge H x y) :=
    ⟨MinorModel.ofHom ⟨id,fun {_ _} h => Or.inl h⟩ Function.injective_id⟩
  by_contra hfree
  have hS : S.Conforming (TriangularDisks (kleinMesh 4)) := by
    by_contra hn
    exact hfree (((fixed_mesh_enlargement_hasK7Minor (.split a S hn)).trans ⟨N⟩).trans hadd)
  obtain ⟨Q⟩ := exists_minorContacts N
  let R := {z | P.project z = b} \ L.side
  let f (c : Vertex 4) := S.endpoint c b
  have hf : Function.Injective f := by
    intro c d h
    exact (ExpansionProjection.projected_endpoint S c b).symm.trans
      ((congrArg (fun z : Option (Vertex 4) => z.getD a) h).trans
        (ExpansionProjection.projected_endpoint S d b))
  have hproj {u : Option (Vertex 4)} {z : V} (hz : z ∈ N.bag u) :
      P.project z = u.getD a := by
    cases u with
    | none =>
      have hz' : z ∈ {z | P.project z = a} \ K.side := hNnone ▸ hz
      exact hz'.1
    | some u =>
      by_cases hu : u = a
      · subst u
        exact K.inside (hNa ▸ hz)
      · have hz' : z ∈ {z | P.project z = u} := hN u hu ▸ hz
        exact hz'
  have hterm (A : Set V) (hA : A ⊆ {z | P.project z = b}) :
      Q.terminalSide (some b) A = f '' P.contactSet b A := by
    ext u
    constructor
    · rintro ⟨hu,hm⟩
      obtain ⟨c,hc,he⟩ := (S.adj_at_unchanged hba u).mp hu
      refine ⟨c,⟨hc,Q.terminal hu,hm,Q.terminal hu.symm,?_,Q.adj hu⟩,he.symm⟩
      exact (hproj (Q.mem_bag hu.symm)).trans ((congrArg (fun z : Option (Vertex 4) => z.getD a) he).trans
        (ExpansionProjection.projected_endpoint S c b))
    · rintro ⟨c,⟨hbc,s,hs,t,ht,hst⟩,rfl⟩
      have hu : S.graph.Adj (some b) (f c) := (S.adj_at_unchanged hba _).mpr ⟨c,hbc,rfl⟩
      have hq₁ := hproj (Q.mem_bag hu)
      have hq₂ := (hproj (Q.mem_bag hu.symm)).trans (ExpansionProjection.projected_endpoint S c b)
      have he := (P.unique_contact (Q.adj hu) hst (hq₁.trans (hA hs).symm) (hq₂.trans ht.symm)
        (fun h => hbc.ne (hq₁.symm.trans (h.trans hq₂)))).1
      exact ⟨hu,he.symm ▸ hs⟩
  have hRsub : R ⊆ {z | P.project z = b} := fun _ h => h.1
  have h₁ : 2 ≤ (Q.terminalSide (some b) L.side).ncard := by
    rw [hterm L.side L.inside,Set.ncard_image_of_injective _ hf]
    exact L.first_size
  have h₂ : 2 ≤ (Q.terminalSide (some b) R).ncard := by
    rw [hterm R hRsub,Set.ncard_image_of_injective _ hf,P.contactSet_otherSide b L.side L.inside]
    exact L.second_size
  have hdis : Disjoint L.side R := Set.disjoint_left.mpr (fun _ h hn => hn.2 h)
  have hpart : L.side ∪ R = N.bag (some b) := by
    rw [hN b hba]
    exact union_sdiff_cancel L.inside
  obtain ⟨T,M,hTfirst,hMnone,_,hM⟩ :=
    Q.exists_split_minorModel (some b) hdis hpart L.first L.second L.link h₁ h₂
  have hT : T.Conforming (S.disks (TriangularDisks (kleinMesh 4))) := by
    by_contra hn
    obtain ⟨U,hU,hUM⟩ := S.enlargement_of_nonconforming_other hba T hn
    exact hfree (((fixed_mesh_enlargement_hasK7Minor hU).trans (hUM.trans ⟨M⟩)).trans hadd)
  have hkeep (c : Vertex 4) : f c ∈ T.first ↔ c ∈ P.contactSet b L.side := by
    rw [hTfirst,hterm L.side L.inside]
    exact hf.mem_set_image
  have hAlongD : T.Along (S.disks (TriangularDisks (kleinMesh 4))) (S.lift D) := by
    obtain ⟨c,hm,d,hn,hc,hd⟩ := hcrossD
    exact ⟨hT,⟨D,hD,rfl⟩,f c,(hkeep c).mpr hm,f d,fun h => hn ((hkeep d).mp h),
      (S.lift_adj_at_unchanged D hba _).mpr ⟨c,hc,rfl⟩,
      (S.lift_adj_at_unchanged D hba _).mpr ⟨d,hd,rfl⟩⟩
  have heS : S.graph.Adj (some a) (some b) := S.first_edge hbK
  have hfb : f a = some a := S.endpoint_of_first hbK
  have hTank : some a ∈ T.first := hfb ▸ (hkeep a).mpr haL
  have heT := T.adj_endpoint heS
  rw [T.endpoint_of_ne (fun h => hab.ne (Option.some.inj h)),T.endpoint_of_first hTank] at heT
  have hEnl : Enlargement (TriangularDisks (kleinMesh 4)) (addEdge T.graph (some none) none) :=
    .doubleSplitJump a b C D S T hD hCD hCab hDab ⟨hS,hC,hcrossC⟩ hAlongD heT
  have hxN : x ∈ N.bag none := hNnone.symm ▸ (show x ∈ {z | P.project z = a} \ K.side from ⟨hx,hxK⟩)
  have hxM : x ∈ M.bag (some none) := (hM none (Option.some_ne_none _).symm).symm ▸ hxN
  have hyM : y ∈ M.bag none := hMnone.symm ▸ (show y ∈ R from ⟨hy,hyL⟩)
  exact hfree ((fixed_mesh_enlargement_hasK7Minor hEnl).trans (addEdge_of_minorModel M hxM hyM hne))

/-- Every nonconfluent added edge between distinct branch vertices of
an arbitrary conforming expansion of the fixed mesh yields a complete
minor of order seven. -/
theorem fixed_mesh_K7_of_expansion_branch_jump {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    {x y : A.Vertex} (hne : x ≠ y) (hjump : ¬ Confluent A.disks x y) :
    HasK7Minor (addEdge A.graph x y) := by
  classical
  obtain ⟨P,face,htree,hface,hcases⟩ := fixed_mesh_expansion_jump_cases hexp
  by_contra hfree
  obtain ⟨C,D,hCD,hCab,hDab,hxC,hyD⟩ := hcases x y hne hjump hfree
  have hmin : MinDegree (kleinMesh 4) 3 :=
    fun a => Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) a)
  obtain ⟨hfinite,hdeg⟩ := finite_minDegree_of_expansion hexp hmin
  obtain ⟨_,hc⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  exact hfree (fixed_mesh_K7_of_opposite_face_jump P hdeg htree C.property D.property
    (fun h => hCD (Subtype.ext h)) (hface C) (hface D)
    (hc _ (face C).property) (hc _ (face D).property) hCab hDab rfl rfl hxC
    (fun hxD => hjump ⟨_,(face D).property,hxD,hyD⟩) hyD
    (fun hyC => hjump ⟨_,(face C).property,hxC,hyC⟩))

end Paper2.Surfaces.KleinSquareMesh
