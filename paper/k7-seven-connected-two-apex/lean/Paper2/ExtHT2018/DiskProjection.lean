module

public import Paper2.ExtHT2018.ProjectionTrees

/-! A lifted disk follows connected portions of the original vertex
trees and preserves its original edges between those trees. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V W : Type} {F : SimpleGraph U} {H : SimpleGraph V} {G : SimpleGraph W}

namespace ExpansionProjection

/-- The projection restricts to a projection of the lifted disk,
with connected fibres and one contact over each edge of the disk. -/
def Tracks (P : ExpansionProjection F H) (C : F.Subgraph) (C' : H.Subgraph) : Prop :=
  ∃ Q : ExpansionProjection C.coe C'.coe, ∀ x, (Q.project x).val = P.project x.val

theorem Tracks.comp {P : ExpansionProjection F H} {Q : ExpansionProjection H G}
    {C : F.Subgraph} {A : H.Subgraph} {B : G.Subgraph} (hP : P.Tracks C A) (hQ : Q.Tracks A B) :
    (P.comp Q).Tracks C B := by
  obtain ⟨P',hP'⟩ := hP
  obtain ⟨Q',hQ'⟩ := hQ
  refine ⟨P'.comp Q',fun x => ?_⟩
  change (P'.project (Q'.project x)).val = P.project (Q.project x.val)
  rw [hP',hQ']

theorem Tracks.mem_project {P : ExpansionProjection F H} {C : F.Subgraph} {C' : H.Subgraph}
    (hC : P.Tracks C C') {x : V} (hx : x ∈ C'.verts) : P.project x ∈ C.verts := by
  obtain ⟨Q,hQ⟩ := hC
  exact hQ ⟨x,hx⟩ ▸ (Q.project ⟨x,hx⟩).property

theorem Tracks.adj_project_iff {P : ExpansionProjection F H} {C : F.Subgraph} {C' : H.Subgraph}
    (hC : P.Tracks C C') {x y : V} (h : H.Adj x y) (hne : P.project x ≠ P.project y) :
    C'.Adj x y ↔ C.Adj (P.project x) (P.project y) := by
  obtain ⟨Q,hQ⟩ := hC
  constructor
  · intro he
    let a : C'.verts := ⟨x,he.fst_mem⟩
    let b : C'.verts := ⟨y,he.snd_mem⟩
    have hn : Q.project a ≠ Q.project b := by
      intro h
      exact hne ((hQ a).symm.trans ((congrArg Subtype.val h).trans (hQ b)))
    have he' : C.Adj (Q.project a).val (Q.project b).val := Q.adj_of_ne (x := a) (y := b) he hn
    rwa [hQ a,hQ b] at he'
  · intro he
    let a : C.verts := ⟨P.project x,he.fst_mem⟩
    let b : C.verts := ⟨P.project y,he.snd_mem⟩
    obtain ⟨u,v,hu,hv,he'⟩ := Q.contact (a := a) (b := b) he
    have hx : P.project x = P.project u.val := (congrArg Subtype.val hu).symm.trans (hQ u)
    have hy : P.project y = P.project v.val := (congrArg Subtype.val hv).symm.trans (hQ v)
    have hed : C'.Adj u.val v.val := he'
    obtain ⟨he₁,he₂⟩ := P.unique_contact h (C'.adj_sub hed) hx hy hne
    exact he₁.symm ▸ he₂.symm ▸ hed

theorem Tracks.connected_trace {P : ExpansionProjection F H} {C : F.Subgraph} {C' : H.Subgraph}
    (hC : P.Tracks C C') {a : U} (ha : a ∈ C.verts) :
    ((H.induce {x | P.project x = a}).induce {x | x.val ∈ C'.verts}).Connected := by
  obtain ⟨Q,hQ⟩ := hC
  let b : C.verts := ⟨a,ha⟩
  let X := {z : C'.verts | Q.project z = b}
  let Y := {z : {x : V // P.project x = a} | z.val ∈ C'.verts}
  let f (z : X) : Y :=
    ⟨⟨z.val.val,(hQ z.val).symm.trans (congrArg Subtype.val z.property)⟩,z.val.property⟩
  let g : C'.coe.induce X →g (H.induce {x | P.project x = a}).induce Y :=
    ⟨f,fun {_ _} h => C'.adj_sub h⟩
  have hg : Function.Surjective g := by
    intro z
    have h : Q.project ⟨z.val.val,z.property⟩ = b :=
      Subtype.ext ((hQ _).trans z.val.property)
    exact ⟨⟨⟨z.val.val,z.property⟩,h⟩,rfl⟩
  exact (Q.connected b).map g hg

/-- The unique path in an original vertex tree between two vertices
of a lifted disk is contained in that disk. -/
theorem Tracks.path_mem {P : ExpansionProjection F H} {C : F.Subgraph} {C' : H.Subgraph}
    (hC : P.Tracks C C') {a : U} (ha : (H.induce {x | P.project x = a}).IsAcyclic)
    {x y : {z : V // P.project z = a}} (hx : x.val ∈ C'.verts) (hy : y.val ∈ C'.verts)
    (p : (H.induce {z | P.project z = a}).Path x y) :
    ∀ z ∈ p.val.support, z.val ∈ C'.verts := by
  classical
  let b : C.verts := ⟨a,x.property ▸ hC.mem_project hx⟩
  obtain ⟨Q,hQ⟩ := hC
  let X := {z : C'.verts | Q.project z = b}
  let f (z : X) : {z : V // P.project z = a} :=
    ⟨z.val.val,(hQ z.val).symm.trans (congrArg Subtype.val z.property)⟩
  let g : C'.coe.induce X →g H.induce {z | P.project z = a} := ⟨f,fun {_ _} h => C'.adj_sub h⟩
  have hg : Function.Injective g := by
    intro u v h
    have he : (f u).val = (f v).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  have hx' : (⟨x.val,hx⟩ : C'.verts) ∈ X := Subtype.ext ((hQ _).trans x.property)
  have hy' : (⟨y.val,hy⟩ : C'.verts) ∈ X := Subtype.ext ((hQ _).trans y.property)
  let u : X := ⟨⟨x.val,hx⟩,hx'⟩
  let v : X := ⟨⟨y.val,hy⟩,hy'⟩
  let q := ((Q.connected b).preconnected u v).some.toPath
  let r : (H.induce {z | P.project z = a}).Path x y :=
    ⟨q.val.map g,q.property.map hg⟩
  have := ha.subsingleton_path x y
  have he : p = r := Subsingleton.elim _ _
  intro z hz
  have hz' : z ∈ List.map g q.val.support := by
    rw [← Walk.support_map]
    change z ∈ r.val.support
    exact he ▸ hz
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz'
  exact t.val.property

end ExpansionProjection

namespace Split

variable {v : U} (S : Split F v) (C : F.Subgraph)

theorem lift_project_mem {x : Option U} (hx : x ∈ (S.lift C).verts) : x.getD v ∈ C.verts := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := hx
  rw [ExpansionProjection.projected_endpoint]
  exact h.fst_mem

private theorem lift_fibre_connected (hC : ∀ a ∈ C.verts, ∃ b, C.Adj a b)
    (a : C.verts) :
    ((S.lift C).coe.induce {x | x.val.getD v = a.val}).Connected := by
  rw [connected_iff]
  constructor
  · intro x y
    by_cases he : x = y
    · exact he ▸ Reachable.rfl
    · have hxy : x.val.val ≠ y.val.val := fun he' => he (Subtype.ext (Subtype.ext he'))
      obtain ⟨⟨x,hx⟩,hxa⟩ := x
      obtain ⟨⟨y,hy⟩,hya⟩ := y
      have hcross :
          none ∈ (S.lift C).verts → some v ∈ (S.lift C).verts → S.Crosses C := by
        rintro ⟨⟨b,c⟩,hbc,he⟩ ⟨⟨d,e⟩,hde,he'⟩
        change S.endpoint b c = none at he
        change S.endpoint d e = some v at he'
        have hb : v = b := (congrArg (fun t : Option U => t.getD v) he.symm).trans
          (ExpansionProjection.projected_endpoint S b c)
        have hd : v = d := (congrArg (fun t : Option U => t.getD v) he'.symm).trans
          (ExpansionProjection.projected_endpoint S d e)
        subst b
        subst d
        classical
        have hc : c ∉ S.first := by
          intro h
          rw [S.endpoint_of_first h] at he
          exact Option.some_ne_none _ he
        have he'' : e ∈ S.first := by
          by_contra hn
          simp [Split.endpoint,hn] at he'
        exact ⟨e,he'',c,hc,hde,hbc⟩
      cases x with
      | none =>
        cases y with
        | none => exact (hxy rfl).elim
        | some b =>
          have hb : b = v := hya.trans hxa.symm
          subst b
          apply Adj.reachable
          exact ((S.lift_first_mate C).mpr (hcross hx hy)).symm
      | some b =>
        cases y with
        | none =>
          have hb : b = v := hxa.trans hya.symm
          subst b
          apply Adj.reachable
          exact (S.lift_first_mate C).mpr (hcross hy hx)
        | some c =>
          exact (hxy (congrArg some (hxa.trans hya.symm))).elim
  · obtain ⟨b,hb⟩ := hC a.val a.property
    exact ⟨⟨⟨S.endpoint a.val b,(S.lift_adj_of_adj C hb).fst_mem⟩,
      ExpansionProjection.projected_endpoint S a.val b⟩⟩

/-- Lifting a disk without isolated vertices commutes with contraction
of the split edge, including the restriction to each vertex fibre. -/
theorem tracks_lift (hC : ∀ a ∈ C.verts, ∃ b, C.Adj a b) :
    (ExpansionProjection.ofSplit S).Tracks C (S.lift C) := by
  let f (x : (S.lift C).verts) : C.verts := ⟨x.val.getD v,S.lift_project_mem C x.property⟩
  refine ⟨{
    project := f
    connected := ?_
    adj_of_ne := ?_
    contact := ?_
    unique_contact := ?_ },fun _ => rfl⟩
  · intro a
    have he : {x | f x = a} = {x | x.val.getD v = a.val} := by
      ext x
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [he]
    exact S.lift_fibre_connected C hC a
  · intro x y h hn
    have hne : x.val.getD v ≠ y.val.getD v := fun e => hn (Subtype.ext e)
    have hed : (S.lift C).Adj x.val y.val := h
    rcases hed with ⟨a,b,h,ha,hb⟩ | ⟨_,h | ⟨_,⟨ha,hb⟩ | ⟨ha,hb⟩⟩⟩
    · have ha' := (congrArg (fun z : Option U => z.getD v) ha).trans
          (ExpansionProjection.projected_endpoint S a b)
      have hb' := (congrArg (fun z : Option U => z.getD v) hb).trans
          (ExpansionProjection.projected_endpoint S b a)
      change C.Adj (x.val.getD v) (y.val.getD v)
      rwa [ha',hb']
    · exact h.elim
    · exact (hne (by rw [ha,hb]; rfl)).elim
    · exact (hne (by rw [ha,hb]; rfl)).elim
  · intro a b h
    have he := S.lift_adj_of_adj C (show C.Adj a.val b.val from h)
    exact ⟨⟨_,he.fst_mem⟩,⟨_,he.snd_mem⟩,
      Subtype.ext (ExpansionProjection.projected_endpoint S _ _),
      Subtype.ext (ExpansionProjection.projected_endpoint S _ _),he⟩
  · intro x y x' y' h h' hx hy hn
    have hx' : x.val.getD v = x'.val.getD v := congrArg Subtype.val hx
    have hy' : y.val.getD v = y'.val.getD v := congrArg Subtype.val hy
    have hA : (S.lift C).Adj x.val y.val := h
    have hB : (S.lift C).Adj x'.val y'.val := h'
    obtain ⟨ha,hb⟩ := (ExpansionProjection.ofSplit S).unique_contact
      ((S.lift C).adj_sub hA) ((S.lift C).adj_sub hB) hx' hy' (fun h => hn (Subtype.ext h))
    exact ⟨Subtype.ext ha,Subtype.ext hb⟩

theorem lift_incident {x : Option U} (hx : x ∈ (S.lift C).verts) :
    ∃ y, (S.lift C).Adj x y := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := hx
  exact ⟨_,S.lift_adj_of_adj C h⟩

end Split

/-- The same projection tracks both the vertex trees and all lifted
disks of a conforming expansion. -/
theorem exists_expansionProjection_disks {A B : GraphWithDisks}
    (h : Relation.ReflTransGen ConformingStep A B)
    (hA : ∀ C ∈ A.disks, ∀ a ∈ C.verts, ∃ b, C.Adj a b) :
    ∃ (P : ExpansionProjection A.graph B.graph) (face : A.disks → B.disks),
      (∀ a, (B.graph.induce {x | P.project x = a}).IsTree) ∧
      Function.Surjective face ∧
      (∀ C, P.Tracks C.val (face C).val) ∧
      (∀ C ∈ B.disks, ∀ a ∈ C.verts, ∃ b, C.Adj a b) := by
  induction h with
  | refl =>
    let P := ExpansionProjection.refl A.graph
    refine ⟨P,id,fun a => ⟨P.connected a,?_⟩,Function.surjective_id,
      fun C => ⟨ExpansionProjection.refl C.val.coe,fun _ => rfl⟩,hA⟩
    apply isAcyclic_iff_forall_adj_isBridge.mpr
    intro x y h
    exact (h.ne (Subtype.ext (x.property.trans y.property.symm))).elim
  | tail _ h ih =>
    obtain ⟨v,S,_,rfl⟩ := h
    obtain ⟨P,face,hP,hs,ht,hi⟩ := ih
    let Q := P.comp (ExpansionProjection.ofSplit S)
    refine ⟨Q,(fun C => ⟨S.lift (face C).val,⟨_,(face C).property,rfl⟩⟩),?_,?_,?_,?_⟩
    · exact fun a => ⟨Q.connected a,P.acyclic_comp_split (fun z => (hP z).2) S a⟩
    · rintro ⟨_,C,hC,rfl⟩
      obtain ⟨C',he⟩ := hs ⟨C,hC⟩
      exact ⟨C',Subtype.ext (congrArg (fun t => S.lift t.val) he)⟩
    · exact fun C => (ht C).comp (S.tracks_lift (face C).val (hi _ (face C).property))
    · rintro _ ⟨C,_,rfl⟩ _ ha
      exact S.lift_incident C ha

end Paper2.Surfaces.HegdeThomas
