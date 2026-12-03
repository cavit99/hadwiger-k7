module

public import Paper2.ExtHT2018.CubicTwin
public import Paper2.ExtHT2018.NonconformingExpansion
public import Paper2.ExtHT2018.TwinStrictDescent
public import Paper2.ExtHT2018.TwinSwap

/-! Contract one of the two cubic twins to a neighbour of the
other after a split separates their contacts. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U}

private theorem minor_map_of_connected_fibres {X Y : Type} {H : SimpleGraph X}
    (f : X → Y) (hf : ∀ y, (H.induce {x | f x = y}).Connected) :
    IsMinor (H.map f) H := by
  refine ⟨{
    bag := fun y => {x | f x = y}
    connected := hf
    disjoint := fun a b h => Set.disjoint_left.mpr (fun _ ha hb => h (ha.symm.trans hb))
    contact := ?_ }⟩
  intro a b h
  obtain ⟨_,x,y,he,hx,hy⟩ := (SimpleGraph.map_adj' f H a b).mp h
  exact ⟨x,hx,y,hy,he⟩

private def collapseTwinTo (x : U) : Option (Option U) → Option U
  | none => none
  | some none => some x
  | some (some u) => some u

private theorem mapped_edge {H : SimpleGraph (Option (Option U))} {x : U}
    {u v : Option (Option U)} (h : H.Adj u v) (hne : collapseTwinTo x u ≠ collapseTwinTo x v) :
    (H.map (collapseTwinTo x)).Adj (collapseTwinTo x u) (collapseTwinTo x v) :=
  SimpleGraph.map_adj_apply' h hne

private theorem old_adj_of_unlinked {v q : U}
    (hqu : ∀ x, F.Adj v x → ¬ F.Adj q x) {a : U} :
    (cubicTwin F v).Adj (some q) (some a) ↔ F.Adj q a := by
  rw [cubicTwin_adj_some_some]
  exact ⟨And.left,fun h => ⟨h,fun hn => hqu a hn.2 h⟩⟩

private theorem digit_not_split {v q : U} (T : Split (cubicTwin F v) (some q)) {a : U}
    (h : a ≠ q) (b : Option U) : T.endpoint (some a) b = some (some a) :=
  T.endpoint_of_ne (fun e => h (Option.some.inj e))

private theorem collapseTwinTo_minor {v q x : U}
    (T : Split (cubicTwin F v) (some q)) (hx : F.Adj v x) (hxq : x ≠ q) :
    IsMinor (T.graph.map (collapseTwinTo x)) T.graph := by
  classical
  apply minor_map_of_connected_fibres
  have h : T.graph.Adj (some none) (some (some x)) := by
    have hz : (cubicTwin F v).Adj none (some x) := (cubicTwin_adj_none_some _ _).mpr hx
    have hne : (none : Option U) ≠ some q := fun e => Option.some_ne_none _ e.symm
    simpa only [T.endpoint_of_ne hne,digit_not_split T hxq] using T.adj_endpoint hz
  intro i
  cases i with
  | none =>
    have he : {u | collapseTwinTo x u = none} = ({none} : Set (Option (Option U))) := by
      ext u
      rcases u with _ | (_ | u) <;> simp [collapseTwinTo]
    rw [he]
    simp
  | some i =>
    by_cases he : i = x
    · subst i
      have he : {u | collapseTwinTo x u = some x} = ({some none,some (some x)} : Set _) := by
        ext u
        rcases u with _ | (_ | u) <;> simp [collapseTwinTo]
      rw [he]
      exact induce_pair_connected_of_adj h
    · have he' : {u | collapseTwinTo x u = some i} = ({some (some i)} : Set _) := by
        ext u
        rcases u with _ | (_ | u) <;> simp [collapseTwinTo,Ne.symm he]
      rw [he']
      simp

private def splitSide {v q : U} (T : Split (cubicTwin F v) (some q)) : Set U :=
  F.neighborSet q ∩ some ⁻¹' T.first

private theorem size_splitSide [Finite U] {v q : U}
    (T : Split (cubicTwin F v) (some q)) (hnone : none ∉ T.first)
    (hqu : ∀ x, F.Adj v x → ¬ F.Adj q x) : 2 ≤ (splitSide T).ncard := by
  have he : T.first = some '' splitSide T := by
    ext a
    cases a with
    | none => simp [hnone]
    | some a =>
      constructor
      · intro ha
        exact ⟨a,⟨(old_adj_of_unlinked hqu).mp (T.subset ha),ha⟩,rfl⟩
      · rintro ⟨b,⟨_,hb⟩,h⟩
        exact (Option.some.inj h) ▸ hb
  have hn := T.first_size
  rwa [he,Set.ncard_image_of_injective _ (Option.some_injective U)] at hn

private theorem splitSide_compl_nonempty [Finite U] {v q : U}
    (T : Split (cubicTwin F v) (some q))
    (hqu : ∀ a, F.Adj v a → ¬ F.Adj q a) :
    (F.neighborSet q \ some ⁻¹' T.first).Nonempty := by
  classical
  by_contra h
  have hsub : (cubicTwin F v).neighborSet (some q) \ T.first ⊆ ({none} : Set (Option U)) := by
    intro z hz'
    cases z with
    | none => rfl
    | some a =>
      have hAdj : (cubicTwin F v).Adj (some q) (some a) := hz'.1
      exact (h ⟨a,(old_adj_of_unlinked hqu).mp hAdj,hz'.2⟩).elim
  have hs := Set.ncard_le_ncard hsub
  have htwo := T.second_size
  rw [Set.ncard_singleton] at hs
  omega

private theorem project_twin_old_edge {v q x : U}
    (hqu : ∀ a, F.Adj v a → ¬ F.Adj q a)
    (hrestore : ∀ {a b}, F.Adj a b → F.Adj v a → F.Adj v b → a = x ∨ b = x)
    (T : Split (cubicTwin F v) (some q)) {a b : U} (h : F.Adj a b) :
    (T.graph.map (collapseTwinTo x)).Adj
      (collapseTwinTo x (T.endpoint (some a) (some b)))
      (collapseTwinTo x (T.endpoint (some b) (some a))) := by
  classical
  have at_q {c : U} (h : F.Adj q c) :
      (T.graph.map (collapseTwinTo x)).Adj
        (collapseTwinTo x (T.endpoint (some q) (some c)))
        (collapseTwinTo x (T.endpoint (some c) (some q))) := by
    have he := T.adj_endpoint ((old_adj_of_unlinked hqu).mpr h)
    apply mapped_edge he
    rw [digit_not_split T h.ne.symm]
    by_cases hc : some c ∈ T.first
    · rw [T.endpoint_of_first hc]
      exact fun e => h.ne (Option.some.inj e)
    · rw [show T.endpoint (some q) (some c) = none from ite_eq_left ⟨rfl,hc⟩]
      exact fun e => Option.some_ne_none _ e.symm
  by_cases ha : a = q
  · subst a
    exact at_q h
  by_cases hb : b = q
  · subst b
    exact (at_q h.symm).symm
  rw [digit_not_split T ha,digit_not_split T hb]
  have tripodEdge {c : U} (hc : F.Adj v c) (hcq : c ≠ q) :
      T.graph.Adj (some none) (some (some c)) := by
    have he := T.adj_endpoint ((cubicTwin_adj_none_some _ _).mpr hc)
    simpa only [T.endpoint_of_ne (fun e => Option.some_ne_none q e.symm),
      digit_not_split T hcq] using he
  by_cases ht : F.Adj v a ∧ F.Adj v b
  · rcases hrestore h ht.1 ht.2 with hax | hbx
    · subst a
      exact mapped_edge (x := x) (u := some none) (tripodEdge ht.2 hb)
        (fun e => h.ne (Option.some.inj e))
    · subst b
      exact mapped_edge (x := x) (v := some none) (tripodEdge ht.1 ha).symm
        (fun e => h.ne (Option.some.inj e))
  · have he := T.adj_endpoint ((cubicTwin_adj_some_some _ _ _).mpr ⟨h,ht⟩)
    rw [digit_not_split T ha,digit_not_split T hb] at he
    exact mapped_edge he (fun e => h.ne (Option.some.inj e))

private theorem project_twin_new_edge {v q x : U} (hq : F.Adj v q)
    (T : Split (cubicTwin F v) (some q)) (hz : none ∉ T.first) :
    (T.graph.map (collapseTwinTo x)).Adj none (some x) := by
  classical
  have he := T.adj_endpoint ((cubicTwin_adj_none_some _ _).mpr hq).symm
  have hend : T.endpoint (some q) none = none := ite_eq_left ⟨rfl,hz⟩
  rw [hend,T.endpoint_of_ne (fun e => Option.some_ne_none q e.symm)] at he
  exact mapped_edge he (fun e => Option.some_ne_none _ e.symm)

/-- When the split neighbour has no edge to the other two neighbours,
contract the added twin to one of those two. If the far side has two
old contacts then the result retains the corresponding split of the
original graph and contains an extra edge from that side. -/
theorem cubicTwin_split_minor_of_two_contacts [Finite U]
    {v q x : U} (hvq : F.Adj v q) (hvx : F.Adj v x) (hxq : x ≠ q)
    (hqu : ∀ a, F.Adj v a → ¬ F.Adj q a)
    (hrestore : ∀ {a b}, F.Adj a b → F.Adj v a → F.Adj v b → a = x ∨ b = x)
    (T : Split (cubicTwin F v) (some q)) (hv : some v ∈ T.first) (hz : none ∉ T.first)
    (h₂ : 2 ≤ (F.neighborSet q \ some ⁻¹' T.first).ncard) :
    ∃ S : Split F q, S.first = F.neighborSet q ∩ some ⁻¹' T.first ∧ v ∈ S.first ∧
      IsMinor (addEdge S.graph none (some x)) T.graph := by
  classical
  have hcomp : F.neighborSet q \ splitSide T = F.neighborSet q \ some ⁻¹' T.first := by
    ext a
    exact ⟨fun h => ⟨h.1,fun he => h.2 ⟨h.1,he⟩⟩,
      fun h => ⟨h.1,fun he => h.2 he.2⟩⟩
  let S : Split F q :=
    ⟨splitSide T,inter_subset_left,size_splitSide T hz hqu,hcomp.symm ▸ h₂⟩
  let H := T.graph.map (collapseTwinTo x)
  have project {a b : U} (h : F.Adj a b) :
      collapseTwinTo x (T.endpoint (some a) (some b)) = S.endpoint a b := by
    by_cases ha : a = q
    · subst a
      by_cases hb : some b ∈ T.first
      · rw [T.endpoint_of_first hb,S.endpoint_of_first ⟨h,hb⟩]
        rfl
      · have hT : T.endpoint (some q) (some b) = none := ite_eq_left ⟨rfl,hb⟩
        have hS : S.endpoint q b = none := ite_eq_left ⟨rfl,fun h' => hb h'.2⟩
        rw [hT,hS]
        rfl
    · rw [digit_not_split T ha,S.endpoint_of_ne ha]
      rfl
  have old {a b : U} (h : F.Adj a b) : H.Adj (S.endpoint a b) (S.endpoint b a) := by
    have he := project_twin_old_edge (x := x) hqu hrestore T h
    rwa [project h, project h.symm] at he
  have hsplit : H.Adj (some q) none :=
    mapped_edge T.first_mate_adj (fun e => Option.some_ne_none _ e)
  have hnew : H.Adj none (some x) := project_twin_new_edge hvq T hz
  have hle : addEdge S.graph none (some x) ≤ H := by
    intro a b h
    rcases h with h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_,⟨a,b,h,rfl,rfl⟩ | ⟨a,b,h,rfl,rfl⟩⟩
      · exact h.elim
      · exact hsplit
      · exact hsplit.symm
      · exact old h
      · exact (old h).symm
    · exact hnew
    · exact hnew.symm
  have hm : IsMinor (addEdge S.graph none (some x)) H :=
    ⟨MinorModel.ofHom ⟨id,fun h => hle h⟩ Function.injective_id⟩
  exact ⟨S,rfl,⟨hvq.symm,hv⟩,hm.trans (collapseTwinTo_minor T hvx hxq)⟩

/-- A split with just one old contact on the far side leaves that
side as the subdivision vertex of a T-edge. -/
theorem cubicTwin_tEdge_minor_of_one_contact {v q x b : U}
    (hvq : F.Adj v q) (hvx : F.Adj v x) (hxq : x ≠ q)
    (hqu : ∀ a, F.Adj v a → ¬ F.Adj q a)
    (hrestore : ∀ {a b}, F.Adj a b → F.Adj v a → F.Adj v b → a = x ∨ b = x)
    (T : Split (cubicTwin F v) (some q)) (hz : none ∉ T.first)
    (hfar : F.neighborSet q \ some ⁻¹' T.first = {b}) :
    IsMinor (addEdge (subdivideEdge F q b) none (some x)) T.graph := by
  classical
  let H := T.graph.map (collapseTwinTo x)
  have hnb : b ∈ F.neighborSet q \ some ⁻¹' T.first :=
    hfar.symm ▸ mem_singleton b
  have project {a c : U} (h : F.Adj a c) (hne : s(a,c) ≠ s(q,b)) :
      collapseTwinTo x (T.endpoint (some a) (some c)) = some a := by
    by_cases hae : a = q
    · subst a
      have hc : some c ∈ T.first := by
        by_contra hn
        have he : c ∈ ({b} : Set U) := hfar ▸ ⟨h,hn⟩
        exact hne (congrArg (fun t => s(q,t)) he)
      rw [T.endpoint_of_first hc]
      rfl
    · rw [digit_not_split T hae]
      rfl
  have hbase {a c : U} (h : F.Adj a c) (hne : s(a,c) ≠ s(q,b)) : H.Adj (some a) (some c) := by
    have he := project_twin_old_edge (x := x) hqu hrestore T h
    rwa [project h hne, project h.symm (fun he => hne (Sym2.eq_swap.trans he))] at he
  have hqpin : H.Adj none (some q) :=
    mapped_edge T.first_mate_adj.symm (fun e => Option.some_ne_none _ e.symm)
  have hbpin : H.Adj none (some b) := by
    have he := T.adj_endpoint ((old_adj_of_unlinked hqu).mpr (show F.Adj q b from hnb.1))
    have hb : b ≠ q := (show F.Adj q b from hnb.1).ne.symm
    have hend : T.endpoint (some q) (some b) = none := ite_eq_left ⟨rfl,hnb.2⟩
    rw [hend,digit_not_split T hb] at he
    exact mapped_edge he (fun e => Option.some_ne_none _ e.symm)
  have hnew : H.Adj none (some x) := project_twin_new_edge hvq T hz
  have hsub {a : U} (ha : a = q ∨ a = b) : H.Adj none (some a) := by
    rcases ha with rfl | rfl
    · exact hqpin
    · exact hbpin
  have hle : addEdge (subdivideEdge F q b) none (some x) ≤ H := by
    intro a c h
    rcases h with h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · cases a with
      | none =>
        cases c with
        | none => exact (h.ne rfl).elim
        | some c => exact hsub (subdivideEdge_adj_none.mp h)
      | some a =>
        cases c with
        | none => exact (hsub (subdivideEdge_adj_none.mp h.symm)).symm
        | some c =>
          obtain ⟨ha,hc⟩ := subdivideEdge_adj_some.mp h
          exact hbase ha hc
    · exact hnew
    · exact hnew.symm
  have hm : IsMinor (addEdge (subdivideEdge F q b) none (some x)) H :=
    ⟨MinorModel.ofHom ⟨id,fun h => hle h⟩ Function.injective_id⟩
  exact hm.trans (collapseTwinTo_minor T hvx hxq)

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

private theorem two_faces_at_cubic_vertex {U : Type} [Finite U] {F : SimpleGraph U} {D : Disks F}
    (hc : ∀ C ∈ D, IsCircuit C) (hi : DiskIntersections D)
    (hcover : ∀ e ∈ F.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    {v q x y : U} (hq : F.Adj v q) (hx : F.Adj v x) (hy : F.Adj v y)
    (hqx : q ≠ x) (hqy : q ≠ y) (hxy : x ≠ y)
    (hdeg : (F.neighborSet v).ncard = 3) :
    ∃ C ∈ D, ∃ E ∈ D, C ≠ E ∧ C.Adj v q ∧ C.Adj v x ∧ E.Adj v q ∧ E.Adj v y := by
  obtain ⟨C,hC,hCvq,hCvx⟩ := exists_disk_of_degree_three hc hi hcover hq hx hqx hdeg
  obtain ⟨E,hE,hEvq,hEvy⟩ := exists_disk_of_degree_three hc hi hcover hq hy hqy hdeg
  refine ⟨C,hC,E,hE,?_,hCvq,hCvx,hEvq,hEvy⟩
  intro he
  obtain ⟨p,r,_,hn⟩ := exists_two_disk_neighbours (hc C hC) v hCvq.fst_mem
  have hyC : C.Adj v y := he.symm ▸ hEvy
  rcases (hn q).mp hCvq with hqp | hqr
  · have hxr := ((hn x).mp hCvx).resolve_left (fun h => hqx (hqp.trans h.symm))
    have hyr := ((hn y).mp hyC).resolve_left (fun h => hqy (hqp.trans h.symm))
    exact hxy (hxr.trans hyr.symm)
  · have hxp := ((hn x).mp hCvx).resolve_right (fun h => hqx (hqr.trans h.symm))
    have hyp := ((hn y).mp hyC).resolve_right (fun h => hqy (hqr.trans h.symm))
    exact hxy (hxp.trans hyp.symm)

private theorem either_twin_contact_restores {U : Type} [Finite U] {F : SimpleGraph U}
    {v q x y z : U} (hq : F.Adj v q) (hx : F.Adj v x) (hy : F.Adj v y)
    (hqx : q ≠ x) (hqy : q ≠ y) (hxy : x ≠ y)
    (hdeg : (F.neighborSet v).ncard = 3)
    (hqu : ∀ a, F.Adj v a → ¬ F.Adj q a)
    (hz : z = x ∨ z = y)
    {a b : U} (hab : F.Adj a b) (ha : F.Adj v a) (hb : F.Adj v b) :
    a = z ∨ b = z := by
  have hNbr : ({q,x,y} : Set U) = F.neighborSet v := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · rintro a (rfl | rfl | rfl)
      · exact hq
      · exact hx
      · exact hy
    · rw [Set.ncard_eq_three.mpr ⟨q,x,y,hqx,hqy,hxy,rfl⟩,hdeg]
  have ma : a ∈ ({q,x,y} : Set U) := hNbr.symm ▸ (show a ∈ F.neighborSet v from ha)
  have mb : b ∈ ({q,x,y} : Set U) := hNbr.symm ▸ (show b ∈ F.neighborSet v from hb)
  have ha' : a ≠ q := fun e => hqu b hb (e ▸ hab)
  have hb' : b ≠ q := fun e => hqu a ha (e ▸ hab.symm)
  rcases ma.resolve_left ha' with rfl | rfl <;> rcases mb.resolve_left hb' with rfl | rfl
  all_goals first
    | exact (hab.ne rfl).elim
    | exact hz.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    | exact hz.elim (fun e => Or.inr e.symm) (fun e => Or.inl e.symm)

/-- A split separating the twin contacts gives a complete minor of
order seven if the split neighbour has no edge to either of the other
two neighbours and its far side retains two old contacts. -/
theorem fixed_mesh_K7_of_twin_split_two_contacts {V : Type} {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A)
    {v q x y : A.Vertex} (hq : A.graph.Adj v q) (hx : A.graph.Adj v x) (hy : A.graph.Adj v y)
    (hqx : q ≠ x) (hqy : q ≠ y) (hxy : x ≠ y)
    (hdeg : (A.graph.neighborSet v).ncard = 3)
    (hqu : ∀ a, A.graph.Adj v a → ¬ A.graph.Adj q a)
    (T : Split (cubicTwin A.graph v) (some q)) (hv : some v ∈ T.first) (hz : none ∉ T.first)
    (h₂ : 2 ≤ (A.graph.neighborSet q \ some ⁻¹' T.first).ncard)
    (hm : IsMinor T.graph G) : HasK7Minor G := by
  obtain ⟨hfin,hc⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  have hcover := (circuit_double_cover_of_expansion hexp
    (triangular_disks (j := 4) le_rfl).1 (triangular_disks (j := 4) le_rfl).2.1).2
  have hi := diskIntersections_of_expansion hexp triangular_diskIntersections
  obtain ⟨S,hS,hvS,hMx⟩ := cubicTwin_split_minor_of_two_contacts hq hx hqx.symm hqu
    (either_twin_contact_restores hq hx hy hqx hqy hxy hdeg hqu (Or.inl rfl)) T hv hz h₂
  by_cases hconf : S.Conforming A.disks
  · obtain ⟨C,hC,E,hE,hCE,hCvq,hCvx,hEvq,hEvy⟩ :=
      two_faces_at_cubic_vertex hc hi hcover hq hx hy hqx hqy hxy hdeg
    have mate_jump {P : A.graph.Subgraph} (hP : P ∈ A.disks)
        (hPvq : P.Adj v q) {z : A.Vertex} (hPvz : P.Adj v z) (hqz : q ≠ z)
        (hn : ¬ S.Crosses P) :
        ¬ Confluent (S.disks A.disks) none (some z) := by
      rintro ⟨_,⟨D,hD,rfl⟩,hDq,hDz⟩
      have hu := S.lift_project_mem D hDq
      have hzD := S.lift_project_mem D hDz
      have hPD : P = D := by
        by_contra he
        have hadj := (hi hP hD he hqz ⟨hPvq.snd_mem,hu⟩ ⟨hPvz.snd_mem,hzD⟩).1
        exact hqu z (P.adj_sub hPvz) (P.adj_sub hadj)
      subst D
      obtain ⟨⟨a,b⟩,hab,hend⟩ := hDq
      change S.endpoint a b = none at hend
      have ha : a = q := (ExpansionProjection.projected_endpoint S a b).symm.trans
        (congrArg (fun t : Option A.Vertex => t.getD q) hend)
      subst a
      have hb : b ∉ S.first := fun hb => Option.some_ne_none _ ((S.endpoint_of_first hb).symm.trans hend)
      exact hn ⟨v,hvS,b,hb,hPvq.symm,hab⟩
    have hnot : ¬ (S.Crosses C ∧ S.Crosses E) := by
      rintro ⟨hC',hE'⟩
      have hI := hconf.crossing_intersection hC hE hC' hE' hCE
      have hvBoth : v ∈ C.verts ∩ E.verts := ⟨hCvq.fst_mem,hEvq.fst_mem⟩
      exact hq.ne (show v ∈ ({q} : Set A.Vertex) from hI ▸ hvBoth)
    let B : GraphWithDisks := ⟨Option A.Vertex,S.graph,S.disks A.disks⟩
    have hB : Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ B :=
      .tail hexp ⟨q,S,hconf,rfl⟩
    by_cases hC' : S.Crosses C
    · have hE' : ¬ S.Crosses E := fun he => hnot ⟨hC',he⟩
      obtain ⟨S',hS',_,hMy⟩ := cubicTwin_split_minor_of_two_contacts hq hy hqy.symm hqu
        (either_twin_contact_restores hq hx hy hqx hqy hxy hdeg hqu (Or.inr rfl)) T hv hz h₂
      have heq : S' = S := by
        cases S
        cases S'
        congr
        exact hS'.trans hS.symm
      have hk := fixed_mesh_K7_of_expansion_branch_jump hB (fun e => Option.some_ne_none _ e.symm)
        (mate_jump hE hEvq hEvy hqy hE')
      exact hk.trans ((heq ▸ hMy).trans hm)
    · exact (fixed_mesh_K7_of_expansion_branch_jump hB (fun e => Option.some_ne_none _ e.symm)
        (mate_jump hC hCvq hCvx hqx hC')).trans (hMx.trans hm)
  · have hle : IsMinor S.graph (addEdge S.graph none (some x)) :=
      ⟨MinorModel.ofHom ⟨id,fun h => Or.inl h⟩ Function.injective_id⟩
    obtain ⟨w,R,hR,hmR⟩ := nonconformingSplitMinor_descends hexp fixed_mesh_connected_diskLinks
      ⟨q,S,hconf,(hle.trans hMx).trans hm⟩
    exact (fixed_mesh_enlargement_hasK7Minor (.split w R hR)).trans hmR

/-- If the split neighbour is cubic, the repaired twin descends to a
cubic twin on a strictly smaller conforming expansion. -/
theorem fixed_mesh_twin_split_strict_of_one_contact {V : Type} {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A)
    (hfree : ¬ HasK7Minor G)
    {v q x y b : A.Vertex} (hq : A.graph.Adj v q) (hx : A.graph.Adj v x) (hy : A.graph.Adj v y)
    (hqx : q ≠ x) (hqy : q ≠ y) (hxy : x ≠ y)
    (hdeg : (A.graph.neighborSet v).ncard = 3) (hqdeg : (A.graph.neighborSet q).ncard = 3)
    (hqu : ∀ a, A.graph.Adj v a → ¬ A.graph.Adj q a)
    (T : Split (cubicTwin A.graph v) (some q)) (hv : some v ∈ T.first) (hz : none ∉ T.first)
    (hfar : A.graph.neighborSet q \ some ⁻¹' T.first = {b})
    (hm : IsMinor T.graph G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ B ∧
      Nat.card B.Vertex < Nat.card A.Vertex ∧
      ∃ w : B.Vertex, (B.graph.neighborSet w).ncard = 3 ∧ IsMinor (cubicTwin B.graph w) G := by
  obtain ⟨hfin,hc⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  have hcover := (circuit_double_cover_of_expansion hexp
    (triangular_disks (j := 4) le_rfl).1 (triangular_disks (j := 4) le_rfl).2.1).2
  have hi := diskIntersections_of_expansion hexp triangular_diskIntersections
  obtain ⟨C,hC,E,hE,hCE,hCvq,hCvx,hEvq,hEvy⟩ :=
    two_faces_at_cubic_vertex hc hi hcover hq hx hy hqx hqy hxy hdeg
  have hb : b ∈ A.graph.neighborSet q \ some ⁻¹' T.first := hfar.symm ▸ mem_singleton b
  have hqb : A.graph.Adj q b := hb.1
  have hvb : v ≠ b := fun h => hb.2 (h ▸ hv)
  have hnvb : ¬ A.graph.Adj v b := fun h => hqu b h hqb
  have not_both : ¬ (b ∈ C.verts ∧ b ∈ E.verts) := by
    intro h
    obtain ⟨_,_,only⟩ := hi hC hE hCE hq.ne
      ⟨hCvq.fst_mem,hEvq.fst_mem⟩ ⟨hCvq.snd_mem,hEvq.snd_mem⟩
    exact (only b h).elim hvb.symm hqb.ne.symm
  have descend {D : A.graph.Subgraph} (hD : D ∈ A.disks) {z : A.Vertex}
      (hDvq : D.Adj v q) (hDvz : D.Adj v z) (hqz : q ≠ z)
      (hnb : b ∉ D.verts) (hzxy : z = x ∨ z = y) :
      ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
          ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ B ∧
        Nat.card B.Vertex < Nat.card A.Vertex ∧
        ∃ w : B.Vertex, (B.graph.neighborSet w).ncard = 3 ∧ IsMinor (cubicTwin B.graph w) G := by
    have hvz := D.adj_sub hDvz
    have hzb : z ≠ b := fun e => hnvb (e ▸ hvz)
    have hno (L : A.graph.Subgraph) (hL : L ∈ A.disks) (hLqb : L.Adj q b) :
        z ∉ L.verts := by
      intro hzL
      have hn : D ≠ L := fun e => hnb (e.symm ▸ hLqb.snd_mem)
      have hqz' := (hi hD hL hn hqz ⟨hDvq.snd_mem,hLqb.fst_mem⟩ ⟨hDvz.snd_mem,hzL⟩).1
      exact hqu z hvz (D.adj_sub hqz')
    have hT := cubicTwin_tEdge_minor_of_one_contact hq hvz hqz.symm hqu
      (either_twin_contact_restores hq hx hy hqx hqy hxy hdeg hqu hzxy) T hz hfar
    exact fixed_mesh_tEdge_strict_descent_of_cubic_endpoint hexp hfree hqb hqz.symm hzb
      hqdeg hq.symm hvz hvb hnvb hno (hT.trans hm)
  by_cases hCb : b ∈ C.verts
  · exact descend hE hEvq hEvy hqy (fun he => not_both ⟨hCb,he⟩) (Or.inr rfl)
  · exact descend hC hCvq hCvx hqx hCb (Or.inl rfl)

/-- Resolve the unlinked-neighbour split in the twin repair. Cubic
neighbours can preserve a twin minor only on a smaller expansion. -/
theorem fixed_mesh_twin_descent_of_unlinked_split {V : Type} {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A)
    (hfree : ¬ HasK7Minor G) {v q : A.Vertex}
    (hq : A.graph.Adj v q) (hdeg : (A.graph.neighborSet v).ncard = 3)
    (hqu : ∀ a, A.graph.Adj v a → ¬ A.graph.Adj q a)
    (T : Split (cubicTwin A.graph v) (some q)) (hv : some v ∈ T.first) (hz : none ∉ T.first)
    (hm : IsMinor T.graph G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ B ∧
      Nat.card B.Vertex < Nat.card A.Vertex ∧
      ∃ w : B.Vertex, (B.graph.neighborSet w).ncard = 3 ∧ IsMinor (cubicTwin B.graph w) G := by
  classical
  have hfin := (circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1).1
  have hN : (A.graph.neighborSet v \ {q}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem (show q ∈ A.graph.neighborSet v from hq),hdeg]
  obtain ⟨x,y,hxy,hset⟩ := Set.ncard_eq_two.mp hN
  have hx : x ∈ A.graph.neighborSet v \ {q} := hset.symm ▸ Or.inl rfl
  have hy : y ∈ A.graph.neighborSet v \ {q} := hset.symm ▸ Or.inr rfl
  by_cases h₂ : 2 ≤ (A.graph.neighborSet q \ some ⁻¹' T.first).ncard
  · exact (hfree (fixed_mesh_K7_of_twin_split_two_contacts hexp hq hx.1 hy.1
      (Ne.symm hx.2) (Ne.symm hy.2) hxy hdeg hqu T hv hz h₂ hm)).elim
  by_cases h₃ : 3 ≤ (splitSide T).ncard
  · obtain ⟨S,hSv,hSz,hmove,hMS⟩ := cubicTwin_split_reorient hq T hv hz
    have hsub : splitSide T \ {v} ⊆ A.graph.neighborSet q \ some ⁻¹' S.first :=
      fun a h => ⟨h.1.1,hmove a h.2 h.1.2⟩
    have hcard := Set.ncard_le_ncard hsub
    have hvT : v ∈ splitSide T := ⟨hq.symm,hv⟩
    rw [Set.ncard_sdiff_singleton_of_mem hvT] at hcard
    exact (hfree (fixed_mesh_K7_of_twin_split_two_contacts hexp hq hx.1 hy.1
      (Ne.symm hx.2) (Ne.symm hy.2) hxy hdeg hqu S hSv hSz (by omega) (hMS.trans hm))).elim
  have h₃' := size_splitSide T hz hqu
  have hfar : (A.graph.neighborSet q \ some ⁻¹' T.first).ncard = 1 := by
    have hn := (splitSide_compl_nonempty T hqu).ncard_pos
    omega
  have htotal := Set.ncard_inter_add_ncard_sdiff_eq_ncard (A.graph.neighborSet q) (some ⁻¹' T.first)
  change (splitSide T).ncard + _ = _ at htotal
  have hqdeg : (A.graph.neighborSet q).ncard = 3 := by omega
  obtain ⟨b,hb⟩ := Set.ncard_eq_one.mp hfar
  exact fixed_mesh_twin_split_strict_of_one_contact hexp hfree hq hx.1 hy.1
    (Ne.symm hx.2) (Ne.symm hy.2) hxy hdeg hqdeg hqu T hv hz hb hm

end Paper2.Surfaces.KleinSquareMesh
