module

public import Paper2.ExtHT2018.SplitTriad
public import Paper2.ExtHT2018.TEdgeDescent

/-! Descent at two consecutive split mates of a branch cross. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Split

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {v : U} (S : Split F v)

private theorem exists_contact_of_lift_none {C : F.Subgraph} (h : none ∈ (S.lift C).verts) :
    ∃ z, C.Adj v z ∧ z ∉ S.first := by
  obtain ⟨⟨a,b⟩,hab,he⟩ := h
  change S.endpoint a b = none at he
  have hv : v = a :=
    (congrArg (fun z : Option U => z.getD v) he.symm).trans (ExpansionProjection.projected_endpoint S a b)
  subst a
  exact ⟨b,hab,fun h => Option.some_ne_none _ ((S.endpoint_of_first h).symm.trans he)⟩

variable [Finite U]

/-- If the split mates are consecutive feet of a cross and the next
foot is joined to the second mate by a rim edge, move that contact to
the first mate. The remaining diagonal becomes a branch jump, or the
second mate becomes the subdivision vertex of a weak T-edge. -/
theorem cross_across_mates_of_next_contact {D : Disks F}
    (hD : DiskIntersections D)
    (hcover : ∀ ⦃a b⦄, F.Adj a b → ∃ E ∈ D, E.Adj a b)
    {C : F.Subgraph} (hC : IsCircuit C)
    (hAlong : S.Along D C) {x w y : U}
    (hx : C.Adj v x) (hw : C.Adj v w) (hxS : x ∉ S.first) (hwS : w ∈ S.first)
    (hyC : y ∈ C.verts) (hyv : y ≠ v) (hyx : y ≠ x) :
    let X := addEdge (addEdge S.graph (some v) (some x)) none (some y)
    (∃ T : Split F v, ¬ Confluent (T.disks D) none (some y) ∧
      IsMinor (addEdge T.graph none (some y)) X) ∨
    (∃ r, F.Adj v r ∧ y ≠ r ∧ (∀ E ∈ D, E.Adj v r → y ∉ E.verts) ∧
      IsMinor (addEdge (subdivideEdge F v r) none (some y)) X) := by
  classical
  let X := addEdge (addEdge S.graph (some v) (some x)) none (some y)
  let R := F.neighborSet v \ S.first
  let R' := R \ {x}
  have hxw : x ≠ w := fun h => hxS (h.symm ▸ hwS)
  have hsector := hC.adj_iff_of_two_incident hx hw hxw
  have hxR : x ∈ R := ⟨C.adj_sub hx,hxS⟩
  have hyContact {E : F.Subgraph} (hE : E ∈ D) (hCE : C ≠ E) (hyE : y ∈ E.verts)
      (hvE : v ∈ E.verts) : ∀ z, E.Adj v z → z ∈ S.first := by
    obtain ⟨hCy,hEy,_⟩ := hD hAlong.2.1 hE hCE hyv.symm ⟨hx.fst_mem,hvE⟩ ⟨hyC,hyE⟩
    have hY : y ∈ S.first := (((hsector y).mp hCy).resolve_left hyx).symm ▸ hwS
    exact fun z hz => (Along.same_side_across_edge hAlong hE hCE hCy hEy hz).mp hY
  have old {a b : Option U} (hab : S.graph.Adj a b) : X.Adj a b := Or.inl (Or.inl hab)
  have diagx : X.Adj (some v) (some x) :=
    Or.inl (Or.inr ⟨fun h => (C.adj_sub hx).ne (Option.some.inj h),Or.inl ⟨rfl,rfl⟩⟩)
  have diagy : X.Adj none (some y) :=
    Or.inr ⟨fun h => Option.some_ne_none _ h.symm,Or.inl ⟨rfl,rfl⟩⟩
  by_cases hsize : 2 ≤ R'.ncard
  · let T : Split F v :=
      ⟨insert x S.first,insert_subset (C.adj_sub hx) S.subset,
        S.first_size.trans (Set.ncard_le_ncard (subset_insert _ _)),
        by
          have hEq : F.neighborSet v \ insert x S.first = R' := by
            ext z
            change (_ ∧ ¬ (z = x ∨ z ∈ S.first)) ↔ ((_ ∧ _) ∧ _)
            tauto
          rw [hEq]
          exact hsize⟩
    have first_mono : S.first ⊆ T.first := subset_insert _ _
    have hxT : x ∈ T.first := Or.inl rfl
    have hjump : ¬ Confluent (T.disks D) none (some y) := by
      rintro ⟨_,⟨E,hE,rfl⟩,hM,hY⟩
      obtain ⟨z,hz,hzT⟩ := T.exists_contact_of_lift_none hM
      have hyE : y ∈ E.verts := T.lift_project_mem E hY
      by_cases h : C = E
      · subst E
        exact hzT (((hsector z).mp hz).elim (fun h => h.symm ▸ hxT)
          (fun h => h.symm ▸ first_mono hwS))
      · exact hzT (first_mono (hyContact hE h hyE hz.fst_mem _ hz))
    have edge {a b : U} (hab : F.Adj a b) : X.Adj (T.endpoint a b) (T.endpoint b a) := by
      have endpoint {a b : U} (hn : s(a,b) ≠ s(v,x)) :
          T.endpoint a b = S.endpoint a b := by
        by_cases he : a = v
        · subst a
          have hb : b ≠ x := fun h => hn (congrArg (fun z => s(v,z)) h)
          simp [Split.endpoint,T,hb]
        · rw [T.endpoint_of_ne he,S.endpoint_of_ne he]
      by_cases he : s(a,b) = s(v,x)
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rwa [T.endpoint_of_first hxT,T.endpoint_of_ne (C.adj_sub hx).ne.symm]
        · rw [T.endpoint_of_ne (C.adj_sub hx).ne.symm,T.endpoint_of_first hxT]
          exact diagx.symm
      · rw [endpoint he, endpoint (fun h => he (Sym2.eq_swap.trans h))]
        exact old (S.adj_endpoint hab)
    let f : addEdge T.graph none (some y) →g X := ⟨id,by
      rintro a b (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
      · rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) |
          ⟨_,⟨a,b,h,rfl,rfl⟩ | ⟨a,b,h,rfl,rfl⟩⟩
        · exact h.elim
        · exact old S.first_mate_adj
        · exact old S.first_mate_adj.symm
        · exact edge h
        · exact (edge h).symm
      · exact diagy
      · exact diagy.symm⟩
    exact Or.inl ⟨T,hjump,⟨MinorModel.ofHom f Function.injective_id⟩⟩
  · have hcard : R'.ncard = 1 := by
      have h := Set.ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr hxR)
      rw [Set.ncard_singleton] at h
      change R'.ncard + 1 = R.ncard at h
      have hs := S.second_size
      change 2 ≤ R.ncard at hs
      omega
    obtain ⟨r,hr⟩ := Set.ncard_eq_one.mp hcard
    have hrR : r ∈ R' := hr.symm ▸ (rfl : r ∈ ({r} : Set U))
    have old_r : F.Adj v r := hrR.1.1
    have hrw : r ≠ w := fun h => hrR.1.2 (h.symm ▸ hwS)
    have other {E : F.Subgraph} (hE : E ∈ D) (hvr : E.Adj v r) (hyE : y ∈ E.verts) : False := by
      by_cases h : C = E
      · subst E
        exact ((hsector r).mp hvr).elim hrR.2 hrw
      · exact hrR.1.2 (hyContact hE h hyE hvr.fst_mem r hvr)
    have hyr : y ≠ r := by
      intro h
      subst y
      obtain ⟨E,hE,hvr⟩ := hcover old_r
      exact other hE hvr hvr.snd_mem
    have at_v {z : U} (hz : F.Adj v z) (hneq : s(v,z) ≠ s(v,r)) : X.Adj (some v) (some z) := by
      by_cases he : z = x
      · exact he.symm ▸ diagx
      · by_cases h : z ∈ S.first
        · exact old (S.first_edge h)
        · have hzR : z ∈ R' := ⟨⟨hz,h⟩,he⟩
          have he' : z ∈ ({r} : Set U) := hr ▸ hzR
          exact (hneq (congrArg (fun z => s(v,z)) he')).elim
    have edge {a b : U} (hab : F.Adj a b) (hne : s(a,b) ≠ s(v,r)) :
        X.Adj (some a) (some b) := by
      by_cases ha : a = v
      · subst a
        exact at_v hab hne
      · by_cases hb : b = v
        · subst b
          exact (at_v hab.symm (fun h => hne (Sym2.eq_swap.trans h))).symm
        · exact old (by simpa only [S.endpoint_of_ne ha,S.endpoint_of_ne hb] using S.adj_endpoint hab)
    have new {a : U} (h : a = v ∨ a = r) : X.Adj none (some a) := by
      rcases h with rfl | rfl
      · exact old S.first_mate_adj.symm
      · exact old (S.second_edge old_r hrR.1.2)
    let f : addEdge (subdivideEdge F v r) none (some y) →g X := ⟨id,by
      rintro a b (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
      · cases a with
        | none =>
          cases b with
          | none => exact (h.ne rfl).elim
          | some b => exact new (subdivideEdge_adj_none.mp h)
        | some a =>
          cases b with
          | none => exact (new (subdivideEdge_adj_none.mp h.symm)).symm
          | some b =>
            obtain ⟨hab,hne⟩ := subdivideEdge_adj_some.mp h
            exact edge hab hne
      · exact diagy
      · exact diagy.symm⟩
    exact Or.inr ⟨r,old_r,hyr,fun _ hE h => other hE h,⟨MinorModel.ofHom f Function.injective_id⟩⟩

end Paper2.Surfaces.HegdeThomas.Split

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} [Finite U] {F : SimpleGraph U}

/-- In a crossed four-vertex circuit the two diagonals account for
every pair of its vertices that is not a rim edge. -/
theorem CyclicFour.diagonal_of_card_le_four {C : F.Subgraph} {a b c d : U}
    (h : CyclicFour C a b c d) (hC : C.verts.ncard ≤ 4)
    {x y : U} (hx : x ∈ C.verts) (hy : y ∈ C.verts)
    (hne : x ≠ y) (hno : ¬ C.Adj x y) :
    (addEdge (addEdge F a c) b d).Adj x y := by
  classical
  obtain ⟨p,hp,rfl,i,j,k,hi,hij,hjk,hb,hc,hd⟩ := h
  have hfin : (↑p.support.dropLast.toFinset : Set U) = p.toSubgraph.verts := by
    have ha : a ∈ p.support.dropLast := by
      rw [← p.support_dropLast hp.not_nil]
      exact p.dropLast.start_mem_support
    ext z
    rw [Finset.mem_coe,List.mem_toFinset,Walk.mem_verts_toSubgraph]
    conv_rhs => rw [← p.dropLast_support_concat]
    exact ⟨fun h => List.mem_append_left _ h,fun h => (List.mem_append.mp h).elim id
      (fun h => (List.mem_singleton.mp h).symm ▸ ha)⟩
  have hlen : p.length ≤ 4 := by
    rwa [← hfin,Set.ncard_coe_finset,List.toFinset_card_of_nodup hp.nodup_dropLast_support,
      List.length_dropLast,Walk.length_support,Nat.add_sub_cancel] at hC
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hk : k.val < p.length := k.isLt
  have e₁ : i.val = 1 := by omega
  have e₂ : j.val = 2 := by omega
  have e₃ : k.val = 3 := by omega
  have e₄ : p.length = 4 := by omega
  have ha : p.getVert 0 = a := p.getVert_zero
  rw [e₁] at hb
  rw [e₂] at hc
  rw [e₃] at hd
  have he : p.getVert 4 = a := e₄ ▸ p.getVert_length
  have hadj (n : ℕ) (hn : n < p.length) :
      p.toSubgraph.Adj (p.getVert n) (p.getVert (n+1)) :=
    (Walk.mem_edges_toSubgraph p).mpr (p.mk_mem_edges_iff_exists.mpr ⟨n,hn,rfl⟩)
  have hab : p.toSubgraph.Adj a b := by
    have hh := hadj 0 (by omega)
    change p.toSubgraph.Adj (p.getVert 0) (p.getVert 1) at hh
    rwa [ha,hb] at hh
  have hbc : p.toSubgraph.Adj b c := by
    have hh := hadj 1 (by omega)
    change p.toSubgraph.Adj (p.getVert 1) (p.getVert 2) at hh
    rwa [hb,hc] at hh
  have hcd : p.toSubgraph.Adj c d := by
    have hh := hadj 2 (by omega)
    change p.toSubgraph.Adj (p.getVert 2) (p.getVert 3) at hh
    rwa [hc,hd] at hh
  have hda : p.toSubgraph.Adj d a := by
    have hh := hadj 3 (by omega)
    change p.toSubgraph.Adj (p.getVert 3) (p.getVert 4) at hh
    rwa [hd,he] at hh
  have hac : a ≠ c := fun h => by
    have heq := hp.getVert_injOn' (show 0 ≤ p.length - 1 by omega)
      (show 2 ≤ p.length - 1 by omega) (ha.trans (h.trans hc.symm))
    omega
  have hbd : b ≠ d := fun h => by
    have heq := hp.getVert_injOn' (show 1 ≤ p.length - 1 by omega)
      (show 3 ≤ p.length - 1 by omega) (hb.trans (h.trans hd.symm))
    omega
  have vertices : ({a,b,c,d} : Set U) = p.toSubgraph.verts := by
    refine Set.eq_of_subset_of_ncard_le
      (insert_subset hab.fst_mem (insert_subset hbc.fst_mem
        (insert_subset hcd.fst_mem (singleton_subset_iff.mpr hda.fst_mem)))) ?_
    rw [Set.ncard_insert_of_notMem (by simp [hab.ne,hac,hda.ne.symm]),
      Set.ncard_insert_of_notMem (by simp [hbc.ne,hbd]),Set.ncard_pair hcd.ne]
    exact hC
  have hx' : x ∈ ({a,b,c,d} : Set U) := vertices.symm ▸ hx
  have hy' : y ∈ ({a,b,c,d} : Set U) := vertices.symm ▸ hy
  have diag₁ : (addEdge (addEdge F a c) b d).Adj a c :=
    Or.inl (Or.inr ⟨hac,Or.inl ⟨rfl,rfl⟩⟩)
  have diag₂ : (addEdge (addEdge F a c) b d).Adj b d :=
    Or.inr ⟨hbd,Or.inl ⟨rfl,rfl⟩⟩
  rcases hx' with rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl
  all_goals first
    | exact (hne rfl).elim
    | exact (hno hab).elim | exact (hno hab.symm).elim
    | exact (hno hbc).elim | exact (hno hbc.symm).elim
    | exact (hno hcd).elim | exact (hno hcd.symm).elim
    | exact (hno hda).elim | exact (hno hda.symm).elim
    | exact diag₁ | exact diag₁.symm
    | exact diag₂ | exact diag₂.symm

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- Once a branch cross has consecutive split mates and the second
mate's next rim neighbour is a foot, a complete minor of order seven
or a cubic twin on a strictly smaller expansion follows. -/
theorem fixed_mesh_branch_cross_to_smaller_twin_of_next_contact
    {V : Type} {G : SimpleGraph V} {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (hfree : ¬ HasK7Minor G)
    {v : A.Vertex} (S : Split A.graph v)
    {C : A.graph.Subgraph} (hC : S.Along A.disks C)
    {x w y : A.Vertex} (hx : C.Adj v x) (hw : C.Adj v w)
    (hxS : x ∉ S.first) (hwS : w ∈ S.first)
    (hyC : y ∈ C.verts) (hyv : y ≠ v) (hyx : y ≠ x)
    (hm : IsMinor (addEdge (addEdge S.graph (some v) (some x)) none (some y)) G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ B ∧
      Nat.card B.Vertex < Nat.card (Option A.Vertex) ∧
      ∃ v : B.Vertex, (B.graph.neighborSet v).ncard = 3 ∧ IsMinor (cubicTwin B.graph v) G := by
  have hc := (triangular_disks (j := 4) le_rfl).1
  have hbase := (triangular_disks (j := 4) le_rfl).2.1
  obtain ⟨hfinite,hcircuits⟩ := circuits_of_conforming_expansion hexp hc
  have hcount := (circuit_double_cover_of_expansion hexp hc hbase).2
  have hcover {a b : A.Vertex} (h : A.graph.Adj a b) : ∃ E ∈ A.disks, E.Adj a b := by
    obtain ⟨E,D,_,he⟩ := Set.ncard_eq_two.mp (hcount s(a,b) h)
    have hE : E ∈ {P ∈ A.disks | s(a,b) ∈ P.edgeSet} := by rw [he]; exact Or.inl rfl
    exact ⟨E,hE.1,hE.2⟩
  have hlocal := S.cross_across_mates_of_next_contact
    (diskIntersections_of_expansion hexp triangular_diskIntersections)
    (fun {_ _} he => hcover he) (hcircuits C hC.2.1)
    hC hx hw hxS hwS hyC hyv hyx
  rcases hlocal with ⟨T,hjump,hM⟩ | ⟨r,hr,hyr,hno,hM⟩
  · by_cases hT : T.Conforming A.disks
    · have hnext : Relation.ReflTransGen ConformingStep
          ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩
          ⟨Option A.Vertex,T.graph,T.disks A.disks⟩ := .tail hexp ⟨v,T,hT,rfl⟩
      exact (hfree ((fixed_mesh_K7_of_expansion_branch_jump hnext
        (fun h => Option.some_ne_none _ h.symm) hjump).trans (hM.trans hm))).elim
    · have hsub : IsMinor T.graph (addEdge T.graph none (some y)) :=
        ⟨MinorModel.ofHom ⟨id,fun {_ _} h => Or.inl h⟩ Function.injective_id⟩
      obtain ⟨w,R,hR,hRM⟩ := nonconformingSplitMinor_descends hexp fixed_mesh_connected_diskLinks
        ⟨v,T,hT,hsub.trans (hM.trans hm)⟩
      exact (hfree ((fixed_mesh_enlargement_hasK7Minor (.split w R hR)).trans hRM)).elim
  · obtain ⟨B,hB,hcard,_,v,hv,hTwin⟩ :=
      fixed_mesh_tEdge_descent_with_order hexp hfree hr hyv hyr hno (hM.trans hm)
    let _ := Fintype.ofFinite A.Vertex
    have hPlus : Nat.card (Option A.Vertex) = Nat.card A.Vertex + 1 := by
      simp [Nat.card_eq_fintype_card]
    exact ⟨B,hB,by omega,v,hv,hTwin⟩

/-- A branch cross on a face of a single conforming split of the
four-column Klein mesh gives a complete minor of order seven. -/
theorem fixed_mesh_K7_of_one_split_branch_cross {v : Vertex 4}
    (S : Split (kleinMesh 4) v) (hS : S.Conforming (TriangularDisks (kleinMesh 4)))
    {C : (kleinMesh 4).Subgraph} (hC : C ∈ TriangularDisks (kleinMesh 4))
    {a b c d : Option (Vertex 4)} (hcyc : CyclicFour (S.lift C) a b c d) :
    HasK7Minor (addEdge (addEdge S.graph a c) b d) := by
  classical
  let X := addEdge (addEdge S.graph a c) b d
  have hProj : (fun z : Option (Vertex 4) => z.getD v) '' (S.lift C).verts ⊆ C.verts := by
    rintro _ ⟨z,hz,rfl⟩
    exact S.lift_project_mem C hz
  have hDup : ¬ Set.InjOn (fun z : Option (Vertex 4) => z.getD v) (S.lift C).verts := by
    intro hi
    have hd := Set.ncard_le_ncard hProj
    rw [hi.ncard_image,hC.2.1] at hd
    have hf := hcyc.four_le_ncard
    omega
  have hm : none ∈ (S.lift C).verts ∧ some v ∈ (S.lift C).verts := by
    by_contra! hn
    apply hDup
    intro p hp q hq he
    by_contra hneq
    rcases Split.split_mates_of_project_eq he hneq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn hp hq
    · exact hn hq hp
  have hcross := S.crosses_of_both_lift_vertices C hm.1 hm.2
  obtain ⟨w,hwS,x,hxS,hw,hx⟩ := hcross
  have hxw : x ≠ w := fun h => hxS (h.symm ▸ hwS)
  have hcw : (S.lift C).Adj (some v) (some w) := (S.lift_first_adj C w).mpr ⟨hw,hwS⟩
  have hcx : (S.lift C).Adj none (some x) := by
    have he : S.endpoint v x = none := ite_eq_left ⟨rfl,hxS⟩
    simpa only [he,S.endpoint_of_ne (C.adj_sub hx).ne.symm] using S.lift_adj_of_adj C hx
  have hset : C.verts = {v,x,w} := by
    symm
    refine Set.eq_of_subset_of_ncard_le
      (insert_subset hx.fst_mem (insert_subset hx.snd_mem (singleton_subset_iff.mpr hw.snd_mem))) ?_
    rw [hC.2.1,(Set.ncard_eq_three.mpr ⟨v,x,w,(C.adj_sub hx).ne,(C.adj_sub hw).ne,hxw,rfl⟩)]
  have hlim : (S.lift C).verts.ncard ≤ 4 := by
    have hs : (S.lift C).verts ⊆ ({none,some v,some x,some w} : Set (Option (Vertex 4))) := by
      intro z hz
      cases z with
      | none => exact Or.inl rfl
      | some z =>
        have hh : z ∈ ({v,x,w} : Set (Vertex 4)) := hset ▸ S.lift_project_mem C hz
        rcases hh with rfl | rfl | rfl <;> simp
    have hxv : v ≠ x := (C.adj_sub hx).ne
    have hwv : v ≠ w := (C.adj_sub hw).ne
    exact (Set.ncard_le_ncard hs).trans (by
      rw [Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp [hxv,hwv]),
        Set.ncard_pair (fun h => hxw (Option.some.inj h))])
  have hnotx : ¬ (S.lift C).Adj (some v) (some x) := fun h => hxS ((S.lift_first_adj _ _).mp h).2
  have hnotw : ¬ (S.lift C).Adj none (some w) := by
    intro h
    obtain ⟨z,_,he⟩ := (S.lift_adj_at_unchanged C (C.adj_sub hw).ne.symm none).mp h.symm
    have hz : z = v := (ExpansionProjection.projected_endpoint S z w).symm.trans
      (congrArg (fun z : Option (Vertex 4) => z.getD v) he.symm)
    subst z
    exact Option.some_ne_none _ ((S.endpoint_of_first hwS).symm.trans he.symm)
  have hdiagx : X.Adj (some v) (some x) :=
    hcyc.diagonal_of_card_le_four hlim hm.2 hcx.snd_mem
      (fun h => (C.adj_sub hx).ne (Option.some.inj h)) hnotx
  have hdiagw : X.Adj none (some w) :=
    hcyc.diagonal_of_card_le_four hlim hm.1 hcw.snd_mem
      (fun h => Option.some_ne_none _ h.symm) hnotw
  let f : addEdge (addEdge S.graph (some v) (some x)) none (some w) →g X := ⟨id,by
    rintro p q (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · rcases h with h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact Or.inl (Or.inl h)
      · exact hdiagx
      · exact hdiagx.symm
    · exact hdiagw
    · exact hdiagw.symm⟩
  have hf : IsMinor (addEdge (addEdge S.graph (some v) (some x)) none (some w)) X :=
    ⟨MinorModel.ofHom f Function.injective_id⟩
  have hcover ⦃p q⦄ (he : (kleinMesh 4).Adj p q) :
      ∃ E ∈ TriangularDisks (kleinMesh 4), E.Adj p q := by
    have h := (triangular_disks (j := 4) le_rfl).2.1 s(p,q) he
    obtain ⟨A,B,_,hAB⟩ := Set.ncard_eq_two.mp h
    have hA : A ∈ {E ∈ TriangularDisks (kleinMesh 4) | s(p,q) ∈ E.edgeSet} := by
      rw [hAB]
      exact Or.inl rfl
    exact ⟨A,hA.1,hA.2⟩
  have hCC := (triangular_disks (j := 4) le_rfl).1 C hC
  have hlocal := S.cross_across_mates_of_next_contact triangular_diskIntersections hcover hCC
    ⟨hS,hC,⟨w,hwS,x,hxS,hw,hx⟩⟩ hx hw hxS hwS hw.snd_mem (C.adj_sub hw).ne.symm hxw.symm
  rcases hlocal with ⟨T,hjump,hmT⟩ | ⟨r,hr,hwr,hno,hmR⟩
  · by_cases hT : T.Conforming (TriangularDisks (kleinMesh 4))
    · exact (fixed_mesh_K7_of_one_split_jump T hT (fun h => Option.some_ne_none _ h.symm) hjump)
        |>.trans (hmT.trans hf)
    · exact (fixed_mesh_split_hasK7Minor T hT).trans
        ((show IsMinor T.graph (addEdge T.graph none (some w)) from
          ⟨MinorModel.ofHom ⟨id,fun {_ _} h => Or.inl h⟩ Function.injective_id⟩).trans (hmT.trans hf))
  · by_contra hfree
    let A : GraphWithDisks := ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩
    obtain ⟨_,⟨E,hE,hrE,hwE⟩⟩ := fixed_mesh_tEdge_confluent (A := A) .refl hfree
      (C.adj_sub hw).ne.symm hwr (hmR.trans hf)
    have hrw : (kleinMesh 4).Adj r w := hE.2.2 hrE hwE hwr.symm
    have hclique : (kleinMesh 4).IsClique ({v,r,w} : Set (Vertex 4)) := by
      rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hn
      all_goals first
        | exact (hn rfl).elim | exact hr | exact hr.symm
        | exact C.adj_sub hw | exact (C.adj_sub hw).symm | exact hrw | exact hrw.symm
    obtain ⟨D,hD,hsub,hed⟩ := clique_in_triangular_disk le_rfl _ hclique
    exact hno D hD (hed v (Or.inl rfl) r (Or.inr (Or.inl rfl)) hr) (hsub (Or.inr (Or.inr rfl)))

end Paper2.Surfaces.KleinSquareMesh
