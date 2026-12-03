module

public import Paper2.ExtHT2018.SplitTriad

/-! Project a cyclic order through a contraction with unique contacts. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}
variable (P : ExpansionProjection F H)

noncomputable def projectWalk {x y : V} (p : H.Walk x y) : F.Walk (P.project x) (P.project y) := by
  classical
  induction p with
  | nil => exact .nil
  | @cons x z y h p q =>
    exact if he : P.project x = P.project z then q.copy he.symm rfl
      else .cons (P.adj_of_ne h he) q

noncomputable def projectEdge (e : Sym2 V) : Option (Sym2 U) := by
  classical
  exact if e ∈ H.edgeSet ∧ ¬ (e.map P.project).IsDiag then some (e.map P.project) else none

private theorem projectWalk_cons_eq {x z y : V} (h : H.Adj x z) (p : H.Walk z y)
    (he : P.project x = P.project z) :
    P.projectWalk (.cons h p) = (P.projectWalk p).copy he.symm rfl := by
  classical
  simp [projectWalk,he]

private theorem projectWalk_cons_ne {x z y : V} (h : H.Adj x z) (p : H.Walk z y)
    (he : P.project x ≠ P.project z) :
    P.projectWalk (.cons h p) = .cons (P.adj_of_ne h he) (P.projectWalk p) := by
  classical
  simp [projectWalk,he]

theorem edges_projectWalk {x y : V} (p : H.Walk x y) :
    (P.projectWalk p).edges = p.edges.filterMap P.projectEdge := by
  classical
  induction p with
  | nil => rfl
  | @cons x z y h p ih =>
    by_cases he : P.project x = P.project z
    · have hn : P.projectEdge s(x,z) = none := by simp [projectEdge,he]
      rw [P.projectWalk_cons_eq h p he,Walk.edges_copy,ih,Walk.edges_cons,List.filterMap_cons_none hn]
    · have hn : P.projectEdge s(x,z) = some s(P.project x,P.project z) := by
        simp [projectEdge,he,show s(x,z) ∈ H.edgeSet from h]
      rw [P.projectWalk_cons_ne h p he,Walk.edges_cons,Walk.edges_cons,ih,List.filterMap_cons_some hn]

theorem projectWalk_append {x y z : V} (p : H.Walk x y) (q : H.Walk y z) :
    P.projectWalk (p.append q) = (P.projectWalk p).append (P.projectWalk q) := by
  classical
  induction p with
  | nil => rfl
  | @cons x t y h p ih =>
    by_cases he : P.project x = P.project t
    · rw [Walk.cons_append,P.projectWalk_cons_eq h (p.append q) he,P.projectWalk_cons_eq h p he,ih q]
      exact (Walk.append_copy_copy (P.projectWalk p) (P.projectWalk q) he.symm rfl rfl).symm
    · rw [Walk.cons_append,P.projectWalk_cons_ne h (p.append q) he,P.projectWalk_cons_ne h p he,ih q]
      rfl

private theorem projectWalk_at_prefix {x y : V} (p : H.Walk x y) (i : ℕ) :
    (P.projectWalk p).getVert (P.projectWalk (p.take i)).length = P.project (p.getVert i) := by
  have he := congrArg (fun q : F.Walk (P.project x) (P.project y) =>
    q.getVert (P.projectWalk (p.take i)).length)
    ((P.projectWalk_append (p.take i) (p.drop i)).symm.trans
      (congrArg (fun q : H.Walk x y => P.projectWalk q) (p.append_take_drop_eq i)))
  rw [Walk.getVert_append',ite_eq_left le_rfl,Walk.getVert_length] at he
  exact he.symm

private theorem projectWalk_take_le {x y : V} (p : H.Walk x y) {i j : ℕ} (hij : i ≤ j) :
    (P.projectWalk (p.take i)).length ≤ (P.projectWalk (p.take j)).length := by
  rw [← Walk.length_edges,← Walk.length_edges,P.edges_projectWalk,P.edges_projectWalk,
    Walk.edges_take,Walk.edges_take]
  exact ((List.take_prefix_take_left hij).filterMap P.projectEdge).length_le

private theorem projectEdge_mk {x y : V} (h : H.Adj x y) (hne : P.project x ≠ P.project y) :
    P.projectEdge s(x,y) = some s(P.project x,P.project y) := by
  classical
  simp [projectEdge,show s(x,y) ∈ H.edgeSet from h,hne]

private theorem projectEdge_some_iff {e : Sym2 V} {d : Sym2 U} :
    P.projectEdge e = some d ↔ e ∈ H.edgeSet ∧ ¬ (e.map P.project).IsDiag ∧ e.map P.project = d := by
  classical
  by_cases h : e ∈ H.edgeSet ∧ ¬ (e.map P.project).IsDiag
  · simp only [projectEdge,ite_eq_left h,Option.some.injEq]
    exact ⟨fun he => ⟨h.1,h.2,he⟩,fun he => he.2.2⟩
  · rw [projectEdge,ite_eq_right h]
    exact ⟨fun he => (Option.some_ne_none _ he.symm).elim,fun he => (h ⟨he.1,he.2.1⟩).elim⟩

private theorem projectEdge_unique {e e' : Sym2 V} {d : Sym2 U}
    (he : P.projectEdge e = some d) (he' : P.projectEdge e' = some d) : e = e' := by
  induction e using Sym2.inductionOn with | _ x y =>
  induction e' using Sym2.inductionOn with | _ x' y' =>
  obtain ⟨hxy,hne,h⟩ := P.projectEdge_some_iff.mp he
  obtain ⟨hxy',_,h'⟩ := P.projectEdge_some_iff.mp he'
  have heq : s(P.project x,P.project y) = s(P.project x',P.project y') := h.trans h'.symm
  rcases Sym2.eq_iff.mp heq with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · obtain ⟨rfl,rfl⟩ := P.unique_contact hxy hxy' hx hy hne
    rfl
  · have hxy's : H.Adj y' x' := (show H.Adj x' y' from hxy').symm
    obtain ⟨rfl,rfl⟩ := P.unique_contact hxy hxy's hx hy hne
    exact Sym2.eq_swap

theorem isTrail_projectWalk {x y : V} {p : H.Walk x y} (hp : p.IsTrail) :
    (P.projectWalk p).IsTrail := by
  rw [Walk.isTrail_def,P.edges_projectWalk]
  exact hp.edges_nodup.filterMap (fun _ _ _ h h' => P.projectEdge_unique h h')

private theorem edgeSet_projectWalk_of_tracks {C : F.Subgraph} {E : H.Subgraph}
    (hTrack : P.Tracks C E) {x y : V} (p : H.Walk x y) (hp : p.toSubgraph = E) :
    (P.projectWalk p).edgeSet = C.edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    change s(a,b) ∈ (P.projectWalk p).edges ↔ C.Adj a b
    rw [P.edges_projectWalk]
    constructor
    · intro h
      obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp h
      induction t using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hu,hd,he⟩ := (P.projectEdge_some_iff (e := s(u,v)) (d := s(a,b))).mp he
        change H.Adj u v at hu
        change P.project u ≠ P.project v at hd
        have hE : s(u,v) ∈ E.edgeSet := hp ▸ p.mem_edges_toSubgraph.mpr ht
        have h := (hTrack.adj_project_iff hu hd).mp hE
        rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact h₁ ▸ h₂ ▸ h
        · exact h₂ ▸ h₁ ▸ h.symm
    · intro h
      obtain ⟨u,v,hu,hv,he⟩ := P.contact (C.adj_sub h)
      have hne : P.project u ≠ P.project v := fun h' => h.ne (hu.symm.trans (h'.trans hv))
      have heE : s(u,v) ∈ E.edgeSet :=
        (hTrack.adj_project_iff he hne).mpr (hu.symm ▸ hv.symm ▸ h)
      exact List.mem_filterMap.mpr ⟨s(u,v),p.mem_edges_toSubgraph.mp (hp.symm ▸ heE),
        by rw [P.projectEdge_mk he hne,hu,hv]⟩

private theorem eq_of_circuit_le [Finite U] {C D : F.Subgraph} (hC : IsCircuit C)
    (hD : IsCircuit D) (hCD : C ≤ D) : C = D := by
  have transfer {u v : U} (hu : u ∈ C.verts) (h : D.Adj u v) : C.Adj u v := by
    obtain ⟨x,y,hxy,hpair⟩ := exists_two_disk_neighbours hC u hu
    have hx : C.Adj u x := (hpair x).mpr (Or.inl rfl)
    have hy : C.Adj u y := (hpair y).mpr (Or.inr rfl)
    exact (hpair v).mpr ((hD.adj_iff_of_two_incident (hCD.2 hx) (hCD.2 hy) hxy v).mp h)
  have hconn : D.coe.Connected := by
    obtain ⟨u,p,_,rfl⟩ := hD
    exact Subgraph.connected_iff'.mp p.toSubgraph_connected
  obtain ⟨a,p,_,rfl⟩ := hC
  have ha : a ∈ p.toSubgraph.verts := p.start_mem_verts_toSubgraph
  have walk {u v : D.verts} (q : D.coe.Walk u v) (hu : u.val ∈ p.toSubgraph.verts) :
      v.val ∈ p.toSubgraph.verts := by
    induction q with
    | nil => exact hu
    | cons h _ ih => exact ih (transfer hu h).snd_mem
  apply le_antisymm hCD
  refine ⟨fun v hv => ?_,fun u v huv => ?_⟩
  · obtain ⟨q⟩ := hconn.preconnected ⟨a,hCD.1 ha⟩ ⟨v,hv⟩
    exact walk q ha
  · obtain ⟨q⟩ := hconn.preconnected ⟨a,hCD.1 ha⟩ ⟨u,huv.fst_mem⟩
    exact transfer (walk q ha) huv

/-- Project a marked cyclic order across contractions that retain
distinct images for the four marked vertices. -/
theorem cyclicFour_project_of_tracks [Finite U] {C : F.Subgraph} {E : H.Subgraph}
    (hC : IsCircuit C) (hTrack : P.Tracks C E) {a b c d : V}
    (h : CyclicFour E a b c d)
    (hab : P.project a ≠ P.project b) (hbc : P.project b ≠ P.project c)
    (hcd : P.project c ≠ P.project d) (hda : P.project d ≠ P.project a) :
    CyclicFour C (P.project a) (P.project b) (P.project c) (P.project d) := by
  classical
  obtain ⟨p,hp,hE,i,j,k,hi,hij,hjk,hb,hc,hd⟩ := h
  let q := P.projectWalk p
  let i' := (P.projectWalk (p.take i)).length
  let j' := (P.projectWalk (p.take j)).length
  let k' := (P.projectWalk (p.take k)).length
  have hqi : q.getVert i' = P.project b := (P.projectWalk_at_prefix p i).trans (congrArg P.project hb)
  have hqj : q.getVert j' = P.project c := (P.projectWalk_at_prefix p j).trans (congrArg P.project hc)
  have hqk : q.getVert k' = P.project d := (P.projectWalk_at_prefix p k).trans (congrArg P.project hd)
  have hi' : 0 < i' := by
    by_contra! hn
    have e : i' = 0 := by omega
    exact hab (q.getVert_zero.symm.trans (e ▸ hqi))
  have hij' : i' < j' := lt_of_le_of_ne (P.projectWalk_take_le p hij.le)
    (fun he => hbc (hqi.symm.trans (he.symm ▸ hqj)))
  have hjk' : j' < k' := lt_of_le_of_ne (P.projectWalk_take_le p hjk.le)
    (fun he => hcd (hqj.symm.trans (he.symm ▸ hqk)))
  have hqfull : (P.projectWalk (p.take p.length)).length = q.length := by
    have he : p.take p.length = p.copy rfl p.getVert_length.symm := p.take_of_length_le le_rfl
    have heEdges : (P.projectWalk (p.take p.length)).edges = (P.projectWalk p).edges := by
      rw [P.edges_projectWalk,P.edges_projectWalk,he,Walk.edges_copy]
    simpa only [Walk.length_edges] using congrArg List.length heEdges
  have hk' : k' < q.length := lt_of_le_of_ne
    (hqfull ▸ P.projectWalk_take_le p k.isLt.le)
    (fun he => hda (hqk.symm.trans (he.symm ▸ q.getVert_length)))
  have hqn : ¬ q.Nil := by
    rw [Walk.not_nil_iff_lt_length]
    omega
  have htrail := P.isTrail_projectWalk hp.isTrail
  have hqc : q.IsCircuit := ⟨htrail,fun he => hqn (Walk.eq_nil_iff_nil.mp he)⟩
  have hEdges : q.edgeSet = C.edgeSet := P.edgeSet_projectWalk_of_tracks hTrack p hE
  let r := q.cycleBypass
  have hr : r.IsCycle := hqc.isCycle_cycleBypass
  have hrsub : r.toSubgraph ≤ C := (Walk.toSubgraph_le_iff hr.not_nil).mpr
    (fun _ he => hEdges ▸ q.edges_cycleBypass_subset_edges he)
  have hrC : r.toSubgraph = C := eq_of_circuit_le ⟨_,r,hr,rfl⟩ hC hrsub
  have hlen : q.length ≤ r.length := by
    have hsets : q.edges.toFinset ⊆ r.edges.toFinset := by
      intro e he
      rw [List.mem_toFinset] at he ⊢
      exact r.mem_edges_toSubgraph.mp (hrC.symm ▸ (hEdges ▸ (he : e ∈ q.edgeSet)))
    have h := Finset.card_le_card hsets
    rwa [List.toFinset_card_of_nodup htrail.edges_nodup,
      List.toFinset_card_of_nodup hr.isTrail.edges_nodup,Walk.length_edges,Walk.length_edges] at h
  have hre : r = q := (q.cycleBypass_eq_self_iff_length_le).mpr hlen
  exact ⟨q,hre ▸ hr,hre ▸ hrC,⟨i',lt_trans (lt_trans hij' hjk') hk'⟩,
    ⟨j',lt_trans hjk' hk'⟩,⟨k',hk'⟩,hi',hij',hjk',hqi,hqj,hqk⟩

end Paper2.Surfaces.HegdeThomas.ExpansionProjection
