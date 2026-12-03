module

public import Paper2.ExtHT2018.SegmentCuts
public import Paper2.ExtHT2018.DiskProjection

/-! Projection of a subdivision by independently chosen segment cuts. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- View the image of a subgraph inside the graph of the whole
subdivision. -/
def relativeImage (M : Subdivision F G) (C : F.Subgraph) : (M.image ⊤).coe.Subgraph :=
  (M.image C).comap (M.image ⊤).hom

theorem image_le_top (M : Subdivision F G) (C : F.Subgraph) :
    M.image C ≤ M.image ⊤ := by
  refine ⟨?_,?_⟩
  · rintro _ (⟨a,_,rfl⟩ | ⟨a,b,h,hz⟩)
    · exact Or.inl ⟨a,trivial,rfl⟩
    · exact Or.inr ⟨a,b,C.adj_sub h,hz⟩
  · rintro _ _ ⟨a,b,h,hz⟩
    exact ⟨a,b,C.adj_sub h,hz⟩

private theorem segment_pieces_le_image (M : Subdivision F G) {C : F.Subgraph}
    {a b : U} (h : C.Adj a b) (K : M.SegmentCut (C.adj_sub h)) :
    K.front.toSubgraph ≤ M.image C ∧ K.edge.toWalk.toSubgraph ≤ M.image C ∧
      K.back.toSubgraph ≤ M.image C := by
  have hs : (M.path (C.adj_sub h)).toSubgraph ≤ M.image C := by
    refine ⟨fun _ hz => Or.inr ⟨a,b,h,(Walk.mem_verts_toSubgraph _).mp hz⟩,
      fun _ _ hz => ⟨a,b,h,hz⟩⟩
  rw [← K.factor,Walk.toSubgraph_append,Walk.toSubgraph_append] at hs
  exact ⟨le_sup_left.trans (le_sup_left.trans hs),le_sup_right.trans (le_sup_left.trans hs),
    le_sup_right.trans hs⟩

/-- A cut in each segment gives a projection of the subdivision, and
its restrictions to subgraphs use the same vertex labels. -/
theorem exists_tracked_projection_of_segmentCuts (M : Subdivision F G) [LinearOrder U]
    (cut : ∀ ⦃a b : U⦄ (h : F.Adj a b), a < b → M.SegmentCut h) :
    ∃ P : ExpansionProjection F (M.image ⊤).coe,
      (∀ C : F.Subgraph, P.Tracks C (M.relativeImage C)) ∧
      (∀ a, P.project ⟨M.branch a,Or.inl ⟨a,trivial,rfl⟩⟩ = a) ∧
      ∀ ⦃a b : U⦄ (h : F.Adj a b) (hlt : a < b) (z : (M.image ⊤).verts),
        (z.val ∈ (cut h hlt).front.support → P.project z = a) ∧
        (z.val ∈ (cut h hlt).back.support → P.project z = b) := by
  classical
  obtain ⟨N,hN,hcut⟩ := M.exists_minorModel_of_segmentCuts cut
  let H := (M.image ⊤).coe
  have vertex_cases (C : F.Subgraph) {z : V} (hz : z ∈ (M.image C).verts) :
      (∃ a ∈ C.verts, z = M.branch a) ∨
      ∃ a b : U, ∃ h : C.Adj a b, ∃ hlt : a < b,
        z ∈ (cut (C.adj_sub h) hlt).front.support ∨ z ∈ (cut (C.adj_sub h) hlt).back.support := by
    rcases hz with ⟨a,ha,rfl⟩ | ⟨a,b,h,hz⟩
    · exact Or.inl ⟨a,ha,rfl⟩
    · have split {a b : U} (h : C.Adj a b) (hlt : a < b)
          (hz : z ∈ (M.path (C.adj_sub h)).support) :
          z ∈ (cut (C.adj_sub h) hlt).front.support ∨ z ∈ (cut (C.adj_sub h) hlt).back.support := by
        rw [← (cut _ hlt).factor,Walk.mem_support_append_iff,Walk.mem_support_append_iff] at hz
        rcases hz with (hz | hz) | hz
        · exact Or.inl hz
        · rw [Adj.support_toWalk,List.mem_cons,List.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Or.inl (cut _ hlt).front.end_mem_support
          · exact Or.inr (cut _ hlt).back.start_mem_support
        · exact Or.inr hz
      apply Or.inr
      rcases lt_or_gt_of_ne (C.adj_sub h).ne with hlt | hlt
      · exact ⟨a,b,h,hlt,split h hlt hz⟩
      · have hz' : z ∈ (M.path (C.adj_sub h.symm)).support := by
          rw [show C.adj_sub h.symm = (C.adj_sub h).symm from rfl,M.reverse,
            Walk.support_reverse,List.mem_reverse]
          exact hz
        exact ⟨b,a,h.symm,hlt,split h.symm hlt hz'⟩
  have own (z : (M.image ⊤).verts) : ∃ a, z.val ∈ N.bag a := by
    rcases vertex_cases ⊤ z.property with ⟨a,_,h⟩ | ⟨a,b,h,hlt,hz | hz⟩
    · exact ⟨a,h.symm ▸ (hN a).1⟩
    · exact ⟨a,(hcut h hlt).1 hz⟩
    · exact ⟨b,(hcut h hlt).2 hz⟩
  let label (z : (M.image ⊤).verts) := (own z).choose
  have label_iff {z : (M.image ⊤).verts} {a : U} : label z = a ↔ z.val ∈ N.bag a := by
    constructor
    · intro h
      exact h ▸ (own z).choose_spec
    · intro ha
      by_contra h
      exact (Set.disjoint_left.mp (N.disjoint h)) (own z).choose_spec ha
  have root (a : U) (z : (M.image ⊤).verts) (hz : z.val = M.branch a) : label z = a :=
    label_iff.mpr (hz.symm ▸ (hN a).1)
  have left {a b : U} (h : F.Adj a b) (hlt : a < b) {z : (M.image ⊤).verts}
      (hz : z.val ∈ (cut h hlt).front.support) : label z = a :=
    label_iff.mpr ((hcut h hlt).1 hz)
  have right {a b : U} (h : F.Adj a b) (hlt : a < b) {z : (M.image ⊤).verts}
      (hz : z.val ∈ (cut h hlt).back.support) : label z = b :=
    label_iff.mpr ((hcut h hlt).2 hz)
  have label_in {C : F.Subgraph} {z : (M.image ⊤).verts} (hz : z.val ∈ (M.image C).verts) :
      label z ∈ C.verts := by
    rcases vertex_cases C hz with ⟨a,ha,h⟩ | ⟨a,b,h,hlt,hz | hz⟩
    · exact (root a z h).symm ▸ ha
    · exact (left (C.adj_sub h) hlt hz).symm ▸ h.fst_mem
    · exact (right (C.adj_sub h) hlt hz).symm ▸ h.snd_mem
  have edge_cases (C : F.Subgraph) {z t : (M.image ⊤).verts}
      (h : (M.image C).Adj z.val t.val) (hne : label z ≠ label t) :
      ∃ a b : U, ∃ h : C.Adj a b, ∃ hlt : a < b,
        (z.val = (cut (C.adj_sub h) hlt).left ∧ t.val = (cut (C.adj_sub h) hlt).right ∧
          label z = a ∧ label t = b) ∨
        (z.val = (cut (C.adj_sub h) hlt).right ∧ t.val = (cut (C.adj_sub h) hlt).left ∧
          label z = b ∧ label t = a) := by
    obtain ⟨u,v,h,hst⟩ := h
    have onEdge {a b : U} (h : C.Adj a b) (hlt : a < b)
        (hadj : (M.path (C.adj_sub h)).toSubgraph.Adj z.val t.val) :
        (z.val = (cut (C.adj_sub h) hlt).left ∧ t.val = (cut (C.adj_sub h) hlt).right ∧
          label z = a ∧ label t = b) ∨
        (z.val = (cut (C.adj_sub h) hlt).right ∧ t.val = (cut (C.adj_sub h) hlt).left ∧
          label z = b ∧ label t = a) := by
      let K := cut (C.adj_sub h) hlt
      change (M.path (C.adj_sub h)).toSubgraph.Adj z.val t.val at hadj
      rw [← K.factor,Walk.toSubgraph_append,Walk.toSubgraph_append] at hadj
      rcases hadj with (hL | hK) | hR
      · exact (hne ((left _ hlt (Walk.mem_support_of_adj_toSubgraph hL)).trans
          (left _ hlt (Walk.mem_support_of_adj_toSubgraph hL.symm)).symm)).elim
      · have hh := (Walk.adj_toSubgraph_iff_mem_edges.mp hK)
        have he : s(z.val,t.val) = s(K.left,K.right) := by simpa using hh
        rcases Sym2.eq_iff.mp he with ⟨hz,ht⟩ | ⟨hz,ht⟩
        · have hfront : z.val ∈ K.front.support := hz.symm ▸ K.front.end_mem_support
          have hback : t.val ∈ K.back.support := ht.symm ▸ K.back.start_mem_support
          exact Or.inl ⟨hz,ht,left (C.adj_sub h) hlt hfront,right (C.adj_sub h) hlt hback⟩
        · have hback : z.val ∈ K.back.support := hz.symm ▸ K.back.start_mem_support
          have hfront : t.val ∈ K.front.support := ht.symm ▸ K.front.end_mem_support
          exact Or.inr ⟨hz,ht,right (C.adj_sub h) hlt hback,left (C.adj_sub h) hlt hfront⟩
      · exact (hne ((right _ hlt (Walk.mem_support_of_adj_toSubgraph hR)).trans
          (right _ hlt (Walk.mem_support_of_adj_toSubgraph hR.symm)).symm)).elim
    rcases lt_or_gt_of_ne (C.adj_sub h).ne with hlt | hlt
    · exact ⟨u,v,h,hlt,onEdge h hlt hst⟩
    · have hs' : (M.path (C.adj_sub h.symm)).toSubgraph.Adj z.val t.val := by
        rw [show C.adj_sub h.symm = (C.adj_sub h).symm from rfl,M.reverse,Walk.toSubgraph_reverse]
        exact hst
      exact ⟨v,u,h.symm,hlt,onEdge h.symm hlt hs'⟩
  have fibre_connected (C : F.Subgraph) {a : U} (ha : a ∈ C.verts) :
      ((M.relativeImage C).coe.induce {z | label z.val = a}).Connected := by
    let E := M.relativeImage C
    let L := {z : E.verts | label z.val = a}
    let oG : (M.image C).verts := ⟨M.branch a,Or.inl ⟨a,ha,rfl⟩⟩
    let o : E.verts := ⟨⟨oG.val,(M.image_le_top C).1 oG.property⟩,oG.property⟩
    let oL : L := ⟨o,root a o.val rfl⟩
    have travel {u v : V} (r : G.Walk u v) (hr : r.toSubgraph ≤ M.image C)
        (hl : ∀ z ∈ r.support, z ∈ N.bag a)
        {x y : L} (hx : x.val.val.val ∈ r.support) (hy : y.val.val.val ∈ r.support) :
        (E.coe.induce L).Reachable x y := by
      let f (z : r.toSubgraph.verts) : L :=
        ⟨⟨⟨z.val,(M.image_le_top C).1 (hr.1 z.property)⟩,hr.1 z.property⟩,
          label_iff.mpr (hl z.val ((Walk.mem_verts_toSubgraph _).mp z.property))⟩
      let hom : r.toSubgraph.coe →g E.coe.induce L := ⟨f,fun {_ _} h =>
        ⟨(M.image_le_top C).2 (hr.2 h),hr.2 h⟩⟩
      have hconn := Subgraph.connected_iff'.mp r.toSubgraph_connected
      exact (hconn.preconnected ⟨x.val.val.val,(Walk.mem_verts_toSubgraph _).mpr hx⟩
        ⟨y.val.val.val,(Walk.mem_verts_toSubgraph _).mpr hy⟩).map hom
    have reach (z : L) : (E.coe.induce L).Reachable oL z := by
      have hz : z.val.val.val ∈ (M.image C).verts := z.val.property
      rcases vertex_cases C hz with ⟨b,_,he⟩ | ⟨u,v,h,hlt,hz | hz⟩
      · have hba : b = a := (root b z.val.val he).symm.trans z.property
        subst b
        have he' : z = oL := Subtype.ext (Subtype.ext (Subtype.ext he))
        exact he'.symm ▸ Reachable.rfl
      · have hba : u = a := (left (C.adj_sub h) hlt hz).symm.trans z.property
        subst u
        let K := cut (C.adj_sub h) hlt
        exact travel K.front (M.segment_pieces_le_image h K).1
          (fun _ hm => (hcut (C.adj_sub h) hlt).1 hm) K.front.start_mem_support hz
      · have hba : v = a := (right (C.adj_sub h) hlt hz).symm.trans z.property
        subst v
        let K := cut (C.adj_sub h) hlt
        exact (travel K.back (M.segment_pieces_le_image h K).2.2
          (fun _ hm => (hcut (C.adj_sub h) hlt).2 hm) (x := z) (y := oL) hz K.back.end_mem_support).symm
    change (E.coe.induce L).Connected
    exact {preconnected := fun x y => (reach x).symm.trans (reach y),nonempty := ⟨oL⟩}
  have contact (C : F.Subgraph) {a b : U} (h : C.Adj a b) :
      ∃ u v : (M.relativeImage C).verts, label u.val = a ∧ label v.val = b ∧
        (M.relativeImage C).coe.Adj u v := by
    have ordered {a b : U} (h : C.Adj a b) (hlt : a < b) :
        ∃ u v : (M.relativeImage C).verts, label u.val = a ∧ label v.val = b ∧
          (M.relativeImage C).coe.Adj u v := by
      let K := cut (C.adj_sub h) hlt
      have hK : K.edge.toWalk.toSubgraph.Adj K.left K.right :=
        K.edge.toWalk.toSubgraph_adj_snd (by simp)
      have he := (M.segment_pieces_le_image h K).2.1.2 hK
      let u : (M.relativeImage C).verts := ⟨⟨K.left,(M.image_le_top C).1 he.fst_mem⟩,he.fst_mem⟩
      let v : (M.relativeImage C).verts := ⟨⟨K.right,(M.image_le_top C).1 he.snd_mem⟩,he.snd_mem⟩
      exact ⟨u,v,left _ hlt K.front.end_mem_support,right _ hlt K.back.start_mem_support,
        ⟨(M.image_le_top C).2 he,he⟩⟩
    rcases lt_or_gt_of_ne (C.adj_sub h).ne with hlt | hlt
    · exact ordered h hlt
    · obtain ⟨u,v,hu,hv,he⟩ := ordered h.symm hlt
      exact ⟨v,u,hv,hu,he.symm⟩
  have edge_ordered {z t : (M.image ⊤).verts} (h : H.Adj z t) (hlt : label z < label t) :
      ∃ e : F.Adj (label z) (label t),
        z.val = (cut e hlt).left ∧ t.val = (cut e hlt).right := by
    obtain ⟨a,b,h,hab,e | e⟩ := edge_cases ⊤ h (ne_of_lt hlt)
    · obtain ⟨hz,ht,hza,htb⟩ := e
      have keep {a b a' b' : U} (ha : a = a') (hb : b = b')
          (e : F.Adj a' b') (hab : a' < b') (hab' : a < b)
          (hz : z.val = (cut e hab).left) (ht : t.val = (cut e hab).right) :
          ∃ e' : F.Adj a b, z.val = (cut e' hab').left ∧ t.val = (cut e' hab').right := by
        subst a' b'
        exact ⟨e,hz,ht⟩
      exact keep hza htb h hab hlt hz ht
    · obtain ⟨_,_,hzb,hta⟩ := e
      rw [hzb,hta] at hlt
      exact (lt_asymm hab hlt).elim
  have unique {z t z' t' : (M.image ⊤).verts} (h : H.Adj z t) (h' : H.Adj z' t')
      (hz : label z = label z') (ht : label t = label t') (hn : label z ≠ label t) :
      z = z' ∧ t = t' := by
    have ordered {z t z' t' : (M.image ⊤).verts} (h : H.Adj z t) (h' : H.Adj z' t')
        (hz : label z = label z') (ht : label t = label t') (hlt : label z < label t) :
        z = z' ∧ t = t' := by
      obtain ⟨e,hzK,htK⟩ := edge_ordered h hlt
      obtain ⟨e',hzK',htK'⟩ := edge_ordered h' (hz ▸ ht ▸ hlt)
      have same {a b a' b' : U} (ha : a = a') (hb : b = b')
          (e : F.Adj a b) (e' : F.Adj a' b') (h : a < b) (h' : a' < b') :
          (cut e h).left = (cut e' h').left ∧ (cut e h).right = (cut e' h').right := by
        subst a' b'
        exact ⟨rfl,rfl⟩
      obtain ⟨hEq,hEq'⟩ := same hz ht e e' hlt (hz ▸ ht ▸ hlt)
      exact ⟨Subtype.ext (hzK.trans (hEq.trans hzK'.symm)),
        Subtype.ext (htK.trans (hEq'.trans htK'.symm))⟩
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ordered h h' hz ht hlt
    · exact (ordered h.symm h'.symm ht hz hlt).symm
  let P : ExpansionProjection F H := {
    project := label
    connected := fun a => by
      let E := M.relativeImage (⊤ : F.Subgraph)
      let f : E.coe.induce {z | label z.val = a} →g H.induce {z | label z = a} :=
        ⟨fun z => ⟨z.val.val,z.property⟩,fun {_ _} h => h.1⟩
      exact (fibre_connected ⊤ (show a ∈ (⊤ : F.Subgraph).verts from trivial)).map f
        (fun ⟨z,hz⟩ => ⟨⟨⟨z,z.property⟩,hz⟩,rfl⟩)
    adj_of_ne := fun {z t} h hne => by
      obtain ⟨a,b,e,_,k | k⟩ := edge_cases ⊤ h hne
      · exact k.2.2.1.symm ▸ k.2.2.2.symm ▸ e
      · exact k.2.2.1.symm ▸ k.2.2.2.symm ▸ e.symm
    contact := fun {_ _} h => by
      obtain ⟨u,v,hu,hv,he⟩ := contact ⊤ h
      exact ⟨u.val,v.val,hu,hv,he.1⟩
    unique_contact := fun {_ _ _ _} h h' hz ht hn => unique h h' hz ht hn }
  refine ⟨P,?_,fun a => root a _ rfl,fun {_ _} h hlt _ => ⟨left h hlt,right h hlt⟩⟩
  intro C
  let E := M.relativeImage C
  let proj (z : E.verts) : C.verts := ⟨label z.val,label_in z.property⟩
  have hmap (a : C.verts) : {z : E.verts | proj z = a} = {z | label z.val = a.val} := by
    ext z
    change proj z = a ↔ label z.val = a.val
    exact ⟨congrArg Subtype.val,fun h => Subtype.ext (show (proj z).val = a.val from h)⟩
  refine ⟨{
    project := proj
    connected := fun a => (hmap a).symm ▸ fibre_connected C a.property
    adj_of_ne := ?_
    contact := ?_
    unique_contact := ?_ },fun _ => rfl⟩
  · intro z t h hne
    obtain ⟨a,b,h,_,k | k⟩ := edge_cases C h.2 (fun e => hne (Subtype.ext e))
    · change C.Adj (label z.val) (label t.val)
      rw [k.2.2.1,k.2.2.2]
      exact h
    · change C.Adj (label z.val) (label t.val)
      rw [k.2.2.1,k.2.2.2]
      exact h.symm
  · intro a b h
    obtain ⟨z,t,hz,ht,he⟩ := contact C h
    exact ⟨z,t,Subtype.ext hz,Subtype.ext ht,he⟩
  · intro z t z' t' h h' hz ht hn
    obtain ⟨he,he'⟩ := unique h.1 h'.1 (congrArg Subtype.val hz) (congrArg Subtype.val ht)
      (fun eq => hn (Subtype.ext eq))
    exact ⟨Subtype.ext he,Subtype.ext he'⟩

end Paper2.Surfaces.HegdeThomas.Subdivision
