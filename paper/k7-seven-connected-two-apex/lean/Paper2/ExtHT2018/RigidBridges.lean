module

public import Paper2.ExtHT2018.Bridge
public import Paper2.ExtHT2018.Reroute
public import Paper2.ExtHT2018.SplitRoutes
public import Paper2.Surfaces.KleinBridgeRealisation

/-! Transport of subdivision bridges under changes of the subdivision. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- A bridge is rigid when its attachment set is not contained in any
single segment. -/
def Subdivision.RigidBridge (M : Subdivision F G) (B : G.Subgraph) : Prop :=
  IsBridge (M.image ⊤) B ∧
    ∀ ⦃u v⦄ (e : F.Adj u v), ∃ z ∈ B.verts ∩ (M.image ⊤).verts, z ∉ (M.path e).support

theorem IsBridge.eq_of_common_edge {S B B' : G.Subgraph}
    (hB : IsBridge S B) (hB' : IsBridge S B') {x y : V} (he : B.Adj x y) (he' : B'.Adj x y) :
    B = B' := by
  by_cases hx : x ∉ S.verts
  · obtain ⟨C,_,hC⟩ := existsUnique_bridge_of_off_vertex S hx
    exact congrArg Subtype.val ((hC ⟨B,hB⟩ he.fst_mem).trans (hC ⟨B',hB'⟩ he'.fst_mem).symm)
  by_cases hy : y ∉ S.verts
  · obtain ⟨C,_,hC⟩ := existsUnique_bridge_of_off_vertex S hy
    exact congrArg Subtype.val ((hC ⟨B,hB⟩ he.snd_mem).trans (hC ⟨B',hB'⟩ he'.snd_mem).symm)
  have single {K : G.Subgraph} (hK : IsBridge S K) (h : K.Adj x y) :
      K = G.subgraphOfAdj (K.adj_sub h) := by
    rcases hK with ⟨a,_,b,_,_,_,hV,hE⟩ | ⟨C,_,hE⟩
    · rcases (hE x y).mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · apply Subgraph.ext hV
        funext u v
        exact propext ((hE u v).trans (show _ ↔ s(x,y) = s(u,v) by
          rw [Sym2.eq_iff]; grind))
      · apply Subgraph.ext (hV.trans (pair_comm _ _))
        funext u v
        exact propext ((hE u v).trans (show _ ↔ s(x,y) = s(u,v) by
          rw [Sym2.eq_iff]; grind))
    · exfalso
      rcases ((hE x y).mp h).2 with h' | h'
      · obtain ⟨v,_,rfl⟩ := h'.1
        exact v.property (not_not.mp hx)
      · obtain ⟨v,_,rfl⟩ := h'.1
        exact v.property (not_not.mp hy)
  exact (single hB he).trans (single hB' he').symm

/-- If an old bridge remains entirely off the new subdivision except
at its former attachments, its edges persist in one new bridge provided
that no bridge edge has been inserted into the subdivision. -/
theorem IsBridge.exists_superbridge_of_avoid {S S' B : G.Subgraph} (hB : IsBridge S B)
    (havoid : Disjoint (B.verts \ S.verts) S'.verts)
    (hEdge : ∀ ⦃x y⦄, B.Adj x y → ¬ S'.Adj x y) :
    ∃ B' : {B' : G.Subgraph // IsBridge S' B'}, B ≤ B'.val := by
  classical
  rcases hB with ⟨u,_,v,_,huv,_,hV,hAdj⟩ | ⟨C,hV,hAdj⟩
  · have h : B.Adj u v := (hAdj u v).mpr (Or.inl ⟨rfl,rfl⟩)
    obtain ⟨B',h'⟩ := exists_bridge_of_edge S' huv (hEdge h)
    refine ⟨B',?_,?_⟩
    · intro z hz
      rw [hV] at hz
      exact hz.elim (fun h => h.symm ▸ h'.fst_mem) (fun h => h.symm ▸ h'.snd_mem)
    · intro x y hxy
      rcases (hAdj x y).mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h'
      · exact h'.symm
  · let J := Subtype.val '' C.supp
    have hJ : J ⊆ S'.vertsᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      exact fun h => Set.disjoint_left.mp havoid ⟨hV.symm ▸ Or.inl ⟨x,hx,rfl⟩,x.property⟩ h
    obtain ⟨u,hu⟩ := C.nonempty_supp
    let u' : ↥(S'.vertsᶜ) := ⟨u.val,hJ ⟨u,hu,rfl⟩⟩
    obtain ⟨B',huB,_⟩ := existsUnique_bridge_of_off_vertex S' u'.property
    obtain ⟨D,hD,hAdjD⟩ := B'.property.resolve_left (by
      rintro ⟨a,ha,b,hb,_,_,h,_⟩
      exact u'.property ((h ▸ huB).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)))
    let K := Subtype.val '' D.supp
    have uD : u' ∈ D.supp := by
      have h : u'.val ∈ K := (hD ▸ huB).resolve_right (fun h => u'.property h.1)
      obtain ⟨v,hv,he⟩ := h
      exact (Subtype.ext he : v = u') ▸ hv
    have incl : J ⊆ K := by
      rintro _ ⟨v,hv,rfl⟩
      have hReach := ConnectedComponent.exact
        (((ConnectedComponent.mem_supp_iff C u).mp hu).trans
          ((ConnectedComponent.mem_supp_iff C v).mp hv).symm)
      obtain ⟨p⟩ := hReach
      let p' : G.Walk u.val v.val := p.map (SimpleGraph.Embedding.induce S.vertsᶜ).toHom
      have hsub : ∀ z ∈ p'.support, z ∈ S'.vertsᶜ := by
        intro z hz
        rw [show p'.support = p.support.map Subtype.val from p.support_map _] at hz
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        exact hJ ⟨w, (ConnectedComponent.mem_supp_iff C w).mpr
          ((ConnectedComponent.sound (p.takeUntil w hw).reachable).symm.trans
            ((ConnectedComponent.mem_supp_iff C u).mp hu)), rfl⟩
      let v' : ↥(S'.vertsᶜ) := ⟨v.val,hJ ⟨v,hv,rfl⟩⟩
      have vD : v' ∈ D.supp :=
        (ConnectedComponent.mem_supp_iff D _).mpr
          ((ConnectedComponent.sound (p'.induce _ hsub).reachable).symm.trans
            ((ConnectedComponent.mem_supp_iff D u').mp uD))
      exact ⟨v',vD,rfl⟩
    have attach {x y : V} (hx : x ∈ K) (he : G.Adj x y) : B'.val.Adj x y := by
      apply (hAdjD x y).mpr
      refine ⟨he,Or.inl ⟨hx,?_⟩⟩
      by_cases hy : y ∈ S'.verts
      · exact Or.inr hy
      obtain ⟨z,hz,rfl⟩ := hx
      exact Or.inl ⟨⟨y,hy⟩,(ConnectedComponent.mem_supp_iff D _).mpr
        ((ConnectedComponent.sound (show (delete G S'.verts).Adj ⟨y,hy⟩ z from he.symm).reachable).trans
          ((ConnectedComponent.mem_supp_iff D z).mp hz)),rfl⟩
    refine ⟨B',?_,?_⟩
    · intro x hx
      rcases hV ▸ hx with h | ⟨_,y,hy,hxy⟩
      · exact hD.symm ▸ Or.inl (incl h)
      · exact (attach (incl hy) hxy.symm).snd_mem
    · intro x y he
      rcases (hAdj x y).mp he with ⟨h,h' | h'⟩
      · exact attach (incl h'.1) h
      · exact (attach (incl h'.1) h.symm).symm

/-- If an off-subdivision vertex of a bridge is incident with a host
edge, that bridge contains the edge. -/
theorem IsBridge.adj_of_off_vertex {S B : G.Subgraph} (hB : IsBridge S B)
    {x y : V} (hx : x ∈ B.verts) (hxS : x ∉ S.verts) (hxy : G.Adj x y) : B.Adj x y := by
  obtain ⟨B',he⟩ := exists_bridge_of_edge S hxy (fun h => hxS h.fst_mem)
  obtain ⟨C,_,hC⟩ := existsUnique_bridge_of_off_vertex S hxS
  have h' := (hC B' he.fst_mem).trans (hC ⟨B,hB⟩ hx).symm
  simpa only [h'] using he

/-- A bridge containing an internal vertex of a clean path contains the
path and both of its ends. -/
theorem IsBridge.path_subset_of_internal {S B : G.Subgraph} (hB : IsBridge S B)
    {x y z : V} (p : G.Walk x y) (hz : z ∈ p.support) (hzB : z ∈ B.verts)
    (hzS : z ∉ S.verts) (hClean : ∀ t ∈ p.support, t ∈ S.verts → t = x ∨ t = y)
    (hp : p.IsPath) (hx : x ∈ S.verts) (hy : y ∈ S.verts) : p.toSubgraph ≤ B := by
  classical
  let q := (p.takeUntil z hz).reverse
  let r := p.dropUntil z hz
  have hpq : q.IsPath := (hp.takeUntil hz).reverse
  have hpr : r.IsPath := hp.dropUntil hz
  have hzx : z ≠ x := fun h => hzS (h.symm ▸ hx)
  have hzy : z ≠ y := fun h => hzS (h.symm ▸ hy)
  have hleft (t : V) (ht : t ∈ q.dropLast.support) : t ∉ S.verts := by
    have ht' := Subdivision.support_prefix_mem _ hzx ht
    rw [Walk.support_reverse,List.mem_reverse] at ht'
    have htx := Subdivision.support_prefix_ne_end _ hpq hzx ht
    have hty : t ≠ y := fun h => Subdivision.take_excludes_end p hp hz hzy (h ▸ ht')
    exact fun h => (hClean t (p.support_takeUntil_subset_support hz ht') h).elim htx hty
  have hright (t : V) (ht : t ∈ r.dropLast.support) : t ∉ S.verts := by
    have ht' := Subdivision.support_prefix_mem _ hzy ht
    change t ∈ (p.dropUntil z hz).support at ht'
    have htx : t ≠ x := fun h => Subdivision.drop_excludes_start p hp hz hzx (h ▸ ht')
    have hty := Subdivision.support_prefix_ne_end _ hpr hzy ht
    exact fun h => (hClean t (p.support_dropUntil_subset_support hz ht') h).elim htx hty
  have contain {a b : V} (q : G.Walk a b) (ha : a ∈ B.verts)
      (hOff : ∀ t ∈ q.support.dropLast, t ∉ S.verts) : q.toSubgraph ≤ B := by
    induction q with
    | nil => exact ⟨by simpa using ha,by simp⟩
    | @cons a t b hat q ih =>
      have haOff : a ∉ S.verts := hOff a (by
        rw [Walk.support_cons,List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)]; exact List.Mem.head _)
      have ht : B.Adj a t := hB.adj_of_off_vertex ha haOff hat
      change G.subgraphOfAdj hat ⊔ q.toSubgraph ≤ B
      apply sup_le ?_ ?_
      · exact ⟨by
          intro x hx
          exact hx.elim (fun e => e.symm ▸ ht.fst_mem) (fun e => e.symm ▸ ht.snd_mem),by
          intro x y h
          rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ht
          · exact ht.symm⟩
      · exact ih ht.snd_mem (fun t ht' => hOff t (by
          rw [Walk.support_cons,List.dropLast_cons_of_ne_nil (Walk.support_ne_nil _)];
          exact List.mem_cons.mpr (Or.inr ht')))
  have hqB : q.toSubgraph ≤ B := contain q hzB (by rwa [← Walk.support_dropLast (Walk.not_nil_of_ne hzx)])
  have hrB : r.toSubgraph ≤ B := contain r hzB (by rwa [← Walk.support_dropLast (Walk.not_nil_of_ne hzy)])
  rw [← p.take_spec hz,Walk.toSubgraph_append]
  exact sup_le (by simpa [q] using hqB) hrB

theorem IsBridge.exists_clean_path_in_bridge {S B : G.Subgraph} (hB : IsBridge S B)
    {x y : V} (hx : x ∈ B.verts ∩ S.verts) (hy : y ∈ B.verts ∩ S.verts) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.toSubgraph ≤ B ∧
      ∀ z ∈ p.support, z ∈ S.verts → z = x ∨ z = y := by
  classical
  rcases hB with ⟨a,_,b,_,_,_,hV,hE⟩ | ⟨C,hV,hE⟩
  · have he : B.Adj x y := by
      have hx' := hV ▸ hx.1
      have hy' := hV ▸ hy.1
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (hxy rfl).elim
      · exact (hE _ _).mpr (Or.inl ⟨rfl,rfl⟩)
      · exact (hE _ _).mpr (Or.inr ⟨rfl,rfl⟩)
      · exact (hxy rfl).elim
    let p := (B.adj_sub he).toWalk
    have hp : p.toSubgraph ≤ B := by
      refine ⟨?_,?_⟩
      · intro z hz
        have hz' := (Walk.mem_verts_toSubgraph p).mp hz
        simp only [p,Adj.support_toWalk,List.mem_cons,List.not_mem_nil,or_false] at hz'
        exact hz'.elim (fun e => e.symm ▸ he.fst_mem) (fun e => e.symm ▸ he.snd_mem)
      · intro z w hzw
        rw [show p.toSubgraph = G.subgraphOfAdj (B.adj_sub he) from
          Walk.toSubgraph_cons_nil_eq_subgraphOfAdj _] at hzw
        change s(x,y) = s(z,w) at hzw
        rcases Sym2.eq_iff.mp hzw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact he
        · exact he.symm
    exact ⟨p,(B.adj_sub he).isPath_toWalk,hp,by
      intro z hz _
      simpa only [p,Adj.support_toWalk,List.mem_cons,List.not_mem_nil,or_false] using hz⟩
  · have attach {z : V} (hz : z ∈ B.verts ∩ S.verts) : ∃ w : ↥(S.vertsᶜ), w ∈ C.supp ∧ G.Adj z w.val := by
      rcases hV ▸ hz.1 with ⟨u,_,rfl⟩ | ⟨_,w,⟨u,hu,rfl⟩,h⟩
      · exact (u.property hz.2).elim
      · exact ⟨u,hu,h⟩
    obtain ⟨u,hu,hxu⟩ := attach hx
    obtain ⟨v,hv,hyv⟩ := attach hy
    obtain ⟨p⟩ := ConnectedComponent.exact
      (((ConnectedComponent.mem_supp_iff C u).mp hu).trans ((ConnectedComponent.mem_supp_iff C v).mp hv).symm)
    let r : G.Walk u.val v.val := p.bypass.map (SimpleGraph.Embedding.induce S.vertsᶜ).toHom
    have hr : r.IsPath := p.bypass_isPath.map Subtype.val_injective
    have hOutside {z : V} (hz : z ∈ r.support) : z ∉ S.verts := by
      rw [show r.support = p.bypass.support.map Subtype.val from p.bypass.support_map _] at hz
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
      exact t.property
    have hxu' : x ∉ r.support := fun h => hOutside h hx.2
    have hyu' : y ∉ r.support := fun h => hOutside h hy.2
    have hp' : (Walk.cons hxu r).IsPath := by
      rw [Walk.isPath_def,Walk.support_cons,List.nodup_cons]
      exact ⟨hxu',hr.support_nodup⟩
    let w := (Walk.cons hxu r).concat hyv.symm
    have hwp : w.IsPath := hp'.concat (by simp [hxy.symm,hyu']) _
    have hw : ∀ z ∈ w.support, z ∈ S.verts → z = x ∨ z = y := by
      intro z hz hzS
      change z ∈ ((Walk.cons hxu r).concat hyv.symm).support at hz
      rw [Walk.support_concat,Walk.support_cons,List.mem_append,List.mem_cons,List.mem_singleton] at hz
      rcases hz with (rfl | hz) | rfl
      · exact Or.inl rfl
      · exact (hOutside hz hzS).elim
      · exact Or.inr rfl
    have huB : u.val ∈ B.verts := hV.symm ▸ Or.inl ⟨u,hu,rfl⟩
    have huw : u.val ∈ w.support := by
      change u.val ∈ ((Walk.cons hxu r).concat hyv.symm).support
      rw [Walk.support_concat,Walk.support_cons]
      exact List.mem_append_left _ (List.mem_cons.mpr (Or.inr r.start_mem_support))
    exact ⟨w,hwp,(show IsBridge S B from Or.inr ⟨C,hV,hE⟩).path_subset_of_internal
      w huw huB u.property hw hwp hx.2 hy.2,hw⟩

namespace Subdivision

private theorem segment_eq_of_two_common {M : Subdivision F G} {a b u v : U}
    (e : F.Adj a b) (f : F.Adj u v) {x y : V} (hne : x ≠ y)
    (hx : x ∈ (M.path e).support ∧ x ∈ (M.path f).support)
    (hy : y ∈ (M.path e).support ∧ y ∈ (M.path f).support) : s(a,b) = s(u,v) := by
  by_contra hd
  obtain ⟨i,rfl,hi,hi'⟩ := M.disjoint_paths e f hd x hx.1 hx.2
  obtain ⟨j,rfl,hj,hj'⟩ := M.disjoint_paths e f hd y hy.1 hy.2
  have hij : i ≠ j := fun h => hne (congrArg M.branch h)
  have ho {a b : U} (hi : i = a ∨ i = b) (hj : j = a ∨ j = b) : s(i,j) = s(a,b) := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hij rfl).elim
  exact hd ((ho hi hj).symm.trans (ho hi' hj'))

private theorem segment_support_eq {M : Subdivision F G} {u v a b : U}
    (e : F.Adj u v) (f : F.Adj a b) (he : s(u,v) = s(a,b)) :
    {z | z ∈ (M.path e).support} = {z | z ∈ (M.path f).support} := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · ext z
    change z ∈ (M.path e).support ↔ z ∈ (M.path e.symm).support
    rw [M.reverse,Walk.support_reverse,List.mem_reverse]

/-- The vertex and edge changes of a proper segment rerouting. The
removed path is retained in the host, and the newly used edges and
vertices are supplied by a bridge confined to the old segment. -/
structure ProperRerouting (M N : Subdivision F G) (a b : U) (e : F.Adj a b)
    (J : G.Subgraph) {x y : V} (p : G.Walk x y) : Prop where
  bridge : IsBridge (M.image ⊤) J
  confined : J.verts ∩ (M.image ⊤).verts ⊆ {z | z ∈ (M.path e).support}
  fresh_verts : (N.image ⊤).verts \ (M.image ⊤).verts ⊆ J.verts
  fresh_edges : ∀ ⦃s t⦄, (N.image ⊤).Adj s t → ¬ (M.image ⊤).Adj s t → J.Adj s t
  lost_verts : (M.image ⊤).verts \ (N.image ⊤).verts ⊆ {z | z ∈ p.support}
  removed_segment : ∀ z ∈ p.support, z ∈ (M.path e).support
  removed_edges : p.toSubgraph ≤ M.image ⊤
  retained_segment : ∀ ⦃s t⦄ (f : F.Adj s t) ⦃z⦄, z ∈ (M.image ⊤).verts →
    z ∈ (N.path f).support → z ∈ (M.path f).support
  anchors : x ∈ (N.path e).support ∧ y ∈ (N.path e).support
  clean : ∀ z ∈ p.support, z ∈ (N.image ⊤).verts → z = x ∨ z = y
  path : p.IsPath
  ends_ne : x ≠ y

end Subdivision

theorem IsBridge.adj_not_image {S B : G.Subgraph} (hB : IsBridge S B)
    {x y : V} (hxy : B.Adj x y) : ¬ S.Adj x y := by
  rcases hB with ⟨u,_,v,_,_,hn,_,he⟩ | ⟨C,_,he⟩
  · rcases (he x y).mp hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hn
    · exact fun h => hn h.symm
  · intro h
    rcases ((he x y).mp hxy).2 with h' | h'
    · obtain ⟨z,_,rfl⟩ := h'.1
      exact z.property h.fst_mem
    · obtain ⟨z,_,rfl⟩ := h'.1
      exact z.property h.snd_mem

namespace Subdivision

/-- A proper rerouting preserves every rigid bridge in a new rigid
bridge. If it removes an attachment of the old bridge, the entire
removed path also belongs to the new bridge. -/
theorem ProperRerouting.preserves_rigid {M N : Subdivision F G} {a b : U} {e : F.Adj a b}
    {J : G.Subgraph} {x y : V} {p : G.Walk x y} (h : M.ProperRerouting N a b e J p)
    {B : G.Subgraph} (hB : M.RigidBridge B) :
    ∃ B', N.RigidBridge B' ∧ B ≤ B' ∧
      (((B.verts ∩ (M.image ⊤).verts) \ (N.image ⊤).verts).Nonempty → p.toSubgraph ≤ B') := by
  have hne : B ≠ J := by
    intro he
    obtain ⟨z,hz,hn⟩ := hB.2 e
    exact hn (h.confined (show z ∈ J.verts ∩ (M.image ⊤).verts from he ▸ hz))
  have hAvoid : Disjoint (B.verts \ (M.image ⊤).verts) (N.image ⊤).verts := by
    rw [Set.disjoint_left]
    intro z hz hzN
    obtain ⟨C,_,hC⟩ := existsUnique_bridge_of_off_vertex (M.image ⊤) hz.2
    have he := (hC ⟨B,hB.1⟩ hz.1).trans (hC ⟨J,h.bridge⟩ (h.fresh_verts ⟨hzN,hz.2⟩)).symm
    exact hne (congrArg Subtype.val he)
  have hEdge {s t : V} (he : B.Adj s t) : ¬ (N.image ⊤).Adj s t := fun hn =>
    hne (hB.1.eq_of_common_edge h.bridge he (h.fresh_edges hn (hB.1.adj_not_image he)))
  obtain ⟨B',hBB'⟩ := hB.1.exists_superbridge_of_avoid hAvoid (fun {_ _} => hEdge)
  have anchors : x ∈ (N.image ⊤).verts ∧ y ∈ (N.image ⊤).verts :=
    ⟨Or.inr ⟨a,b,e,h.anchors.1⟩,Or.inr ⟨a,b,e,h.anchors.2⟩⟩
  have hP (hn : ((B.verts ∩ (M.image ⊤).verts) \ (N.image ⊤).verts).Nonempty) :
      p.toSubgraph ≤ B'.val := by
    obtain ⟨z,hz⟩ := hn
    exact B'.property.path_subset_of_internal p (h.lost_verts ⟨hz.1.2,hz.2⟩)
      (hBB'.1 hz.1.1) hz.2 h.clean h.path anchors.1 anchors.2
  refine ⟨B'.val,⟨B'.property,?_⟩,hBB',hP⟩
  intro s t f
  by_cases hn : ((B.verts ∩ (M.image ⊤).verts) \ (N.image ⊤).verts).Nonempty
  · have hx := (hP hn).1 p.start_mem_verts_toSubgraph
    have hy := (hP hn).1 p.end_mem_verts_toSubgraph
    by_cases hxf : x ∈ (N.path f).support
    · by_cases hyf : y ∈ (N.path f).support
      · have hef := segment_eq_of_two_common e f h.ends_ne ⟨h.anchors.1,hxf⟩ ⟨h.anchors.2,hyf⟩
        obtain ⟨z,hz,hzout⟩ := hB.2 e
        have hzN : z ∈ (N.image ⊤).verts := by
          by_contra hno
          exact hzout (h.removed_segment z (h.lost_verts ⟨hz.2,hno⟩))
        refine ⟨z,⟨hBB'.1 hz.1,hzN⟩,?_⟩
        intro hz'
        have hz'' : z ∈ {x | x ∈ (M.path f).support} := h.retained_segment f hz.2 hz'
        exact hzout ((segment_support_eq (M := M) e f hef).symm ▸ hz'' :
          z ∈ {x | x ∈ (M.path e).support})
      · exact ⟨y,⟨hy,anchors.2⟩,hyf⟩
    · exact ⟨x,⟨hx,anchors.1⟩,hxf⟩
  · obtain ⟨z,hz,hout⟩ := hB.2 f
    have hzN : z ∈ (N.image ⊤).verts := by
      by_contra hno
      exact hn ⟨z,⟨hz,hno⟩⟩
    exact ⟨z,⟨hBB'.1 hz.1,hzN⟩,fun hz' => hout (h.retained_segment f hz.2 hz')⟩

/-- The edges in at least one rigid bridge of a subdivision. -/
def rigidEdges (M : Subdivision F G) : Set (Sym2 V) :=
  {e | ∃ B, M.RigidBridge B ∧ e ∈ B.edgeSet}

/-- Removing an attachment in a rigid bridge strictly increases the
number of edges in rigid bridges. -/
theorem ProperRerouting.rigidEdges_ssubset {M N : Subdivision F G} {a b : U} {e : F.Adj a b}
    {J : G.Subgraph} {x y : V} {p : G.Walk x y} (h : M.ProperRerouting N a b e J p)
    {B : G.Subgraph} (hB : M.RigidBridge B)
    (hn : ((B.verts ∩ (M.image ⊤).verts) \ (N.image ⊤).verts).Nonempty) :
    M.rigidEdges ⊂ N.rigidEdges := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · rintro f ⟨C,hC,hf⟩
    obtain ⟨C',hC',hsub,_⟩ := h.preserves_rigid hC
    exact ⟨C',hC',Subgraph.edgeSet_mono hsub hf⟩
  · obtain ⟨B',hB',_,hRemoved⟩ := h.preserves_rigid hB
    let f := s(x,p.snd)
    have hp : p.toSubgraph.Adj x p.snd := p.toSubgraph_adj_snd (Walk.not_nil_of_ne h.ends_ne)
    have hfN : f ∈ N.rigidEdges := ⟨B',hB',(hRemoved hn).2 hp⟩
    have hfM : f ∉ M.rigidEdges := by
      rintro ⟨C,hC,hf⟩
      exact hC.1.adj_not_image (show C.Adj x p.snd from hf) (h.removed_edges.2 hp)
    exact fun he => hfM (he.symm ▸ hfN)

private theorem path_replacement_in_segment {A x y B : V} {l : G.Walk A x} {r : G.Walk y B}
    {p q : G.Walk x y} (hne : x ≠ y) (hp : ((l.append p).append r).IsPath) (hq : q.IsPath)
    (hClean : ∀ z ∈ q.support, z ∈ ((l.append p).append r).support → z = x ∨ z = y) :
    ((l.append q).append r).IsPath := by
  have supp (s : G.Walk x y) : ((l.append s).append r).support =
      (l.support.dropLast ++ s.support.dropLast) ++ r.support := by
    rw [← Walk.append_assoc,Walk.support_append_eq_support_dropLast_append,
      Walk.support_append_eq_support_dropLast_append,List.append_assoc]
  have hpN := hp.support_nodup
  rw [supp,List.nodup_append',List.nodup_append'] at hpN
  have hqN : q.support.dropLast.Nodup := hq.support_nodup.sublist (List.dropLast_sublist _)
  have sh {x y : V} (s : G.Walk x y) : s.support.dropLast ++ [y] = s.support :=
    s.dropLast_support_concat
  have hxP : x ∈ p.support.dropLast := by
    rw [← Walk.support_dropLast (Walk.not_nil_of_ne hne)]
    exact p.dropLast.start_mem_support
  have hLx : x ∉ l.support.dropLast := fun h => hpN.1.2.2 h hxP
  have hLy : y ∉ l.support.dropLast := fun h => hpN.2.2 (List.mem_append_left _ h) r.start_mem_support
  have hRx : x ∉ r.support := fun h => hpN.2.2 (List.mem_append_right _ hxP) h
  have hyQ : y ∉ q.support.dropLast := by
    have h := hq.support_nodup
    rw [← sh q,List.nodup_append'] at h
    exact fun hy => h.2.2 hy (List.mem_singleton_self y)
  have hlq : l.support.dropLast.Disjoint q.support.dropLast := by
    intro z hz hqz
    have hqz' : z ∈ q.support := by rw [← sh q]; exact List.mem_append_left _ hqz
    have hpz : z ∈ ((l.append p).append r).support := by
      rw [supp]
      exact List.mem_append_left _ (List.mem_append_left _ hz)
    exact (hClean z hqz' hpz).elim (fun h => hLx (h ▸ hz)) (fun h => hLy (h ▸ hz))
  have hqr : q.support.dropLast.Disjoint r.support := by
    intro z hqz hz
    have hqz' : z ∈ q.support := by rw [← sh q]; exact List.mem_append_left _ hqz
    have hpz : z ∈ ((l.append p).append r).support := by
      rw [supp]
      exact List.mem_append_right _ hz
    exact (hClean z hqz' hpz).elim (fun h => hRx (h ▸ hz)) (fun h => hyQ (h ▸ hqz))
  rw [Walk.isPath_def,supp,List.nodup_append',List.nodup_append']
  exact ⟨⟨hpN.1.1,hqN,hlq⟩,hpN.2.1,fun z hz hz' =>
    (List.mem_append.mp hz).elim (fun h => hpN.2.2 (List.mem_append_left _ h) hz')
      (fun h => hqr h hz')⟩

/-- A clean route in a bridge confined to one segment replaces the
interval between its ends. -/
theorem exists_properRerouting (M : Subdivision F G) {a b : U} (e : F.Adj a b)
    {J : G.Subgraph} (hJ : IsBridge (M.image ⊤) J)
    (hConfined : J.verts ∩ (M.image ⊤).verts ⊆ {z | z ∈ (M.path e).support})
    {x y : V} (l : G.Walk (M.branch a) x) (r : G.Walk y (M.branch b)) (p q : G.Walk x y)
    (h : (l.append p).append r = M.path e) (hne : x ≠ y) (hq : q.IsPath) (hqJ : q.toSubgraph ≤ J)
    (hClean : ∀ z ∈ q.support, z ∈ (M.image ⊤).verts → z = x ∨ z = y) :
    ∃ N : Subdivision F G, M.ProperRerouting N a b e J p := by
  classical
  let old := (l.append p).append r
  let new := (l.append q).append r
  have old_eq : old = M.path e := h
  have hp : old.IsPath := old_eq.symm ▸ M.isPath e
  have hOld (z : V) (hz : z ∈ old.support) : z ∈ (M.image ⊤).verts := Or.inr ⟨a,b,e,h ▸ hz⟩
  have hNew : new.IsPath := path_replacement_in_segment hne hp hq (fun z hz h' => hClean z hz (hOld z h'))
  have supp {s : G.Walk x y} (z : V) : z ∈ ((l.append s).append r).support ↔
      z ∈ l.support ∨ z ∈ s.support ∨ z ∈ r.support := by
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,or_assoc]
  have xs : x ∈ old.support := (supp x).mpr (Or.inl l.end_mem_support)
  have ys : y ∈ old.support := (supp y).mpr (Or.inr (Or.inr r.start_mem_support))
  have old_part {z : V} (hOldV : z ∈ (M.image ⊤).verts) (hz : z ∈ new.support) : z ∈ old.support := by
    rcases (supp z).mp hz with h | h | h
    · exact (supp z).mpr (Or.inl h)
    · exact (hClean z h hOldV).elim (fun he => he.symm ▸ xs) (fun he => he.symm ▸ ys)
    · exact (supp z).mpr (Or.inr (Or.inr h))
  obtain ⟨N,hBranch,hChanged,hOther⟩ := M.exists_replaceSegment_preserving_others new e hNew (by
    intro z hz h'
    rcases h' with ⟨u,rfl⟩ | ⟨u,v,f,hf,hs⟩
    · exact (M.no_inner_branch e u (h ▸ old_part (Or.inl ⟨u,trivial,rfl⟩) hz)).imp
        (congrArg M.branch) (congrArg M.branch)
    · have hOldV : z ∈ (M.image ⊤).verts := Or.inr ⟨u,v,f,hs⟩
      obtain ⟨t,he,ht,_⟩ := M.disjoint_paths e f hf.symm z (h ▸ old_part hOldV hz) hs
      exact ht.imp (fun h => he.trans (congrArg M.branch h)) (fun h => he.trans (congrArg M.branch h)))
  have keep {z : V} {u v : U} (f : F.Adj u v) (hf : s(u,v) ≠ s(a,b))
      (hz : z ∈ (M.path f).support) : z ∈ (N.image ⊤).verts := by
    refine Or.inr ⟨u,v,f,(Walk.mem_verts_toSubgraph _).mp ?_⟩
    rw [hOther f hf]
    exact (Walk.mem_verts_toSubgraph _).mpr hz
  have in_new {z : V} (hz : z ∈ new.support) : z ∈ (N.image ⊤).verts := by
    refine Or.inr ⟨a,b,e,(Walk.mem_verts_toSubgraph _).mp ?_⟩
    rw [hChanged e rfl]
    exact (Walk.mem_verts_toSubgraph _).mpr hz
  have old_clean {z : V} (hz : z ∈ p.support) (hxy : z ≠ x ∧ z ≠ y) : z ∉ (N.image ⊤).verts := by
    have hzOld : z ∈ (M.path e).support := h ▸ (supp z).mpr (Or.inr (Or.inl hz))
    have hOldV := hOld z (old_eq.symm ▸ hzOld)
    have heA : z ≠ M.branch a := by
      intro he
      have hp' := hp.of_append_left
      have hzL : z ∈ l.support := he.symm ▸ l.start_mem_support
      exact (hp'.ne_of_mem_support_of_append hxy.1 hzL hz) rfl
    have heB : z ≠ M.branch b := by
      intro he
      have hzLP : z ∈ (l.append p).support := (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
      have hzR : z ∈ r.support := he.symm ▸ r.end_mem_support
      exact (hp.ne_of_mem_support_of_append hxy.2 hzLP hzR) rfl
    rintro (⟨u,_,rfl⟩ | ⟨u,v,f,hzN⟩)
    · rw [hBranch] at hzOld
      rcases M.no_inner_branch e u hzOld with he | he
      · exact heA ((congrArg (fun f : U ↪ V => f u) hBranch).trans (congrArg M.branch he))
      · exact heB ((congrArg (fun f : U ↪ V => f u) hBranch).trans (congrArg M.branch he))
    · have hzN' := (Walk.mem_verts_toSubgraph _).mpr hzN
      by_cases hf : s(u,v) = s(a,b)
      · rw [hChanged f hf] at hzN'
        rcases (supp z).mp ((Walk.mem_verts_toSubgraph _).mp hzN') with h | h | h
        · exact (hp.of_append_left.ne_of_mem_support_of_append hxy.1 h hz) rfl
        · exact (hClean z h hOldV).elim hxy.1 hxy.2
        · exact (hp.ne_of_mem_support_of_append hxy.2
            ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz)) h) rfl
      · rw [hOther f hf] at hzN'
        obtain ⟨t,he,ht,_⟩ := M.disjoint_paths e f (Ne.symm hf) z hzOld ((Walk.mem_verts_toSubgraph _).mp hzN')
        exact ht.elim (fun h => heA (he.trans (congrArg M.branch h)))
          (fun h => heB (he.trans (congrArg M.branch h)))
  refine ⟨N,⟨hJ,hConfined,?_,?_,?_,?_,?_,?_,?_,?_,hp.of_append_left.of_append_right,hne⟩⟩
  · rintro z ⟨hz,hzOld⟩
    rcases hz with ⟨u,_,rfl⟩ | ⟨u,v,f,hz⟩
    · exact (hzOld (Or.inl ⟨u,trivial,congrArg (fun b : U ↪ V => b u) hBranch.symm⟩)).elim
    have hmem := (Walk.mem_verts_toSubgraph _).mpr hz
    by_cases hf : s(u,v) = s(a,b)
    · rw [hChanged f hf] at hmem
      rcases (supp z).mp ((Walk.mem_verts_toSubgraph _).mp hmem) with h' | h' | h'
      · exact (hzOld (hOld z ((supp z).mpr (Or.inl h')))).elim
      · exact hqJ.1 ((Walk.mem_verts_toSubgraph _).mpr h')
      · exact (hzOld (hOld z ((supp z).mpr (Or.inr (Or.inr h'))))).elim
    · rw [hOther f hf] at hmem
      exact (hzOld (Or.inr ⟨u,v,f,(Walk.mem_verts_toSubgraph _).mp hmem⟩)).elim
  · rintro s t ⟨u,v,f,hf⟩ hOld'
    by_cases he : s(u,v) = s(a,b)
    · rw [hChanged f he,Walk.toSubgraph_append,Walk.toSubgraph_append,Subgraph.sup_adj,Subgraph.sup_adj] at hf
      have hAdj : old.toSubgraph ≤ M.image ⊤ := by
        rw [old_eq]
        exact ⟨fun z hz => hOld z (old_eq.symm ▸ (Walk.mem_verts_toSubgraph _).mp hz),
          fun _ _ hz => ⟨a,b,e,hz⟩⟩
      have hl : l.toSubgraph ≤ old.toSubgraph := by
        dsimp [old]
        rw [Walk.toSubgraph_append,Walk.toSubgraph_append]
        exact le_sup_left.trans le_sup_left
      have hr : r.toSubgraph ≤ old.toSubgraph := by
        dsimp [old]
        rw [Walk.toSubgraph_append]
        exact le_sup_right
      rcases hf with (hf | hf) | hf
      · exact (hOld' ((hl.trans hAdj).2 hf)).elim
      · exact hqJ.2 hf
      · exact (hOld' ((hr.trans hAdj).2 hf)).elim
    · rw [hOther f he] at hf
      exact (hOld' ⟨u,v,f,hf⟩).elim
  · rintro z ⟨hz,hzN⟩
    rcases hz with ⟨u,_,rfl⟩ | ⟨u,v,f,hz⟩
    · exact (hzN (Or.inl ⟨u,trivial,congrArg (fun b : U ↪ V => b u) hBranch⟩)).elim
    by_cases hf : s(u,v) = s(a,b)
    · have hzM : z ∈ {t | t ∈ (M.path e).support} :=
        segment_support_eq (M := M) f e hf ▸ (show z ∈ {t | t ∈ (M.path f).support} from hz)
      have hz' : z ∈ old.support := old_eq.symm ▸ hzM
      rcases (supp z).mp hz' with hl | hp | hr
      · exact (hzN (in_new ((supp z).mpr (Or.inl hl)))).elim
      · exact hp
      · exact (hzN (in_new ((supp z).mpr (Or.inr (Or.inr hr))))).elim
    · exact (hzN (keep f hf hz)).elim
  · exact fun z hz => h ▸ (supp z).mpr (Or.inr (Or.inl hz))
  · exact ⟨fun z hz => hOld z ((supp z).mpr (Or.inr (Or.inl ((Walk.mem_verts_toSubgraph _).mp hz)))),
      fun s t he => ⟨a,b,e,h ▸ (show old.toSubgraph.Adj s t from by
        dsimp [old]
        rw [Walk.toSubgraph_append,Walk.toSubgraph_append,Subgraph.sup_adj,Subgraph.sup_adj]
        exact Or.inl (Or.inr he))⟩⟩
  · intro u v f z hz hzN
    have hm := (Walk.mem_verts_toSubgraph _).mpr hzN
    by_cases he : s(u,v) = s(a,b)
    · rw [hChanged f he] at hm
      have h' : z ∈ (M.path e).support := h ▸ old_part hz ((Walk.mem_verts_toSubgraph _).mp hm)
      change z ∈ {t | t ∈ (M.path f).support}
      exact segment_support_eq (M := M) e f he.symm ▸ (show z ∈ {t | t ∈ (M.path e).support} from h')
    · rw [hOther f he] at hm
      exact (Walk.mem_verts_toSubgraph _).mp hm
  · have hX : x ∈ new.support := (supp x).mpr (Or.inl l.end_mem_support)
    have hY : y ∈ new.support := (supp y).mpr (Or.inr (Or.inr r.start_mem_support))
    refine ⟨(Walk.mem_verts_toSubgraph _).mp ?_,(Walk.mem_verts_toSubgraph _).mp ?_⟩
    · rw [hChanged e rfl]; exact (Walk.mem_verts_toSubgraph _).mpr hX
    · rw [hChanged e rfl]; exact (Walk.mem_verts_toSubgraph _).mpr hY
  · intro z hz hzN
    by_contra! hno
    exact old_clean hz hno hzN

/-- Maximise the edges in rigid bridges. In the resulting subdivision,
no confined bridge bypasses a rigid attachment along its segment. -/
theorem exists_subdivision_without_rigid_bypass [Finite V] (M₀ : Subdivision F G) :
    ∃ M : Subdivision F G, ∀ {a b} (e : F.Adj a b) {J : G.Subgraph},
      IsBridge (M.image ⊤) J →
      J.verts ∩ (M.image ⊤).verts ⊆ {z | z ∈ (M.path e).support} →
      ∀ {x y} (l : G.Walk (M.branch a) x) (p : G.Walk x y) (r : G.Walk y (M.branch b)),
      (l.append p).append r = M.path e →
      x ∈ J.verts → y ∈ J.verts → x ≠ y →
      ∀ {B}, M.RigidBridge B → ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ B.verts := by
  classical
  let k := Nat.card (Sym2 V)
  let feasible (n : ℕ) := ∃ M : Subdivision F G, k - M.rigidEdges.ncard = n
  have hex : ∃ n, feasible n := ⟨_,M₀,rfl⟩
  obtain ⟨M,hM⟩ := Nat.find_spec hex
  refine ⟨M,?_⟩
  intro a b e J hJ hConfined x y l p r hOld hx hy hne B hB z hz hzx hzy hzB
  have supp (s : V) (hs : s ∈ p.support) : s ∈ (M.image ⊤).verts := by
    refine Or.inr ⟨a,b,e,?_⟩
    rw [← hOld,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact Or.inl (Or.inr hs)
  obtain ⟨q,hq,hqJ,hqClean⟩ := hJ.exists_clean_path_in_bridge ⟨hx,supp x p.start_mem_support⟩
    ⟨hy,supp y p.end_mem_support⟩ hne
  obtain ⟨N,hN⟩ := M.exists_properRerouting e hJ hConfined l r p q hOld hne hq hqJ hqClean
  have hzN : z ∉ (N.image ⊤).verts := fun h => (hN.clean z hz h).elim hzx hzy
  have hlt := Set.ncard_lt_ncard (hN.rigidEdges_ssubset hB ⟨z,⟨hzB,supp z hz⟩,hzN⟩)
  have hcard : N.rigidEdges.ncard ≤ k := Set.ncard_le_card _
  have hmin := Nat.find_min' hex (show feasible (k - N.rigidEdges.ncard) from ⟨N,rfl⟩)
  omega

/-- Between two attachments of a confined bridge, the extremal
subdivision has no rigid attachment in the open interval. -/
theorem exists_subdivision_no_straddling [Finite V] (M₀ : Subdivision F G) :
    ∃ M : Subdivision F G, ∀ {a b} (e : F.Adj a b) {J : G.Subgraph},
      IsBridge (M.image ⊤) J →
      J.verts ∩ (M.image ⊤).verts ⊆ {z | z ∈ (M.path e).support} →
      ∀ {i j k : ℕ}, i < k → k < j → j ≤ (M.path e).length →
      (M.path e).getVert i ∈ J.verts → (M.path e).getVert j ∈ J.verts →
      ∀ {B}, M.RigidBridge B → (M.path e).getVert k ∉ B.verts := by
  obtain ⟨M,hM⟩ := exists_subdivision_without_rigid_bypass M₀
  refine ⟨M,?_⟩
  intro a b e J hJ hC i j k hik hkj hj hi hjJ B hB
  let P := M.path e
  change j ≤ P.length at hj
  have hij : i + (j - i) = j := by omega
  have ht : ((P.drop i).getVert (j - i)) = P.getVert j := by rw [Walk.drop_getVert,hij]
  let Q : G.Walk (P.getVert i) (P.getVert j) := ((P.drop i).take (j-i)).copy rfl ht
  have hQ : ((P.take i).append Q).append (P.drop j) = P := by
    have he : (P.take i).append Q = P.take j := by
      apply Walk.ext_support
      have h' := congrArg Walk.support (Walk.take_add_eq P i (j-i))
      rw [show (P.take j).support = (P.take (i+(j-i))).support by rw [hij]]
      simpa only [Q,Walk.support_copy,Walk.support_append] using h'.symm
    rw [he,Walk.append_take_drop_eq]
  have hSupp : P.getVert k ∈ Q.support := by
    have hm := Q.getVert_mem_support (k - i)
    have hkj' : min (j - i) (k - i) = k - i := min_eq_right (by omega)
    simpa [Q,Walk.drop_getVert,hkj',show i + (k-i) = k by omega] using hm
  have hn : Set.InjOn P.getVert {i | i ≤ P.length} := (M.isPath e).getVert_injOn
  have hne₁ : P.getVert i ≠ P.getVert j := fun h => by
    have eq := hn (show i ≤ P.length by omega) hj h
    omega
  have hne₂ : P.getVert k ≠ P.getVert i := fun h => by
    have eq := hn (show k ≤ P.length by omega) (show i ≤ P.length by omega) h
    omega
  have hne₃ : P.getVert k ≠ P.getVert j := fun h => by
    have eq := hn (show k ≤ P.length by omega) hj h
    omega
  exact hM e hJ hC (P.take i) Q (P.drop j) hQ hi hjJ hne₁ hB _ hSupp hne₂ hne₃

private theorem cannot_cut_off_at_most_two [Finite V] (hG : IsKConnected 3 G)
    {X C : Set V} (hX : X.Nonempty) (hY : (X ∪ C)ᶜ.Nonempty) (hC : C.ncard ≤ 2)
    (hAdj : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∪ C) : False := by
  let Y := (X ∪ C)ᶜ
  have hdis : Disjoint X Y := Set.disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx))
  have hsep := hG.2 X Y hX hY hdis (fun x hx y hy he => hy (hAdj x hx y he))
  have hl : (X ∪ Y)ᶜ ⊆ C := by
    intro z hz
    by_contra h
    exact hz (Or.inr (fun he => he.elim (fun hx => hz (Or.inl hx)) h))
  have hle := Set.ncard_le_ncard hl
  omega

/-- In a three-connected host, a subdivision with at least three
branch vertices can be chosen so every bridge is rigid. -/
theorem exists_rigid_subdivision [Finite V] (hG : IsKConnected 3 G) (M₀ : Subdivision F G)
    (hThird : ∀ a b : U, ∃ w : U, w ≠ a ∧ w ≠ b) :
    ∃ M : Subdivision F G, ∀ B : G.Subgraph, IsBridge (M.image ⊤) B → M.RigidBridge B := by
  classical
  obtain ⟨M,hM⟩ := exists_subdivision_no_straddling M₀
  refine ⟨M,?_⟩
  intro J hJ
  refine ⟨hJ,?_⟩
  intro a b e
  by_contra! hConfined
  let S := M.image ⊤
  let P := M.path e
  let Att (B : G.Subgraph) := B.verts ∩ S.verts
  have hIn (i : ℕ) : P.getVert i ∈ S.verts := Or.inr ⟨a,b,e,P.getVert_mem_support i⟩
  have hPos {z : V} (h : z ∈ P.support) : ∃ i ≤ P.length, P.getVert i = z := by
    obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp h
    exact ⟨i,hi,he⟩
  have hIndex : Set.InjOn P.getVert {i | i ≤ P.length} := (M.isPath e).getVert_injOn
  obtain ⟨w,hwa,hwb⟩ := hThird a b
  have hwPath : M.branch w ∉ P.support := fun h => (M.no_inner_branch e w h).elim hwa hwb
  have hwS : M.branch w ∈ S.verts := Or.inl ⟨w,trivial,rfl⟩
  have hwJ : M.branch w ∉ J.verts := fun h => hwPath (hConfined _ ⟨h,hwS⟩)
  let AJ := {i : ℕ | i ≤ P.length ∧ P.getVert i ∈ J.verts}
  have hMany : ∃ i j : ℕ, i ∈ AJ ∧ j ∈ AJ ∧ i < j := by
    by_contra! hn
    have hSub : (Att J).Subsingleton := by
      intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := hPos (hConfined x hx)
      obtain ⟨j,hj,rfl⟩ := hPos (hConfined y hy)
      have h₁ := hn i j ⟨hi,hx.1⟩ ⟨hj,hy.1⟩
      have h₂ := hn j i ⟨hj,hy.1⟩ ⟨hi,hx.1⟩
      exact congrArg P.getVert (by omega : i = j)
    have hInterior : (J.verts \ S.verts).Nonempty := by
      rcases hJ with ⟨u,hu,v,hv,he,_,hV,_⟩ | ⟨C,hV,_⟩
      · exact (he.ne (hSub ⟨hV.symm ▸ Or.inl rfl,hu⟩ ⟨hV.symm ▸ Or.inr rfl,hv⟩)).elim
      · obtain ⟨u,hu⟩ := C.nonempty_supp
        exact ⟨u.val,hV.symm ▸ Or.inl ⟨u,hu,rfl⟩,u.property⟩
    apply cannot_cut_off_at_most_two hG hInterior
      (show ((J.verts \ S.verts) ∪ Att J)ᶜ.Nonempty from ⟨M.branch w,fun h => hwJ (h.elim And.left And.left)⟩)
      (Nat.le_trans (Set.ncard_le_one_iff_subsingleton.mpr hSub) (by decide))
    rintro x ⟨hx,hxS⟩ y h
    have hy := (hJ.adj_of_off_vertex hx hxS h).snd_mem
    by_cases hyS : y ∈ S.verts
    · exact Or.inr ⟨hy,hyS⟩
    · exact Or.inl ⟨hy,hyS⟩
  obtain ⟨i₀,j₀,hi₀,hj₀,hij₀⟩ := hMany
  have hne : ∃ i, i ∈ AJ := ⟨i₀,hi₀⟩
  let i := Nat.find hne
  let j := Nat.findGreatest (fun k => k ∈ AJ) P.length
  have hi : i ∈ AJ := Nat.find_spec hne
  have hj : j ∈ AJ := Nat.findGreatest_spec hi₀.1 hi₀
  have hleI (k : ℕ) (hk : k ∈ AJ) : i ≤ k := Nat.find_min' hne hk
  have hleJ (k : ℕ) (hk : k ∈ AJ) : k ≤ j := Nat.le_findGreatest hk.1 hk
  have hij : i < j := (hleI _ hi₀).trans_lt (hij₀.trans_le (hleJ _ hj₀))
  let Landmark (k : ℕ) := k = 0 ∨ k = P.length ∨ ∃ B, M.RigidBridge B ∧ P.getVert k ∈ B.verts
  let l := Nat.findGreatest Landmark i
  have hl : Landmark l := Nat.findGreatest_spec (Nat.zero_le i) (Or.inl rfl)
  have hli : l ≤ i := Nat.findGreatest_le i
  have hrExists : ∃ k, j ≤ k ∧ Landmark k := ⟨P.length,hj.1,Or.inr (Or.inl rfl)⟩
  let r := Nat.find hrExists
  have hr : j ≤ r ∧ Landmark r := Nat.find_spec hrExists
  have hrn : r ≤ P.length := Nat.find_min' hrExists ⟨hj.1,Or.inr (Or.inl rfl)⟩
  have hlr : l < r := hli.trans_lt (hij.trans_le hr.1)
  have hOpen (k : ℕ) (hk₁ : l < k) (hk₂ : k < r) : ¬ Landmark k := by
    intro h
    by_cases hki : k ≤ i
    · exact (not_lt_of_ge (Nat.le_findGreatest hki h)) hk₁
    by_cases hkj : j ≤ k
    · exact (not_lt_of_ge (Nat.find_min' hrExists ⟨hkj,h⟩)) hk₂
    rcases h with h | h | ⟨B,hB,hBk⟩
    · omega
    · omega
    · exact hM e hJ hConfined (by omega) (by omega) hj.1 hi.2 hj.2 hB hBk
  let Closed := {z | ∃ k : ℕ, l ≤ k ∧ k ≤ r ∧ P.getVert k = z}
  let Open := {z | ∃ k : ℕ, l < k ∧ k < r ∧ P.getVert k = z}
  let Cut : Set V := {P.getVert l,P.getVert r}
  let Side : Set V := Open ∪ {z | ∃ B : G.Subgraph, IsBridge S B ∧ z ∈ B.verts \ S.verts ∧ Att B ⊆ Closed}
  have hClosedCut : Closed ⊆ Side ∪ Cut := by
    rintro z ⟨k,hk₁,hk₂,rfl⟩
    by_cases hl : k = l
    · exact Or.inr (Or.inl (congrArg P.getVert hl))
    by_cases hr : k = r
    · exact Or.inr (Or.inr (congrArg P.getVert hr))
    exact Or.inl (Or.inl ⟨k,by omega,by omega,rfl⟩)
  have hJClosed : Att J ⊆ Closed := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := hPos (hConfined z hz)
    exact ⟨k,hli.trans (hleI k ⟨hk,hz.1⟩),(hleJ k ⟨hk,hz.1⟩).trans hr.1,rfl⟩
  have hSide : Side.Nonempty := by
    rcases hJ with ⟨u,hu,v,hv,huv,hn,hV,_⟩ | ⟨C,hV,_⟩
    · by_cases he : i + 1 = j
      · have hUV : P.getVert i ≠ P.getVert j := fun h => hij.ne (hIndex hi.1 hj.1 h)
        have h' (k : ℕ) (hk : P.getVert k ∈ J.verts) : P.getVert k = u ∨ P.getVert k = v :=
          (show P.getVert k ∈ ({u,v} : Set V) from hV ▸ hk)
        have hAdj : S.Adj (P.getVert i) (P.getVert j) := by
          refine ⟨a,b,e,(P.toSubgraph_adj_iff).mpr ⟨i,?_,by omega⟩⟩
          rw [he]
        rcases h' i hi.2 with hi | hi <;> rcases h' j hj.2 with hj | hj
        · exact (hUV (hi.trans hj.symm)).elim
        · exact (hn (hi ▸ hj ▸ hAdj)).elim
        · exact (hn (hi ▸ hj ▸ hAdj.symm)).elim
        · exact (hUV (hi.trans hj.symm)).elim
      · exact ⟨P.getVert (i+1),Or.inl ⟨i+1,by omega,by omega,rfl⟩⟩
    · obtain ⟨t,ht⟩ := C.nonempty_supp
      exact ⟨t.val,Or.inr ⟨J,Or.inr ⟨C,hV,by assumption⟩,
        ⟨hV.symm ▸ Or.inl ⟨t,ht,rfl⟩,t.property⟩,hJClosed⟩⟩
  have hOutside : (Side ∪ Cut)ᶜ.Nonempty := by
    refine ⟨M.branch w,?_⟩
    rintro ((⟨k,_,_,he⟩ | ⟨B,_,hw,_⟩) | h | h)
    · exact hwPath (he ▸ P.getVert_mem_support k)
    · exact hw.2 hwS
    · exact hwPath (h.symm ▸ P.getVert_mem_support l)
    · exact hwPath (h.symm ▸ P.getVert_mem_support r)
  have hCut : Cut.ncard ≤ 2 := by
    simpa only [Set.ncard_singleton] using Set.ncard_insert_le (P.getVert l) {P.getVert r}
  apply cannot_cut_off_at_most_two hG hSide hOutside hCut
  intro x hx y he
  rcases hx with ⟨k,hkl,hkr,rfl⟩ | ⟨B,hB,hxB,hBC⟩
  · have hxP := P.getVert_mem_support k
    have hInternal : P.getVert k ≠ M.branch a ∧ P.getVert k ≠ M.branch b := by
      constructor
      · intro h
        have h' : k = 0 := hIndex (by omega : k ≤ P.length) (Nat.zero_le _) (h.trans P.getVert_zero.symm)
        omega
      · intro h
        have h' : k = P.length := hIndex (by omega : k ≤ P.length) (show P.length ≤ P.length by rfl)
          (h.trans P.getVert_length.symm)
        omega
    have onlySegment {u v : U} (f : F.Adj u v) (hf : P.getVert k ∈ (M.path f).support) : s(u,v) = s(a,b) := by
      by_contra hn
      obtain ⟨t,ht,ht',_⟩ := M.disjoint_paths e f (Ne.symm hn) _ hxP hf
      exact ht'.elim (fun h => hInternal.1 (ht.trans (congrArg M.branch h)))
        (fun h => hInternal.2 (ht.trans (congrArg M.branch h)))
    by_cases hEdge : S.Adj (P.getVert k) y
    · obtain ⟨u,v,f,hf⟩ := hEdge
      have hf' := onlySegment f ((Walk.mem_verts_toSubgraph _).mp hf.fst_mem)
      have hEq : (M.path f).toSubgraph = P.toSubgraph := by
        rcases Sym2.eq_iff.mp hf' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rfl
        · exact M.reverse e ▸ Walk.toSubgraph_reverse _
      obtain ⟨n,hn,hn'⟩ := (P.toSubgraph_adj_iff).mp (hEq ▸ hf)
      apply hClosedCut
      rcases Sym2.eq_iff.mp hn with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · have hnk := hIndex hn'.le (by omega : k ≤ P.length) h₁
        exact ⟨n+1,by omega,by omega,h₂⟩
      · have hnk := hIndex (by omega : n+1 ≤ P.length) (by omega : k ≤ P.length) h₂
        exact ⟨n,by omega,by omega,h₁⟩
    · obtain ⟨B,hB⟩ := exists_bridge_of_edge S he hEdge
      have hBR : ¬ M.RigidBridge B.val := fun h => hOpen k hkl hkr (Or.inr (Or.inr ⟨B.val,h,hB.fst_mem⟩))
      have conf : ∃ (u v : U) (f : F.Adj u v), Att B.val ⊆ {z | z ∈ (M.path f).support} := by
        by_contra! hn
        exact hBR ⟨B.property,fun {_ _} f => Set.not_subset.mp (hn _ _ f)⟩
      obtain ⟨u,v,f,hf⟩ := conf
      have hf' := onlySegment f (hf ⟨hB.fst_mem,hIn k⟩)
      have hBP : Att B.val ⊆ {z | z ∈ P.support} := segment_support_eq f e hf' ▸ hf
      have hBC : Att B.val ⊆ Closed := by
        intro z hz
        obtain ⟨m,hm,rfl⟩ := hPos (hBP hz)
        have hBounds : l ≤ m ∧ m ≤ r := by
          constructor
          · by_contra! hn
            rcases hl with he | he | ⟨R,hR,hRh⟩
            · omega
            · omega
            · exact hM e B.property hBP hn hkl (hkr.le.trans hrn) hz.1 hB.fst_mem hR hRh
          · by_contra! hn
            rcases hr.2 with he | he | ⟨R,hR,hRh⟩
            · omega
            · omega
            · exact hM e B.property hBP hkr hn hm hB.fst_mem hz.1 hR hRh
        exact ⟨m,hBounds.1,hBounds.2,rfl⟩
      by_cases hy : y ∈ S.verts
      · exact hClosedCut (hBC ⟨hB.snd_mem,hy⟩)
      · exact Or.inl (Or.inr ⟨B.val,B.property,⟨hB.snd_mem,hy⟩,hBC⟩)
  · have hyB := (hB.adj_of_off_vertex hxB.1 hxB.2 he).snd_mem
    by_cases hy : y ∈ S.verts
    · exact hClosedCut (hBC ⟨hyB,hy⟩)
    · exact Or.inl (Or.inr ⟨B,hB,⟨hyB,hy⟩,hBC⟩)

end Subdivision

end Paper2.Surfaces.HegdeThomas
