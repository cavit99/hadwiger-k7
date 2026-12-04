module

public import Paper2.ExtHT2018.RigidBridges
public import GraphMinor.HP25.CrossTools

/-! Finding the third arm of a crossing leg confined to a segment. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private theorem IsBridge.exists_path_to_attachment {S B : G.Subgraph} (hB : IsBridge S B)
    {x y : V} (hx : x ∈ B.verts \ S.verts) (hy : y ∈ B.verts ∩ S.verts) :
    ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ B.verts) ∧
      ∀ z ∈ p.support, z ∈ S.verts → z = y := by
  classical
  rcases hB with ⟨a,ha,b,hb,_,_,hV,_⟩ | ⟨C,hV,_⟩
  · exact (hx.2 ((show x ∈ ({a,b} : Set V) from hV ▸ hx.1).elim
      (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb))).elim
  · have hComp : x ∈ Subtype.val '' C.supp := (hV ▸ hx.1).resolve_right (fun h => hx.2 h.1)
    obtain ⟨u,hu,rfl⟩ := hComp
    have hAttach : ∃ z ∈ Subtype.val '' C.supp, G.Adj y z := by
      have hh := hV ▸ hy.1
      rcases hh with ⟨z,_,rfl⟩ | hh
      · exact (z.property hy.2).elim
      · exact hh.2
    obtain ⟨_,⟨w,hw,rfl⟩,hyw⟩ := hAttach
    have hEq := ((ConnectedComponent.mem_supp_iff C u).mp hu).trans
      ((ConnectedComponent.mem_supp_iff C w).mp hw).symm
    obtain ⟨p⟩ := ConnectedComponent.exact hEq
    let f : delete G S.verts →g G := (Embedding.induce S.vertsᶜ).toHom
    let q : G.Walk u.val w.val := p.bypass.map f
    have hqS {z : V} (hz : z ∈ q.support) : z ∈ (Subtype.val '' C.supp : Set V) := by
      rw [show q.support = p.bypass.support.map Subtype.val from p.bypass.support_map f] at hz
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      exact ⟨t,(ConnectedComponent.mem_supp_iff C t).mpr
        ((ConnectedComponent.sound (p.bypass.takeUntil t ht).reachable).symm.trans
          ((ConnectedComponent.mem_supp_iff C u).mp hu)),rfl⟩
    have dis {z : V} (hz : z ∈ q.support) : z ∉ S.verts := by
      obtain ⟨t,_,rfl⟩ := hqS hz
      exact t.property
    have hqy : y ∉ q.support := fun h => dis h hy.2
    let r := q.concat hyw.symm
    have rSupp (z : V) : z ∈ r.support ↔ z ∈ q.support ∨ z = y := by simp [r]
    refine ⟨r,(p.bypass_isPath.map Subtype.val_injective).concat hqy hyw.symm,?_,?_⟩
    · intro z hz
      rcases (rSupp z).mp hz with h | rfl
      · exact hV.symm ▸ Or.inl (hqS h)
      · exact hy.1
    · intro z hz hzS
      exact ((rSupp z).mp hz).resolve_left (fun h => dis h hzS)

/-- A clean path within a rigid bridge with both feet on one segment
leaves the subdivision on its first edge. -/
theorem IsBridge.snd_off_of_rigid_segment_leg
    (M : Subdivision F G) {B : G.Subgraph} (hB : M.RigidBridge B) {a b : U} (e : F.Adj a b)
    {x y : V} (p : G.Walk x y) (hne : x ≠ y) (hP : p.toSubgraph ≤ B)
    (hx : x ∈ (M.path e).support) (hy : y ∈ (M.path e).support)
    (hclean : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = x ∨ z = y) :
    p.snd ∉ (M.image ⊤).verts := by
  intro hs
  have hp : ¬ p.Nil := Walk.not_nil_of_ne hne
  have hsupp := List.mem_of_mem_tail (p.snd_mem_tail_support hp)
  have h := hclean p.snd hsupp hs
  have he : p.snd = y := h.resolve_left ((p.adj_snd hp).ne.symm)
  have hb : B.Adj x y := he ▸ hP.2 (p.toSubgraph_adj_snd hp)
  have hx' : x ∈ (M.image ⊤).verts := Or.inr ⟨a,b,e,hx⟩
  have hy' : y ∈ (M.image ⊤).verts := Or.inr ⟨a,b,e,hy⟩
  obtain ⟨z,hz,hout⟩ := hB.2 e
  rcases hB.1 with ⟨u,_,v,_,_,_,hV,hA⟩ | ⟨C,_,hA⟩
  · have h' : z = u ∨ z = v := (show z ∈ ({u,v} : Set V) from hV ▸ hz.1)
    rcases (hA x y).mp hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hout (h'.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy))
    · exact hout (h'.elim (fun h => h.symm ▸ hy) (fun h => h.symm ▸ hx))
  · rcases ((hA x y).mp hb).2 with h | h
    · obtain ⟨t,_,rfl⟩ := h.1
      exact t.property hx'
    · obtain ⟨t,_,rfl⟩ := h.1
      exact t.property hy'

/-- A leg on a single segment in a rigid bridge has an arm from one of
its internal vertices to an attachment off the segment. The arm avoids
the rest of the leg and meets the subdivision only at that attachment. -/
theorem Subdivision.exists_arm_off_segment
    (M : Subdivision F G) {B : G.Subgraph} (hB : M.RigidBridge B) {a b : U} (e : F.Adj a b)
    {x y : V} (p : G.Walk x y) (hne : x ≠ y) (hP : p.toSubgraph ≤ B)
    (hx : x ∈ (M.path e).support) (hy : y ∈ (M.path e).support)
    (hclean : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = x ∨ z = y) :
    ∃ w v : V, w ∈ p.support ∧ w ∉ (M.image ⊤).verts ∧
      v ∈ B.verts ∩ (M.image ⊤).verts ∧ v ∉ (M.path e).support ∧
      ∃ r : G.Walk w v, r.IsPath ∧ (∀ z ∈ r.support, z ∈ B.verts) ∧
        (∀ z ∈ r.support, z ∈ p.support → z = w) ∧
        ∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = v := by
  classical
  obtain ⟨v,hv,hvOff⟩ := hB.2 e
  have hvp : v ∉ p.support := fun h => (hclean v h hv.2).elim
    (fun h => hvOff (h.symm ▸ hx)) (fun h => hvOff (h.symm ▸ hy))
  have hp : ¬ p.Nil := Walk.not_nil_of_ne hne
  have hs : p.snd ∈ p.support := List.mem_of_mem_tail (p.snd_mem_tail_support hp)
  have hsOff := IsBridge.snd_off_of_rigid_segment_leg M hB e p hne hP hx hy hclean
  obtain ⟨s,hsP,hsB,hsS⟩ := hB.1.exists_path_to_attachment
    ⟨hP.1 ((Walk.mem_verts_toSubgraph _).mpr hs),hsOff⟩ hv
  let t := s.reverse
  let hit (n : ℕ) : Prop := n ≤ t.length ∧ t.getVert n ∈ p.support
  have hex : ∃ n, hit n := ⟨t.length,le_rfl,t.getVert_length.symm ▸ hs⟩
  let n := Nat.find hex
  have hn : hit n := Nat.find_spec hex
  let w := t.getVert n
  let r := (t.take n).reverse
  have hOff : w ∉ (M.image ⊤).verts := by
    intro h
    exact hvp ((hsS w (by simpa [t,w] using t.getVert_mem_support n) h) ▸ hn.2)
  have hr : r.IsPath := by
    have htake : ((t.take n).append (t.drop n)).IsPath := by
      rw [Walk.append_take_drop_eq]
      exact hsP.reverse
    exact htake.of_append_left.reverse
  have hrT {z : V} (hz : z ∈ r.support) : z ∈ t.support := by
    change z ∈ (t.take n).reverse.support at hz
    rw [Walk.support_reverse,List.mem_reverse,Walk.support_take] at hz
    exact List.mem_of_mem_take hz
  refine ⟨w,v,hn.2,hOff,hv,hvOff,r,hr,?_,?_,?_⟩
  · exact fun z hz => hsB z (by simpa [t] using hrT hz)
  · intro z hz hzp
    change z ∈ (t.take n).reverse.support at hz
    rw [Walk.support_reverse,List.mem_reverse] at hz
    obtain ⟨k,hk,hkn⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hle : k ≤ n := by
      rw [Walk.take_length] at hkn
      exact hkn.trans (Nat.min_le_left _ _)
    have hk' : t.getVert k = z := by simpa only [Walk.take_getVert,min_eq_right hle] using hk
    have hmin : n ≤ k := Nat.find_min' hex ⟨hle.trans hn.1,hk'.symm ▸ hzp⟩
    have he : k = n := hle.antisymm hmin
    exact hk'.symm.trans (congrArg t.getVert he)
  · exact fun z hz hzS => hsS z (by simpa [t] using hrT hz) hzS

/-- For legs in distinct bridges, the added arm can meet the second
leg only at its endpoint off the segment. If it meets that foot, the
three paths are a tripod. Otherwise the arm avoids the second leg. -/
theorem Subdivision.exists_cross_arm_of_distinct_bridges
    (M : Subdivision F G) {B B' : G.Subgraph} {C : Set V} (hB : M.RigidBridge B)
    (hB' : IsBridge (M.image ⊤) B') (hBB' : B ≠ B')
    (hC : B.verts ∩ (M.image ⊤).verts ⊆ C) {a b : U} (e : F.Adj a b)
    {x y k l : V} (p : G.Walk x y) (q : G.Walk k l) (hne : x ≠ y)
    (hP : p.toSubgraph ≤ B) (hQ : q.toSubgraph ≤ B')
    (hx : x ∈ (M.path e).support) (hy : y ∈ (M.path e).support) (hk : k ∈ (M.path e).support)
    (hp : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = x ∨ z = y)
    (hq : ∀ z ∈ q.support, z ∈ (M.image ⊤).verts → z = k ∨ z = l) :
    ∃ w v : V, w ∈ p.support ∧ w ∉ (M.image ⊤).verts ∧
      v ∈ (M.image ⊤).verts ∧ v ∈ C ∧ v ∉ (M.path e).support ∧
      ∃ r : G.Walk w v, r.IsPath ∧
        (∀ z ∈ r.support, z ∈ p.support → z = w) ∧
        (∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = v) ∧
        ∀ z ∈ r.support, z ∈ q.support → z = v ∧ v = l := by
  obtain ⟨w,v,hw,hwo,hv,hvo,r,hr,hBᵣ,hrP,hrS⟩ := M.exists_arm_off_segment hB e p hne hP hx hy hp
  refine ⟨w,v,hw,hwo,hv.2,hC hv,hvo,r,hr,hrP,hrS,?_⟩
  intro z hz hzq
  have hzS : z ∈ (M.image ⊤).verts := by
    by_contra! ho
    obtain ⟨D,_,hD⟩ := existsUnique_bridge_of_off_vertex (M.image ⊤) ho
    have e₁ := hD ⟨B,hB.1⟩ (hBᵣ z hz)
    have e₂ := hD ⟨B',hB'⟩ (hQ.1 ((Walk.mem_verts_toSubgraph _).mpr hzq))
    exact hBB' (congrArg Subtype.val (e₁.trans e₂.symm))
  have he := hrS z hz hzS
  have hzL := (hq z hzq hzS).resolve_left (fun he' => hvo ((he'.symm.trans he) ▸ hk))
  exact ⟨he,he.symm.trans hzL⟩

/-- The part of a leg before its meeting with a clean arm can be
extended along that arm. -/
theorem path_with_cross_arm [DecidableEq V] {T : List V} {x y w v : V} (p : G.Walk x y)
    (hp : GraphMinor.HP25.IsTPath G T p) (hw : w ∈ p.support) (hwT : w ∉ T)
    {r : G.Walk w v} (hr : r.IsPath) (hvT : v ∈ T)
    (hrP : ∀ z ∈ r.support, z ∈ p.support → z = w)
    (hrT : ∀ z ∈ r.support, z ∈ T → z = v) :
    let P := (p.takeUntil w hw).append r
    GraphMinor.HP25.IsTPath G T P ∧ ∀ z ∈ P.support, z ∈ p.support ∨ z ∈ r.support := by
  classical
  let pre := p.takeUntil w hw
  let P := pre.append r
  have hwv : w ≠ v := fun h => hwT (h.symm ▸ hvT)
  have hrTail : w ∉ r.support.tail := by
    have hn := hr.support_nodup
    rw [← Walk.cons_support_tail (Walk.not_nil_of_ne hwv),List.nodup_cons] at hn
    have h := hn.1
    rw [r.support_tail_of_not_nil (Walk.not_nil_of_ne hwv)] at h
    exact h
  have hpath : P.IsPath := (Walk.isPath_append pre r).mpr
    ⟨hp.1.takeUntil hw, hr.tail,fun z hz hz' => hrTail
      (hrP z (List.mem_of_mem_tail hz') (p.support_takeUntil_subset_support hw hz) ▸ hz')⟩
  have hmeet {z : V} (hz : z ∈ P.support) : z ∈ pre.support ∨ z ∈ r.support :=
    (Walk.mem_support_append_iff _ _).mp hz
  refine ⟨⟨hpath,hp.2.1,hvT,?_⟩,fun z hz => (hmeet hz).imp
    (fun h => p.support_takeUntil_subset_support hw h) id⟩
  intro z hz hzx hzv
  have hAvoid : z ∉ T := by
    intro hzT
    rcases hmeet hz with h | h
    · change z ∈ (p.takeUntil w hw).support at h
      have hzy : z ≠ y := fun he => Subdivision.take_excludes_end p hp.1 hw
        (fun h => hwT (h.symm ▸ hp.2.2.1)) (he ▸ h)
      exact (hp.2.2.2 z (p.support_takeUntil_subset_support hw h) hzx hzy).1 hzT
    · exact hzv (hrT z h hzT)
  exact ⟨hAvoid,hAvoid⟩

/-- If the arm avoids the other leg and its new foot lies outside the
interval of the old same-segment feet, it extends one of the two
halves of the first leg to a new crossing. -/
theorem exists_cross_with_extended_leg_exact {T : List V} {x y k l w v : V}
    (p : G.Walk x y) (q : G.Walk k l) (r : G.Walk w v)
    (hp : GraphMinor.HP25.IsTPath G T p) (hq : GraphMinor.HP25.IsTPath G T q)
    (hd : p.support.Disjoint q.support) (hr : r.IsPath) (hrq : r.support.Disjoint q.support)
    (hw : w ∈ p.support) (hwT : w ∉ T) (hvT : v ∈ T)
    (hrP : ∀ z ∈ r.support, z ∈ p.support → z = w)
    (hrT : ∀ z ∈ r.support, z ∈ T → z = v)
    {i j k' l' m : ℕ} (hik : i < k') (hkj : k' < j) (hjl : j < l')
    (hi : T[i]? = some x) (hk : T[k']? = some k) (hj : T[j]? = some y) (hl : T[l']? = some l)
    (hm : T[m]? = some v) (hmOut : m < i ∨ j < m) (hmNe : m ≠ l') :
    ∃ z ∈ ({x,y} : Set V), ∃ s : G.Walk z v,
      (∀ t ∈ s.support, t ∈ p.support ∨ t ∈ r.support) ∧
      (GraphMinor.HP25.IsCrossing G T s q ∨ GraphMinor.HP25.IsCrossing G T s.reverse q ∨
        GraphMinor.HP25.IsCrossing G T q s) := by
  classical
  have revMem : w ∈ p.reverse.support := by rwa [Walk.support_reverse,List.mem_reverse]
  let P := (p.takeUntil w hw).append r
  let Q := (p.reverse.takeUntil w revMem).append r
  obtain ⟨hP,hPS⟩ := path_with_cross_arm p hp hw hwT hr hvT hrP hrT
  obtain ⟨hQ,hQS⟩ := path_with_cross_arm p.reverse hp.reverse revMem hwT hr hvT
    (fun z hz hz' => hrP z hz (by simpa only [Walk.support_reverse,List.mem_reverse] using hz')) hrT
  have hPD : P.support.Disjoint q.support := fun z hz hq =>
    (hPS z hz).elim (fun h => hd h hq) (fun h => hrq h hq)
  have hQD : Q.support.Disjoint q.support := fun z hz hq =>
    (hQS z hz).elim (fun h => hd (by simpa only [Walk.support_reverse,List.mem_reverse] using h) hq)
      (fun h => hrq h hq)
  have hQS' : ∀ z ∈ Q.support, z ∈ p.support ∨ z ∈ r.support := by
    simpa only [Walk.support_reverse,List.mem_reverse] using hQS
  rcases hmOut with hmi | hjm
  · have hQrev : Q.reverse.support.Disjoint q.support := by
      rw [Walk.support_reverse]
      exact List.disjoint_reverse_left.mpr hQD
    exact ⟨y,Or.inr rfl,Q,hQS',Or.inr (Or.inl ⟨⟨m,k',j,l',hmi.trans hik,hkj,hjl,hm,hk,hj,hl⟩,
      hQ.reverse,hq,hQrev⟩)⟩
  · rcases lt_or_gt_of_ne hmNe with hml | hlm
    · exact ⟨x,Or.inl rfl,P,hPS,Or.inl ⟨⟨i,k',m,l',hik,hkj.trans hjm,hml,hi,hk,hm,hl⟩,hP,hq,hPD⟩⟩
    · exact ⟨y,Or.inr rfl,Q,hQS',Or.inr (Or.inr ⟨⟨k',j,l',m,hkj,hjl,hlm,hk,hj,hl,hm⟩,
        hq,hQ,hQD.symm⟩)⟩

/-- An arm with a foot outside the old same-segment interval extends
one half of the old leg to a crossing. -/
theorem exists_cross_with_extended_leg {T : List V} {x y k l w v : V}
    (p : G.Walk x y) (q : G.Walk k l) (r : G.Walk w v)
    (hp : GraphMinor.HP25.IsTPath G T p) (hq : GraphMinor.HP25.IsTPath G T q)
    (hd : p.support.Disjoint q.support) (hr : r.IsPath) (hrq : r.support.Disjoint q.support)
    (hw : w ∈ p.support) (hwT : w ∉ T) (hvT : v ∈ T)
    (hrP : ∀ z ∈ r.support, z ∈ p.support → z = w)
    (hrT : ∀ z ∈ r.support, z ∈ T → z = v)
    {i j k' l' m : ℕ} (hik : i < k') (hkj : k' < j) (hjl : j < l')
    (hi : T[i]? = some x) (hk : T[k']? = some k) (hj : T[j]? = some y) (hl : T[l']? = some l)
    (hm : T[m]? = some v) (hmOut : m < i ∨ j < m) (hmNe : m ≠ l') :
    ∃ z ∈ ({x,y} : Set V), ∃ s : G.Walk z v,
      GraphMinor.HP25.IsCrossing G T s q ∨ GraphMinor.HP25.IsCrossing G T s.reverse q ∨
        GraphMinor.HP25.IsCrossing G T q s := by
  obtain ⟨z,hz,s,_,hc⟩ := exists_cross_with_extended_leg_exact p q r hp hq hd hr hrq hw hwT hvT
    hrP hrT hik hkj hjl hi hk hj hl hm hmOut hmNe
  exact ⟨z,hz,s,hc⟩

private theorem Subdivision.no_shared_segment_of_internal_foot (M : Subdivision F G)
    {a b : U} (e : F.Adj a b) {x y : V} (hx : x ∈ (M.path e).support)
    (hxa : x ≠ M.branch a) (hxb : x ≠ M.branch b) (hy : y ∉ (M.path e).support) :
    ∀ ⦃u v⦄ (f : F.Adj u v), ¬ (x ∈ (M.path f).support ∧ y ∈ (M.path f).support) := by
  intro u v f h
  have he : s(a,b) = s(u,v) := by
    by_contra hn
    obtain ⟨c,hc,hac,_⟩ := M.disjoint_paths e f hn x hx h.1
    exact hac.elim (fun d => hxa (hc.trans (congrArg M.branch d)))
      (fun d => hxb (hc.trans (congrArg M.branch d)))
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hy h.2
  · exact hy (by simpa only [M.reverse e,Walk.support_reverse,List.mem_reverse] using h.2)

/-- For distinct bridges and interior feet on the confined segment,
the two legs can be replaced by a weakly free cross, or refined to a
tripod with the extra arm ending at the outer foot of the second leg. -/
theorem Subdivision.weakly_free_cross_or_tripod_of_internal_feet
    (M : Subdivision F G) {B B' : G.Subgraph} (hB : M.RigidBridge B)
    (hB' : IsBridge (M.image ⊤) B') (hBB' : B ≠ B') {a b : U} (e : F.Adj a b)
    {T : List V} (hFace : ∀ z ∈ B.verts ∩ (M.image ⊤).verts, z ∈ T)
    (hTS : ∀ z ∈ T, z ∈ (M.image ⊤).verts)
    {x y k l : V} (p : G.Walk x y) (q : G.Walk k l)
    (hpT : GraphMinor.HP25.IsTPath G T p) (hqT : GraphMinor.HP25.IsTPath G T q)
    (hne : x ≠ y) (hd : p.support.Disjoint q.support) (hP : p.toSubgraph ≤ B) (hQ : q.toSubgraph ≤ B')
    (hx : x ∈ (M.path e).support) (hy : y ∈ (M.path e).support) (hk : k ∈ (M.path e).support)
    (hxa : x ≠ M.branch a) (hxb : x ≠ M.branch b) (hya : y ≠ M.branch a) (hyb : y ≠ M.branch b)
    (hka : k ≠ M.branch a) (hkb : k ≠ M.branch b) (hl : l ∉ (M.path e).support)
    (hp : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = x ∨ z = y)
    (hq : ∀ z ∈ q.support, z ∈ (M.image ⊤).verts → z = k ∨ z = l)
    {i j k' l' : ℕ} (hik : i < k') (hkj : k' < j) (hjl : j < l')
    (hi : T[i]? = some x) (hki : T[k']? = some k) (hj : T[j]? = some y) (hli : T[l']? = some l)
    (hInterval : ∀ m z, i ≤ m → m ≤ j → T[m]? = some z → z ∈ (M.path e).support) :
    (∃ z v : V, z ∈ ({x,y} : Set V) ∧ v ∉ (M.path e).support ∧
      ∃ s : G.Walk z v,
        (∀ ⦃u v'⦄ (f : F.Adj u v'), ¬ (z ∈ (M.path f).support ∧ v ∈ (M.path f).support)) ∧
        (∀ ⦃u v'⦄ (f : F.Adj u v'), ¬ (k ∈ (M.path f).support ∧ l ∈ (M.path f).support)) ∧
        (GraphMinor.HP25.IsCrossing G T s q ∨ GraphMinor.HP25.IsCrossing G T s.reverse q ∨
          GraphMinor.HP25.IsCrossing G T q s)) ∨
    ∃ w ∈ p.support, w ∉ (M.image ⊤).verts ∧ ∃ r : G.Walk w l, r.IsPath ∧
      (∀ z ∈ r.support, z ∈ p.support → z = w) ∧
      (∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = l) ∧
      ∀ z ∈ r.support, z ∈ q.support → z = l := by
  obtain ⟨w,v,hw,hwo,hv,ht,hvo,r,hr,hrP,hrS,hrQ⟩ := M.exists_cross_arm_of_distinct_bridges
    hB hB' hBB' (C := {z | z ∈ T}) (fun z hz => hFace z hz) e p q hne hP hQ hx hy hk hp hq
  by_cases he : v = l
  · subst v
    exact Or.inr ⟨w,hw,hwo,r,hr,hrP,hrS,fun z hz h => (hrQ z hz h).1⟩
  · have hDis : r.support.Disjoint q.support := fun z hz hq => he (hrQ z hz hq).2
    obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp ht
    have hm' : m < i ∨ j < m := by
      by_contra! h
      exact hvo (hInterval m v h.1 h.2 hm)
    have hmNe : m ≠ l' := fun h => he (Option.some.inj (hm.symm.trans (h.symm ▸ hli)))
    obtain ⟨z,hz,s,hs⟩ := exists_cross_with_extended_leg p q r hpT hqT hd hr hDis hw
      (fun h => hwo (hTS w h)) ht hrP (fun z hz h => hrS z hz (hTS z h))
      hik hkj hjl hi hki hj hli hm hm' hmNe
    refine Or.inl ⟨z,v,hz,hvo,s,?_,M.no_shared_segment_of_internal_foot e hk hka hkb hl,hs⟩
    rcases hz with rfl | rfl
    · exact M.no_shared_segment_of_internal_foot e hx hxa hxb hvo
    · exact M.no_shared_segment_of_internal_foot e hy hya hyb hvo

/-- Two legs of a component bridge admit a clean path joining
their interiors. A shortest such path is disjoint from both legs
except at its ends. -/
theorem exists_cross_arm_of_same_bridge {S B : G.Subgraph}
    (hB : IsBridge S B) {x y k l : V} (p : G.Walk x y) (q : G.Walk k l)
    (hP : p.toSubgraph ≤ B) (hQ : q.toSubgraph ≤ B) (hpn : x ≠ y) (hqn : k ≠ l)
    (hk : k ∈ S.verts) (hOff : p.snd ∉ S.verts) :
    ∃ w z : V, w ∈ p.support ∧ z ∈ q.support ∧ ∃ r : G.Walk w z, r.IsPath ∧
      (∀ t ∈ r.support, t ∈ B.verts \ S.verts) ∧
      (∀ t ∈ r.support, t ∈ p.support → t = w) ∧
      ∀ t ∈ r.support, t ∈ q.support → t = z := by
  classical
  have hsP : p.snd ∈ B.verts := (hP.2 (p.toSubgraph_adj_snd (Walk.not_nil_of_ne hpn))).snd_mem
  have hsQ : B.Adj k q.snd := hQ.2 (q.toSubgraph_adj_snd (Walk.not_nil_of_ne hqn))
  obtain ⟨C,hV,hAdj⟩ := hB.resolve_left (by
    rintro ⟨u,hu,v,hv,_,_,hV,_⟩
    have hh : p.snd = u ∨ p.snd = v := (show p.snd ∈ ({u,v} : Set V) from hV ▸ hsP)
    exact hOff (hh.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv)))
  have su : p.snd ∈ Subtype.val '' C.supp := (hV ▸ hsP).resolve_right (fun h => hOff h.1)
  have sv : q.snd ∈ Subtype.val '' C.supp := by
    rcases ((hAdj k q.snd).mp hsQ).2 with ⟨⟨t,_,rfl⟩,_⟩ | h
    · exact (t.property hk).elim
    · exact h.1
  let admissible (n : ℕ) := ∃ w ∈ p.support, ∃ z ∈ q.support, ∃ r : G.Walk w z,
    r.length = n ∧ ∀ t ∈ r.support, t ∈ B.verts \ S.verts
  have hex : ∃ n, admissible n := by
    obtain ⟨u,hu,heU⟩ := su
    obtain ⟨v,hv,heV⟩ := sv
    have he := ((ConnectedComponent.mem_supp_iff C u).mp hu).trans
      ((ConnectedComponent.mem_supp_iff C v).mp hv).symm
    obtain ⟨s⟩ := ConnectedComponent.exact he
    let r : G.Walk u.val v.val := s.map (Embedding.induce S.vertsᶜ).toHom
    have hs (t : V) (ht : t ∈ r.support) : t ∈ B.verts \ S.verts := by
      rw [show r.support = s.support.map Subtype.val from s.support_map _] at ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      have hzC := (ConnectedComponent.mem_supp_iff C z).mpr
        ((ConnectedComponent.sound (s.takeUntil z hz).reachable).symm.trans
          ((ConnectedComponent.mem_supp_iff C u).mp hu))
      exact ⟨hV.symm ▸ Or.inl ⟨z,hzC,rfl⟩,z.property⟩
    refine ⟨r.length,u.val,heU.symm ▸ List.mem_of_mem_tail (p.snd_mem_tail_support (Walk.not_nil_of_ne hpn)),
      v.val,heV.symm ▸ List.mem_of_mem_tail (q.snd_mem_tail_support (Walk.not_nil_of_ne hqn)),r,rfl,hs⟩
  obtain ⟨w,hw,z,hz,r,hlen,hS⟩ := Nat.find_spec hex
  have hMin {u v : V} (hu : u ∈ p.support) (hv : v ∈ q.support) (s : G.Walk u v)
      (hs : ∀ t ∈ s.support, t ∈ B.verts \ S.verts) : r.length ≤ s.length :=
    hlen.symm ▸ Nat.find_min' hex ⟨u,hu,v,hv,s,rfl,hs⟩
  have hPath : r.IsPath := by
    have he := (r.length_le_bypass_length_iff).mp <| hMin hw hz r.bypass
      (fun t ht => hS t (r.support_bypass_subset_support ht))
    exact he ▸ r.bypass_isPath
  refine ⟨w,z,hw,hz,r,hPath,hS,?_,?_⟩
  · intro t ht htP
    by_contra h
    exact (not_lt_of_ge (hMin htP hz (r.dropUntil t ht)
      (fun z hz => hS z (r.support_dropUntil_subset_support ht hz))))
        (r.length_dropUntil_lt_length ht h)
  · intro t ht htQ
    by_contra h
    exact (not_lt_of_ge (hMin hw htQ (r.takeUntil t ht)
      (fun z hz => hS z (r.support_takeUntil_subset_support ht hz))))
        (r.length_takeUntil_lt_length ht h)

/-- If both legs lie over one segment, a shortest arm to a new
attachment leaves the union of the two legs immediately. -/
theorem Subdivision.exists_cross_arm_avoiding_other_leg
    (M : Subdivision F G) {B : G.Subgraph} (hB : M.RigidBridge B) {a b : U} (e : F.Adj a b)
    {x y k l : V} (p : G.Walk x y) (q : G.Walk k l) (hne : x ≠ y)
    (hP : p.toSubgraph ≤ B) (hx : x ∈ (M.path e).support) (hy : y ∈ (M.path e).support)
    (hk : k ∈ (M.path e).support) (hl : l ∈ (M.path e).support)
    (hp : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = x ∨ z = y)
    (hq : ∀ z ∈ q.support, z ∈ (M.image ⊤).verts → z = k ∨ z = l) :
    ∃ w v : V, (w ∈ p.support ∨ w ∈ q.support) ∧ w ∉ (M.image ⊤).verts ∧
      v ∈ B.verts ∩ (M.image ⊤).verts ∧ v ∉ (M.path e).support ∧
      ∃ r : G.Walk w v, r.IsPath ∧
        (∀ z ∈ r.support, z ∈ p.support ∨ z ∈ q.support → z = w) ∧
        ∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = v := by
  classical
  obtain ⟨v,hv,hvo⟩ := hB.2 e
  have hOutside : v ∉ p.support ∧ v ∉ q.support :=
    ⟨fun h => (hp v h hv.2).elim (fun e => hvo (e.symm ▸ hx)) (fun e => hvo (e.symm ▸ hy)),
      fun h => (hq v h hv.2).elim (fun e => hvo (e.symm ▸ hk)) (fun e => hvo (e.symm ▸ hl))⟩
  have hn := Walk.not_nil_of_ne (p := p) hne
  have hsP : p.snd ∈ B.verts := (hP.2 (p.toSubgraph_adj_snd hn)).snd_mem
  have hsOff := IsBridge.snd_off_of_rigid_segment_leg M hB e p hne hP hx hy hp
  obtain ⟨s,_,_,hsClean⟩ := hB.1.exists_path_to_attachment ⟨hsP,hsOff⟩ hv
  let admissible (n : ℕ) := ∃ w, (w ∈ p.support ∨ w ∈ q.support) ∧ ∃ r : G.Walk w v,
    r.length = n ∧ (∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = v)
  have hex : ∃ n, admissible n := ⟨s.length,p.snd,
    Or.inl (List.mem_of_mem_tail (p.snd_mem_tail_support hn)),s,rfl,hsClean⟩
  obtain ⟨w,hw,r,hlen,hClean⟩ := Nat.find_spec hex
  have hwOff : w ∉ (M.image ⊤).verts := by
    intro h
    have hw' : v ∈ p.support ∨ v ∈ q.support := hClean w r.start_mem_support h ▸ hw
    exact hw'.elim hOutside.1 hOutside.2
  have hmin {z : V} (hz : z ∈ p.support ∨ z ∈ q.support) (s : G.Walk z v)
      (hs : ∀ t ∈ s.support, t ∈ (M.image ⊤).verts → t = v) : r.length ≤ s.length :=
    hlen.symm ▸ Nat.find_min' hex ⟨z,hz,s,rfl,hs⟩
  have hPath : r.IsPath := by
    have he := (r.length_le_bypass_length_iff).mp (hmin hw r.bypass
      (fun z hz => hClean z (r.support_bypass_subset_support hz)))
    exact he ▸ r.bypass_isPath
  refine ⟨w,v,hw,hwOff,hv,hvo,r,hPath,?_,hClean⟩
  intro z hz h
  by_contra hn
  exact (not_lt_of_ge (hmin h (r.dropUntil z hz) (fun t ht => hClean t
    (r.support_dropUntil_subset_support hz ht)))) (r.length_dropUntil_lt_length hz hn)

end Paper2.Surfaces.HegdeThomas
