module

public import Paper2.ExtHT2018.CrossArms
public import Paper2.ExtHT2018.CrossCorners
public import Paper2.ExtHT2018.CrossCycle
public import Paper2.ExtHT2018.CrossReroute
public import Paper2.ExtHT2018.RimArcs
public import Paper2.ExtHT2018.TripodRerouting

/-! A facial cross with a leg on one segment yields a tripod, a
weakly free cross, or a split or cubic twin. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set GraphMinor

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- The two clean legs of a cross have no common segment within either
leg on the specified rim. -/
def HasCleanWeaklyFreeCross (M : Subdivision F G) (C : F.Subgraph) : Prop :=
  ∃ (x k y l : V) (p : G.Walk x y) (q : G.Walk k l),
    CyclicFour (M.image C) x k y l ∧ p.IsPath ∧ q.IsPath ∧ p.support.Disjoint q.support ∧
    (∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = y) ∧
    (∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = k ∨ t = l) ∧
    ∀ ⦃a b : U⦄ (e : C.Adj a b),
      ¬ (x ∈ (M.path (C.adj_sub e)).support ∧ y ∈ (M.path (C.adj_sub e)).support) ∧
      ¬ (k ∈ (M.path (C.adj_sub e)).support ∧ l ∈ (M.path (C.adj_sub e)).support)

private theorem tripod_of_arm (M : Subdivision F G) {a b : U} (e : F.Adj a b)
    {x k y l w v : V} (S₀ : G.Walk (M.branch a) x) (S₁ : G.Walk x k)
    (S₂ : G.Walk k y) (S₃ : G.Walk y (M.branch b))
    (hSeg : ((S₀.append S₁).append S₂).append S₃ = M.path e)
    (p : G.Walk x y) (q : G.Walk k l) (r : G.Walk w v)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath) (hd : p.support.Disjoint q.support)
    (hw : w ∈ p.support) (hv : v ∈ q.support)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = y)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = k ∨ t = l)
    (hrS : ∀ t ∈ r.support, t ∈ (M.image ⊤).verts → t = l)
    (hrP : ∀ t ∈ r.support, t ∈ p.support → t = w)
    (hrQ : ∀ t ∈ r.support, t ∈ q.support → t = v)
    (hl : l ∈ (M.image ⊤).verts) (hl' : l ∉ (M.path e).support) : Nonempty (M.Tripod) := by
  classical
  have pEq := p.take_spec hw
  have qEq := q.take_spec hv
  refine ⟨{
    a := a, b := b, edge := e, x₁ := x, x₂ := k, y₁ := y, y₂ := l, x₃ := w, y₃ := v
    left := S₀, middleLeft := S₁, middleRight := S₂, right := S₃, segment_eq := hSeg
    hx₁₂ := ?_, hx₂y₁ := ?_
    sideLeft := p.takeUntil w hw, sideRight := p.dropUntil w hw
    centre := q.takeUntil v hv, tail := q.dropUntil v hv, link := r
    side_path := pEq.symm ▸ hp, centre_path := qEq.symm ▸ hq, link_path := hr
    side_meets := pEq.symm ▸ hpS, centre_meets := qEq.symm ▸ hqS, link_meets := hrS
    side_centre_disjoint := pEq.symm ▸ qEq.symm ▸ hd
    link_side := pEq.symm ▸ hrP, link_centre := qEq.symm ▸ hrQ
    outside := hl, outside_segment := hl' }⟩
  · exact fun h => hd p.start_mem_support (h.symm ▸ q.start_mem_support)
  · exact fun h => hd p.end_mem_support (h ▸ q.start_mem_support)

private theorem path_take_toSubgraph_le {x y z : V} (p : G.Walk x y) [DecidableEq V]
    (hz : z ∈ p.support) : (p.takeUntil z hz).toSubgraph ≤ p.toSubgraph := by
  have h := congrArg (fun p : G.Walk x y => p.toSubgraph) (p.take_spec hz)
  rw [Walk.toSubgraph_append] at h
  exact le_sup_left.trans h.le

private theorem extended_leg_cyclic {M : Subdivision F G} {C : F.Subgraph} {r x k y l : V} (R : G.Walk r r)
    (hR : R.IsCycle) (hRC : R.toSubgraph = M.image C) (p : G.Walk x y) (q : G.Walk k l)
    (h : HP25.IsCrossing G R.support.dropLast p q ∨ HP25.IsCrossing G R.support.dropLast p.reverse q ∨
      HP25.IsCrossing G R.support.dropLast q p) :
    CyclicFour (M.image C) x k y l ∧ HP25.IsTPath G R.support.dropLast p ∧
      p.support.Disjoint q.support := by
  rcases h with h | h | h
  · exact ⟨hRC ▸ cyclicFour_of_cross_on_cycle_walk R hR p q h,h.2.1,h.2.2.2⟩
  · have hc := (cyclicFour_of_cross_on_cycle_walk R hR p.reverse q h).rotate_one.rotate_one.reverse
    exact ⟨hRC ▸ hc,by simpa only [Walk.reverse_reverse] using h.2.1.reverse,
      by simpa only [Walk.support_reverse,List.disjoint_reverse_left] using h.2.2.2⟩
  · exact ⟨hRC ▸ (cyclicFour_of_cross_on_cycle_walk R hR q p h).rotate_one.reverse,
      h.2.2.1,h.2.2.2.symm⟩

/-- A branch foot shared by two facial segments permits a rerouting
of the extended cross and gives a split or cubic twin. -/
theorem endpoint_on_adjacent_segment [Finite U] [Finite V] (M : Subdivision F G)
    {C : F.Subgraph} (hc : IsCircuit C) {a b c : U} (e : F.Adj a b) (f : C.Adj a c) (hbc : b ≠ c)
    (hdeg : 3 ≤ (F.neighborSet a).ncard)
    {x k l v w : V} (S₀ : G.Walk (M.branch a) k) (S₁ : G.Walk k x)
    (S₂ : G.Walk x (M.branch b)) (hSeg : (S₀.append S₁).append S₂ = M.path e)
    (hAk : M.branch a ≠ k) (hkx : k ≠ x) (hAl : M.branch a ≠ l)
    (hlv : l ≠ v) (hkf : k ∉ (M.path (C.adj_sub f)).support)
    (hvf : v ∈ (M.path (C.adj_sub f)).support)
    (hcyc : CyclicFour (M.image C) (M.branch a) k v l)
    (p : G.Walk x (M.branch a)) (q : G.Walk k l) (r : G.Walk w v)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath) (hw : w ∈ p.support)
    (hwS : w ∉ (M.image ⊤).verts) (hd : p.support.Disjoint q.support) (hdR : r.support.Disjoint q.support)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = M.branch a)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = k ∨ t = l)
    (hrS : ∀ t ∈ r.support, t ∈ (M.image ⊤).verts → t = v)
    (hrP : ∀ t ∈ r.support, t ∈ p.support → t = w) :
    (∃ S : Split F a, IsMinor S.graph G) ∨
      (F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G := by
  classical
  let W := M.path (C.adj_sub f)
  let J := W.takeUntil v hvf
  have hjp : J.IsPath := (M.isPath (C.adj_sub f)).takeUntil hvf
  have hsub : J.toSubgraph ≤ M.image C := (path_take_toSubgraph_le W hvf).trans (by
    refine ⟨fun t ht => Or.inr ⟨a,c,f,(Walk.mem_verts_toSubgraph _).mp ht⟩,fun _ _ h => ⟨a,c,f,h⟩⟩)
  have hkl := hcyc.path_contains_one_alternating_foot (M.image_isCircuit hc) J hjp hsub
  have hlJ : l ∈ J.support := (hkl.resolve_left (fun h => hkf (W.support_takeUntil_subset_support hvf h.1))).1
  let Q₀ := J.takeUntil l hlJ
  let Q₁ := J.dropUntil l hlJ
  let Q₂ := W.dropUntil v hvf
  have hQ : (Q₀.append Q₁).append Q₂ = W :=
    (congrArg (fun s : G.Walk (M.branch a) v => s.append Q₂) (J.take_spec hlJ)).trans (W.take_spec hvf)
  exact M.split_or_cubicTwin_of_cross_arm_at_endpoint e (C.adj_sub f) hbc hdeg
    S₀ S₁ S₂ Q₀ Q₁ Q₂ hSeg hQ hAk hkx hAl hlv p q r hp hq hr hw hwS hd hdR hpS hqS hrS hrP

/-- An off-segment arm converts an ordered three-foot cross into a
weakly free cross, or yields a split or cubic twin by rerouting. -/
theorem normalise_cross_with_off_segment_arm [Finite U] [Finite V] (M : Subdivision F G)
    {C : F.Subgraph} (hc : IsCircuit C) (hdeg : ∀ a : U, 3 ≤ (F.neighborSet a).ncard)
    {r₀ : V} (R : G.Walk r₀ r₀) (hR : R.IsCycle) (hRC : R.toSubgraph = M.image C)
    {a b : U} (e : C.Adj a b) {x k y l : V}
    (S₀ : G.Walk (M.branch a) x) (S₁ : G.Walk x k) (S₂ : G.Walk k y) (S₃ : G.Walk y (M.branch b))
    (hSeg : ((S₀.append S₁).append S₂).append S₃ = M.path (C.adj_sub e))
    (p : G.Walk x y) (q : G.Walk k l) (hcross : HP25.IsCrossing G R.support.dropLast p q)
    (hxy : x ≠ y) (hl : l ∉ (M.path (C.adj_sub e)).support)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = y)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = k ∨ t = l)
    {w v : V} (s : G.Walk w v) (hs : s.IsPath) (hw : w ∈ p.support)
    (hwS : w ∉ (M.image ⊤).verts) (hvC : v ∈ (M.image C).verts)
    (hvE : v ∉ (M.path (C.adj_sub e)).support) (hvl : v ≠ l)
    (hsP : ∀ t ∈ s.support, t ∈ p.support → t = w)
    (hsS : ∀ t ∈ s.support, t ∈ (M.image ⊤).verts → t = v)
    (hsD : s.support.Disjoint q.support)
    (hInterval : ∀ i j : ℕ, R.support.dropLast[i]? = some x → R.support.dropLast[j]? = some y →
      ∀ m z, i ≤ m → m ≤ j → R.support.dropLast[m]? = some z → z ∈ (M.path (C.adj_sub e)).support) :
    M.HasCleanWeaklyFreeCross C ∨ ∃ a : U,
      (∃ S : Split F a, IsMinor S.graph G) ∨
        (F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G := by
  classical
  let E := M.path (C.adj_sub e)
  let T := R.support.dropLast
  obtain ⟨⟨i,j,k',l',hij,hjk,hkl,hi,hj,hk',hl'⟩,hp,hq,hd⟩ := hcross
  have hIn (t : V) (ht : t ∈ T) : t ∈ (M.image C).verts := hRC ▸
    (Walk.mem_verts_toSubgraph R).mpr (List.mem_of_mem_dropLast ht)
  have hTop {t : V} (ht : t ∈ (M.image C).verts) : t ∈ (M.image ⊤).verts := by
    rcases ht with ⟨u,_,rfl⟩ | ⟨u,v,h,ht⟩
    · exact Or.inl ⟨u,trivial,rfl⟩
    · exact Or.inr ⟨u,v,C.adj_sub h,ht⟩
  have hx : x ∈ E.support := hInterval i k' hi hk' i x le_rfl (hij.trans hjk).le hi
  have hy : y ∈ E.support := hInterval i k' hi hk' k' y (hij.trans hjk).le le_rfl hk'
  have hk : k ∈ E.support := hInterval i k' hi hk' j k hij.le hjk.le hj
  have hkx : k ≠ x := fun h => hd p.start_mem_support (h ▸ q.start_mem_support)
  have hky : k ≠ y := fun h => hd p.end_mem_support (h ▸ q.start_mem_support)
  have hePath : (((S₀.append S₁).append S₂).append S₃).IsPath := hSeg.symm ▸ M.isPath (C.adj_sub e)
  have hka : k ≠ M.branch a := by
    intro h
    exact hePath.of_append_left.of_append_left.ne_of_mem_support_of_append hkx
      (h.symm ▸ S₀.start_mem_support) S₁.end_mem_support rfl
  have hkb : k ≠ M.branch b := by
    intro h
    exact hePath.ne_of_mem_support_of_append hky
      ((Walk.mem_support_append_iff _ _).mpr (Or.inr S₂.start_mem_support))
      (h.symm ▸ S₃.end_mem_support) rfl
  have notOnOther {u v : U} (f : F.Adj u v) (hne : s(a,b) ≠ s(u,v)) : k ∉ (M.path f).support := by
    intro h
    obtain ⟨t,ht,hEnds,_⟩ := M.disjoint_paths (C.adj_sub e) f hne k hk h
    exact hEnds.elim (fun h => hka (ht.trans (congrArg M.branch h))) (fun h => hkb (ht.trans (congrArg M.branch h)))
  have qFree {u v : U} (f : C.Adj u v) :
      ¬ (k ∈ (M.path (C.adj_sub f)).support ∧ l ∈ (M.path (C.adj_sub f)).support) := by
    intro h
    have he : s(a,b) = s(u,v) := by by_contra hn; exact notOnOther (C.adj_sub f) hn h.1
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hl h.2
    · exact hl (by simpa only [M.reverse (C.adj_sub e),Walk.support_reverse,List.mem_reverse] using h.2)
  have hvT : v ∈ T := by
    have hV := cycleList_of_cycle_walk R hR (le_refl R.toSubgraph)
    have hm : v ∈ ({t | t ∈ R.support.dropLast} : Set V) := hV.2.1.symm ▸ hRC.symm ▸ hvC
    exact hm
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp hvT
  have hmOut : m < i ∨ k' < m := by
    by_contra! h
    exact hvE (hInterval i k' hi hk' m v h.1 h.2 hm)
  have hmNe : m ≠ l' := fun hn => hvl (Option.some.inj (hm.symm.trans (hn.symm ▸ hl')))
  obtain ⟨z,hz,t,htSupp,htCross⟩ := exists_cross_with_extended_leg_exact p q s hp hq hd hs hsD hw
    (fun h => hwS (hTop (hIn w h))) hvT hsP (fun z hz h => hsS z hz (hTop (hIn z h)))
    hij hjk hkl hi hj hk' hl' hm hmOut hmNe
  obtain ⟨htCyc,ht,htD⟩ := extended_leg_cyclic R hR hRC t q htCross
  have htS : ∀ u ∈ t.support, u ∈ (M.image ⊤).verts → u = z ∨ u = v := by
    intro u hu huS
    by_contra! hn
    have huT : u ∈ T := (htSupp u hu).elim
      (fun h => (hpS u h huS).elim (fun h => h.symm ▸ hp.2.1) (fun h => h.symm ▸ hp.2.2.1))
      (fun h => (hsS u h huS).symm ▸ hvT)
    exact (ht.2.2.2 u hu hn.1 hn.2).1 huT
  by_cases hF1 : ∀ ⦃u v' : U⦄ (f : C.Adj u v'),
      ¬ (z ∈ (M.path (C.adj_sub f)).support ∧ v ∈ (M.path (C.adj_sub f)).support)
  · exact Or.inl ⟨z,k,v,l,t,q,htCyc,ht.1,hq.1,htD,htS,hqS,fun _ _ f => ⟨hF1 f,qFree f⟩⟩
  push Not at hF1
  obtain ⟨u,v',f,hzF,hvF⟩ := hF1
  have hne : s(a,b) ≠ s(u,v') := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hvE hvF
    · exact hvE (by simpa only [M.reverse (C.adj_sub e),Walk.support_reverse,List.mem_reverse] using hvF)
  have hzE : z ∈ E.support := hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)
  obtain ⟨u',hzu',hEnd,hEnd'⟩ := M.disjoint_paths (C.adj_sub e) (C.adj_sub f) hne z hzE hzF
  obtain ⟨o,fo,ho,hok⟩ : ∃ o : U, ∃ fo : C.Adj u' o, v ∈ (M.path (C.adj_sub fo)).support ∧
      k ∉ (M.path (C.adj_sub fo)).support := by
    rcases hEnd' with rfl | rfl
    · exact ⟨v',f,hvF,notOnOther (C.adj_sub f) hne⟩
    · exact ⟨u,f.symm,
        by simpa only [M.reverse (C.adj_sub f),Walk.support_reverse,List.mem_reverse] using hvF,
        by simpa only [M.reverse (C.adj_sub f),Walk.support_reverse,List.mem_reverse] using notOnOther (C.adj_sub f) hne⟩
  have hlz : M.branch u' ≠ l := fun h => hl ((hzu'.trans h) ▸ hzE)
  have hxB : x ≠ M.branch b := by
    intro h
    exact hePath.ne_of_mem_support_of_append hxy
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl ((Walk.mem_support_append_iff _ _).mpr (Or.inr S₁.start_mem_support))))
      (h.symm ▸ S₃.end_mem_support) rfl
  have hyA : y ≠ M.branch a := by
    intro h
    exact hePath.of_append_left.ne_of_mem_support_of_append hka.symm
      ((S₀.append S₁).start_mem_support) (h ▸ S₂.end_mem_support) rfl
  have hlv : l ≠ v := Ne.symm hvl
  have hcZ : CyclicFour (M.image C) (M.branch u') k v l := hzu' ▸ htCyc
  refine Or.inr ?_
  rcases hEnd with ha | hb
  · subst u'
    have hzX : z = x := hz.resolve_right (fun h => hyA (h.symm.trans hzu'))
    have hxa : x = M.branch a := hzX.symm.trans hzu'
    have hbo : b ≠ o := by
      intro h
      subst o
      exact hvE ho
    refine ⟨a,endpoint_on_adjacent_segment M hc (C.adj_sub e) fo hbo (hdeg a)
      (S₀.append S₁) S₂ S₃ hSeg hka.symm hky hlz hlv hok ho hcZ (p.reverse.copy rfl hxa) q s
      ?_ hq.1 hs ?_ hwS ?_ hsD ?_ hqS hsS ?_⟩
    · simpa only [Walk.isPath_copy] using hp.1.reverse
    · simpa only [Walk.support_copy,Walk.support_reverse,List.mem_reverse] using hw
    · simpa only [Walk.support_copy,Walk.support_reverse,List.disjoint_reverse_left] using hd
    · intro t ht htS
      exact ((hpS t (by simpa only [Walk.support_copy,Walk.support_reverse,List.mem_reverse] using ht) htS).imp
        (fun h => h.trans hxa) id).symm
    · intro t ht htP
      exact hsP t ht (by simpa only [Walk.support_copy,Walk.support_reverse,List.mem_reverse] using htP)
  · subst u'
    have hzY : z = y := hz.resolve_left (fun h => hxB (h.symm.trans hzu'))
    have hyb : y = M.branch b := hzY.symm.trans hzu'
    have hao : a ≠ o := by
      intro h
      subst o
      exact hvE (by simpa only [M.reverse (C.adj_sub e),Walk.support_reverse,List.mem_reverse] using ho)
    have hSeg' : ((S₃.reverse.append S₂.reverse).append S₁.reverse).append S₀.reverse = M.path (C.adj_sub e.symm) := by
      rw [M.reverse (C.adj_sub e),← hSeg]
      simp only [Walk.reverse_append,← Walk.append_assoc]
    refine ⟨b,endpoint_on_adjacent_segment M hc (C.adj_sub e.symm) fo hao (hdeg b)
      (S₃.reverse.append S₂.reverse) S₁.reverse S₀.reverse hSeg' hkb.symm hkx hlz hlv hok ho hcZ
      (p.copy rfl hyb) q s ?_ hq.1 hs ?_ hwS ?_ hsD ?_ hqS hsS ?_⟩
    · simpa only [Walk.isPath_copy] using hp.1
    · simpa only [Walk.support_copy] using hw
    · simpa only [Walk.support_copy] using hd
    · intro t ht htS
      exact (hpS t (by simpa only [Walk.support_copy] using ht) htS).imp id (fun h => h.trans hyb)
    · intro t ht htP
      exact hsP t ht (by simpa only [Walk.support_copy] using htP)

/-- A cross with exactly three successive feet on one segment yields a
weakly free cross or a tripod unless it already gives a split or cubic twin. -/
theorem normalise_cross_at_segment [Finite U] [Finite V] (M : Subdivision F G)
    {C : F.Subgraph} (hc : IsCircuit C) (hdeg : ∀ a : U, 3 ≤ (F.neighborSet a).ncard)
    {r₀ : V} (R : G.Walk r₀ r₀) (hR : R.IsCycle) (hRC : R.toSubgraph = M.image C)
    {a b : U} (e : C.Adj a b) {x k y l : V}
    (S₀ : G.Walk (M.branch a) x) (S₁ : G.Walk x k) (S₂ : G.Walk k y) (S₃ : G.Walk y (M.branch b))
    (hSeg : ((S₀.append S₁).append S₂).append S₃ = M.path (C.adj_sub e))
    (p : G.Walk x y) (q : G.Walk k l) (hcross : HP25.IsCrossing G R.support.dropLast p q)
    (hxy : x ≠ y) (hl : l ∉ (M.path (C.adj_sub e)).support)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = y)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = k ∨ t = l)
    {B D : G.Subgraph} (hB : M.RigidBridge B) (hD : IsBridge (M.image ⊤) D)
    (hFace : B.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts)
    (hpB : p.toSubgraph ≤ B) (hqD : q.toSubgraph ≤ D)
    (hInterval : ∀ i j : ℕ, R.support.dropLast[i]? = some x → R.support.dropLast[j]? = some y →
      ∀ m z, i ≤ m → m ≤ j → R.support.dropLast[m]? = some z → z ∈ (M.path (C.adj_sub e)).support) :
    M.HasCleanWeaklyFreeCross C ∨ Nonempty (M.Tripod) ∨ ∃ a : U,
      (∃ S : Split F a, IsMinor S.graph G) ∨
        (F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G := by
  classical
  let E := M.path (C.adj_sub e)
  let T := R.support.dropLast
  obtain ⟨⟨i,j,k',l',hij,hjk,hkl,hi,hj,hk',hl'⟩,hp,hq,hd⟩ := hcross
  have hIn (t : V) (ht : t ∈ T) : t ∈ (M.image C).verts := hRC ▸
    (Walk.mem_verts_toSubgraph R).mpr (List.mem_of_mem_dropLast ht)
  have hTop {t : V} (ht : t ∈ (M.image C).verts) : t ∈ (M.image ⊤).verts := by
    rcases ht with ⟨u,_,rfl⟩ | ⟨u,v,h,ht⟩
    · exact Or.inl ⟨u,trivial,rfl⟩
    · exact Or.inr ⟨u,v,C.adj_sub h,ht⟩
  have hx : x ∈ E.support := hInterval i k' hi hk' i x le_rfl (hij.trans hjk).le hi
  have hy : y ∈ E.support := hInterval i k' hi hk' k' y (hij.trans hjk).le le_rfl hk'
  have hk : k ∈ E.support := hInterval i k' hi hk' j k hij.le hjk.le hj
  have hlS : l ∈ (M.image ⊤).verts := hTop (hIn l hq.2.2.1)
  have hkx : k ≠ x := fun h => hd p.start_mem_support (h ▸ q.start_mem_support)
  have hky : k ≠ y := fun h => hd p.end_mem_support (h ▸ q.start_mem_support)
  have hkl' : k ≠ l := fun h => hl (h ▸ hk)
  have hePath : (((S₀.append S₁).append S₂).append S₃).IsPath := hSeg.symm ▸ M.isPath (C.adj_sub e)
  by_cases hBD : B = D
  · subst D
    obtain ⟨w,v,hw,hv,s,hs,hsOff,hsP,hsQ⟩ := exists_cross_arm_of_same_bridge hB.1 p q hpB hqD
      hxy hkl' (Or.inr ⟨a,b,C.adj_sub e,hk⟩)
      (IsBridge.snd_off_of_rigid_segment_leg M hB (C.adj_sub e) p hxy hpB hx hy hpS)
    exact Or.inr (Or.inl (tripod_of_arm M (C.adj_sub e) S₀ S₁ S₂ S₃ hSeg p q s hp.1 hq.1 hs hd hw hv
      hpS hqS (fun t ht htS => ((hsOff t ht).2 htS).elim) hsP hsQ hlS hl))
  obtain ⟨w,v,hw,hwS,_,hvC,hvE,s,hs,hsP,hsS,hsQ⟩ := M.exists_cross_arm_of_distinct_bridges
    hB hD hBD hFace (C.adj_sub e) p q hxy hpB hqD hx hy hk hpS hqS
  by_cases hvl : v = l
  · subst v
    exact Or.inr (Or.inl (tripod_of_arm M (C.adj_sub e) S₀ S₁ S₂ S₃ hSeg p q s hp.1 hq.1 hs hd hw
      q.end_mem_support hpS hqS hsS hsP (fun t ht htq => (hsQ t ht htq).1) hlS hl))
  have hsD : s.support.Disjoint q.support := fun t ht htq => hvl (hsQ t ht htq).2
  exact (M.normalise_cross_with_off_segment_arm hc hdeg R hR hRC e S₀ S₁ S₂ S₃ hSeg p q
    ⟨⟨i,j,k',l',hij,hjk,hkl,hi,hj,hk',hl'⟩,hp,hq,hd⟩ hxy hl hpS hqS s hs hw hwS hvC hvE hvl hsP hsS hsD
    hInterval).imp id Or.inr

private theorem extend_clean_leg (M : Subdivision F G) {T : List V} {a b c d w v : V}
    (hTop : ∀ z ∈ T, z ∈ (M.image ⊤).verts)
    (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk w v)
    (hp : HP25.IsTPath G T p) (hpS : ∀ z ∈ p.support, z ∈ (M.image ⊤).verts → z = a ∨ z = b)
    (hd : p.support.Disjoint q.support) (hr : r.IsPath) (hrD : r.support.Disjoint q.support)
    (hw : w ∈ p.support) (hwS : w ∉ (M.image ⊤).verts) (hvT : v ∈ T)
    (hrP : ∀ z ∈ r.support, z ∈ p.support → z = w)
    (hrS : ∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = v) :
    ∃ (s : G.Walk a v) (B : G.Subgraph), HP25.IsTPath G T s ∧ s.support.Disjoint q.support ∧
      (∀ z ∈ s.support, z ∈ (M.image ⊤).verts → z = a ∨ z = v) ∧
      IsBridge (M.image ⊤) B ∧ s.toSubgraph ≤ B := by
  classical
  let s := (p.takeUntil w hw).append r
  obtain ⟨hs,hsSupp⟩ := path_with_cross_arm p hp hw (fun h => hwS (hTop w h)) hr hvT hrP
    (fun z hz ht => hrS z hz (hTop z ht))
  have hsClean : ∀ z ∈ s.support, z ∈ (M.image ⊤).verts → z = a ∨ z = v := by
    intro z hz hzS
    by_contra! hn
    have hzT : z ∈ T := (hsSupp z hz).elim
      (fun h => (hpS z h hzS).elim (fun h => h.symm ▸ hp.2.1) (fun h => h.symm ▸ hp.2.2.1))
      (fun h => (hrS z h hzS).symm ▸ hvT)
    exact (hs.2.2.2 z hz hn.1 hn.2).1 hzT
  obtain ⟨B,hBw,_⟩ := existsUnique_bridge_of_off_vertex (M.image ⊤) hwS
  have hw' : w ∈ s.support := (Walk.mem_support_append_iff _ _).mpr (Or.inr r.start_mem_support)
  exact ⟨s,B.val,hs,fun z hz hq => (hsSupp z hz).elim (fun h => hd h hq) (fun h => hrD h hq),
    hsClean,B.property,B.property.path_subset_of_internal s hw' hBw hwS hsClean hs.1
      (hTop a hp.2.1) (hTop v hvT)⟩

/-- If all four feet lie on the same initial segment of the traversal,
move a foot off the segment and use the resulting three-foot normalisation. -/
theorem normalise_cross_with_four_feet_on_segment [Finite U] [Finite V] (M : Subdivision F G)
    {C : F.Subgraph} (hc : IsCircuit C) (hdeg : ∀ a : U, 3 ≤ (F.neighborSet a).ncard)
    {r₀ : V} (R : G.Walk r₀ r₀) (hR : R.IsCycle) (hRC : R.toSubgraph = M.image C)
    {a b : U} (e : C.Adj a b) {x k y l : V}
    (S₀ : G.Walk (M.branch a) x) (S₁ : G.Walk x k) (S₂ : G.Walk k y)
    (S₃ : G.Walk y l) (S₄ : G.Walk l (M.branch b))
    (hSeg : (((S₀.append S₁).append S₂).append S₃).append S₄ = M.path (C.adj_sub e))
    (p : G.Walk x y) (q : G.Walk k l) (hcross : HP25.IsCrossing G R.support.dropLast p q)
    (hxy : x ≠ y) (hkl : k ≠ l)
    (hpS : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = y)
    (hqS : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = k ∨ t = l)
    {B D : G.Subgraph} (hB : M.RigidBridge B) (hD : M.RigidBridge D)
    (hFaceB : B.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts)
    (hFaceD : D.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts)
    (hpB : p.toSubgraph ≤ B) (hqD : q.toSubgraph ≤ D)
    (hInitial : ∀ i j : ℕ, i ≤ j → ∀ x y : V,
      R.support.dropLast[i]? = some x → R.support.dropLast[j]? = some y →
      y ∈ (M.path (C.adj_sub e)).support → x ∈ (M.path (C.adj_sub e)).support) :
    M.HasCleanWeaklyFreeCross C ∨ Nonempty (M.Tripod) ∨ ∃ a : U,
      (∃ S : Split F a, IsMinor S.graph G) ∨
        (F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G := by
  classical
  let E := M.path (C.adj_sub e)
  let T := R.support.dropLast
  obtain ⟨⟨i,j,k',l',hij,hjk,hkl',hi,hj,hk',hl'⟩,hp,hq,hd⟩ := hcross
  have hl : l ∈ E.support := by
    rw [show E = _ from hSeg.symm,Walk.mem_support_append_iff]
    exact Or.inr S₄.start_mem_support
  have hx : x ∈ E.support := hInitial i l' (hij.trans (hjk.trans hkl')).le x l hi hl' hl
  have hk : k ∈ E.support := hInitial j l' (hjk.trans hkl').le k l hj hl' hl
  have hy : y ∈ E.support := hInitial k' l' hkl'.le y l hk' hl' hl
  have hTop (t : V) (ht : t ∈ T) : t ∈ (M.image ⊤).verts := by
    have hh : t ∈ (M.image C).verts := hRC ▸
      (Walk.mem_verts_toSubgraph R).mpr (List.mem_of_mem_dropLast ht)
    rcases hh with ⟨u,_,rfl⟩ | ⟨u,v,h,ht⟩
    · exact Or.inl ⟨u,trivial,rfl⟩
    · exact Or.inr ⟨u,v,C.adj_sub h,ht⟩
  have harm : ∃ w v : V, (w ∈ p.support ∨ w ∈ q.support) ∧ w ∉ (M.image ⊤).verts ∧
      v ∈ (M.image C).verts ∧ v ∉ E.support ∧ ∃ r : G.Walk w v, r.IsPath ∧
      (∀ z ∈ r.support, z ∈ p.support ∨ z ∈ q.support → z = w) ∧
      ∀ z ∈ r.support, z ∈ (M.image ⊤).verts → z = v := by
    by_cases hBD : B = D
    · subst D
      obtain ⟨w,v,hw,hwS,hv,hvE,r,hr,hrMeet,hrS⟩ := M.exists_cross_arm_avoiding_other_leg hB
        (C.adj_sub e) p q hxy hpB hx hy hk hl hpS hqS
      exact ⟨w,v,hw,hwS,hFaceB hv,hvE,r,hr,hrMeet,hrS⟩
    · obtain ⟨w,v,hw,hwS,_,hvC,hvE,r,hr,hrP,hrS,hrQ⟩ := M.exists_cross_arm_of_distinct_bridges
        hB hD.1 hBD hFaceB (C.adj_sub e) p q hxy hpB hqD hx hy hk hpS hqS
      exact ⟨w,v,Or.inl hw,hwS,hvC,hvE,r,hr,fun z hz h => h.elim (hrP z hz)
        (fun ht => (hvE ((hrQ z hz ht).2.symm ▸ hl)).elim),hrS⟩
  obtain ⟨w,v,hw,hwS,hvC,hvE,r,hr,hrMeet,hrS⟩ := harm
  have hvT : v ∈ T := by
    have hV := cycleList_of_cycle_walk R hR (le_refl R.toSubgraph)
    have hm : v ∈ ({t | t ∈ R.support.dropLast} : Set V) := hV.2.1.symm ▸ hRC.symm ▸ hvC
    exact hm
  obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp hvT
  have hlm : l' < m := lt_of_not_ge (fun h => hvE (hInitial m l' h v l hm hl' hl))
  rcases hw with hw | hw
  · have hw' : w ∈ p.reverse.support := by simpa only [Walk.support_reverse,List.mem_reverse] using hw
    have hpS' : ∀ z ∈ p.reverse.support, z ∈ (M.image ⊤).verts → z = y ∨ z = x := by
      intro z hz h
      exact (hpS z (by simpa only [Walk.support_reverse,List.mem_reverse] using hz) h).symm
    obtain ⟨s,B',hs,hsD,hsS,hB',hsB'⟩ := extend_clean_leg M hTop p.reverse q r hp.reverse hpS'
      (by simpa only [Walk.support_reverse,List.disjoint_reverse_left] using hd) hr
      (fun z hz hzq => hd hw (hrMeet z hz (Or.inr hzq) ▸ hzq))
      hw' hwS hvT (fun z hz hzp => hrMeet z hz (Or.inl (by
        simpa only [Walk.support_reverse,List.mem_reverse] using hzp))) hrS
    exact M.normalise_cross_at_segment hc hdeg R hR hRC e (S₀.append S₁) S₂ S₃ S₄ hSeg q s
      ⟨⟨j,k',l',m,hjk,hkl',hlm,hj,hk',hl',hm⟩,hq,hs,hsD.symm⟩ hkl hvE
      hqS hsS hD hB' hFaceD hqD hsB'
      (fun i j _ hj m z _ hjm hm => hInitial m j hjm z l hm hj hl)
  · obtain ⟨s,D',hs,hsD,hsS,hD',hsD'⟩ := extend_clean_leg M hTop q p r hq hqS hd.symm hr
      (fun z hz hzp => hd (hrMeet z hz (Or.inl hzp) ▸ hzp) hw)
      hw hwS hvT (fun z hz hzq => hrMeet z hz (Or.inr hzq)) hrS
    have hSeg' : ((S₀.append S₁).append S₂).append (S₃.append S₄) = E := by
      rw [Walk.append_assoc]
      exact hSeg
    exact M.normalise_cross_at_segment hc hdeg R hR hRC e S₀ S₁ S₂ (S₃.append S₄) hSeg' p s
      ⟨⟨i,j,k',m,hij,hjk,hkl'.trans hlm,hi,hj,hk',hm⟩,hp,hs,hsD.symm⟩ hxy hvE
      hpS hsS hB hD' hFaceB hpB hsD'
      (fun i j _ hj m z _ hjm hm => hInitial m j hjm z y hm hj hy)

end Paper2.Surfaces.HegdeThomas.Subdivision
