module

public import Paper2.ExtKNTW18Leaps.TripodTunnel
public import Paper2.ExtKNTW18Leaps.StableStrip
public import Paper2.ExtKNTW18Leaps.StripRim
public import Paper2.ExtKNTW18Leaps.StripOrientation

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type}

private theorem no_long_chord {G : Graph V E} {n : ℕ} {r : Fin n → V}
    (h : ∀ i j, G.Adj (r i) (r j) → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    {a b c : V} (hsub : [a,b,c] <+ List.ofFn r) : ¬ G.Adj a c := by
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let j (t : Fin 3) : Fin n := Fin.cast (List.length_ofFn (f := r)) (f t)
  have compute (t : Fin 3) : (List.ofFn r).get (f t) = r (j t) := by
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  have hx : a = r (j 0) := (hf 0).trans (compute 0)
  have hy : c = r (j 2) := (hf 2).trans (compute 2)
  have hp : (j 0).val < (j 1).val := f.strictMono (by decide : (0 : Fin 3) < 1)
  have hq : (j 1).val < (j 2).val := f.strictMono (by decide : (1 : Fin 3) < 2)
  intro ha
  have he := (h (j 0) (j 2) (hx ▸ hy ▸ ha)).2
  omega

/-- A high-contact cross in a strip that retains its interior edges
gives either a two-contact cross or a tripod with an escape in the
whole society. The bordering bump may be listed in either direction. -/
theorem RimCross.two_contacts_or_global_tripod_escape
    {S T : Society V E} {X Y : Set V} {n m : ℕ}
    (R : OrderedLinkage S.G X Y n) (i : Fin n) (r : Fin m → V)
    (hr : Function.Injective r) (hrange : range r = range (R.vertex i)) {B : List V}
    (C : RimCross T.G (List.ofFn r ++ B))
    (hle : T.G ≤ S.G) (hc : S.IsKConnected 4)
    (hRim : T.Ω.IsOrbitList (List.ofFn r ++ B)) (hframe : R.frame ∩ V(T.G) = T.Ω.bar)
    (hlink : ∀ e x y, S.G.IsLink e x y → x ∈ V(T.G) \ T.Ω.bar → T.G.IsLink e x y)
    (hFG : R.frame ⊆ V(S.G)) (hbar : S.Ω.bar ⊆ R.frame)
    (hbarRail : ∀ i, r i ∈ S.Ω.bar → i.val = 0 ∨ i.val + 1 = m)
    (hstable : V(S.G) \ R.frame ⊆ R.StableOutside)
    (hchord : ∀ i j, S.G.Adj (r i) (r j) → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (hcount : 3 ≤ ((V(C.P) ∪ V(C.Q)) ∩ range r).ncard) :
    (∃ D : RimCross T.G (List.ofFn r ++ B), [D.a,D.b] <+ List.ofFn r ∧ [D.c,D.d] <+ B) ∨
      ∃ (y z : V) (K : TripodPath S.G y z) (U : FrameTripod S.G R.frame r y z K),
        z ∈ B ∧ (y ∈ R.frame → y = z) ∧ Nonempty U.Escape := by
  have hI : ({x | x ∈ List.ofFn r} : Set V) = range r := Set.ext fun _ => List.mem_ofFn
  have hd (x : V) (hx : x ∈ V(T.G)) : x ∈ R.frame ↔ x ∈ List.ofFn r ++ B := by
    constructor
    · intro h
      exact (show x ∈ {z | z ∈ List.ofFn r ++ B} from hRim.2.2.1.symm ▸ hframe ▸ ⟨h,hx⟩)
    · intro h
      exact ((hframe.symm ▸ hRim.2.2.1 ▸
        (show x ∈ {z | z ∈ List.ofFn r ++ B} from h)) : x ∈ R.frame ∩ V(T.G)).1
  have hkeep : ∀ e x y, S.G.IsLink e x y →
      x ∈ V(T.G) \ {v | v ∈ List.ofFn r ++ B} → T.G.IsLink e x y := by
    intro e x y h hx
    exact hlink e x y h (hRim.2.2.1 ▸ hx)
  have same (x : V) (hx : x ∈ List.ofFn r) (y : V) (hy : y ∈ List.ofFn r) :
      R.SameClass x y := Or.inr ⟨i, (hI.trans hrange) ▸ hx, (hI.trans hrange) ▸ hy⟩
  rcases C.two_contacts_or_tripod_of_closed_strip R hle hd hkeep same hstable
    (fun a b c habc hadj => no_long_chord hchord habc (hadj.mono hle)) hRim.1
    (hI.symm ▸ hcount) with h | ⟨D, hD, hz, J, x, y, hJ, hJP, hJQ, hxa, hxc, hyb, hJf⟩
  · exact Or.inl h
  apply Or.inr
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hD
  let j (t : Fin 3) : Fin m := Fin.cast (List.length_ofFn (f := r)) (f t)
  have compute (t : Fin 3) : (List.ofFn r).get (f t) = r (j t) := by
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  have ha : D.a = r (j 0) := (hf 0).trans (compute 0)
  have hb : D.b = r (j 1) := (hf 1).trans (compute 1)
  have hcc : D.c = r (j 2) := (hf 2).trans (compute 2)
  have h₀₁ : j 0 < j 1 := f.strictMono (by decide : (0 : Fin 3) < 1)
  have h₁₂ : j 1 < j 2 := f.strictMono (by decide : (1 : Fin 3) < 2)
  have hx : x ∈ V(D.P) :=
    (show x ∈ V(J) ∩ V(D.P) from hJP.symm ▸ mem_singleton x).2
  have hy : y ∈ V(D.Q) :=
    (show y ∈ V(J) ∩ V(D.Q) from hJQ.symm ▸ mem_singleton y).2
  have Pclean (w : V) (hw : w ∈ V(D.P)) (hf : w ∈ R.frame) : w = D.a ∨ w = D.c :=
    D.cleanP ⟨hw,(hd w (D.pathP.le.vertexSet_mono hw)).mp hf⟩
  have Qclean (w : V) (hw : w ∈ V(D.Q)) (hf : w ∈ R.frame) : w = D.b ∨ w = D.d :=
    D.cleanQ ⟨hw,(hd w (D.pathQ.le.vertexSet_mono hw)).mp hf⟩
  obtain ⟨K,⟨U⟩,hyF⟩ := FrameTripod.exists_of_cross_paths h₀₁ h₁₂
    ⟨D.P,ha ▸ hcc ▸ D.pathP.mono hle⟩ ⟨D.Q,hb ▸ D.pathQ.mono hle⟩ ⟨J,hJ.mono hle⟩
    hx hy (fun h => (Pclean x hx h).elim hxa hxc) (hb ▸ hyb) D.disjoint
    (fun w hw h => show w ∈ ({x} : Set V) from hJP ▸ ⟨h,hw⟩)
    (fun w hw h => show w ∈ ({y} : Set V) from hJQ ▸ ⟨h,hw⟩)
    (fun w hw hf => ha ▸ hcc ▸ Pclean w hw hf) (fun w hw hf => hb ▸ Qclean w hw hf)
    (fun w hw hf => hJf ⟨hw,(hd w (hJ.le.vertexSet_mono hw)).mp hf⟩)
  have hrF : range r ⊆ R.frame := fun t ht => Or.inr (mem_iUnion.mpr ⟨i,hrange ▸ ht⟩)
  have stable_exit (w : V) (hw : w ∈ V(S.G)) (hwF : w ∉ R.frame) :
      ∃ a ∈ R.frame \ range r, ∃ W : GraphWalk S.G w a, ∀ v ∈ W.support, v ∈ R.frame → v = a := by
    obtain ⟨a,b,ha,hb,hne⟩ := hstable ⟨hw,hwF⟩
    have off_rail : ∃ a ∉ range r, R.Attaches w a := by
      by_cases ha' : a ∈ range r
      · exact ⟨b, fun hb' => hne (Or.inr ⟨i,hrange ▸ ha',hrange ▸ hb'⟩),hb⟩
      · exact ⟨a,ha',ha⟩
    obtain ⟨a,ha,hFa,u,W,hW,e,he⟩ := off_rail
    refine ⟨a,⟨hFa,ha⟩, W.append (.cons he (.nil he.right_mem)), fun v hv hF => ?_⟩
    rcases (GraphWalk.mem_support_append W _).mp hv with h | h
    · exact (hW v h hF).elim
    · change v ∈ [u,a] at h
      rcases (List.mem_cons.mp h) with h | h
      · exact (hW u W.end_mem_support (h ▸ hF)).elim
      · exact List.mem_singleton.mp h
  have hzRail : D.d ∉ range r := fun h =>
    (List.nodup_append.mp hRim.1).2.2 _ (List.mem_ofFn.mpr h) _ hz rfl
  obtain ⟨v,K,U,hv,E⟩ := U.exists_escape hc hr hrF hFG hbar hbarRail hchord
    stable_exit hyF hzRail
  exact ⟨v,D.d,K,U,hz,hv,E⟩

private theorem pair_sublist_of_spoke_order {n : ℕ} {r : Fin n → V}
    {p q : Fin n} (hpq : p < q) : [r p,r q] <+ List.ofFn r := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  let m (i : Fin 2) : Fin n := ![p,q] i
  have hm : StrictMono m := by
    intro a b hab
    have h : a.val < b.val := hab
    have ha : a = 0 := Fin.ext (by have := b.isLt; change a.val = 0; omega)
    have hb : b = 1 := Fin.ext (by have := b.isLt; change b.val = 1; omega)
    subst a b
    exact hpq
  refine ⟨OrderEmbedding.ofStrictMono (fun i => Fin.cast (List.length_ofFn (f := r)).symm (m i))
    (fun a b hab => show m a < m b from hm hab), fun i => ?_⟩
  fin_cases i <;> simp [List.get_eq_getElem,m]

private theorem FrameTripod.ExitPair.rimCross {G : Graph V E} {F : Set V}
    {n : ℕ} {r : Fin n → V} {z v : V} (P : FrameTripod.ExitPair G F r z v) {B : List V}
    (hB : [z,v] <+ B) (hF : {x | x ∈ List.ofFn r ++ B} ⊆ F) :
    ∃ C : RimCross G (List.ofFn r ++ B), [C.a,C.b] <+ List.ofFn r ∧ [C.c,C.d] <+ B ∧
      (V(C.P) ∪ V(C.Q)) ∩ F ⊆ {x | x ∈ List.ofFn r ++ B} := by
  have hA := pair_sublist_of_spoke_order (r := r) P.pq
  refine ⟨⟨P.first.val,P.second.val,r P.p,r P.q,z,v,P.first.property,P.second.property,
    P.disjoint,hA.append hB,
    (fun w hw => P.cleanFirst w hw.1 (hF hw.2)),
    (fun w hw => P.cleanSecond w hw.1 (hF hw.2))⟩,hA,hB,?_⟩
  rintro w ⟨(hw | hw),hf⟩
  · rcases P.cleanFirst w hw hf with rfl | rfl
    · exact List.mem_append_left _ (List.mem_ofFn.mpr (mem_range_self P.p))
    · exact List.mem_append_right _ (hB.subset (by simp))
  · rcases P.cleanSecond w hw hf with rfl | rfl
    · exact List.mem_append_left _ (List.mem_ofFn.mpr (mem_range_self P.q))
    · exact List.mem_append_right _ (hB.subset (by simp))

/-- A tripod escape within the same strip supplies another cross with
only two contacts on the rail. Otherwise the escape starts on the
sheltered interval and the two legs leave on opposite sides. -/
theorem FrameTripod.Escape.cross_or_opposite_tunnel
    {G : Graph V E} {A B : Set V} {n m : ℕ}
    {R : OrderedLinkage G A B n} (K : R.RegionBounds) {j : Fin n} {r : Fin m → V}
    (hr : Function.Injective r) (hrF : range r ⊆ R.frame)
    (hrank : ∀ t, K.lower (r t) = j.castSucc ∧ K.upper (r t) = j.succ)
    (hclass : ∀ t x, x ∉ range r → ¬ R.SameClass (r t) x)
    {i : Fin (n + 1)} (hi : i = j.castSucc ∨ i = j.succ) {B' : List V}
    (hRim : K.rim i = {x | x ∈ List.ofFn r ++ B'})
    (hnd : (List.ofFn r ++ B').Nodup)
    {y z : V} {L : TripodPath G y z} {T : FrameTripod G R.frame r y z L}
    (X : T.Escape) (hyF : y ∈ R.frame → y = z) (hz : z ∈ B') :
    (∃ C : RimCross G (List.ofFn r ++ B'), [C.a,C.b] <+ List.ofFn r ∧ [C.c,C.d] <+ B' ∧
      (V(C.P) ∪ V(C.Q)) ∩ R.frame ⊆ {x | x ∈ List.ofFn r ++ B'}) ∨
      Nonempty (FrameTripod.Tunnel G R.frame r z X.v) ∧
        ((K.upper z ≤ j.castSucc ∧ j.castSucc < K.lower X.v) ∨
          (K.upper X.v ≤ j.castSucc ∧ j.castSucc < K.lower z)) := by
  have hf : {x | x ∈ List.ofFn r ++ B'} ⊆ R.frame := fun _ h => (hRim.symm ▸ h : _ ∈ K.rim i).1
  have hzR : z ∈ K.rim i := hRim.symm ▸
    (show z ∈ {x | x ∈ List.ofFn r ++ B'} from List.mem_append_right _ hz)
  have hzrail : z ∉ range r := fun h =>
    (List.nodup_append.mp hnd).2.2 _ (List.mem_ofFn.mpr h) _ hz rfl
  obtain ⟨⟨P⟩,⟨Q⟩⟩ := X.exitPairs hr hrF hyF
  by_cases hVr : X.v ∈ K.rim i
  · apply Or.inl
    have hVr' : X.v ∈ {x | x ∈ List.ofFn r ++ B'} := hRim ▸ hVr
    have hvB := (List.mem_append.mp hVr').resolve_left
      (fun h => X.target.2 (List.mem_ofFn.mp h))
    have hne : z ≠ X.v := fun h =>
      disjoint_left.mp X.legDisjoint X.path.property.right_mem (h ▸ L.property.right_mem)
    exact (pair_sublist_or_swap hz hvB hne).elim (fun h => P.rimCross h hf) (fun h => Q.rimCross h hf)
  have hP : R.Bridge (r P.q) X.v := ⟨P.second.val,P.second.property,
    fun w hw h₁ h₂ h => (P.cleanSecond w hw h).elim h₁ h₂⟩
  have hxF := X.target.1
  have ⟨hV₀,hV₁⟩ := K.bridge _ (hrF (mem_range_self P.q)) X.v hxF hP
  rw [(hrank P.q).1] at hV₀
  rw [(hrank P.q).2] at hV₁
  have next : j.castSucc ≤ j.succ := by change j.val ≤ j.val + 1; omega
  have cannot_both {x : V} (hx : x ∉ range r) (h₀ : x ∈ K.rim j.castSucc)
      (h₁ : x ∈ K.rim j.succ) : False := by
    have h₀' : j.castSucc ∈ Icc (K.lower (r P.q)) (K.upper (r P.q)) := by
      rw [(hrank P.q).1,(hrank P.q).2]
      exact ⟨le_rfl,next⟩
    have h₁' : j.succ ∈ Icc (K.lower (r P.q)) (K.upper (r P.q)) := by
      rw [(hrank P.q).1,(hrank P.q).2]
      exact ⟨next,le_rfl⟩
    have e := K.unique _ (hrF (mem_range_self P.q)) _ h₀.1 (hclass P.q x hx) _ _ h₀' h₀.2 h₁' h₁.2
    have he : j.val = j.val + 1 := congrArg Fin.val e
    omega
  have before {x : V} (hx : x ∉ range r) (h : x ∈ K.rim j.castSucc) : K.upper x ≤ j.castSucc := by
    by_contra! hn
    have ht : j.succ ≤ K.upper x := by
      have h' : j.val < (K.upper x).val := hn
      change j.val + 1 ≤ (K.upper x).val
      omega
    exact cannot_both hx h ⟨h.1,h.2.1.trans next,ht⟩
  have after {x : V} (hx : x ∉ range r) (h : x ∈ K.rim j.succ) : j.castSucc < K.lower x := by
    by_contra! hn
    exact cannot_both hx ⟨h.1,hn,next.trans h.2.2⟩ h
  have sides : (K.upper z ≤ j.castSucc ∧ j.castSucc < K.lower X.v) ∨
      (K.upper X.v ≤ j.castSucc ∧ j.castSucc < K.lower z) := by
    rcases hi with rfl | rfl
    · have hlate : j.castSucc < K.lower X.v :=
        lt_of_not_ge (fun h => hVr ⟨hxF,h,hV₀⟩)
      exact Or.inl ⟨before hzrail hzR,hlate⟩
    · have hearly : K.upper X.v ≤ j.castSucc := by
        by_contra! hn
        have ht : j.succ ≤ K.upper X.v := by
          have h' : j.val < (K.upper X.v).val := hn
          change j.val + 1 ≤ (K.upper X.v).val
          omega
        exact hVr ⟨hxF,hV₁,ht⟩
      exact Or.inr ⟨hearly,after hzrail hzR⟩
  rcases X.source with ⟨hbody,huF⟩ | ⟨t,hat,htc,ht⟩
  · obtain ⟨D,hD⟩ := X.path_between_exits hyF hbody huF
    have ⟨h₁,h₂⟩ := K.bridge z hzR.1 X.v hxF
      ⟨D.val,D.property,fun w hw ha hb h => (hD w hw h).elim ha hb⟩
    exact (sides.elim (fun h => (h.1.trans_lt h.2).not_ge h₂)
      (fun h => (h.1.trans_lt h.2).not_ge h₁)).elim
  · exact Or.inr ⟨X.tunnel hr hrF hyF hat htc ht,sides⟩

private theorem RimCross.contacts_subset_of_frame {G : Graph V E} {I : List V}
    (C : RimCross G I) {F : Set V}
    (h : (V(C.P) ∪ V(C.Q)) ∩ F ⊆ {x | x ∈ I}) :
    (V(C.P) ∪ V(C.Q)) ∩ F ⊆ {x | x ∈ [C.a,C.b,C.c,C.d]} := by
  rintro x ⟨hx,hF⟩
  have hI := h ⟨hx,hF⟩
  rcases hx with hx | hx
  · rcases C.cleanP ⟨hx,hI⟩ with rfl | rfl <;> simp
  · rcases C.cleanQ ⟨hx,hI⟩ with rfl | rfl <;> simp

private theorem RimCross.contact_bound_after_reduction
    {G : Graph V E} {I B : List V} (C : RimCross G (I ++ B)) {F Y : Set V}
    (h : (V(C.P) ∪ V(C.Q)) ∩ F ⊆ {x | x ∈ I ++ B})
    (hI : [C.a,C.b] <+ I) (hB : [C.c,C.d] <+ B) (hY : Y ⊆ F)
    (hd : Disjoint Y {x | x ∈ I} ∨ Disjoint Y {x | x ∈ B}) :
    ((V(C.P) ∪ V(C.Q)) ∩ Y).ncard ≤ 2 := by
  have he := C.contacts_subset_of_frame h
  have count_pair {a b : V} (h : (V(C.P) ∪ V(C.Q)) ∩ Y ⊆ {a,b}) :
      ((V(C.P) ∪ V(C.Q)) ∩ Y).ncard ≤ 2 := by
    have hc := Set.ncard_le_ncard h ((Set.finite_singleton b).insert a)
    by_cases e : a = b
    · subst b
      exact hc.trans (by simp)
    · exact hc.trans (le_of_eq (Set.ncard_pair e))
  rcases hd with hd | hd
  · apply count_pair (a := C.c) (b := C.d)
    rintro x ⟨hx,hxY⟩
    have he' := he ⟨hx,hY hxY⟩
    have hnot : x ∉ I := disjoint_left.mp hd hxY
    simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · exact (hnot (hI.subset (by simp))).elim
    · exact (hnot (hI.subset (by simp))).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · apply count_pair (a := C.a) (b := C.b)
    rintro x ⟨hx,hxY⟩
    have he' := he ⟨hx,hY hxY⟩
    have hnot : x ∉ B := disjoint_left.mp hd hxY
    simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hnot (hB.subset (by simp))).elim
    · exact (hnot (hB.subset (by simp))).elim

/-- A stable ordinary transaction with no jump has a low-contact strip
cross or an opposite-sided tunnel whenever its society is nonrural.
All frame contacts of the cross occur on its strip rim. The tunnel
keeps the two exact strip rims of its exterior endpoints. -/
theorem exists_low_contact_cross_or_tunnel_of_not_rural
    {S : Society V E} {A B : Set V} {n : ℕ}
    (R : OrderedLinkage S.G A B n) (P : Fin n → Graph V E) (u v : Fin n → V)
    (hn : n ≠ 0) (hc : S.IsKConnected 4) (hp : ∀ j, IsBump S (P j) (u j) (v j))
    (hdis : Pairwise fun i j => Disjoint V(P i) V(P j))
    (horder : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    (hjump : ∀ i (Q : Graph V E) (a b : V), IsGraphPathWithEnds S.G Q a b →
      Disjoint V(Q) V(P i) → a ∈ S.Ω.interval (v i) (u i) → b ∈ S.Ω.interval (u i) (v i) → False)
    (hRbar : A ∪ B = S.Ω.bar)
    (hframe : R.frame = S.Ω.bar ∪ ⋃ j, V(P j))
    (hlist : ∀ j, (pathWalkTS (hp j).1.1.symm).support = List.ofFn (R.vertex j))
    (hstable : V(S.G) \ R.frame ⊆ R.StableOutside)
    (hchord : ∀ i (p q : Fin (R.length i + 1)), S.G.Adj (R.vertex i p) (R.vertex i q) →
      p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1)
    (hnr : ¬ S.IsRuralSociety) :
    (∃ (i : Fin (n + 1)) (C : RimCross S.G (stripOrbit hp i)),
      (stripOrbit hp i).Nodup ∧
      (V(C.P) ∪ V(C.Q)) ∩ R.frame ⊆ {x | x ∈ stripOrbit hp i} ∧
      (∀ j, ((V(C.P) ∪ V(C.Q)) ∩ V(P j)).ncard ≤ 2) ∧
      ∀ j, i ≠ j.castSucc → i ≠ j.succ → Disjoint (V(C.P) ∪ V(C.Q)) V(P j)) ∨
      ∃ (i : Fin (n + 1)) (j : Fin n) (z w : V),
        (i = j.castSucc ∨ i = j.succ) ∧ z ∉ V(P j) ∧ w ∉ V(P j) ∧
        Nonempty (FrameTripod.Tunnel S.G R.frame (stripSpoke R i j) z w) ∧
        ((z ∈ stripOrbit hp j.castSucc ∧ w ∈ stripOrbit hp j.succ) ∨
         (w ∈ stripOrbit hp j.castSucc ∧ z ∈ stripOrbit hp j.succ)) := by
  have hR (j : Fin n) : range (R.vertex j) = V(P j) := by
    rw [vertexSet_eq_support_pathWalkTS (hp j).1.1.symm,hlist j]
    exact Set.ext fun _ => List.mem_ofFn.symm
  obtain ⟨K,hKpath,hKbar⟩ := OrderedLinkage.exists_regionBounds_of_no_jump hRbar hR hp hdis horder hjump
  have hK (i) := K.rim_eq_stripOrbit hp hn hframe horder hKpath hKbar i
  have hbar : S.Ω.bar ⊆ R.frame := hframe.symm ▸ subset_union_left
  have hPath (j) : V(P j) ⊆ R.frame := fun _ h => hframe.symm ▸ Or.inr (mem_iUnion.mpr ⟨j,h⟩)
  have hFG : R.frame ⊆ V(S.G) := hframe.symm ▸ union_subset S.bar_subset
    (iUnion_subset fun j => (hp j).1.1.le.vertexSet_mono)
  obtain ⟨i,T,hT,_,hTbar,_,ho,hTdis,hTlink,X,Y,hcross⟩ :=
    exists_ordered_cross_in_closed_strip_of_not_rural S P u v hc hp hdis horder hjump hnr
  have hOrb := ho hn
  have hTF : R.frame ∩ V(T.G) = T.Ω.bar := by
    rw [hframe]
    exact strip_frame_inter_eq_rim hp hn hOrb hTbar hTdis
  have no_other (D : RimCross S.G (stripOrbit hp i))
      (hF : (V(D.P) ∪ V(D.Q)) ∩ R.frame ⊆ {x | x ∈ stripOrbit hp i})
      (j : Fin n) (h₀ : i ≠ j.castSucc) (h₁ : i ≠ j.succ) :
      Disjoint (V(D.P) ∪ V(D.Q)) V(P j) := by
    apply Set.disjoint_left.mpr
    intro x hx hj
    have hxR : x ∈ K.rim i := (hK i).symm ▸ hF ⟨hx,hPath j hj⟩
    have hband := hxR.2
    rw [(hKpath j x hj).1,(hKpath j x hj).2] at hband
    have hw₀ : j.val ≤ i.val := hband.1
    have hw₁ : i.val ≤ j.val + 1 := hband.2
    have hn₀ := Fin.val_ne_of_ne h₀
    have hn₁ := Fin.val_ne_of_ne h₁
    change i.val ≠ j.val at hn₀
    change i.val ≠ j.val + 1 at hn₁
    omega
  have lift (D : RimCross T.G (stripOrbit hp i)) :
      ∃ D' : RimCross S.G (stripOrbit hp i), D'.P = D.P ∧ D'.Q = D.Q ∧
        (V(D'.P) ∪ V(D'.Q)) ∩ R.frame ⊆ {x | x ∈ stripOrbit hp i} := by
    refine ⟨⟨D.P,D.Q,D.a,D.b,D.c,D.d,D.pathP.mono hT,D.pathQ.mono hT,D.disjoint,
      D.ordered,D.cleanP,D.cleanQ⟩,rfl,rfl,?_⟩
    rintro x ⟨hx,hxF⟩
    change x ∈ V(D.P) ∪ V(D.Q) at hx
    exact hOrb.2.2.1.symm ▸ hTF ▸
      ⟨hxF,hx.elim (fun h => D.pathP.le.vertexSet_mono h) (fun h => D.pathQ.le.vertexSet_mono h)⟩
  obtain ⟨C,_⟩ := RimCross.of_cross_in_orbit (G := T.G) le_rfl hOrb hcross
  by_cases hLow : ∀ j, ((V(C.P) ∪ V(C.Q)) ∩ V(P j)).ncard ≤ 2
  · obtain ⟨D,hP,hQ,hF⟩ := lift C
    exact Or.inl ⟨i,D,hOrb.1,hF,fun j => by simpa only [hP,hQ] using hLow j,no_other D hF⟩
  push Not at hLow
  obtain ⟨j,hCount⟩ := hLow
  have hi : i = j.castSucc ∨ i = j.succ := by
    by_contra! hh
    have hEmpty := disjoint_iff_inter_eq_empty.mp ((hTdis j hh.1 hh.2).mono_left
      (union_subset C.pathP.le.vertexSet_mono C.pathQ.le.vertexSet_mono))
    rw [hEmpty,ncard_empty] at hCount
    omega
  let r := stripSpoke R i j
  have hrange : range r = range (R.vertex j) := stripSpoke.range R i j
  have hRail : range r = V(P j) := hrange.trans (hR j)
  have hInject : Function.Injective (R.vertex j) :=
    List.nodup_ofFn.mp (hlist j ▸ isSimple_pathWalkTS (hp j).1.1.symm)
  have hri : Function.Injective r := stripSpoke.injective R i j hInject
  have hfr : range r ⊆ R.frame := fun x h => hPath j (hRail ▸ h)
  have hrank (t) : K.lower (r t) = j.castSucc ∧ K.upper (r t) = j.succ :=
    hKpath j _ (hRail ▸ mem_range_self t)
  have hClass (t) (x : V) (hx : x ∉ range r) : ¬ R.SameClass (r t) x := by
    rintro (he | ⟨l,hl,hxl⟩)
    · exact hx (he ▸ mem_range_self t)
    · have e : l = j := by
        by_contra hne
        exact disjoint_left.mp (hdis hne) (hR l ▸ hl) (hRail ▸ mem_range_self t)
      exact hx (hrange.symm ▸ e ▸ hxl)
  have hRailBar (p) (hp' : r p ∈ S.Ω.bar) :
      p.val = 0 ∨ p.val + 1 = R.length j + 1 := stripSpoke.bar_at_ends R hRbar i j p hp'
  obtain ⟨J,hJ,hJset⟩ := exists_spoke_first_strip_orbit R hp hlist hOrb hi
  change T.Ω.IsOrbitList (List.ofFn r ++ J) at hJ
  change {x | x ∈ List.ofFn r ++ J} = {x | x ∈ stripOrbit hp i} at hJset
  obtain ⟨D,_,hDPQ⟩ := C.reorient hOrb hJ
  have same_paths {a b c d : Graph V E}
      (h : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) : V(a) ∪ V(b) = V(c) ∪ V(d) := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact union_comm ..
  have countD : 3 ≤ ((V(D.P) ∪ V(D.Q)) ∩ range r).ncard := by
    rw [same_paths hDPQ,hRail]
    exact hCount
  have low (E : RimCross S.G (List.ofFn r ++ J))
      (hA : [E.a,E.b] <+ List.ofFn r) (hB : [E.c,E.d] <+ J)
      (hF : (V(E.P) ∪ V(E.Q)) ∩ R.frame ⊆ {x | x ∈ List.ofFn r ++ J}) :
      ∃ D' : RimCross S.G (stripOrbit hp i),
        (V(D'.P) ∪ V(D'.Q)) ∩ R.frame ⊆ {x | x ∈ stripOrbit hp i} ∧
        (∀ l, ((V(D'.P) ∪ V(D'.Q)) ∩ V(P l)).ncard ≤ 2) ∧
        ∀ l, i ≠ l.castSucc → i ≠ l.succ → Disjoint (V(D'.P) ∪ V(D'.Q)) V(P l) := by
    obtain ⟨D',_,hDE⟩ := E.reorient hJ hOrb
    have he := same_paths hDE
    have hF' : (V(D'.P) ∪ V(D'.Q)) ∩ R.frame ⊆ {x | x ∈ stripOrbit hp i} := by
      rw [he,← hJset]
      exact hF
    refine ⟨D',hF',fun l => ?_,no_other D' hF'⟩
    rw [he]
    apply E.contact_bound_after_reduction hF hA hB (hPath l)
    by_cases e : l = j
    · subst l
      exact Or.inr (disjoint_left.mpr fun x hx hxJ =>
        (List.nodup_append.mp hJ.1).2.2 _
          (List.mem_ofFn.mpr (show x ∈ range r from hRail.symm ▸ hx)) _ hxJ rfl)
    · exact Or.inl (disjoint_left.mpr fun x hx hxJ =>
        disjoint_left.mp (hdis e) hx (hRail ▸ List.mem_ofFn.mp hxJ))
  have close_low (E : RimCross T.G (List.ofFn r ++ J))
      (hA : [E.a,E.b] <+ List.ofFn r) (hB : [E.c,E.d] <+ J) :
      ∃ D' : RimCross S.G (stripOrbit hp i),
        (V(D'.P) ∪ V(D'.Q)) ∩ R.frame ⊆ {x | x ∈ stripOrbit hp i} ∧
        (∀ l, ((V(D'.P) ∪ V(D'.Q)) ∩ V(P l)).ncard ≤ 2) ∧
        ∀ l, i ≠ l.castSucc → i ≠ l.succ → Disjoint (V(D'.P) ∪ V(D'.Q)) V(P l) := by
    let E' : RimCross S.G (List.ofFn r ++ J) :=
      ⟨E.P,E.Q,E.a,E.b,E.c,E.d,E.pathP.mono hT,E.pathQ.mono hT,E.disjoint,E.ordered,E.cleanP,E.cleanQ⟩
    apply low E' hA hB
    rintro x ⟨hx,hxF⟩
    change x ∈ V(E.P) ∪ V(E.Q) at hx
    exact hJ.2.2.1.symm ▸ hTF ▸
      ⟨hxF,hx.elim (fun h => E.pathP.le.vertexSet_mono h) (fun h => E.pathQ.le.vertexSet_mono h)⟩
  have hSpokeCh (p q) (h : S.G.Adj (r p) (r q)) :=
    stripSpoke.adjacent_indices R i j (hchord j) h
  rcases RimCross.two_contacts_or_global_tripod_escape R j r hri hrange D hT hc hJ hTF hTlink
    hFG hbar hRailBar hstable hSpokeCh countD with ⟨E,hA,hB⟩ | ⟨y,z,L,U,hz,hyF,⟨E⟩⟩
  · obtain ⟨D',hF,hC,hD⟩ := close_low E hA hB
    exact Or.inl ⟨i,D',hOrb.1,hF,hC,hD⟩
  have hOrbitR : K.rim i = {x | x ∈ List.ofFn r ++ J} := (hK i).trans hJset.symm
  rcases E.cross_or_opposite_tunnel K hri hfr hrank hClass hi hOrbitR hJ.1 hyF hz
    with ⟨C',hA,hB,hF⟩ | ⟨⟨Tu⟩,hs⟩
  · obtain ⟨D',hF',hC,hD⟩ := low C' hA hB hF
    exact Or.inl ⟨i,D',hOrb.1,hF',hC,hD⟩
  have hzF : z ∈ R.frame := (hOrbitR.symm ▸
    (show z ∈ {x | x ∈ List.ofFn r ++ J} from List.mem_append_right _ hz) : z ∈ K.rim i).1
  have leg_bounds {x : V} {t : Fin (R.length j + 1)} (hf : x ∈ R.frame)
      (Q : TripodPath S.G (r t) x) (h : ∀ w ∈ V(Q.val), w ∈ R.frame → w = r t ∨ w = x) :
      j.castSucc ≤ K.upper x ∧ K.lower x ≤ j.succ := by
    have hb := K.bridge _ (hfr (mem_range_self t)) x hf
      ⟨Q.val,Q.property,fun w hw ha hb hf => (h w hw hf).elim ha hb⟩
    rwa [(hrank t).1,(hrank t).2] at hb
  have hzB := leg_bounds hzF Tu.firstLeg Tu.cleanFirst
  have hvB := leg_bounds E.target.1 Tu.secondLeg Tu.cleanSecond
  have outside {x : V} (hf : x ∈ R.frame) (h : K.upper x ≤ j.castSucc)
      (h' : j.castSucc ≤ K.upper x) : x ∈ stripOrbit hp j.castSucc := by
    have hu : K.upper x = j.castSucc := le_antisymm h h'
    have hm : x ∈ K.rim j.castSucc := ⟨hf,hu ▸ K.nonempty x hf,h'⟩
    exact (show x ∈ {w | w ∈ stripOrbit hp j.castSucc} from hK j.castSucc ▸ hm)
  have inside {x : V} (hf : x ∈ R.frame) (h : j.castSucc < K.lower x)
      (h' : K.lower x ≤ j.succ) : x ∈ stripOrbit hp j.succ := by
    have hl : j.succ ≤ K.lower x := by
      have hn' : j.val < (K.lower x).val := h
      change j.val + 1 ≤ (K.lower x).val
      omega
    have hl' : K.lower x = j.succ := le_antisymm h' hl
    have hm : x ∈ K.rim j.succ := ⟨hf,h',hl' ▸ K.nonempty x hf⟩
    exact (show x ∈ {w | w ∈ stripOrbit hp j.succ} from hK j.succ ▸ hm)
  refine Or.inr ⟨i,j,z,E.v,hi,?_,hRail ▸ E.target.2,⟨Tu⟩,?_⟩
  · intro hz'
    exact (List.nodup_append.mp hJ.1).2.2 _
      (List.mem_ofFn.mpr (show z ∈ range r from hRail.symm ▸ hz')) _ hz rfl
  · exact hs.imp
      (fun h => ⟨outside hzF h.1 hzB.1,inside E.target.1 h.2 hvB.2⟩)
      (fun h => ⟨outside E.target.1 h.1 hvB.1,inside hzF h.2 hzB.2⟩)
end Paper2.ExtKNTW18Leaps
