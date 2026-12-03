module

public import Paper2.ExtHT2018.MinorArms
public import Paper2.ExtHT2018.TreeCut
public import Paper2.ExtHT2018.FaceEscape
public import Paper2.ExtHT2018.BranchObstructions
public import Paper2.ExtHT2018.CubicTwin

/-! Repairing a three-separation around two vertices with the same
three neighbours, following Hegde–Thomas Lemma 4.6. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private def bagsOf (N : MinorModel F G) (Q : Set U) : Set V :=
  {x | ∃ q ∈ Q, x ∈ N.bag q}

private theorem connected_induce_image_of_le {B : Set V} {T : SimpleGraph B}
    (hle : T ≤ G.induce B) {L : Set B} (hL : (T.induce L).Connected) :
    (G.induce (Subtype.val '' L)).Connected := by
  let f : T.induce L →g G.induce (Subtype.val '' L) :=
    ⟨fun x => ⟨x.val.val,x.val,x.property,rfl⟩,fun {_ _} h => hle h⟩
  exact hL.map f (by rintro ⟨_,y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩)

private theorem move_contact_side {N : MinorModel F G} (P : MinorContacts N)
    {q p : U} (hqp : F.Adj q p) {L R : Set V}
    (hdis : Disjoint L R) (hpart : L ∪ R = N.bag q)
    (hL : (G.induce L).Connected) (hR : (G.induce R).Connected)
    (hlink : ∃ x ∈ L, ∃ y ∈ R, G.Adj x y)
    (hport : P.terminal hqp ∈ L)
    (hkeep : ∀ {w} (h : F.Adj q w), w ≠ p → P.terminal h ∈ R) :
    ∃ N' : MinorModel F G, N'.bag q = R ∧ N'.bag p = N.bag p ∪ L ∧
      ∀ i, i ≠ q → i ≠ p → N'.bag i = N.bag i := by
  classical
  let bag (i : U) := if i = q then R else if i = p then N.bag p ∪ L else N.bag i
  have hq : bag q = R := by simp [bag]
  have hp : bag p = N.bag p ∪ L := by simp [bag,hqp.ne.symm]
  have hother {i : U} (hiq : i ≠ q) (hip : i ≠ p) : bag i = N.bag i := by simp [bag,hiq,hip]
  have hgrow {i : U} (hiq : i ≠ q) : N.bag i ⊆ bag i := by
    by_cases hip : i = p
    · subst i
      exact hp.symm ▸ subset_union_left
    · exact (hother hiq hip).symm ▸ subset_rfl
  have hsubL : L ⊆ N.bag q := fun _ h => hpart ▸ Or.inl h
  have hsubR : R ⊆ N.bag q := fun _ h => hpart ▸ Or.inr h
  have hconn (i : U) : (G.induce (bag i)).Connected := by
    by_cases hiq : i = q
    · subst i
      exact hq.symm ▸ hR
    by_cases hip : i = p
    · subst i
      rw [hp]
      let s : N.bag p := ⟨P.terminal hqp.symm,P.mem_bag hqp.symm⟩
      let t : L := ⟨P.terminal hqp,hport⟩
      let i₁ := (G.induceHomOfLE (show N.bag p ⊆ N.bag p ∪ L from subset_union_left)).toHom
      let i₂ := (G.induceHomOfLE (show L ⊆ N.bag p ∪ L from subset_union_right)).toHom
      have hst : (G.induce (N.bag p ∪ L)).Adj (i₁ s) (i₂ t) := (P.adj hqp).symm
      rw [connected_iff_exists_forall_reachable]
      refine ⟨i₁ s,fun ⟨z,hz⟩ => ?_⟩
      rcases hz with hz | hz
      · exact ((N.connected p).preconnected s ⟨z,hz⟩).map i₁
      · exact hst.reachable.trans ((hL.preconnected t ⟨z,hz⟩).map i₂)
    exact (hother hiq hip).symm ▸ N.connected i
  have hd (i j : U) (hij : i ≠ j) : Disjoint (bag i) (bag j) := by
    by_cases hip : i = p
    · subst i
      rw [hp]
      by_cases hjq : j = q
      · subst j
        rw [hq]
        exact (N.disjoint hqp.ne.symm |>.mono_right hsubR).union_left hdis
      · rw [hother hjq hij.symm]
        exact (N.disjoint hij).union_left ((N.disjoint (Ne.symm hjq)).mono_left hsubL)
    by_cases hjp : j = p
    · subst j
      rw [hp]
      by_cases hiq : i = q
      · subst i
        rw [hq]
        exact ((N.disjoint hqp.ne).mono_left hsubR).union_right hdis.symm
      · rw [hother hiq hip]
        exact (N.disjoint hij).union_right ((N.disjoint hiq).mono_right hsubL)
    have hmon {k : U} (hkp : k ≠ p) : bag k ⊆ N.bag k := by
      by_cases hkq : k = q
      · subst k
        exact hq.symm ▸ hsubR
      · exact (hother hkq hkp).symm ▸ subset_rfl
    exact (N.disjoint hij).mono (hmon hip) (hmon hjp)
  have at_q {j : U} (h : F.Adj q j) :
      ∃ x ∈ bag q, ∃ y ∈ bag j, G.Adj x y := by
    by_cases hjp : j = p
    · subst j
      obtain ⟨x,hx,y,hy,he⟩ := hlink
      exact ⟨y,hq.symm ▸ hy,x,hp.symm ▸ Or.inr hx,he.symm⟩
    · exact ⟨P.terminal h,hq.symm ▸ hkeep h hjp,P.terminal h.symm,
        hgrow h.ne.symm (P.mem_bag h.symm),P.adj h⟩
  refine ⟨{bag := bag, connected := hconn, disjoint := hd, contact := ?_},hq,hp,fun _ => hother⟩
  intro a b h
  by_cases ha : a = q
  · subst a
    exact at_q h
  by_cases hb : b = q
  · subst b
    obtain ⟨x,hx,y,hy,he⟩ := at_q h.symm
    exact ⟨y,hy,x,hx,he.symm⟩
  obtain ⟨x,hx,y,hy,he⟩ := N.contact h
  exact ⟨x,hgrow ha hx,y,hgrow hb hy,he⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {G : SimpleGraph V}

/-- In a model minimising the vertices in the bags indexed by `Q`, a
branch tree with distinct contacts to two vertices outside `Q` can be
split with those contacts on opposite sides. -/
private theorem optimal_contact_coincides_or_split
    (N : MinorModel F G) (P : MinorContacts N) {Q : Set U}
    (hopt : ∀ N' : MinorModel F G, (bagsOf N Q).ncard ≤ (bagsOf N' Q).ncard)
    {q p₁ p₂ : U} (hq : q ∈ Q) (hp₁ : p₁ ∉ Q) (hp₂ : p₂ ∉ Q)
    (hq₁ : F.Adj q p₁) (hq₂ : F.Adj q p₂) :
    P.terminal hq₁ = P.terminal hq₂ ∨
      ∃ S : Split F q, p₁ ∈ S.first ∧ p₂ ∉ S.first ∧ IsMinor S.graph G := by
  classical
  by_cases he : P.terminal hq₁ = P.terminal hq₂
  · exact Or.inl he
  apply Or.inr
  obtain ⟨T,hTle,hT⟩ := (N.connected q).exists_isTree_le
  let x : N.bag q := ⟨P.terminal hq₁,P.mem_bag hq₁⟩
  let y : N.bag q := ⟨P.terminal hq₂,P.mem_bag hq₂⟩
  have hxy : x ≠ y := fun e => he (congrArg Subtype.val e)
  obtain ⟨L,hx,hy,hL,hR,z,hz,w,hw,hed,_⟩ :=
    exists_tree_cut hT (C := ({x} : Set (N.bag q))) (by simp) (by exact hxy.symm)
  let R := Lᶜ
  let A := Subtype.val '' L
  let B := Subtype.val '' R
  have hdis : Disjoint A B :=
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right
  have hpart : A ∪ B = N.bag q := by
    rw [← image_union,union_compl_self,image_univ]
    exact Subtype.range_coe
  have hconnA := connected_induce_image_of_le hTle hL
  have hconnB := connected_induce_image_of_le hTle hR
  have hlink : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b :=
    ⟨z.val,⟨z,hz,rfl⟩,w.val,⟨w,hw,rfl⟩,hTle hed⟩
  have hport₁ : P.terminal hq₁ ∈ A := ⟨x,hx rfl,rfl⟩
  have hport₂ : P.terminal hq₂ ∈ B := ⟨y,hy,rfl⟩
  have card_side {p : U} (hp : p ∉ Q) (hqp : F.Adj q p) {L R : Set V}
      (hd : Disjoint L R) (hcover : L ∪ R = N.bag q)
      (hL : (G.induce L).Connected) (hR : (G.induce R).Connected)
      (hlink : ∃ a ∈ L, ∃ b ∈ R, G.Adj a b) (hport : P.terminal hqp ∈ L) :
      2 ≤ (P.terminalSide q L).ncard := by
    by_contra! hsmall
    have hsmall' : (P.terminalSide q L).Subsingleton :=
      Set.ncard_le_one_iff_subsingleton.mp (by omega)
    have hmem : p ∈ P.terminalSide q L := ⟨hqp,hport⟩
    have hkeep {i : U} (hqi : F.Adj q i) (hi : i ≠ p) : P.terminal hqi ∈ R := by
      have hm : P.terminal hqi ∈ L ∪ R := hcover.symm ▸ P.mem_bag hqi
      exact hm.resolve_left (fun h => hi (hsmall' ⟨hqi,h⟩ hmem))
    obtain ⟨N',hN'q,_,hN'other⟩ := move_contact_side P hqp hd hcover hL hR hlink hport hkeep
    have hsub : bagsOf N' Q ⊆ bagsOf N Q := by
      rintro a ⟨i,hi,ha⟩
      refine ⟨i,hi,?_⟩
      by_cases he : i = q
      · subst i
        exact hcover ▸ Or.inr (hN'q ▸ ha)
      · exact hN'other i he (fun h => hp (h ▸ hi)) ▸ ha
    have hnot : P.terminal hqp ∉ bagsOf N' Q := by
      rintro ⟨i,hi,hm⟩
      by_cases he : i = q
      · subst i
        exact (Set.disjoint_left.mp hd) hport (hN'q ▸ hm)
      · exact (Set.disjoint_left.mp (N.disjoint (Ne.symm he))) (P.mem_bag hqp)
          (hN'other i he (fun h => hp (h ▸ hi)) ▸ hm)
    have hstrict : bagsOf N' Q ⊂ bagsOf N Q := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨hsub,fun e => hnot ?_⟩
      exact e.symm ▸ ⟨q,hq,P.mem_bag hqp⟩
    exact (not_lt_of_ge (hopt N')) (Set.ncard_lt_ncard hstrict)
  have ha := card_side hp₁ hq₁ hdis hpart hconnA hconnB hlink hport₁
  have hb := card_side hp₂ hq₂ hdis.symm (union_comm _ _ |>.trans hpart) hconnB hconnA
    (by obtain ⟨a,ha,b,hb,h⟩ := hlink; exact ⟨b,hb,a,ha,h.symm⟩) hport₂
  obtain ⟨S,hS,hminor⟩ := P.exists_split_minor q hdis hpart hconnA hconnB hlink ha hb
  exact ⟨S,hS.symm ▸ ⟨hq₁,hport₁⟩,
    fun h => (Set.disjoint_left.mp hdis) (show P.terminal hq₂ ∈ A from
      (hS ▸ h : p₂ ∈ P.terminalSide q A).choose_spec) hport₂,hminor⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- Change the representative edge of one guest edge, keeping each
other contact fixed. -/
private noncomputable def MinorContacts.replace {N : MinorModel F G} (P : MinorContacts N)
    {s t : U} (hst : F.Adj s t)
    {x y : V} (hx : x ∈ N.bag s) (hy : y ∈ N.bag t) (hxy : G.Adj x y) : MinorContacts N := by
  classical
  let terminal {a b : U} (h : F.Adj a b) :=
    if a = s ∧ b = t then x else if a = t ∧ b = s then y else P.terminal h
  refine ⟨@terminal,?_,?_⟩
  · intro a b h
    by_cases h₁ : a = s ∧ b = t
    · rw [show terminal h = x by simp [terminal,h₁],h₁.1]
      exact hx
    by_cases h₂ : a = t ∧ b = s
    · obtain ⟨rfl,rfl⟩ := h₂
      simpa [terminal,hst.ne.symm] using hy
    simpa only [terminal,h₁,h₂,ite_false] using P.mem_bag h
  · intro a b h
    by_cases h₁ : a = s ∧ b = t
    · obtain ⟨rfl,rfl⟩ := h₁
      simpa only [terminal,true_and,ite_true,hst.ne.symm,false_and,ite_false] using hxy
    by_cases h₂ : a = t ∧ b = s
    · obtain ⟨rfl,rfl⟩ := h₂
      simpa only [terminal,true_and,ite_true,hst.ne.symm,false_and,ite_false] using hxy.symm
    have h₁' : ¬ (b = s ∧ a = t) := fun h => h₂ h.symm
    have h₂' : ¬ (b = t ∧ a = s) := fun h => h₁ h.symm
    simpa only [terminal,h₁,h₂,h₁',h₂',ite_false] using P.adj h

variable [Finite U] [Finite V]

/-- For two vertices with exactly the same three neighbours, and at
least two further vertices, weak four-connectivity supplies an edge
from a twin to the rest of the graph or splits one of the common
neighbours with the two twins attached on opposite sides. -/
theorem weaklyFourConnected_twin_minor_repair
    (hG : WeaklyFourConnected G) {p₁ p₂ : U} (hp : p₁ ≠ p₂) {Q : Set U}
    (hqcard : Q.ncard ≤ 3) (hp₁ : F.neighborSet p₁ = Q) (hp₂ : F.neighborSet p₂ = Q)
    (hrest : 1 < (({p₁,p₂} : Set U)ᶜ \ Q).ncard) (hminor : IsMinor F G) :
    (∃ p ∈ ({p₁,p₂} : Set U), ∃ r ∈ ({p₁,p₂} : Set U)ᶜ \ Q,
      IsMinor (addEdge F p r) G) ∨
    ∃ q ∈ Q, ∃ S : Split F q, p₁ ∈ S.first ∧ p₂ ∉ S.first ∧ IsMinor S.graph G := by
  classical
  let W : Set U := {p₁,p₂}
  let R := Wᶜ \ Q
  have hp₁Q : p₁ ∉ Q := fun h => F.irrefl (show p₁ ∈ F.neighborSet p₁ from hp₁.symm ▸ h)
  have hp₂Q : p₂ ∉ Q := fun h => F.irrefl (show p₂ ∈ F.neighborSet p₂ from hp₂.symm ▸ h)
  have hWQ : Disjoint W Q := by
    rw [Set.disjoint_left]
    rintro _ (rfl | rfl)
    · exact hp₁Q
    · exact hp₂Q
  by_cases hsplit : ∃ q ∈ Q, ∃ S : Split F q, p₁ ∈ S.first ∧ p₂ ∉ S.first ∧ IsMinor S.graph G
  · exact Or.inr hsplit
  apply Or.inl
  let cost (N : MinorModel F G) := (bagsOf N Q).ncard
  let feasible (n : ℕ) := ∃ N, cost N = n
  obtain ⟨N₀⟩ := hminor
  have hex : ∃ n, feasible n := ⟨_,N₀,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec hex
  have hopt (E : MinorModel F G) : cost N ≤ cost E :=
    hN.symm ▸ Nat.find_min' hex (show feasible (cost E) from ⟨E,rfl⟩)
  have hadj₁ (q : Q) : F.Adj q.val p₁ := ((hp₁.symm ▸ q.property : q.val ∈ F.neighborSet p₁) :
    F.Adj p₁ q.val).symm
  have hadj₂ (q : Q) : F.Adj q.val p₂ := ((hp₂.symm ▸ q.property : q.val ∈ F.neighborSet p₂) :
    F.Adj p₂ q.val).symm
  have collapse (E : MinorModel F G) (hcost : cost E = cost N)
      (P : MinorContacts E) (q : Q) : P.terminal (hadj₁ q) = P.terminal (hadj₂ q) :=
    (optimal_contact_coincides_or_split E P (fun E' => by
      change cost E ≤ cost E'
      rw [hcost]
      exact hopt E')
      q.property hp₁Q hp₂Q (hadj₁ q) (hadj₂ q)).resolve_right (fun h => hsplit ⟨q.val,q.property,h⟩)
  obtain ⟨P⟩ := exists_minorContacts N
  let tip (q : Q) := P.terminal (hadj₁ q)
  let X := Set.range tip
  let A := bagsOf N W ∪ X
  let B := bagsOf N Wᶜ \ X
  have hX (x : V) (hx : x ∈ X) : x ∈ bagsOf N Q := by
    obtain ⟨j,rfl⟩ := hx
    exact ⟨j.val,j.property,P.mem_bag (hadj₁ j)⟩
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro z (⟨i,hi,hz⟩ | hz) hzB
    · obtain ⟨j,hj,hw⟩ := hzB.1
      have hn : i ≠ j := fun e => hj (e ▸ hi)
      exact (Set.disjoint_left.mp (N.disjoint hn)) hz hw
    · exact hzB.2 hz
  have hcut : X.ncard ≤ 3 := by
    have hi : Function.Injective tip := by
      intro u v h
      by_contra hn
      have hne : u.val ≠ v.val := fun e => hn (Subtype.ext e)
      have hmem : tip u ∈ N.bag v.val := by rw [h]; exact P.mem_bag (hadj₁ v)
      exact (Set.disjoint_left.mp (N.disjoint hne)) (P.mem_bag (hadj₁ u)) hmem
    rw [Set.ncard_range_of_injective hi]
    exact hqcard
  have nonempty_pick (i : U) : ∃ x, x ∈ N.bag i := (N.connected i).nonempty.elim
    fun x => ⟨x.val,x.property⟩
  have hA : 1 < (A \ X).ncard := by
    obtain ⟨a,ha⟩ := nonempty_pick p₁
    obtain ⟨b,hb⟩ := nonempty_pick p₂
    have outside {p : U} (hpW : p ∈ W) (hpQ : p ∉ Q) {x : V} (hx : x ∈ N.bag p) : x ∈ A \ X := by
      refine ⟨Or.inl ⟨p,hpW,hx⟩,fun hn => ?_⟩
      obtain ⟨q,hq,ht⟩ := hX x hn
      have hne : p ≠ q := fun e => hpQ (e.symm ▸ hq)
      exact (Set.disjoint_left.mp (N.disjoint hne)) hx ht
    exact (Set.one_lt_ncard (s := A \ X)).mpr ⟨a,outside (Or.inl rfl) hp₁Q ha,b,outside (Or.inr rfl) hp₂Q hb,
      fun e => (Set.disjoint_left.mp (N.disjoint hp)) ha (e.symm ▸ hb)⟩
  have hB : 1 < B.ncard := by
    obtain ⟨r,hr,s,hs,hrs⟩ := (Set.one_lt_ncard (s := R)).mp hrest
    obtain ⟨a,ha⟩ := nonempty_pick r
    obtain ⟨b,hb⟩ := nonempty_pick s
    have outside {p : U} (hp : p ∈ R) {x : V} (hx : x ∈ N.bag p) : x ∈ B := by
      refine ⟨⟨p,hp.1,hx⟩,fun hn => ?_⟩
      obtain ⟨q,hq,ht⟩ := hX x hn
      have hne : p ≠ q := fun e => hp.2 (e.symm ▸ hq)
      exact (Set.disjoint_left.mp (N.disjoint hne)) hx ht
    exact (Set.one_lt_ncard (s := B)).mpr ⟨a,outside hr ha,b,outside hs hb,
      fun e => (Set.disjoint_left.mp (N.disjoint hrs)) ha (e.symm ▸ hb)⟩
  obtain ⟨a,b,ha,hb,path,hpath,hno,hAend,hBend⟩ :=
    hG.exists_escape (A := A) (B := B) (X := X) subset_union_right hd hcut hB (Or.inr hA)
  obtain ⟨i,hi,hai⟩ := ha.1.resolve_right ha.2
  obtain ⟨j,hj,hbj⟩ := hb.1
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have hab : a ≠ b := fun e => (Set.disjoint_left.mp hd) ha.1 (e.symm ▸ hb)
  have avoid (k : U) (hki : k ≠ i) : Disjoint {z | z ∈ path.dropLast.support} (N.bag k) := by
    rw [Set.disjoint_left]
    intro z hz hzk
    have hzmem := Subdivision.support_prefix_mem path hab hz
    by_cases hk : k ∈ W
    · have hza := hAend z hzmem (Or.inl ⟨k,hk,hzk⟩)
      exact (Set.disjoint_left.mp (N.disjoint hki)) hzk (hza.symm ▸ hai)
    · have hzb := hBend z hzmem ⟨⟨k,hk,hzk⟩,hno z hzmem⟩
      exact Subdivision.support_prefix_ne_end path hpath hab hz hzb
  by_cases hjQ : j ∈ Q
  · exfalso
    obtain ⟨E,hEi,hEother⟩ := exists_minorModel_addEdgeAlong_exact N hai hbj hab path avoid
    let N' : MinorModel F G := ⟨E.bag,E.connected,E.disjoint,fun {_ _} h => E.contact (Or.inl h)⟩
    have hQi : i ∉ Q := (Set.disjoint_left.mp hWQ) hi
    have hsame : cost N' = cost N := by
      unfold cost
      congr 1
      ext z
      constructor <;> rintro ⟨q,hq,hz⟩ <;>
        refine ⟨q,hq,?_⟩
      · exact hEother q (fun e => hQi (e ▸ hq)) ▸ hz
      · exact (hEother q (fun e => hQi (e ▸ hq))).symm ▸ hz
    have hgrow (k : U) : N.bag k ⊆ N'.bag k := by
      by_cases hk : k = i
      · subst k
        exact hEi.symm ▸ subset_union_left
      · exact (hEother k hk).symm ▸ subset_rfl
    let P' : MinorContacts N' := ⟨@P.terminal,fun {u _} h => hgrow u (P.mem_bag h),fun {_ _} h => P.adj h⟩
    let q : Q := ⟨j,hjQ⟩
    have hb' : b ∈ N'.bag j := hgrow j hbj
    have ha' : path.penultimate ∈ N'.bag i :=
      hEi.symm ▸ Or.inr path.dropLast.end_mem_support
    have he := path.adj_penultimate (Walk.not_nil_of_ne hab)
    have hn : b ≠ tip q := fun e => hb.2 ⟨q,e.symm⟩
    rcases hi with (hi : i = p₁) | (hi : i = p₂)
    · subst i
      let P₁ := P'.replace (hadj₁ q) hb' ha' he.symm
      have h := collapse N' hsame P₁ q
      have hj₁ : j ≠ p₁ := fun e => hp₁Q (e ▸ hjQ)
      have hj₂ : j ≠ p₂ := fun e => hp₂Q (e ▸ hjQ)
      have h' : b = P.terminal (hadj₂ q) := by
        simpa [P₁,MinorContacts.replace,P',q,hj₁,hj₂,hp.symm] using h
      exact hn (h'.trans (collapse N rfl P q).symm)
    · subst i
      let P₂ := P'.replace (hadj₂ q) hb' ha' he.symm
      have h := collapse N' hsame P₂ q
      have hj₁ : j ≠ p₁ := fun e => hp₁Q (e ▸ hjQ)
      have hj₂ : j ≠ p₂ := fun e => hp₂Q (e ▸ hjQ)
      have h' : tip q = b := by
        simpa [P₂,MinorContacts.replace,P',q,tip,hj₁,hj₂,hp] using h
      exact hn h'.symm
  · obtain ⟨E,_⟩ := exists_minorModel_addEdgeAlong_exact N hai hbj hab path avoid
    exact ⟨i,hi,j,⟨hj,hjQ⟩,⟨E⟩⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {G : SimpleGraph V}

/-- Apply the twin repair alternative to the graph formed at a
degree-three vertex. -/
theorem cubicTwin_minor_repair (hG : WeaklyFourConnected G)
    {v : U} (hv : (F.neighborSet v).ncard = 3) (hsize : 6 ≤ Nat.card U)
    (hminor : IsMinor (cubicTwin F v) G) :
    (∃ p ∈ ({some v, none} : Set (Option U)), ∃ r : U,
      r ≠ v ∧ ¬ F.Adj v r ∧ IsMinor (addEdge (cubicTwin F v) p (some r)) G) ∨
    ∃ q ∈ F.neighborSet v, ∃ S : Split (cubicTwin F v) (some q),
      some v ∈ S.first ∧ none ∉ S.first ∧ IsMinor S.graph G := by
  let Q := some '' F.neighborSet v
  let W : Set (Option U) := {some v,none}
  have hQ : Q.ncard = 3 := (Set.ncard_image_of_injective _ (Option.some_injective U)).trans hv
  have hW : W.ncard = 2 := Set.ncard_pair (Option.some_ne_none v)
  have hR : 1 < (Wᶜ \ Q).ncard := by
    rw [show Wᶜ \ Q = (W ∪ Q)ᶜ from by ext t; simp only [mem_sdiff,mem_compl_iff,mem_union,not_or],
      Set.ncard_compl]
    have hcard : Nat.card (Option U) = Nat.card U + 1 := by
      let _ := Fintype.ofFinite U
      simp [Nat.card_eq_fintype_card]
    have h := Set.ncard_union_le W Q
    omega
  have hv₁ : (cubicTwin F v).neighborSet (some v) = Q := by
    ext z
    cases z with
    | none =>
      change (cubicTwin F v).Adj (some v) none ↔ none ∈ Q
      rw [adj_comm, cubicTwin_adj_none_some]
      simp [Q]
    | some z =>
      change (cubicTwin F v).Adj (some v) (some z) ↔ some z ∈ Q
      rw [cubicTwin_adj_some_some]
      simp [Q]
  have hv₂ : (cubicTwin F v).neighborSet none = Q := by
    ext z
    cases z with
    | none =>
      change (cubicTwin F v).Adj none none ↔ none ∈ Q
      simp [Q]
    | some z =>
      change (cubicTwin F v).Adj none (some z) ↔ some z ∈ Q
      rw [cubicTwin_adj_none_some]
      simp [Q]
  rcases weaklyFourConnected_twin_minor_repair hG (Option.some_ne_none v) hQ.le hv₁ hv₂ hR hminor
    with ⟨p,hp,r,hr,hm⟩ | ⟨q,hq,S,hS₁,hS₂,hm⟩
  · apply Or.inl
    cases r with
    | none => exact (hr.1 (Or.inr rfl)).elim
    | some r =>
      exact ⟨p,hp,r,fun e => hr.1 (Or.inl (congrArg some e)),
        fun h => hr.2 ⟨r,h,rfl⟩,hm⟩
  · obtain ⟨q,hq,rfl⟩ := hq
    exact Or.inr ⟨q,hq,S,hS₁,hS₂,hm⟩

end Paper2.Surfaces.HegdeThomas
