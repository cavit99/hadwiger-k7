module

public import Paper2.ExtKNTW18Leaps.StripOutcome
import Paper2.ExtKNTW18Leaps.SourceSlide

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type}

/-- A tunnel with the old bump split at its two trunk attachments.
The side paths end at the first frame vertices off the bump. -/
structure RailTunnel (G H : Graph V E) (F : Set V) (u v z w : V) where
  p : V
  q : V
  x : V
  y : V
  leftSection : TripodPath H u p
  middleSection : TripodPath H p q
  rightSection : TripodPath H q v
  meetPrefix : V(leftSection.val) ∩ V(middleSection.val) = {p}
  meetSuffix : V(middleSection.val) ∩ V(rightSection.val) = {q}
  disjointEnds : Disjoint V(leftSection.val) V(rightSection.val)
  trunk : TripodPath G p q
  firstLeg : TripodPath G x z
  secondLeg : TripodPath G y w
  firstInside : x ∈ V(middleSection.val) \ {p,q}
  secondInside : y ∈ V(middleSection.val) \ {p,q}
  cleanTrunk : ∀ s ∈ V(trunk.val), s ∈ F → s = p ∨ s = q
  cleanFirst : ∀ s ∈ V(firstLeg.val), s ∈ F → s = x ∨ s = z
  cleanSecond : ∀ s ∈ V(secondLeg.val), s ∈ F → s = y ∨ s = w
  trunkFirst : Disjoint V(trunk.val) V(firstLeg.val)
  trunkSecond : Disjoint V(trunk.val) V(secondLeg.val)

namespace RailTunnel

variable {G H : Graph V E} {F : Set V} {u v z w : V}

/-- Reversing the ordinary bump also reverses the trunk and swaps its
retained sections. The side paths keep their endpoints. -/
def reverse (T : RailTunnel G H F u v z w) : RailTunnel G H F v u z w where
  p := T.q
  q := T.p
  x := T.x
  y := T.y
  leftSection := ⟨T.rightSection.val,T.rightSection.property.symm⟩
  middleSection := ⟨T.middleSection.val,T.middleSection.property.symm⟩
  rightSection := ⟨T.leftSection.val,T.leftSection.property.symm⟩
  meetPrefix := (inter_comm _ _).trans T.meetSuffix
  meetSuffix := (inter_comm _ _).trans T.meetPrefix
  disjointEnds := T.disjointEnds.symm
  trunk := ⟨T.trunk.val,T.trunk.property.symm⟩
  firstLeg := T.firstLeg
  secondLeg := T.secondLeg
  firstInside := pair_comm T.p T.q ▸ T.firstInside
  secondInside := pair_comm T.p T.q ▸ T.secondInside
  cleanTrunk := fun s hs hf => (T.cleanTrunk s hs hf).symm
  cleanFirst := T.cleanFirst
  cleanSecond := T.cleanSecond
  trunkFirst := T.trunkFirst
  trunkSecond := T.trunkSecond

/-- Exchange the two side paths without changing the trunk. -/
def swapLegs (T : RailTunnel G H F u v z w) : RailTunnel G H F u v w z where
  p := T.p
  q := T.q
  x := T.y
  y := T.x
  leftSection := T.leftSection
  middleSection := T.middleSection
  rightSection := T.rightSection
  meetPrefix := T.meetPrefix
  meetSuffix := T.meetSuffix
  disjointEnds := T.disjointEnds
  trunk := T.trunk
  firstLeg := T.secondLeg
  secondLeg := T.firstLeg
  firstInside := T.secondInside
  secondInside := T.firstInside
  cleanTrunk := T.cleanTrunk
  cleanFirst := T.cleanSecond
  cleanSecond := T.cleanFirst
  trunkFirst := T.trunkSecond
  trunkSecond := T.trunkFirst

/-- Extending a side path along vertices of the frame outside the
bordering bump preserves its disjointness from the trunk. -/
theorem extend_leg {Z P Q : Graph V E} {p q x a b : V}
    (hQ : IsGraphPathWithEnds G Q x a) (hP : IsGraphPathWithEnds G P a b)
    (hQF : ∀ s ∈ V(Q), s ∈ F → s = x ∨ s = a)
    (hZF : ∀ s ∈ V(Z), s ∈ F → s = p ∨ s = q)
    (hPframe : V(P) ⊆ F) (hPH : Disjoint V(P) V(H))
    (hx : x ∈ V(H)) (hp : p ∈ V(H)) (hq : q ∈ V(H))
    (hQH : V(Q) ∩ V(H) ⊆ {x}) (hQZ : Disjoint V(Q) V(Z)) :
    ∃ R : Graph V E,
      IsGraphPathWithEnds G R x b ∧ V(R) = V(Q) ∪ V(P) ∧
      V(R) ∩ V(H) ⊆ {x} ∧ Disjoint V(R) V(Z) ∧ P ≤ R := by
  have hpq : V(Q) ∩ V(P) = {a} := by
    refine subset_antisymm (fun s hs => (hQF s hs.1 (hPframe hs.2)).resolve_left
      (fun e => disjoint_left.mp hPH hs.2 (e.symm ▸ hx))) ?_
    exact singleton_subset_iff.mpr ⟨hQ.right_mem,hP.left_mem⟩
  let R := subgraphUnion G Q P
  have hR := hQ.subgraphUnion hP hpq
  have hPZ : Disjoint V(P) V(Z) := disjoint_left.mpr fun s hs hsZ =>
    (hZF s hsZ (hPframe hs)).elim (fun e => disjoint_left.mp hPH hs (e.symm ▸ hp))
      (fun e => disjoint_left.mp hPH hs (e.symm ▸ hq))
  exact ⟨R,hR,rfl,(fun s hs => hs.1.elim (fun h => hQH ⟨h,hs.2⟩)
    (fun h => (disjoint_left.mp hPH h hs.2).elim)),hQZ.union_left hPZ,
    le_subgraphUnion_right hQ.le hP.le⟩

end RailTunnel

/-- The ordered positions of an indexed tunnel give the three required
subpaths of the bordering bump. -/
theorem FrameTripod.Tunnel.railSections {G H : Graph V E} {F : Set V} {u v z w : V}
    {n : ℕ} {r : Fin n → V} (T : FrameTripod.Tunnel G F r z w)
    (W : GraphWalk H u v) (hW : W.support = List.ofFn r) (hs : W.IsSimple) :
    Nonempty (RailTunnel G H F u v z w) := by
  have inj := List.nodup_ofFn.mp (show (List.ofFn r).Nodup from hW ▸ hs)
  obtain ⟨X,Y,Z,hX,hY,hZ,hXV,hYV,hZV⟩ :=
    path_sections_of_indexed_walk W hW hs (T.ab.trans T.bc).le
  have hXY : V(X) ∩ V(Y) = {r T.a} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hX.right_mem,hY.left_mem⟩)
    rw [hXV,hYV]
    rintro s ⟨⟨p,hp,rfl⟩,q,hq,_,he⟩
    have hEq : p = T.a := le_antisymm hp (inj he ▸ hq)
    exact congrArg r hEq
  have hYZ : V(Y) ∩ V(Z) = {r T.c} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hY.right_mem,hZ.left_mem⟩)
    rw [hYV,hZV]
    rintro s ⟨⟨p,_,hp,rfl⟩,q,hq,he⟩
    have hEq : p = T.c := le_antisymm hp (inj he ▸ hq)
    exact congrArg r hEq
  have hXZ : Disjoint V(X) V(Z) := by
    rw [hXV,hZV]
    refine Set.disjoint_left.mpr ?_
    rintro s ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    exact (not_le_of_gt (T.ab.trans T.bc)) ((inj he ▸ hq).trans hp)
  have strictly_inside {i : Fin n} (h₁ : T.a < i) (h₂ : i < T.c) :
      r i ∈ V(Y) \ {r T.a,r T.c} :=
    ⟨hYV.symm ▸ ⟨i,h₁.le,h₂.le,rfl⟩,fun h => h.elim (fun e => h₁.ne (inj e).symm) (fun e => h₂.ne (inj e))⟩
  exact ⟨⟨r T.a,r T.c,r T.b,r T.t,⟨X,hX⟩,⟨Y,hY⟩,⟨Z,hZ⟩,hXY,hYZ,hXZ,
    T.trunk,T.firstLeg,T.secondLeg,strictly_inside T.ab T.bc,strictly_inside T.at' T.tc,
    T.cleanTrunk,T.cleanFirst,T.cleanSecond,T.trunkFirst,T.trunkSecond⟩⟩

/-- Orient the dissected tunnel along the host bump's forward traversal. -/
theorem FrameTripod.Tunnel.ordinaryRailSections {S : Society V E} {A B F : Set V}
    {n : ℕ} (R : OrderedLinkage S.G A B n)
    {P : Fin n → Graph V E} {u v : Fin n → V}
    (hp : ∀ j, IsBump S (P j) (u j) (v j))
    (hlist : ∀ j, (pathWalkTS (hp j).1.1.symm).support = List.ofFn (R.vertex j))
    {i : Fin (n + 1)} {j : Fin n} {z w : V}
    (T : FrameTripod.Tunnel S.G F (stripSpoke R i j) z w) :
    Nonempty (RailTunnel S.G (P j) F (u j) (v j) z w) := by
  have hS := stripSpoke.support R hp hlist i j
  by_cases h : i = j.castSucc
  · rw [ite_eq_left h] at hS
    exact T.railSections _ hS.symm (isSimple_pathWalkTS _)
  · rw [ite_eq_right h] at hS
    obtain ⟨U⟩ := T.railSections _ hS.symm (isSimple_pathWalkTS _)
    exact ⟨U.reverse⟩

private theorem boundary_stub_of_frame_side {S : Society V E} {n : ℕ}
    {P : Fin n → Graph V E} {u v : Fin n → V} (hp : ∀ l, IsBump S (P l) (u l) (v l))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    {j : Fin n} {x a b : V} (hx : x ∉ V(P j))
    (hside : x ∈ S.Ω.interval a b ∨
      ∃ l, l ≠ j ∧ x ∈ V(P l) ∧ u l ∈ S.Ω.interval a b ∧ v l ∈ S.Ω.interval a b) :
    ∃ J z, IsGraphPathWithEnds S.G J x z ∧ z ∈ S.Ω.interval a b ∧
      V(J) ⊆ S.Ω.bar ∪ ⋃ l, V(P l) ∧ Disjoint V(J) V(P j) ∧ V(J) ∩ S.Ω.bar ⊆ {z} := by
  have trivial (hx' : x ∈ S.Ω.interval a b) :
      ∃ J z, IsGraphPathWithEnds S.G J x z ∧ z ∈ S.Ω.interval a b ∧
        V(J) ⊆ S.Ω.bar ∪ ⋃ l, V(P l) ∧ Disjoint V(J) V(P j) ∧ V(J) ∩ S.Ω.bar ⊆ {z} := by
    let W : GraphWalk S.G x x := .nil (S.bar_subset hx'.1.1)
    have hV : V(walkSubgraph W) = {x} := by rw [vertexSet_walkSubgraph]; ext; simp [W]
    exact ⟨walkSubgraph W,x,isGraphPathWithEnds_walkSubgraph (List.nodup_singleton _),hx',
      hV.symm ▸ (singleton_subset_iff.mpr (Or.inl hx'.1.1)),
      hV.symm ▸ Set.disjoint_singleton_left.mpr hx,hV.symm ▸ inter_subset_left⟩
  rcases hside with hx' | ⟨l,hne,hxl,hu,hv⟩
  · exact trivial hx'
  by_cases h : x ∈ S.Ω.bar
  · rcases (hp l).2 ⟨hxl,h⟩ with rfl | rfl
    · exact trivial hu
    · exact trivial hv
  obtain ⟨J,K,hJ,_,hJL,hKR,_,hJK,_⟩ := (hp l).1.1.exists_split_at hxl
  refine ⟨J,u l,hJL.symm.mono (hp l).1.1.le,hu,
    (fun _ hy => Or.inr (mem_iUnion.mpr ⟨l,hJ.vertexSet_mono hy⟩)),
    (hd hne).mono_left hJ.vertexSet_mono,?_⟩
  rintro s ⟨hs,hb⟩
  rcases (hp l).2 ⟨hJ.vertexSet_mono hs,hb⟩ with he | he
  · exact he
  · have e : s = v l := he
    have hv : v l ∈ ({x} : Set V) := hJK ▸ (⟨e ▸ hs,hKR.right_mem⟩ : v l ∈ V(J) ∩ V(K))
    exact (h ((show v l = x from hv) ▸ (e ▸ hb))).elim

/-- The outer exit of a tunnel has a stub to the exterior boundary
interval of its bump. The stub avoids that bump. -/
theorem exists_boundary_stub_before_strip {S : Society V E} {n : ℕ}
    {P : Fin n → Graph V E} {u v : Fin n → V} (hp : ∀ l, IsBump S (P l) (u l) (v l))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (ho : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    {j : Fin n} {x : V} (hx : x ∈ stripOrbit hp j.castSucc) (hn : x ∉ V(P j)) :
    ∃ J z, IsGraphPathWithEnds S.G J x z ∧ z ∈ S.Ω.interval (v j) (u j) ∧
      V(J) ⊆ S.Ω.bar ∪ ⋃ l, V(P l) ∧ Disjoint V(J) V(P j) ∧ V(J) ∩ S.Ω.bar ⊆ {z} := by
  apply boundary_stub_of_frame_side hp hd hn
  rcases strip_attachment_before hp ho hx hn with ⟨_,h⟩ | ⟨l,he,h⟩
  · exact Or.inl h
  have hlt : l < j := by change l.val < j.val; omega
  have ord := ho l j hlt
  have hu := S.Ω.mem_interval_rotate_right
    (S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
  have hv := S.Ω.mem_interval_rotate_left
    (S.Ω.mem_interval_of_lt ord (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
  rcases h with h | h | h
  · exact Or.inr ⟨l,hlt.ne,h,hu,hv⟩
  · exact Or.inl (S.Ω.interval_subset_interval_right hu h)
  · exact Or.inl (S.Ω.interval_subset_interval_left hv h)

/-- The inner exit of a tunnel has a stub to the interior boundary
interval of its bump. The stub avoids that bump. -/
theorem exists_boundary_stub_after_strip {S : Society V E} {n : ℕ}
    {P : Fin n → Graph V E} {u v : Fin n → V} (hp : ∀ l, IsBump S (P l) (u l) (v l))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (ho : ∀ i j, i < j → S.Ω.IsClockwiseSeq [u i,u j,v j,v i])
    {j : Fin n} {x : V} (hx : x ∈ stripOrbit hp j.succ) (hn : x ∉ V(P j)) :
    ∃ J z, IsGraphPathWithEnds S.G J x z ∧ z ∈ S.Ω.interval (u j) (v j) ∧
      V(J) ⊆ S.Ω.bar ∪ ⋃ l, V(P l) ∧ Disjoint V(J) V(P j) ∧ V(J) ∩ S.Ω.bar ⊆ {z} := by
  apply boundary_stub_of_frame_side hp hd hn
  rcases strip_attachment_after hp ho hx hn with ⟨_,h⟩ | ⟨l,he,h⟩
  · exact Or.inl h
  have hlt : j < l := by change j.val < l.val; omega
  have ord := ho j l hlt
  have hu := S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hv := S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  rcases h with h | h | h
  · exact Or.inr ⟨l,hlt.ne',h,hu,hv⟩
  · exact Or.inl (S.Ω.interval_subset_interval_left hu h)
  · exact Or.inl (S.Ω.interval_subset_interval_right hv h)

end Paper2.ExtKNTW18Leaps
