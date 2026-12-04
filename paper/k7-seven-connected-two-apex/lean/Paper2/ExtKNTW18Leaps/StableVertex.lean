module

public import Paper2.ExtKNTW18Leaps.NearRural
public import Paper2.ExtKNTW18Leaps.StableStrip
import GraphMinor.GM06.Section3Basic

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem path_to_other_end_after_deleting {P : Graph V E} {a v x : V}
    (hP : IsGraphPathWithEnds S.G P a v) (hx : x ∈ V(P)) (hne : x ≠ v) :
    ∃ W : GraphWalk (S.deleteBarVertex v).G x a, ∀ w ∈ W.support, w ∈ V(P) \ {v} := by
  obtain ⟨X, Y, hXP, _, hX, hY, _, hXY, _⟩ := hP.exists_split_at hx
  have hd : Disjoint V(X) ({v} : Set V) := Set.disjoint_left.mpr fun w hw he =>
    hne (show v ∈ ({x} : Set V) from hXY ▸ ⟨he ▸ hw, hY.right_mem⟩).symm
  have hX' := hX.symm.of_le (le_deleteVertices (hXP.trans hP.le) hd)
  obtain ⟨W, _, hW, _⟩ := hX'.2
  refine ⟨W.mono hX'.le, fun w hw => ?_⟩
  have hs : w ∈ W.support := GraphWalk.support_mono hX'.le W ▸ hw
  have h : w ∈ V(X) := hW ▸ (show w ∈ {y | y ∈ W.support} from hs)
  exact ⟨hXP.vertexSet_mono h, Set.disjoint_left.mp hd h⟩

private theorem walk_to_boundary_on_deleted_bump {P : Graph V E} {a b v : V}
    (hP : IsBump S P a b) (hv : v ∈ V(P)) :
    ∀ x ∈ V(P) \ {v}, ∃ c ∈ (S.deleteBarVertex v).Ω.bar,
      ∃ W : GraphWalk (S.deleteBarVertex v).G x c, ∀ w ∈ W.support, w ∈ V(P) \ {v} := by
  obtain ⟨X, Y, hXP, hYP, hX, hY, hXY, _, _⟩ := hP.1.1.exists_split_at hv
  have hbar : (S.deleteBarVertex v).Ω.bar = S.Ω.bar \ {v} := S.Ω.restrict_bar sdiff_subset
  intro x hx
  have hc : x ∈ V(X) ∪ V(Y) := by rw [← vertexSet_subgraphUnion P X Y, hXY]; exact hx.1
  have anchor {Q : Graph V E} {d : V} (hQ : IsGraphPathWithEnds S.G Q d v)
      (hd : d ∈ S.Ω.bar) (hQP : Q ≤ P) (hxQ : x ∈ V(Q)) :
      ∃ c ∈ (S.deleteBarVertex v).Ω.bar,
        ∃ W : GraphWalk (S.deleteBarVertex v).G x c, ∀ w ∈ W.support, w ∈ V(P) \ {v} := by
    obtain ⟨W, hW⟩ := path_to_other_end_after_deleting hQ hxQ hx.2
    exact ⟨d, hbar.symm ▸ ⟨hd, (hW d W.end_mem_support).2⟩, W,
      fun y hy => ⟨hQP.vertexSet_mono (hW y hy).1, (hW y hy).2⟩⟩
  exact hc.elim (anchor (hX.mono hP.1.1.le) hP.1.2.2.1 hXP)
    (anchor (hY.symm.mono hP.1.1.le) hP.1.2.2.2 hYP)

/-- After deleting a vertex of a leap's crossing bump, its ordinary
bumps can be properly rerouted to a stable transaction while retaining
the original crossing bump and its feet in the host. -/
theorem Leap.exists_stable_ordinary_after_vertex_deletion {k : ℕ} (L : Leap S k)
    (hc : S.IsKConnected 4) {v : V} (hv : v ∈ V(L.path 0)) :
    let U := S.deleteBarVertex v
    let A := U.Ω.bar \ range (fun i : Fin k => L.right i.succ)
    let B := range (fun i : Fin k => L.right i.succ)
    ∃ (M : Leap S k) (R₀ R : OrderedLinkage U.G A B k)
      (hQ : ∀ i : Fin k, IsBump U (M.path i.succ) (M.left i.succ) (M.right i.succ)),
      M.feet = L.feet ∧ M.path 0 = L.path 0 ∧
      (∀ i, range (R₀.vertex i) = V(L.path i.succ)) ∧
      Relation.ReflTransGen OrderedLinkage.IsProperRerouting R₀ R ∧
      (∀ i, (pathWalkTS (hQ i).1.1.symm).support = List.ofFn (R.vertex i)) ∧
      R.frame = U.Ω.bar ∪ ⋃ i : Fin k, V(M.path i.succ) ∧
      V(U.G) \ R.frame ⊆ R.StableOutside ∧
      ∀ i (p q : Fin (R.length i + 1)), U.G.Adj (R.vertex i p) (R.vertex i q) →
        p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1 := by
  dsimp only
  let U := S.deleteBarVertex v
  let D := V(L.path 0) \ {v}
  have hbar : U.Ω.bar = S.Ω.bar \ {v} := S.Ω.restrict_bar sdiff_subset
  have hle : U.G ≤ S.G := deleteVertices_le _ _
  have hvS := (L.bump 0).1.1.le.vertexSet_mono hv
  have hcU : U.IsKConnected 3 := connected_after_deleting_vertex hvS hc
  have hb (i : Fin k) : IsBump U (L.path i.succ) (L.left i.succ) (L.right i.succ) := by
    let h := L.bump i.succ
    have hdis : Disjoint V(L.path i.succ) ({v} : Set V) :=
      (L.disjoint (Fin.succ_ne_zero i)).mono_right (singleton_subset_iff.mpr hv)
    have hP := h.1.1.of_le (le_deleteVertices h.1.1.le hdis)
    have hkeep {x : V} (hx : x ∈ V(L.path i.succ)) (hb : x ∈ S.Ω.bar) : x ∈ U.Ω.bar :=
      hbar.symm ▸ ⟨hb, Set.disjoint_left.mp hdis hx⟩
    exact ⟨⟨hP, h.1.2.1, hkeep hP.left_mem h.1.2.2.1, hkeep hP.right_mem h.1.2.2.2⟩,
      fun _ ⟨hX,hΩ⟩ => h.2 ⟨hX, (hbar ▸ hΩ).1⟩⟩
  obtain ⟨R₀, R, Q, hQ, hR₀, _, hproper, hord, hQdis, hQD, hframe, hstable, hchord⟩ :=
    exists_stable_rerouting_of_bumps hcU hb (fun i j hij => L.disjoint ((Fin.succ_injective _).ne hij))
      (D := D) (fun i => (L.disjoint (Fin.succ_ne_zero i)).mono_right sdiff_subset)
      (walk_to_boundary_on_deleted_bump (L.bump 0) hv)
  have hbQ (i : Fin k) : IsBump S (Q i) (L.left i.succ) (L.right i.succ) := by
    refine ⟨⟨(hQ i).1.1.mono hle, (L.bump i.succ).1.2⟩, ?_⟩
    rintro w ⟨hw, hwb⟩
    exact (hQ i).2 ⟨hw, hbar.symm ▸ ⟨hwb, ((hQ i).1.1.le.vertexSet_mono hw).2⟩⟩
  have hQ₀ (i : Fin k) : Disjoint V(L.path 0) V(Q i) :=
    Set.disjoint_left.mpr fun w hw hQw =>
      Set.disjoint_left.mp (hQD i) hQw ⟨hw, ((hQ i).1.1.le.vertexSet_mono hQw).2⟩
  let M := L.withOrdinaryBumps Q hbQ hQdis hQ₀
  exact ⟨M, R₀, R, hQ, rfl, rfl, hR₀, hproper, hord, hframe, hstable, hchord⟩

private theorem avoids_ordinary_bump_after_vertex_rerouting {k : ℕ} {L M : Leap S k}
    {v z : V} {A B : Set V}
    {R₀ R : OrderedLinkage (S.deleteBarVertex v).G A B k}
    (hproper : Relation.ReflTransGen OrderedLinkage.IsProperRerouting R₀ R)
    (hv : v ∈ V(M.path 0))
    (hbar : (S.deleteBarVertex v).Ω.bar ⊆ A ∪ B)
    {J : Graph V E} (hJ : IsGraphPathWithEnds S.G J v z)
    (hz : z ∈ S.Ω.bar) (hzv : z ≠ v) {i : Fin k}
    (hR₀ : range (R₀.vertex i) = V(L.path i.succ))
    (hR : range (R.vertex i) = V(M.path i.succ))
    (hJd : Disjoint V(J) V(L.path i.succ)) : Disjoint V(J) V(M.path i.succ) := by
  have hzU : z ∈ (S.deleteBarVertex v).Ω.bar :=
    (S.Ω.restrict_bar sdiff_subset).symm ▸ (⟨hz,hzv⟩ : z ∈ S.Ω.bar \ {v})
  let D := V(J) \ {v}
  have hD : ∀ x ∈ D, ∃ a ∈ A ∪ B, ∃ W : GraphWalk (S.deleteBarVertex v).G x a,
      ∀ w ∈ W.support, w ∈ D := by
    intro x hx
    obtain ⟨W,hW⟩ := path_to_other_end_after_deleting hJ.symm hx.1 hx.2
    exact ⟨z,hbar hzU,W,hW⟩
  have hd := OrderedLinkage.disjoint_spoke_of_proper_reroutings hproper hD i
    (hR₀.symm ▸ hJd.symm.mono_right (sdiff_subset : D ⊆ V(J)))
  refine Set.disjoint_left.mpr fun w hw hwM => Set.disjoint_left.mp hd (hR.symm ▸ hwM) ⟨hw,?_⟩
  rintro rfl
  exact Set.disjoint_left.mp (M.disjoint (Fin.succ_ne_zero i)) hwM hv

private theorem first_ordinary_contact_after_vertex_rerouting {k : ℕ} (M : Leap S k)
    {J : Graph V E} {v z : V} (hJ : IsGraphPathWithEnds S.G J v z)
    (hJ₀ : V(J) ∩ V(M.path 0) ⊆ {v})
    (hz : z ∈ S.Ω.bar) (hzv : z ≠ v) :
    ∃ (H : Graph V E) (x : V), IsGraphPathWithEnds S.G H v x ∧ x ∈ V(J) ∧
      x ∈ M.ordinaryFrame \ {v} ∧ Disjoint (V(H) \ {v,x}) M.frame := by
  obtain ⟨p, hp, x, hx, H, hHJ, hH⟩ := hJ.exists_isFromToPathWithEnds
    (X := ({v} : Set V)) (Y := M.ordinaryFrame \ {v}) (mem_singleton v) ⟨Or.inl hz,hzv⟩
  have he : p = v := hp
  subst p
  refine ⟨H,x,hH.1,hHJ.vertexSet_mono hH.1.right_mem,hx,disjoint_left.mpr ?_⟩
  rintro w ⟨hw, hW⟩ hF
  have hn : w ≠ v := fun h => hW (Or.inl h)
  have hO : w ∈ M.ordinaryFrame := by
    rcases hF with hb | hP
    · exact Or.inl hb
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hP
      by_cases h : i = 0
      · exact (hn (hJ₀ ⟨hHJ.vertexSet_mono hw, h ▸ hi⟩)).elim
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  exact hW (Or.inr (show w ∈ ({x} : Set V) from hH.2.2 ▸ ⟨hw,hO,hn⟩))

/-- Proper ordinary rerouting after deletion preserves an exposure or
an exterior attachment at the deleted vertex. In each case follow an
old attachment to a boundary foot and stop at its first new contact. -/
theorem Leap.vertex_contact_after_proper_rerouting {L M : Leap S 5} {v : V}
    (hfeet : M.feet = L.feet) (hzero : M.path 0 = L.path 0)
    (hv : v ∈ V(L.path 0))
    {A B : Set V} {R₀ R : OrderedLinkage (S.deleteBarVertex v).G A B 5}
    (hbar : (S.deleteBarVertex v).Ω.bar ⊆ A ∪ B)
    (hR₀ : ∀ i, range (R₀.vertex i) = V(L.path i.succ))
    (hR : ∀ i, range (R.vertex i) = V(M.path i.succ))
    (hproper : Relation.ReflTransGen OrderedLinkage.IsProperRerouting R₀ R) :
    (L.ExposedAt v → M.ExposedAt v) ∧ (L.OuterContactAt v → M.OuterContactAt v) := by
  have hvM : v ∈ V(M.path 0) := hzero.symm ▸ hv
  have hl (i : Fin 6) : M.left i = L.left i := congrFun hfeet _
  have hr (i : Fin 6) : M.right i = L.right i := congrFun hfeet _
  have keep {J : Graph V E} {z : V} (hJ : IsGraphPathWithEnds S.G J v z)
      (hz : z ∈ S.Ω.bar) (hzv : z ≠ v) (i : Fin 5)
      (hd : Disjoint V(J) V(L.path i.succ)) :
      Disjoint V(J) V(M.path i.succ) :=
    avoids_ordinary_bump_after_vertex_rerouting hproper hvM hbar hJ hz hzv (hR₀ i) (hR i) hd
  constructor
  · intro he
    obtain ⟨J,z,_,_,_,hJ,hz,hJbar,hJ₀,hJ₁,hJk,_⟩ :=
      L.exposure_to_boundary_with_spare_bump (by decide) he
    obtain ⟨hzb,hz₀,_,_⟩ := L.middle_boundary_not_mem_extremes
      (by decide : (0 : Fin 6) < 1) (by decide : (1 : Fin 6) < Fin.last 5) hz
    have hzv : z ≠ v := fun h => hz₀ (h.symm ▸ hv)
    have ho₁ : Disjoint V(J) V(M.path 1) := keep hJ hzb hzv 0 hJ₁
    have hok : Disjoint V(J) V(M.path (Fin.last 5)) := keep hJ hzb hzv 4 hJk
    obtain ⟨H,x,hH,hxJ,hxF,hHi⟩ :=
      first_ordinary_contact_after_vertex_rerouting M hJ (hzero.symm ▸ hJ₀) hzb hzv
    refine ⟨H,x,hvM,hH,hHi,?_⟩
    rcases hxF.1 with hb | hP
    · have hxz := (hJbar ⟨hxJ,hb⟩).resolve_left hxF.2
      exact Or.inl (hxz.symm ▸ (by simpa only [Leap.middleBoundary,hl,hr] using hz))
    · obtain ⟨⟨i,hi⟩,hiP⟩ := mem_iUnion.mp hP
      have hi₁ : i ≠ 1 := fun e => disjoint_left.mp ho₁ hxJ (e ▸ hiP)
      have hik : i ≠ Fin.last 5 := fun e => disjoint_left.mp hok hxJ (e ▸ hiP)
      have h₀ := Fin.val_ne_of_ne hi
      have h₁ := Fin.val_ne_of_ne hi₁
      have hlast := Fin.val_ne_of_ne hik
      have hlt := i.isLt
      exact Or.inr ⟨i,by change 1 < i.val; simp at h₀ h₁; omega,
        by change i.val < 5; simp at hlast; omega,hiP⟩
  · intro he
    by_cases hv₀ : v = L.left 0
    · exact Or.inl (hv₀.trans (hl 0).symm)
    obtain ⟨J,z,hJ,hJ₀,hJbar,hz₀,hz,hJd⟩ :=
      L.exterior_attachment_to_boundary (by decide) hv hv₀ he
    have hzb : z ∈ S.Ω.bar := by
      rcases hz with (rfl | rfl) | hz
      · exact (L.bump 1).1.2.2.1
      · exact (L.bump 1).1.2.2.2
      · exact hz.1.1
    have hzv : z ≠ v := fun h => hz₀ (h.symm ▸ hv)
    obtain ⟨H,x,hH,hxJ,hxF,hHi⟩ :=
      first_ordinary_contact_after_vertex_rerouting M hJ (hzero.symm ▸ hJ₀) hzb hzv
    refine Or.inr ⟨H,x,hH,hHi,fun hx => hxF.2 (hJ₀ ⟨hxJ,hzero ▸ hx⟩),?_⟩
    have bar_contact (h : z ∈ ({L.left 1,L.right 1} : Set V) ∨
        z ∈ S.Ω.interval (L.right 1) (L.left 1)) :
        z ∈ V(M.path 1) ∪ S.Ω.interval (M.right 1) (M.left 1) := by
      rcases h with (rfl | rfl) | h
      · exact Or.inl (hl 1 ▸ (M.bump 1).1.1.left_mem)
      · exact Or.inl (hr 1 ▸ (M.bump 1).1.1.right_mem)
      · exact Or.inr (by simpa only [hl,hr] using h)
    rcases hxF.1 with hx | hx
    · exact ((hJbar ⟨hxJ,hx⟩).resolve_left hxF.2).symm ▸ bar_contact hz
    · obtain ⟨⟨i,hi⟩,hxP⟩ := mem_iUnion.mp hx
      by_cases e : i = 1
      · exact Or.inl (e ▸ hxP)
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        exact (disjoint_left.mp (keep hJ hzb hzv j (hJd j.succ hi e)) hxJ hxP).elim

/-- Choose the deleted vertex before stabilising the ordinary bumps.
In the unexposed case the minimal tail is taken over all leaps with
the same feet, so the minimum still applies after proper rerouting. -/
theorem Leap.exists_stable_crossing_deletion_without_jumps (L : Leap S 5)
    (hc : S.IsKConnected 4) (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b) :
    ∃ (M : Leap S 5) (v : V) (A B : Set V)
      (R : OrderedLinkage (S.deleteBarVertex v).G A B 5)
      (hb : ∀ i : Fin 5,
        IsBump (S.deleteBarVertex v) (M.path i.succ) (M.left i.succ) (M.right i.succ)),
      M.feet = L.feet ∧ v ∈ V(M.path 0) ∧ (M.ExposedAt v ∨ M.OuterContactAt v) ∧
      M.NoJumpAfterDeleting v ∧
      (∀ i, (pathWalkTS (hb i).1.1.symm).support = List.ofFn (R.vertex i)) ∧
      R.frame = (S.deleteBarVertex v).Ω.bar ∪ ⋃ i : Fin 5, V(M.path i.succ) ∧
      V((S.deleteBarVertex v).G) \ R.frame ⊆ R.StableOutside ∧
      ∀ i (p q : Fin (R.length i + 1)), (S.deleteBarVertex v).G.Adj (R.vertex i p) (R.vertex i q) →
        p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1 := by
  classical
  have unique (M : Leap S 5) (a b : V) (ha : M.ExposedAt a) (hb : M.ExposedAt b) : a = b := by
    obtain ⟨N,_,_,_,ha',hb'⟩ := M.restrict_exposures_to_four ha hb
    exact hone N a b ha' hb'
  have choose_vertex : ∃ (N : Leap S 5) (v : V), N.feet = L.feet ∧ v ∈ V(N.path 0) ∧
      (N.ExposedAt v ∨ N.OuterContactAt v) ∧
      ∀ M : Leap S 5, M.feet = N.feet → M.path 0 = N.path 0 →
        (N.ExposedAt v → M.ExposedAt v) → (N.OuterContactAt v → M.OuterContactAt v) →
        M.NoJumpAfterDeleting v := by
    by_cases he : ∃ (N : Leap S 5) (v : V), N.feet = L.feet ∧ N.ExposedAt v
    · obtain ⟨N,v,hfeet,hexp⟩ := he
      have hv : v ∈ V(N.path 0) := by
        obtain ⟨_,_,h,_,_,_⟩ := hexp
        exact h
      exact ⟨N,v,hfeet,hv,Or.inl hexp,fun M _ _ he _ i hi P a b hP hvP hd ha hb =>
        M.no_jump_after_deleting_exposure (by decide) hno unique (he hexp) hi hP hvP hd ha hb⟩
    let eligible (n : ℕ) := ∃ (N : Leap S 5) (v : V) (D : Graph V E), N.feet = L.feet ∧
      N.OuterContactAt v ∧ IsGraphPathWithEnds (N.path 0) D v (N.right 0) ∧ V(D).ncard = n
    have hsome : ∃ n, eligible n :=
      ⟨_,L,L.left 0,L.path 0,rfl,Or.inl rfl,(L.bump 0).1.1.of_le le_rfl,rfl⟩
    obtain ⟨N,v,D,hfeet,hcontact,hD,hcard⟩ := Nat.find_spec hsome
    refine ⟨N,v,hfeet,hD.le.vertexSet_mono hD.left_mem,Or.inr hcontact,?_⟩
    intro M hm hzero _ ho i hi P a b hP hvP hd ha hb
    have hD' : IsGraphPathWithEnds (M.path 0) D v (M.right 0) := by
      simpa only [hzero,Leap.right,hm] using hD
    refine M.no_jump_after_deleting_minimum_contact (by decide) hno
      (fun x hx => he ⟨M,x,hm.trans hfeet,hx⟩) hD' (ho hcontact) ?_ hi hP hvP hd ha hb
    intro N' v' T hf _ hcT hT
    rw [hcard]
    exact Nat.find_min' hsome ⟨N',v',T,hf.trans (hm.trans hfeet),hcT,hT,rfl⟩
  obtain ⟨N,v,hNL,hv,hcN,hjN⟩ := choose_vertex
  obtain ⟨M,R₀,R,hb,hMN,hzero,hR₀,hproper,hlist,hframe,hstable,hchord⟩ :=
    N.exists_stable_ordinary_after_vertex_deletion hc hv
  have hR (i : Fin 5) : range (R.vertex i) = V(M.path i.succ) := by
    rw [vertexSet_eq_support_pathWalkTS (hb i).1.1.symm,hlist i]
    exact Set.ext fun _ => List.mem_ofFn.symm
  have hrim : (S.deleteBarVertex v).Ω.bar ⊆
      ((S.deleteBarVertex v).Ω.bar \ range (fun i : Fin 5 => N.right i.succ)) ∪
        range (fun i : Fin 5 => N.right i.succ) := by
    classical
    intro x hx
    by_cases h : x ∈ range (fun i : Fin 5 => N.right i.succ)
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  obtain ⟨hexp,houter⟩ := Leap.vertex_contact_after_proper_rerouting hMN hzero hv hrim hR₀ hR hproper
  exact ⟨M,v,_,_,R,hb,hMN.trans hNL,hzero.symm ▸ hv,hcN.imp hexp houter,
    hjN M hMN hzero hexp houter,hlist,hframe,hstable,hchord⟩

end Paper2.ExtKNTW18Leaps
