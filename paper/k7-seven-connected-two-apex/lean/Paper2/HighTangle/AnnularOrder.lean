module

public import Paper2.HighTangle.AnnulusDrawing
import Paper2.HighTangle.DiscRouting
import GraphMinor.Surface.DiscGrow
import GraphMinor.Surface.Crossing
import GraphMinor.Surface.SphereDisc

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface GM11 GM09.PlanarNests Set

variable {S : Type} [TopologicalSpace S] [T2Space S]

private theorem nonalternating_circle_pairs {F : Set S} (hF : IsOArc F) {a c b d : S}
    (ha : a ∈ F) (hc : c ∈ F) (hb : b ∈ F) (hd : d ∈ F)
    (hac : a ≠ c) (hbd : b ≠ d) (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d)
    (hn : ¬ PairsCrossOn F a c b d) :
    ∃ A B : Set S, A ⊆ F ∧ B ⊆ F ∧ IsCompact A ∧ IsCompact B ∧ IsConnected A ∧ IsConnected B ∧
      a ∈ A ∧ c ∈ A ∧ b ∈ B ∧ d ∈ B ∧ Disjoint A B := by
  classical
  obtain ⟨f, g, hfg, hfa, hfc, hunion⟩ := hF.exists_arcs ha hc hac
  have hga : g 0 = a := hfg.zero.trans hfa
  have hgc : g 1 = c := hfg.one.trans hfc
  have hcap : range f ∩ range g ⊆ {a, c} := by
    rintro x ⟨⟨s, rfl⟩, t, ht⟩
    rcases hfg.meet s t ht.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl hfa
    · exact Or.inr hfc
  let J := F \ {a, c}
  have hbJ : b ∈ J := ⟨hb, fun h => h.elim hab.symm hcb.symm⟩
  have hdJ : d ∈ J := ⟨hd, fun h => h.elim had.symm hcd.symm⟩
  have he : connectedComponentIn J b = connectedComponentIn J d := by
    by_contra h
    exact hn ⟨ha, hb, hc, hd, hac, hbd, hab, had, hcb, hcd, h⟩
  have hcov : connectedComponentIn J b ⊆ range f ∪ range g := hunion.symm ▸
    (connectedComponentIn_subset J b).trans sdiff_subset
  have hconn : IsPreconnected (connectedComponentIn J b) := isPreconnected_connectedComponentIn
  have hchoice : connectedComponentIn J b ⊆ range f ∨ connectedComponentIn J b ⊆ range g := by
    apply isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _
      (isCompact_range hfg.arc_left.1).isClosed (isCompact_range hfg.arc_right.1).isClosed hcov
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨hx, hmem⟩
    exact (connectedComponentIn_subset J b hx).2 (hcap hmem)
  have hbC : b ∈ connectedComponentIn J b := mem_connectedComponentIn hbJ
  have hdC : d ∈ connectedComponentIn J b := he.symm ▸ mem_connectedComponentIn hdJ
  have make (u v : unitInterval → S) (hu : IsArcMap u) (hv : IsArcMap v)
      (hu0 : u 0 = a) (hu1 : u 1 = c) (hv0 : v 0 = a) (hv1 : v 1 = c)
      (hF' : range u ∪ range v = F) (hUv : range u ∩ range v ⊆ {a, c})
      (hbU : b ∈ range u) (hdU : d ∈ range u) :
      ∃ A B : Set S, A ⊆ F ∧ B ⊆ F ∧ IsCompact A ∧ IsCompact B ∧ IsConnected A ∧ IsConnected B ∧
        a ∈ A ∧ c ∈ A ∧ b ∈ B ∧ d ∈ B ∧ Disjoint A B := by
    obtain ⟨p, hp⟩ := hbU
    obtain ⟨q, hq⟩ := hdU
    let K := Icc (min p q) (max p q)
    have hpK : p ∈ K := ⟨min_le_left .., le_max_left ..⟩
    have hqK : q ∈ K := ⟨min_le_right .., le_max_right ..⟩
    have hK : min p q ≤ max p q := hpK.1.trans hpK.2
    have h0 : 0 < min p q := lt_min
      (lt_of_le_of_ne (unitInterval.nonneg p) (fun he => hab (hu0.symm.trans ((congrArg u he).trans hp))))
      (lt_of_le_of_ne (unitInterval.nonneg q) (fun he => had (hu0.symm.trans ((congrArg u he).trans hq))))
    have h1 : max p q < 1 := max_lt
      (lt_of_le_of_ne (unitInterval.le_one p) (fun he => hcb (hu1.symm.trans ((congrArg u he.symm).trans hp))))
      (lt_of_le_of_ne (unitInterval.le_one q) (fun he => hcd (hu1.symm.trans ((congrArg u he.symm).trans hq))))
    refine ⟨range v, u '' K, hF' ▸ subset_union_right, hF' ▸ (image_subset_range _ _).trans subset_union_left,
      isCompact_range hv.1, isCompact_Icc.image hu.1, isConnected_range hv.1,
      (isConnected_Icc hK).image _ hu.1.continuousOn,
      ⟨0, hv0⟩, ⟨1, hv1⟩, ⟨p, hpK, hp⟩, ⟨q, hqK, hq⟩, ?_⟩
    refine Set.disjoint_left.2 ?_
    rintro _ hz ⟨r, hr, rfl⟩
    rcases hUv ⟨mem_range_self r, hz⟩ with h | h
    · exact (h0.trans_le hr.1).ne' (hu.2 ((show u r = a from h).trans hu0.symm))
    · exact (hr.2.trans_lt h1).ne (hu.2 ((show u r = c from h).trans hu1.symm))
  rcases hchoice with h | h
  · exact make f g hfg.arc_left hfg.arc_right hfa hfc hga hgc hunion hcap (h hbC) (h hdC)
  · exact make g f hfg.arc_right hfg.arc_left hga hgc hfa hfc
      ((union_comm _ _).trans hunion) ((inter_comm _ _).subset.trans hcap) (h hbC) (h hdC)

/-- Four points shared by the boundaries of nested discs keep their
alternation order. Each nonalternating pair on the inner boundary can
be connected by disjoint subarcs in the outer disc. -/
theorem shared_boundary_alternation (hS : IsClosedSurface S) (hSphere : IsSphere S)
    {A B : Set S} (hA : IsClosedDisc A) (hB : IsClosedDisc B) (hAB : A ⊆ B)
    {a c b d : S} (ha : a ∈ discBd A ∩ discBd B) (hc : c ∈ discBd A ∩ discBd B)
    (hb : b ∈ discBd A ∩ discBd B) (hd : d ∈ discBd A ∩ discBd B) :
    PairsCrossOn (discBd A) a c b d ↔ PairsCrossOn (discBd B) a c b d := by
  have inward {D E : Set S} (hD : IsClosedDisc D) (hE : IsClosedDisc E) (hDE : D ⊆ E)
      (ha : a ∈ discBd D) (hc : c ∈ discBd D) (hb : b ∈ discBd D) (hd : d ∈ discBd D)
      (h : PairsCrossOn (discBd E) a c b d) : PairsCrossOn (discBd D) a c b d := by
    obtain ⟨_, _, _, _, hac, hbd, hab, had, hcb, hcd, _⟩ := id h
    by_contra hn
    obtain ⟨P, Q, hPD, hQD, hPc, hQc, hPconn, hQconn, hap, hcp, hbq, hdq, hPQ⟩ :=
      nonalternating_circle_pairs hD.isOArc_discBd ha hc hb hd hac hbd hab had hcb hcd hn
    have hsub := (Surface.discBd_subset D).trans hDE
    exact Set.not_disjoint_iff_nonempty_inter.2
      (disc_crossing E P Q a c b d hE (hPD.trans hsub) (hQD.trans hsub)
        hPc hQc hPconn hQconn hap hcp hbq hdq h) hPQ
  have other {D : Set S} (hD : IsClosedDisc D) :
      ∃ D' : Set S, IsClosedDisc D' ∧ discBd D' = discBd D ∧ D ∪ D' = univ ∧
        D ∩ D' = discBd D := by
    obtain ⟨E, F, _, hE, hF, hEbd, hFbd, hu, hi, _, hall⟩ :=
      sphere_disc S hSphere (discBd D) hD.isOArc_discBd
    rcases hall D hD rfl with rfl | rfl
    · exact ⟨F, hF, hFbd, hu, hi⟩
    · exact ⟨E, hE, hEbd, (union_comm _ _).trans hu, (inter_comm _ _).trans hi⟩
  obtain ⟨A', hA', hA'bd, hAunion, hAinter⟩ := other hA
  obtain ⟨B', hB', hB'bd, _, hBinter⟩ := other hB
  have hB'A' : B' ⊆ A' := by
    intro x hx
    rcases (show x ∈ A ∪ A' from hAunion.symm ▸ mem_univ x) with hxA | hxA'
    · have hxBdB : x ∈ discBd B := hBinter ▸ ⟨hAB hxA, hx⟩
      have hxF : x ∈ frontier B := (GM14.IsClosedDisc.frontier_eq_discBd hS hB).symm ▸ hxBdB
      have hxBdA : x ∈ discBd A := GM14.IsClosedDisc.frontier_eq_discBd hS hA ▸
        (show x ∈ frontier A from ⟨subset_closure hxA, fun h => hxF.2 (interior_mono hAB h)⟩)
      exact (show x ∈ A ∩ A' from hAinter.symm ▸ hxBdA).2
    · exact hxA'
  refine ⟨?_, inward hA hB hAB ha.1 hc.1 hb.1 hd.1⟩
  intro h
  rw [← hB'bd]
  exact inward hB' hA' hB'A' (hB'bd.symm ▸ ha.2) (hB'bd.symm ▸ hc.2)
    (hB'bd.symm ▸ hb.2) (hB'bd.symm ▸ hd.2) (hA'bd.symm ▸ h)

/-- A replacement disc missing a plane cycle in its interior retains the
alternation of their shared contacts on either side of that cycle. -/
theorem plane_taper_preserves_alternation {A F : Set ℂ} (hA : IsClosedDisc A) (hF : IsOArc F)
    (havoids : Disjoint (discInt A) F) {a c b d : ℂ}
    (ha : a ∈ discBd A) (hc : c ∈ discBd A) (hb : b ∈ discBd A) (hd : d ∈ discBd A)
    (h : PairsCrossOn F a c b d) : PairsCrossOn (discBd A) a c b d := by
  obtain ⟨_, _, _, _, hac, hbd, hab, had, hcb, hcd, _⟩ := id h
  by_contra hn
  obtain ⟨P, Q, hP, hQ, hPc, hQc, hPconn, hQconn, hap, hcp, hbq, hdq, hPQ⟩ :=
    nonalternating_circle_pairs hA.isOArc_discBd ha hc hb hd hac hbd hab had hcb hcd hn
  have hPA : P ⊆ A := hP.trans (Surface.discBd_subset A)
  have hQA : Q ⊆ A := hQ.trans (Surface.discBd_subset A)
  let J := isJordanParts hF.some
  have hcover : discInt A ⊆ inner F ∪ outer F := by
    rw [J.union_eq]
    exact fun v hv hf => Set.disjoint_left.1 havoids hv hf
  apply Set.not_disjoint_iff_nonempty_inter.2 _ hPQ
  rcases IsPreconnected.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint hcover
      hA.isPreconnected_discInt with hin | hout
  · have hsub : A ⊆ closedInner F := by
      change A ⊆ inner F ∪ F
      rw [← J.closure_inner]
      exact hA.subset_closure_discInt.trans (closure_mono hin)
    obtain ⟨hD, hDF⟩ := isClosedDisc_closedInner hF
    exact disc_crossing _ _ _ _ _ _ _ hD (hPA.trans hsub) (hQA.trans hsub)
      hPc hQc hPconn hQconn hap hcp hbq hdq (hDF.symm ▸ h)
  · have hsub : A ⊆ (inner F)ᶜ := by
      apply hA.subset_closure_discInt.trans ((closure_mono hout).trans ?_)
      rw [J.closure_outer]
      exact union_subset (fun _ z hz => Set.disjoint_left.1 J.disjoint hz z)
        (fun _ z hz => J.inner_subset_compl hz z)
    exact exterior_disc_crossing hF (hPA.trans hsub) (hQA.trans hsub) hPc hPconn.isPreconnected
      hQconn.isPreconnected hap hcp hbq hdq h

private theorem annular_alternation_one_way {F B : Set S}
    (hF : IsOArc F) (hB : IsClosedDisc B) (hFB : F ⊆ B)
    {ι : Type} (u v : ι ↪ S) (Q : ι → Set S)
    (hUF : ∀ i, u i ∈ F)
    (hQ : ∀ i, IsCompact (Q i) ∧ IsConnected (Q i) ∧ Q i ⊆ B ∧
      u i ∈ Q i ∧ v i ∈ Q i ∧ Q i ∩ F = {u i})
    (hDis : Pairwise fun i j => Disjoint (Q i) (Q j))
    {a c b d : ι} (h : PairsCrossOn (discBd B) (v a) (v c) (v b) (v d)) :
    PairsCrossOn F (u a) (u c) (u b) (u d) := by
  obtain ⟨_, _, _, _, hac, hbd, hab, had, hcb, hcd, _⟩ := id h
  have hne₁ := fun h => hac (congrArg v h)
  have hne₂ := fun h => hbd (congrArg v h)
  have hne₃ := fun h => hab (congrArg v h)
  have hne₄ := fun h => had (congrArg v h)
  have hne₅ := fun h => hcb (congrArg v h)
  have hne₆ := fun h => hcd (congrArg v h)
  by_contra hn
  obtain ⟨A, D, hAF, hDF, hAc, hDc, hAconn, hDconn, ha, hc, hb, hd, hAD⟩ :=
    nonalternating_circle_pairs hF (hUF a) (hUF c) (hUF b) (hUF d)
      (u.injective.ne hne₁) (u.injective.ne hne₂) (u.injective.ne hne₃)
      (u.injective.ne hne₄) (u.injective.ne hne₅) (u.injective.ne hne₆) hn
  let join (K : Set S) (r s : ι) := (K ∪ Q r) ∪ Q s
  have join_mem (K : Set S) (r s : ι) {x : S} :
      x ∈ join K r s ↔ x ∈ K ∨ x ∈ Q r ∨ x ∈ Q s := by
    change (x ∈ K ∨ x ∈ Q r) ∨ x ∈ Q s ↔ _
    exact or_assoc
  have hJoin (K : Set S) {r s : ι} (hKF : K ⊆ F) (hKc : IsCompact K) (hKconn : IsConnected K)
      (hr : u r ∈ K) (hs : u s ∈ K) :
      IsCompact (join K r s) ∧ IsConnected (join K r s) ∧ join K r s ⊆ B ∧
        v r ∈ join K r s ∧ v s ∈ join K r s := by
    have hrQ := hQ r
    have hsQ := hQ s
    exact ⟨(hKc.union hrQ.1).union hsQ.1,
      IsConnected.union ⟨u s, Or.inl hs, hsQ.2.2.2.1⟩
        (IsConnected.union ⟨u r, hr, hrQ.2.2.2.1⟩ hKconn hrQ.2.1) hsQ.2.1,
      union_subset (union_subset (hKF.trans hFB) hrQ.2.2.1) hsQ.2.2.1,
      Or.inl (Or.inr hrQ.2.2.2.2.1), Or.inr hsQ.2.2.2.2.1⟩
  have hMeet (x : S) (i : ι) (hQx : x ∈ Q i) (hxF : x ∈ F) : x = u i :=
    (hQ i).2.2.2.2.2.subset ⟨hQx, hxF⟩
  obtain ⟨acC, acConn, acSub, va, vc⟩ := hJoin A hAF hAc hAconn ha hc
  obtain ⟨bdC, bdConn, bdSub, vb, vd⟩ := hJoin D hDF hDc hDconn hb hd
  have hAll : Disjoint (join A a c) (join D b d) := by
    refine Set.disjoint_left.2 fun x hx hy => ?_
    rcases (join_mem A a c).1 hx with hA | hQa | hQc <;>
      rcases (join_mem D b d).1 hy with hD | hQb | hQd
    · exact Set.disjoint_left.1 hAD hA hD
    · exact Set.disjoint_left.1 hAD ((hMeet x b hQb (hAF hA)) ▸ hA) hb
    · exact Set.disjoint_left.1 hAD ((hMeet x d hQd (hAF hA)) ▸ hA) hd
    · exact Set.disjoint_left.1 hAD ha ((hMeet x a hQa (hDF hD)) ▸ hD)
    · exact Set.disjoint_left.1 (hDis hne₃) hQa hQb
    · exact Set.disjoint_left.1 (hDis hne₄) hQa hQd
    · exact Set.disjoint_left.1 hAD hc ((hMeet x c hQc (hDF hD)) ▸ hD)
    · exact Set.disjoint_left.1 (hDis hne₅) hQc hQb
    · exact Set.disjoint_left.1 (hDis hne₆) hQc hQd
  exact (Set.disjoint_iff_inter_eq_empty.1 hAll ▸
    disc_crossing _ _ _ _ _ _ _ hB acSub bdSub acC bdC acConn bdConn va vc vb vd h).ne_empty rfl

/-- Disjoint proper annular rungs preserve the crossing relation on the
two rims. This gives registration independently of the orientation
chosen for either boundary cycle. -/
theorem annular_rungs_preserve_alternation
    (hS : IsClosedSurface S) (hSphere : IsSphere S)
    {A B : Set S} (hA : IsClosedDisc A) (hB : IsClosedDisc B) (hAB : A ⊆ interior B)
    {ι : Type} (u v : ι ↪ S) (Q : ι → Set S)
    (hu : ∀ i, u i ∈ discBd A) (hv : ∀ i, v i ∈ discBd B)
    (hQ : ∀ i, IsCompact (Q i) ∧ IsConnected (Q i) ∧ Q i \ {u i, v i} ⊆ interior B \ A ∧
      u i ∈ Q i ∧ v i ∈ Q i ∧ Q i ∩ discBd A = {u i} ∧ Q i ∩ discBd B = {v i})
    (hDis : Pairwise fun i j => Disjoint (Q i) (Q j))
    (a c b d : ι) :
    PairsCrossOn (discBd A) (u a) (u c) (u b) (u d) ↔
      PairsCrossOn (discBd B) (v a) (v c) (v b) (v d) := by
  have hIn (i : ι) : Q i ⊆ B := by
    intro x hx
    by_cases he : x ∈ ({u i, v i} : Set S)
    · rcases he with (rfl : x = u i) | (rfl : x = v i)
      · exact interior_subset (hAB (Surface.discBd_subset A (hu i)))
      · exact Surface.discBd_subset B (hv i)
    · exact interior_subset ((hQ i).2.2.1 ⟨hx, he⟩).1
  have hExt : ∃ A' : Set S, IsClosedDisc A' ∧ discBd A' = discBd A ∧
      A ∪ A' = univ ∧ A ∩ A' = discBd A := by
    obtain ⟨D, E, _, hD, hE, hDbd, hEbd, hDE, hDE', _, hall⟩ :=
      sphere_disc S hSphere (discBd A) hA.isOArc_discBd
    rcases hall A hA rfl with rfl | rfl
    · exact ⟨E, hE, hEbd, hDE, hDE'⟩
    · exact ⟨D, hD, hDbd, (union_comm _ _).trans hDE, (inter_comm _ _).trans hDE'⟩
  obtain ⟨A', hA', hAbd, hUnion, hInter⟩ := hExt
  have hABdis : Disjoint A (discBd B) := by
    rw [← GM14.IsClosedDisc.frontier_eq_discBd hS hB]
    exact Set.disjoint_left.2 (fun _ hx hy => hy.2 (hAB hx))
  have hOutside : Aᶜ ⊆ A' := by
    intro x hx
    exact (show x ∈ A ∪ A' from hUnion.symm ▸ mem_univ x).resolve_left hx
  have hOut (i : ι) : Q i ⊆ A' := by
    intro x hx
    by_cases he : x ∈ ({u i, v i} : Set S)
    · rcases he with (rfl : x = u i) | (rfl : x = v i)
      · exact ((hInter.symm ▸ hu i) : u i ∈ A ∩ A').2
      · exact hOutside (fun h => Set.disjoint_left.1 hABdis h (hv i))
    · exact hOutside ((hQ i).2.2.1 ⟨hx, he⟩).2
  constructor
  · intro h
    apply annular_alternation_one_way hB.isOArc_discBd hA'
      (fun x hx => hOutside (fun h => Set.disjoint_left.1 hABdis h hx)) v u Q hv
      (fun i => ⟨(hQ i).1, (hQ i).2.1, hOut i, (hQ i).2.2.2.2.1, (hQ i).2.2.2.1,
        (hQ i).2.2.2.2.2.2⟩) hDis
    exact hAbd.symm ▸ h
  · exact annular_alternation_one_way hA.isOArc_discBd hB
      (fun _ h => interior_subset (hAB (Surface.discBd_subset A h))) u v Q hu
      (fun i => ⟨(hQ i).1, (hQ i).2.1, hIn i, (hQ i).2.2.2.1, (hQ i).2.2.2.2.1,
        (hQ i).2.2.2.2.2.1⟩) hDis


/-- Trim crossing paths to proper annular rungs and register their feet
on the two rims by the same four-point crossing relation. -/
theorem registered_annular_rungs
    (hS : IsClosedSurface S) (hSphere : IsSphere S) {H C D : Drawing S}
    (hC : C.IsSubdrawing H) (hD : D.IsSubdrawing H)
    {A B : Set S} (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    (haC : discBd A = C.U) (hbD : discBd B = D.U) (hAB : A ⊆ interior B)
    {ι : Type} (P : ι → Drawing S) (a b : ι → S)
    (hP : ∀ i, (P i).IsSubdrawing H ∧ (P i).IsPathBetween (a i) (b i))
    (hDis : Pairwise fun i j => Disjoint (P i).V (P j).V)
    (ha : ∀ i, a i ∈ interior A) (hb : ∀ i, b i ∉ B) :
    ∃ (Q : ι → Drawing S) (u v : ι ↪ S),
      (∀ i, (Q i).IsSubdrawing (P i) ∧ (Q i).IsPathBetween (u i) (v i) ∧
        u i ∈ C.V ∧ v i ∈ D.V ∧ (Q i).U ∩ C.U = {u i} ∧ (Q i).U ∩ D.U = {v i} ∧
        (Q i).U \ {u i, v i} ⊆ interior B \ A) ∧
      (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      ∀ i k j l, PairsCrossOn C.U (u i) (u k) (u j) (u l) ↔
        PairsCrossOn D.U (v i) (v k) (v j) (v l) := by
  have haF := (GM14.IsClosedDisc.frontier_eq_discBd hS hA).trans haC
  have hbF := (GM14.IsClosedDisc.frontier_eq_discBd hS hB).trans hbD
  obtain ⟨Q, u, v, hQ, hQdis⟩ := extract_annular_rungs hC hD hA.isCompact.isClosed
    hB.isCompact.isClosed haF hbF hAB P a b hP hDis ha hb
  refine ⟨Q, u, v, hQ, hQdis, fun i k j l => ?_⟩
  have hu (i) : u i ∈ discBd A := haC.symm ▸ C.V_subset_U (hQ i).2.2.1
  have hv (i) : v i ∈ discBd B := hbD.symm ▸ D.V_subset_U (hQ i).2.2.2.1
  have hvu (i) : u i ≠ v i := by
    intro h
    have hvb : v i ∈ frontier B := hbF.symm ▸ D.V_subset_U (hQ i).2.2.2.1
    exact hvb.2 (h ▸ hAB (Surface.discBd_subset A (hu i)))
  have hGeom (i) : IsCompact (Q i).U ∧ IsConnected (Q i).U := by
    obtain ⟨f, _, _⟩ := GM14.isLine_of_isPathBetween (hQ i).2.1 (hvu i)
    have he : range (Subtype.val ∘ f) = (Q i).U := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact (f t).property
      · intro hz
        obtain ⟨t, ht⟩ := f.surjective ⟨z, hz⟩
        exact ⟨t, congrArg Subtype.val ht⟩
    have hcont : Continuous (Subtype.val ∘ f) := continuous_subtype_val.comp f.continuous
    exact he ▸ ⟨isCompact_range hcont, isConnected_range hcont⟩
  have hSpec (i) : IsCompact (Q i).U ∧ IsConnected (Q i).U ∧
      (Q i).U \ {u i, v i} ⊆ interior B \ A ∧ u i ∈ (Q i).U ∧ v i ∈ (Q i).U ∧
      (Q i).U ∩ discBd A = {u i} ∧ (Q i).U ∩ discBd B = {v i} := by
    obtain ⟨_, hpath, _, _, hc, hd, hAnn⟩ := hQ i
    exact ⟨(hGeom i).1, (hGeom i).2, hAnn, (Q i).V_subset_U (path_start_mem hpath),
      (Q i).V_subset_U (path_start_mem (Drawing.IsPathBetween.symm hpath)), haC.symm ▸ hc, hbD.symm ▸ hd⟩
  have hPointDis : Pairwise fun i j => Disjoint (Q i).U (Q j).U := by
    intro i j hne
    have hi := (hQ i).1.trans (hP i).1
    have hj := (hQ j).1.trans (hP j).1
    rw [Set.disjoint_iff_inter_eq_empty, GM14.U_inter_of_disjoint hi hj
      (disjoint_E_of_disjoint_V hi hj (hQdis hne)), ← Set.disjoint_iff_inter_eq_empty]
    exact hQdis hne
  rw [← haC, ← hbD]
  exact annular_rungs_preserve_alternation hS hSphere hA hB hAB u v
    (fun i => (Q i).U) hu hv hSpec hPointDis i k j l

end Paper2.HighTangle
