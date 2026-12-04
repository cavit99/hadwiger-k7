module

public import Paper2.ExtKNTW18Leaps.StableTriangle
public import Paper2.ExtKNTW18Leaps.TriangleMiddleCross
public import Paper2.ExtKNTW18Leaps.TunnelSections
public import Paper2.ExtKNTW18Leaps.StableTriangleExterior
import Paper2.ExtKNTW18.Triangle

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem stripOrbit_of_equal_boundary {U : Society V E} {n : ℕ}
    {P : Fin n → Graph V E} {a b : Fin n → V}
    (hΩ : U.Ω = S.Ω)
    (hp : ∀ i, IsBump U (P i) (a i) (b i)) (hq : ∀ i, IsBump S (P i) (a i) (b i))
    (i : Fin (n + 1)) : stripOrbit hp i = stripOrbit hq i := by
  unfold stripOrbit
  split
  · rfl
  · split
    · exact congrArg₂ List.append rfl (intervalList_congr hΩ)
    · split
      · exact congrArg₂ List.append rfl (intervalList_congr hΩ)
      · apply congrArg₂ List.append _ (intervalList_congr hΩ)
        apply congrArg₂ List.append _ rfl
        exact congrArg₂ List.append rfl (intervalList_congr hΩ)

private def RimCross.withRim {G : Graph V E} {I J : List V} (C : RimCross G I)
    (h : I = J) : RimCross G J :=
  ⟨C.P,C.Q,C.a,C.b,C.c,C.d,C.pathP,C.pathQ,C.disjoint,h ▸ C.ordered,h ▸ C.cleanP,h ▸ C.cleanQ⟩

private theorem rim_subset_of_eq {I J : List V} {X : Set V} (e : I = J)
    (h : X ⊆ {x | x ∈ I}) : X ⊆ {x | x ∈ J} :=
  Eq.mp (congrArg (fun L : List V => X ⊆ {x | x ∈ L}) e) h

/-- The triangle-deleted society has no cross with at most two
contacts on each ordinary bump in any of its five strips. -/
theorem Leap.CircuitFrame.Arcs.no_low_contact_triangle_deleted_strip_cross
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {U : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (hb : ∀ j : Fin 4, IsBump U (L.path j.succ) (L.left j.succ) (L.right j.succ))
    (i : Fin 5) (C : RimCross U.G (stripOrbit hb i)) (hN : (stripOrbit hb i).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ stripOrbit hb i})
    (hcount : ∀ j : Fin 4, ((V(C.P) ∪ V(C.Q)) ∩ V(L.path j.succ)).ncard ≤ 2)
    (hdis : ∀ j : Fin 4, i ≠ j.castSucc → i ≠ j.succ →
      Disjoint (V(C.P) ∪ V(C.Q)) V(L.path j.succ)) : False := by
  have eh := stripOrbit_of_equal_boundary hΩ hb (fun j : Fin 4 => L.bump j.succ) i
  have away {r s : Fin 5} (hIdx : ∀ j : Fin 4, i = j.castSucc ∨ i = j.succ →
        j.succ = r ∨ j.succ = s) (k : Fin 5) (hk : k ≠ 0) (hr : k ≠ r) (hs : k ≠ s) :
      Disjoint (V(C.P) ∪ V(C.Q)) V(L.path k) := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    exact hdis j (fun e => (hIdx j (Or.inl e)).elim hr hs) (fun e => (hIdx j (Or.inr e)).elim hr hs)
  have ruleMiddle {r s : Fin 5} (hr : 1 ≤ r) (hrs : s.val = r.val + 1)
      (e : stripOrbit (fun j : Fin 4 => L.bump j.succ) i =
        (pathWalkTS (L.bump s).1.1.symm).support ++
          S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++
          (pathWalkTS (L.bump r).1.1).support ++
          S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1)
      (hIdx : ∀ j : Fin 4, i = j.castSucc ∨ i = j.succ → j.succ = r ∨ j.succ = s) :
      False := by
    let D := C.withRim (eh.trans e)
    apply A.no_small_triangle_deleted_middle_cross hs hC hL hno hnd hG hΩ hr hrs D
      ((eh.trans e) ▸ hN) (rim_subset_of_eq (eh.trans e) hbar)
      (fun k hk hr hs => (away hIdx k hk hr hs).mono_left subset_union_left)
      (fun k hk hr hs => (away hIdx k hk hr hs).mono_left subset_union_right)
    · have hnr := ((by decide : (0 : Fin 5) < 1).trans_le hr).ne'
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hnr
      exact hcount j
    · have hns : s ≠ 0 := by
        intro h
        have he := congrArg Fin.val h
        change s.val = 0 at he
        omega
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hns
      exact hcount j
  fin_cases i
  · let W := pathWalkTS (L.bump 1).1.1.symm
    have e : stripOrbit hb 0 = W.support ++
        S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 := eh.trans rfl
    let D := C.withRim e
    have hIdx : ∀ j : Fin 4, (0 : Fin 5) = j.castSucc ∨ (0 : Fin 5) = j.succ →
        j.succ = 1 ∨ j.succ = 1 := by decide
    exact A.no_triangle_deleted_outer_rim_cross (by decide) hC hs hL hno hnd hG hΩ W
      (isSimple_pathWalkTS _) (vertexSet_eq_support_pathWalkTS _) D (e ▸ hN) (rim_subset_of_eq e hbar)
      (fun k hk hk' => (away hIdx k hk hk' hk').mono_left subset_union_left)
      (fun k hk hk' => (away hIdx k hk hk' hk').mono_left subset_union_right) (hcount 0)
  · exact ruleMiddle (r := 1) (s := 2) (by decide) rfl rfl (by decide)
  · exact ruleMiddle (r := 2) (s := 3) (by decide) rfl rfl (by decide)
  · exact ruleMiddle (r := 3) (s := 4) (by decide) rfl rfl (by decide)
  · let M := L.flip
    let W := pathWalkTS (M.bump 1).1.1.symm
    have hA : M.path 0 = (A.flipArcs (by decide)).crossingBump :=
      L.flip_crossing.1.trans (hL.trans (flip_crossingBump A (by decide)).symm)
    have e : stripOrbit hb 4 = W.support ++
        S.Ω.intervalList (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1 := eh.trans rfl
    let D := C.withRim e
    have hIdx : ∀ j : Fin 4, (4 : Fin 5) = j.castSucc ∨ (4 : Fin 5) = j.succ →
        j.succ = 4 ∨ j.succ = 4 := by decide
    have hOld (k : Fin 5) (hk : k ≠ 0) (hk' : k ≠ 1) :
        Disjoint (V(C.P) ∪ V(C.Q)) V(M.path k) :=
      away hIdx (Leap.mirror k)
        (Leap.mirror_injective.ne hk) (Leap.mirror_injective.ne hk') (Leap.mirror_injective.ne hk')
    exact (A.flipArcs (by decide)).no_triangle_deleted_outer_rim_cross (by decide) hC hs hA hno hnd
      hG hΩ W (isSimple_pathWalkTS _) (vertexSet_eq_support_pathWalkTS _) D (e ▸ hN) (rim_subset_of_eq e hbar)
      (fun k hk hk' => (hOld k hk hk').mono_left subset_union_left)
      (fun k hk hk' => (hOld k hk hk').mono_left subset_union_right) (hcount 3)

/-- Deleting the exposure triangle leaves a rural society. Stabilising
the ordinary transaction preserves the triangle and its middle
attachment, so the remaining cross or tunnel meets the corresponding
exclusion. -/
theorem Leap.CircuitFrame.Arcs.rural_after_exposure_triangle_deletion
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hc : S.IsKConnected 6) (hC : IsTriangle S.G F.cycle)
    (hL : L.path 0 = A.crossingBump) (hno : ¬ HasSocietyObstruction S)
    (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse) :
    let U : Society V E :=
      { S with G := S.G.deleteEdges E(F.cycle)
               finite_E := S.finite_E.subset deleteEdges_le.edgeSet_mono }
    U.IsRuralSociety := by
  dsimp only
  let U : Society V E :=
    { S with G := S.G.deleteEdges E(F.cycle)
             finite_E := S.finite_E.subset deleteEdges_le.edgeSet_mono }
  change U.IsRuralSociety
  by_contra hnr
  obtain ⟨M,F',A',X,Y,R,hb,hcycle,hM,hAB,hlist,hframe,hstable,hchord⟩ :=
    A.exists_stable_triangle_deleted_transaction hs hc hC hL
  change OrderedLinkage U.G X Y 4 at R
  have hUG : U.G = S.G.deleteEdges E(F'.cycle) := hcycle.symm ▸ rfl
  have hC' : IsTriangle S.G F'.cycle := hcycle.symm ▸ hC
  have hconn : U.IsKConnected 4 := connected_after_deleting_triangle hc hC rfl rfl
  let P (j : Fin 4) := M.path j.succ
  let a (j : Fin 4) := M.left j.succ
  let b (j : Fin 4) := M.right j.succ
  have hOrd : Pairwise fun i j => Disjoint V(P i) V(P j) :=
    fun _ _ h => M.disjoint ((Fin.succ_injective _).ne h)
  have ho (i j : Fin 4) (hij : i < j) : U.Ω.IsClockwiseSeq [a i,a j,b j,b i] :=
    M.ordinary_nested_feet (Fin.succ_ne_zero i) (Fin.succ_lt_succ_iff.mpr hij)
  have noExposure : ∀ P x z, P ≤ S.G.deleteEdges E(F'.cycle) → ¬ M.IsExposurePath P x z :=
    fun P x z hP => A'.no_exposure_after_triangle_deletion (by decide) hC' hs hM hno (hnd M) hP
  have noJump (j : Fin 4) (Q : Graph V E) (x y : V) (hQ : IsGraphPathWithEnds U.G Q x y)
      (hd : Disjoint V(Q) V(P j)) (hx : x ∈ U.Ω.interval (b j) (a j))
      (hy : y ∈ U.Ω.interval (a j) (b j)) : False :=
    A'.no_triangle_deleted_path_across_ordinary_bump (by decide) hC' hs hM hnd hno noExposure
      (Fin.succ_ne_zero j) (hUG ▸ hQ) hd (Or.inr hx) (Or.inr hy)
  rcases exists_low_contact_cross_or_tunnel_of_not_rural R P a b (by decide) hconn hb hOrd
    ho noJump hAB hframe hlist hstable hchord hnr with
      ⟨i,C,hN,hCframe,hcount,hdis⟩ | ⟨i,j,z,w,_,hzj,hwj,⟨T⟩,hsides⟩
  · have hBar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ stripOrbit hb i} :=
      fun _ ⟨h,hb⟩ => hCframe ⟨h,hframe.symm ▸ Or.inl hb⟩
    exact A'.no_low_contact_triangle_deleted_strip_cross hs hC' hM hno hnd hUG rfl hb i C hN hBar hcount hdis
  · have hFrameOrd : R.frame = M.ordinaryFrame := by
      rw [hframe,Leap.ordinaryFrame]
      change S.Ω.bar ∪ ⋃ i : Fin 4, V(M.path i.succ) =
        S.Ω.bar ∪ ⋃ i : {i : Fin 5 // i ≠ 0}, V(M.path i)
      congr 1
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨⟨i.succ,Fin.succ_ne_zero i⟩,hi⟩
      · intro hx
        obtain ⟨⟨i,hi⟩,hx⟩ := mem_iUnion.mp hx
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        exact mem_iUnion.mpr ⟨j,hx⟩
    obtain ⟨D⟩ := T.ordinaryRailSections R hb hlist
    rcases hsides with ⟨hz,hw⟩ | ⟨hw,hz⟩
    · exact A'.no_rail_tunnel_after_triangle_deletion hs hC' hM hno hnd hUG rfl hb ho
        (hFrameOrd ▸ D) hzj hwj hz hw
    · exact A'.no_rail_tunnel_after_triangle_deletion hs hC' hM hno hnd hUG rfl hb ho
        (hFrameOrd ▸ D.swapLegs) hwj hzj hw hz

end Paper2.ExtKNTW18Leaps
