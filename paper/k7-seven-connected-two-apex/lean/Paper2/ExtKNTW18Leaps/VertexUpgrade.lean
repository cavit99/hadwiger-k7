module

public import Paper2.ExtKNTW18Leaps.OppositeEnds
public import Paper2.ExtKNTW18Leaps.StripOutcome
public import Paper2.ExtKNTW18Leaps.VertexMiddleCross
public import Paper2.ExtKNTW18Leaps.TunnelSections
import Paper2.ExtKNTW18.RuralLift
public import Paper2.ExtKNTW18Leaps.DiverseLinkage
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- The central bump of a length-five leap is unchanged by exchanging
the two exterior regions. Its ends change direction. -/
theorem Leap.flip_central (L : Leap S 5) :
    L.flip.path 3 = L.path 3 ∧ L.flip.left 3 = L.right 3 ∧ L.flip.right 3 = L.left 3 := by
  have hm : Leap.mirror (3 : Fin 6) = 3 := by decide
  simp only [Leap.flip, Leap.left, Leap.right, Function.comp_apply,
    Leap.oppositeFoot_left, Leap.oppositeFoot_right, hm, and_self]

/-- The one-deletion argument can switch ends once. A surviving cross
on the first pass is kept disjoint from the central spoke in the
second pass, where it forces a separated doublecross. -/
theorem Leap.nearly_rural_of_far_cross_after_stable_deletion (L : Leap S 5)
    (hc : S.IsKConnected 4) (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b)
    (hfar : ∀ (M : Leap S 5) (v : V) {A B : Set V}
      (R : OrderedLinkage (S.deleteBarVertex v).G A B 5)
      (hb : ∀ i : Fin 5,
        IsBump (S.deleteBarVertex v) (M.path i.succ) (M.left i.succ) (M.right i.succ)),
      v ∈ V(M.path 0) → (M.ExposedAt v ∨ M.OuterContactAt v) → M.NoJumpAfterDeleting v →
      A ∪ B = (S.deleteBarVertex v).Ω.bar →
      (∀ i, (pathWalkTS (hb i).1.1.symm).support = List.ofFn (R.vertex i)) →
      R.frame = (S.deleteBarVertex v).Ω.bar ∪ ⋃ i : Fin 5, V(M.path i.succ) →
      V((S.deleteBarVertex v).G) \ R.frame ⊆ R.StableOutside →
      (∀ i (p q : Fin (R.length i + 1)), (S.deleteBarVertex v).G.Adj (R.vertex i p) (R.vertex i q) →
        p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1) →
      ¬ (S.deleteBarVertex v).IsRuralSociety →
      ∃ X : IntervalCross S (M.left 3) (M.right 3),
        Disjoint (V(X.P) ∪ V(X.Q)) V(M.path 3) ∧ v ∉ V(X.P) ∪ V(X.Q)) :
    IsNearlyRural S := by
  by_contra hn
  have hnr (M : Leap S 5) {v : V} (hv : v ∈ V(M.path 0)) : ¬ (S.deleteBarVertex v).IsRuralSociety :=
    fun h => hn (nearlyRural_iff_deleteBarVertex.mpr ⟨v,(M.bump 0).1.1.le.vertexSet_mono hv,h⟩)
  obtain ⟨M,v,A,B,R,hb,_,hv,hC,hj,hbar,hl,hf,hs,hq⟩ :=
    L.exists_stable_crossing_deletion_without_jumps hc hno hone
  obtain ⟨X,hX,_⟩ := hfar M v R hb hv hC hj hbar hl hf hs hq (hnr M hv)
  have hflip := M.flip_central
  have havoid : Disjoint V(M.flip.path ((2 : Fin 5).succ)) (V(X.P) ∪ V(X.Q)) := by
    change Disjoint V(M.flip.path 3) _
    exact hflip.1.symm ▸ hX.symm
  obtain ⟨N,w,A',B',R',hN,hfeet,hprotect,hw,hC',hj',hbar',hl',hf',hs',hq'⟩ :=
    M.flip.exists_stable_crossing_deletion_avoiding_on_spoke hc hno hone
      (D := V(X.P) ∪ V(X.Q)) (j := 2) X.walk_to_boundary_after_deleting havoid
  obtain ⟨Y,hY,hYv⟩ := hfar N w R' hN hw hC' hj' hbar' hl' hf' hs' hq' (hnr N hw)
  have hlN : N.left 3 = M.right 3 := (congrFun hfeet _ : N.left 3 = M.flip.left 3).trans hflip.2.1
  have hrN : N.right 3 = M.left 3 := (congrFun hfeet _ : N.right 3 = M.flip.right 3).trans hflip.2.2
  let X' : IntervalCross S (N.right 3) (N.left 3) :=
    { X with order := hrN.symm ▸ hlN.symm ▸ X.order }
  exact hno (Or.inr (Or.inr (Or.inr (N.separated_doublecross_of_opposite_interval_crosses hj'
    (show (3 : Fin 6) ≠ 0 by decide) X' Y hprotect.symm hY hYv))))

private theorem reversed_bump {U : Society V E} {P : Graph V E} {a b : V}
    (hP : IsBump U P a b) : IsBump U P b a :=
  ⟨Society.IsOmegaPathWithEnds.symm U hP.1,hP.2.trans (pair_comm _ _).subset⟩

private theorem delete_restriction (S : Society V E) (v : V) :
    S.Ω.IsRestriction ({v}ᶜ : Set V) (S.deleteBarVertex v).Ω :=
  ⟨S.Ω.restrict_bar sdiff_subset,(S.Ω.isRestriction_restrict sdiff_subset).2⟩

private theorem flip_outer_list {U : Society V E} {P Q : Graph V E} {a b c d : V}
    (hP : IsBump U P a b) (hQ : IsBump U Q c d) (hQP : Q = P) (hc : c = b) (hd : d = a) :
    (pathWalkTS hQ.1.1.symm).support ++ U.Ω.intervalList hQ.1.2.2.2 hQ.1.2.2.1 =
      (pathWalkTS hP.1.1).support ++ U.Ω.intervalList hP.1.2.2.1 hP.1.2.2.2 := by
  subst Q c d
  rfl

private theorem Leap.far_cross_of_small_inner_rim_cross (L : Leap S 5) {v : V}
    (hb : ∀ i : Fin 5, IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    (C : RimCross (S.deleteBarVertex v).G (stripOrbit hb (Fin.last 5)))
    (hRim : (stripOrbit hb (Fin.last 5)).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ stripOrbit hb (Fin.last 5)})
    (hcount : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path 5)).ncard ≤ 2)
    (hdis : ∀ i, i ≠ 0 → i ≠ 5 → Disjoint (V(C.P) ∪ V(C.Q)) V(L.path i)) :
    ∃ X : IntervalCross S (L.left 3) (L.right 3),
      Disjoint (V(X.P) ∪ V(X.Q)) V(L.path 3) ∧ v ∉ V(X.P) ∪ V(X.Q) := by
  let U := S.deleteBarVertex v
  have hf := L.flip_outside (by decide : 3 ≤ 5)
  let hB : IsBump U (L.flip.path 1) (L.flip.left 1) (L.flip.right 1) :=
    hf.1.symm ▸ hf.2.1.symm ▸ hf.2.2.symm ▸ reversed_bump (hb 4)
  have hSame : stripOrbit hb (Fin.last 5) =
      (pathWalkTS hB.1.1.symm).support ++ U.Ω.intervalList hB.1.2.2.2 hB.1.2.2.1 := by
    rw [flip_outer_list (hb 4) hB hf.1 hf.2.1 hf.2.2]
    simp only [stripOrbit,dite_eq_right (by decide : (5 : ℕ) ≠ 0),
      dite_eq_right (by decide : (Fin.last 5).val ≠ 0),
      dite_eq_left (show (Fin.last 5).val = 5 from rfl), stripOrbitInner]
  let C' : RimCross U.G ((pathWalkTS hB.1.1.symm).support ++
      U.Ω.intervalList hB.1.2.2.2 hB.1.2.2.1) :=
    ⟨C.P,C.Q,C.a,C.b,C.c,C.d,C.pathP,C.pathQ,C.disjoint,hSame ▸ C.ordered,hSame ▸ C.cleanP,hSame ▸ C.cleanQ⟩
  have hP' : C'.P = C.P := rfl
  have hQ' : C'.Q = C.Q := rfl
  have dis (i : Fin 6) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint (V(C.P) ∪ V(C.Q)) V(L.flip.path i) := by
    change Disjoint _ V(L.path (Leap.mirror i))
    exact hdis _ (fun e => hi (Leap.mirror_injective (e.trans (show Leap.mirror (0 : Fin 6) = 0 by decide).symm)))
      (fun e => hi₁ (Leap.mirror_injective (e.trans (show Leap.mirror (1 : Fin 6) = 5 by decide).symm)))
  refine L.flip.no_outer_rim_cross_of_no_coterminal_cross (by decide) ?_ hB C'
    (hSame ▸ hRim) ?_ ?_ ?_ ?_
  · intro P Q a b c d hP hQ hPQ hv hPo hQo _ _ hord
    have hbase : S.Ω.IsClockwiseSeq [L.left 3,L.left 5,L.right 5,L.right 3] :=
      L.ordinary_nested_feet (by decide) (by decide)
    have hfull := clockwise_refine_interval_between S.Ω (A := [L.left 3]) (B := [L.right 3])
      (L.bump 5).1.2.2.1 (L.bump 5).1.2.2.2 hbase
    have ho : [a,b,c,d] <+ [L.left 5] ++
        S.Ω.intervalList (L.bump 5).1.2.2.1 (L.bump 5).1.2.2.2 ++ [L.right 5] := by
      have he : ([L.flip.right 1] ++
          S.Ω.intervalList (L.flip.bump 1).1.2.2.2 (L.flip.bump 1).1.2.2.1 ++ [L.flip.left 1]) =
          ([L.left 5] ++ S.Ω.intervalList (L.bump 5).1.2.2.1 (L.bump 5).1.2.2.2 ++ [L.right 5]) := by
        simp only [hf.2.1,hf.2.2]
        rfl
      exact he ▸ hord
    have hW := hfull.sublist (((List.Sublist.refl [L.left 3]).append ho).append (List.Sublist.refl [L.right 3]))
    exact ⟨⟨P,Q,a,b,c,d,hP,hQ,hPQ,hW⟩,
      L.flip_central.1 ▸ ((hPo 3 (by decide) (by decide)).union_left
        (hQo 3 (by decide) (by decide))),hv⟩
  · rw [hP',hQ']
    exact hSame ▸ hbar
  · intro i hi h1
    rw [hP']
    exact (dis i hi h1).mono_left subset_union_left
  · intro i hi h1
    rw [hQ']
    exact (dis i hi h1).mono_left subset_union_right
  · rw [hP',hQ',hf.1]
    exact hcount

private theorem Leap.exclude_small_outer_rim_cross (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S) (hone : ∀ M : Leap S 4, ∀ x y,
      M.ExposedAt x → M.ExposedAt y → x = y)
    {v : V} (hv : v ∈ V(L.path 0)) (hC : L.ExposedAt v ∨ L.OuterContactAt v) (hj : L.NoJumpAfterDeleting v)
    (hb : ∀ i : Fin 5, IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    (C : RimCross (S.deleteBarVertex v).G (stripOrbit hb 0))
    (hRim : (stripOrbit hb 0).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ stripOrbit hb 0})
    (hcount : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path 1)).ncard ≤ 2)
    (hdis : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint (V(C.P) ∪ V(C.Q)) V(L.path i)) : False := by
  have hP (i) (hx : i ≠ 0) (hy : i ≠ 1) := (hdis i hx hy).mono_left (subset_union_left : V(C.P) ⊆ _)
  have hQ (i) (hx : i ≠ 0) (hy : i ≠ 1) := (hdis i hx hy).mono_left (subset_union_right : V(C.Q) ⊆ _)
  rcases hC with he | ho
  · exact L.no_outer_rim_cross_after_chosen_deletion (by decide) hno (Or.inr he) hj (hb 0)
      C hRim hbar hP hQ hcount
  rcases eq_or_ne v (L.left 0) with rfl | hv₀
  · exact L.no_outer_rim_cross_after_chosen_deletion (by decide) hno (Or.inl rfl) hj (hb 0)
      C hRim hbar hP hQ hcount
  exact L.no_outer_rim_cross_of_no_coterminal_cross (by decide)
    (L.no_outer_coterminal_cross_after_deleting_outer_contact hno hone hv hv₀ ho hj)
      (hb 0) C hRim hbar hP hQ hcount


private theorem Leap.exclude_small_middle_rim_cross (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S) {v : V} (hv : v ∈ V(L.path 0)) (hj : L.NoJumpAfterDeleting v)
    (hb : ∀ i : Fin 5, IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    {i : Fin 6} (hi₀ : i ≠ 0) (hik : i ≠ Fin.last 5)
    (C : RimCross (S.deleteBarVertex v).G (stripOrbit hb i))
    (hRim : (stripOrbit hb i).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ stripOrbit hb i})
    (hcount : ∀ j : Fin 5, ((V(C.P) ∪ V(C.Q)) ∩ V(L.path j.succ)).ncard ≤ 2)
    (hdis : ∀ j : Fin 5, i ≠ j.castSucc → i ≠ j.succ → Disjoint (V(C.P) ∪ V(C.Q)) V(L.path j.succ)) :
    False := by
  let U := S.deleteBarVertex v
  have hi0 : i.val ≠ 0 := fun e => hi₀ (Fin.ext e)
  have hi5 : i.val ≠ 5 := fun e => hik (Fin.ext e)
  let p : Fin 5 := ⟨i.val-1,by have := i.isLt; omega⟩
  let q : Fin 5 := ⟨i.val,by have := i.isLt; omega⟩
  have hp : p.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
  have hq : q.val = i.val := rfl
  have hpq : p.succ < q.succ := by change p.val + 1 < q.val + 1; omega
  let A := U.Ω.intervalList (hb q).1.2.2.2 (hb p).1.2.2.2
  let B := U.Ω.intervalList (hb p).1.2.2.1 (hb q).1.2.2.1
  have horder := L.ordinary_nested_feet (Fin.succ_ne_zero p) hpq
  have hA := intervalList_sublist_of_restriction (delete_restriction S v)
    (hb q).1.2.2.2 (hb p).1.2.2.2 (fun e =>
      (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp horder.1).2).2).1 (by simp [e]))
    (horder.sublist (by simp) : S.Ω.IsClockwiseSeq [L.right q.succ,L.right p.succ])
  have hB := intervalList_sublist_of_restriction (delete_restriction S v)
    (hb p).1.2.2.1 (hb q).1.2.2.1
    (fun e => (List.nodup_cons.mp horder.1).1 (by simp [e]))
    (horder.sublist (by simp) : S.Ω.IsClockwiseSeq [L.left p.succ,L.left q.succ])
  have hEq : stripOrbit hb i =
      (pathWalkTS (L.bump q.succ).1.1.symm).support ++ A ++
      (pathWalkTS (L.bump p.succ).1.1).support ++ B := by
    simp only [stripOrbit,dite_eq_right (by decide : (5 : ℕ) ≠ 0),dite_eq_right hi0,dite_eq_right hi5]
    rfl
  let C' : RimCross U.G ((pathWalkTS (L.bump q.succ).1.1.symm).support ++ A ++
      (pathWalkTS (L.bump p.succ).1.1).support ++ B) :=
    ⟨C.P,C.Q,C.a,C.b,C.c,C.d,C.pathP,C.pathQ,C.disjoint,hEq ▸ C.ordered,hEq ▸ C.cleanP,hEq ▸ C.cleanQ⟩
  have hDis (j : Fin 6) (hj : j ≠ 0) (hjp : j ≠ p.succ) (hjq : j ≠ q.succ) :
      Disjoint (V(C.P) ∪ V(C.Q)) V(L.path j) := by
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    apply hdis l
    · intro e
      have el : i.val = l.val := congrArg Fin.val e
      have he : l = q := Fin.ext (el.symm.trans hq.symm)
      exact hjq (congrArg Fin.succ he)
    · intro e
      have el : i.val = l.val + 1 := congrArg Fin.val e
      have he : l = p := Fin.ext (by omega)
      exact hjp (congrArg Fin.succ he)
  exact L.no_small_middle_rim_cross_after_deletion hno hv hj
    (by change 1 ≤ p.val + 1; omega) (show q.val + 1 = p.val + 1 + 1 by omega)
    hA hB C' (hEq ▸ hRim) (fun x hx =>
      show x ∈ {w | w ∈ (pathWalkTS (L.bump q.succ).1.1.symm).support ++ A ++
        (pathWalkTS (L.bump p.succ).1.1).support ++ B} from hEq ▸ hbar hx)
    (fun j hj hp hq => (hDis j hj hp hq).mono_left subset_union_left)
    (fun j hj hp hq => (hDis j hj hp hq).mono_left subset_union_right) (hcount p) (hcount q)

/-- A low-contact cross after the selected deletion either yields an
obstruction or is confined to the opposite exterior. -/
theorem Leap.far_cross_of_small_rim_cross (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S) (hone : ∀ M : Leap S 4, ∀ x y,
      M.ExposedAt x → M.ExposedAt y → x = y)
    {v : V} (hv : v ∈ V(L.path 0)) (hC : L.ExposedAt v ∨ L.OuterContactAt v) (hj : L.NoJumpAfterDeleting v)
    (hb : ∀ i : Fin 5, IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    {i : Fin 6} (C : RimCross (S.deleteBarVertex v).G (stripOrbit hb i))
    (hRim : (stripOrbit hb i).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ stripOrbit hb i})
    (hcount : ∀ j : Fin 5, ((V(C.P) ∪ V(C.Q)) ∩ V(L.path j.succ)).ncard ≤ 2)
    (hdis : ∀ j : Fin 5, i ≠ j.castSucc → i ≠ j.succ → Disjoint (V(C.P) ∪ V(C.Q)) V(L.path j.succ)) :
    ∃ X : IntervalCross S (L.left 3) (L.right 3),
      Disjoint (V(X.P) ∪ V(X.Q)) V(L.path 3) ∧ v ∉ V(X.P) ∪ V(X.Q) := by
  rcases eq_or_ne i 0 with rfl | hi₀
  · exfalso
    exact L.exclude_small_outer_rim_cross hno hone hv hC hj hb C hRim hbar (hcount 0)
      (fun j hj hj1 => by
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
        apply hdis j (fun e => hj1 (Fin.ext (by
          have h : (0 : Fin 6).val = j.val := congrArg Fin.val e
          change j.val + 1 = 1
          omega))) (Fin.succ_ne_zero j).symm)
  rcases eq_or_ne i (Fin.last 5) with rfl | hik
  · apply L.far_cross_of_small_inner_rim_cross hb C hRim hbar (hcount 4)
    intro j hj hj5
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    apply hdis j
    · intro e
      have h : 5 = j.val := congrArg Fin.val e
      have := j.isLt
      omega
    · intro e
      exact hj5 e.symm
  · exact (L.exclude_small_middle_rim_cross hno hv hj hb hi₀ hik C hRim hbar hcount hdis).elim


private theorem Leap.ordinary_order_after_deletion (L : Leap S 5) (v : V)
    (hb : ∀ i : Fin 5, IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    (i j : Fin 5) (h : i < j) :
    (S.deleteBarVertex v).Ω.IsClockwiseSeq [L.left i.succ,L.left j.succ,L.right j.succ,L.right i.succ] := by
  apply (delete_restriction S v).isClockwiseSeq_iff.mpr
  refine ⟨?_,L.ordinary_nested_feet (Fin.succ_ne_zero i) (Fin.succ_lt_succ_iff.mpr h)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro a (rfl | rfl | rfl | rfl)
  · exact (hb i).1.2.2.1
  · exact (hb j).1.2.2.1
  · exact (hb j).1.2.2.2
  · exact (hb i).1.2.2.2

private theorem Leap.far_tunnel_stub (L : Leap S 5) {v z : V}
    (hb : ∀ i : Fin 5, IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    (hz : z ∈ stripOrbit hb (4 : Fin 5).castSucc) (hz₅ : z ∉ V(L.path 5)) :
    ∃ J b, IsGraphPathWithEnds (S.deleteBarVertex v).G J z b ∧
      V(J) ⊆ (S.deleteBarVertex v).Ω.bar ∪ ⋃ l : Fin 5, V(L.path l.succ) ∧
      Disjoint V(J) V(L.path 5) ∧ Disjoint V(J) V(L.path 3) ∧
      V(J) ∩ S.Ω.bar ⊆ {b} ∧
      ((b = L.left 4 ∨ b ∈ S.Ω.interval (L.left 4) (L.left 5)) ∨
       (b = L.right 4 ∨ b ∈ S.Ω.interval (L.right 5) (L.right 4))) := by
  let U := S.deleteBarVertex v
  have hU := delete_restriction S v
  have horder := L.ordinary_order_after_deletion v hb
  have h45 : S.Ω.IsClockwiseSeq [L.left 3,L.left 4,L.left 5,L.right 5,L.right 4,L.right 3] :=
    clockwise_map_of_increasing L.clockwise (I := [3,4,5,7,8,9]) (by decide)
  have add {a b : V} (ha : a ∈ U.Ω.bar) (hb : b ∈ U.Ω.bar)
      (h : z ∈ U.Ω.interval a b) : z ∈ S.Ω.interval a b :=
    (show z ∈ S.Ω.interval a b ∩ U.Ω.bar from hU.interval_eq ha hb ▸ h).1
  have trivial (hzu : z ∈ U.Ω.bar) (hz₃ : z ∉ V(L.path 3))
      (hs : (z = L.left 4 ∨ z ∈ S.Ω.interval (L.left 4) (L.left 5)) ∨
        (z = L.right 4 ∨ z ∈ S.Ω.interval (L.right 5) (L.right 4))) :
      ∃ J b, IsGraphPathWithEnds U.G J z b ∧
        V(J) ⊆ U.Ω.bar ∪ ⋃ l : Fin 5, V(L.path l.succ) ∧
        Disjoint V(J) V(L.path 5) ∧ Disjoint V(J) V(L.path 3) ∧
        V(J) ∩ S.Ω.bar ⊆ {b} ∧
        ((b = L.left 4 ∨ b ∈ S.Ω.interval (L.left 4) (L.left 5)) ∨
         (b = L.right 4 ∨ b ∈ S.Ω.interval (L.right 5) (L.right 4))) := by
    let W : GraphWalk U.G z z := .nil (U.bar_subset hzu)
    have hV : V(walkSubgraph W) = {z} := by rw [vertexSet_walkSubgraph]; ext; simp [W]
    exact ⟨walkSubgraph W,z,isGraphPathWithEnds_walkSubgraph (List.nodup_singleton _),
      hV.symm ▸ singleton_subset_iff.mpr (Or.inl hzu),
      hV.symm ▸ Set.disjoint_singleton_left.mpr hz₅,hV.symm ▸ Set.disjoint_singleton_left.mpr hz₃,
      hV.symm ▸ inter_subset_left,hs⟩
  rcases strip_attachment_before hb horder hz hz₅ with ⟨h,_⟩ | ⟨j,hj,h⟩
  · exact (by decide : (4 : ℕ) ≠ 0) h |>.elim
  have e : j = 3 := Fin.ext (by change j.val + 1 = 4 at hj; omega)
  subst j
  rcases h with hz4 | h
  · by_cases hzb : z ∈ S.Ω.bar
    · have hzu : z ∈ U.Ω.bar :=
        hU.1.symm ▸ ⟨hzb, ((hb 3).1.1.le.vertexSet_mono hz4).2⟩
      have hz₃ : z ∉ V(L.path 3) := fun h => disjoint_left.mp (L.disjoint (by decide : (4 : Fin 6) ≠ 3)) hz4 h
      exact trivial hzu hz₃ (((L.bump 4).2 ⟨hz4,hzb⟩).elim (fun e => Or.inl (Or.inl e))
        (fun e => Or.inr (Or.inl e)))
    · obtain ⟨J,K,hJ,_,hJL,hKR,_,hJK,_⟩ := (hb 3).1.1.exists_split_at hz4
      refine ⟨J,L.left 4,hJL.symm.mono (hb 3).1.1.le,
        (fun _ hy => Or.inr (mem_iUnion.mpr ⟨3,hJ.vertexSet_mono hy⟩)),
        (L.disjoint (by decide : (4 : Fin 6) ≠ 5)).mono_left hJ.vertexSet_mono,
        (L.disjoint (by decide : (4 : Fin 6) ≠ 3)).mono_left hJ.vertexSet_mono,?_,Or.inl (Or.inl rfl)⟩
      rintro s ⟨hs,hb⟩
      rcases (L.bump 4).2 ⟨hJ.vertexSet_mono hs,hb⟩ with he | he
      · exact he
      · have e : s = L.right 4 := he
        have hz' : L.right 4 ∈ ({z} : Set V) := hJK ▸
          (⟨e ▸ hs,hKR.right_mem⟩ : L.right 4 ∈ V(J) ∩ V(K))
        exact (hzb ((show L.right 4 = z from hz') ▸ (e ▸ hb))).elim
  · have prepare {a b : V} (ha : a ∈ U.Ω.bar) (hb : b ∈ U.Ω.bar)
        (hzU : z ∈ U.Ω.interval a b) (hs : S.Ω.interval a b ⊆ S.Ω.interval (L.left 3) (L.right 3))
        (hside : z ∈ S.Ω.interval a b →
          (z = L.left 4 ∨ z ∈ S.Ω.interval (L.left 4) (L.left 5)) ∨
          (z = L.right 4 ∨ z ∈ S.Ω.interval (L.right 5) (L.right 4))) :
        ∃ J b, IsGraphPathWithEnds U.G J z b ∧
          V(J) ⊆ U.Ω.bar ∪ ⋃ l : Fin 5, V(L.path l.succ) ∧ Disjoint V(J) V(L.path 5) ∧
          Disjoint V(J) V(L.path 3) ∧ V(J) ∩ S.Ω.bar ⊆ {b} ∧
          ((b = L.left 4 ∨ b ∈ S.Ω.interval (L.left 4) (L.left 5)) ∨
           (b = L.right 4 ∨ b ∈ S.Ω.interval (L.right 5) (L.right 4))) := by
      have hzS := add ha hb hzU
      have h3 := hs hzS
      exact trivial hzU.1.1 (fun h =>
        ((L.bump 3).2 ⟨h,h3.1.1⟩).elim (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ h3))
          (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ h3))) (hside hzS)
    rcases h with h | h
    · have ha := S.Ω.mem_interval_of_lt h45 (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
      have hb' := S.Ω.mem_interval_of_lt h45 (i₁ := 0) (i₂ := 2) (i₃ := 5) (by decide) (by decide) (by simp)
      exact prepare (hb 3).1.2.2.1 (hb 4).1.2.2.1 h
        ((S.Ω.interval_subset_interval_right ha).trans (S.Ω.interval_subset_interval_left hb'))
        (fun h => Or.inl (Or.inr h))
    · have ha := S.Ω.mem_interval_of_lt h45 (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
      have hb' := S.Ω.mem_interval_of_lt h45 (i₁ := 0) (i₂ := 3) (i₃ := 5) (by decide) (by decide) (by simp)
      exact prepare (hb 4).1.2.2.2 (hb 3).1.2.2.2 h
        ((S.Ω.interval_subset_interval_left ha).trans (S.Ω.interval_subset_interval_right hb'))
        (fun h => Or.inr (Or.inr h))


/-- A tunnel under the far ordinary bump supplies a cross in the
inner interval of the central bump. Its inside leg already ends
on the boundary, and its other leg may use a stub of the fourth bump. -/
theorem Leap.far_cross_of_inner_tunnel (L : Leap S 5) {v z w : V}
    (hv : v ∈ V(L.path 0))
    (hb : ∀ i : Fin 5, IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    {F : Set V} (hframe : F = (S.deleteBarVertex v).Ω.bar ∪ ⋃ i : Fin 5, V(L.path i.succ))
    (hz : z ∈ stripOrbit hb (4 : Fin 5).castSucc)
    (hw : w ∈ stripOrbit hb (4 : Fin 5).succ)
    (hz₅ : z ∉ V(L.path 5)) (hw₅ : w ∉ V(L.path 5))
    (T : RailTunnel (S.deleteBarVertex v).G (L.path 5) F (L.left 5) (L.right 5) z w) :
    ∃ X : IntervalCross S (L.left 3) (L.right 3),
      Disjoint (V(X.P) ∪ V(X.Q)) V(L.path 3) ∧ v ∉ V(X.P) ∪ V(X.Q) := by
  let U := S.deleteBarVertex v
  have hU := delete_restriction S v
  have hBase : S.Ω.IsClockwiseSeq [L.left 3,L.left 4,L.left 5,L.right 5,L.right 4,L.right 3] :=
    clockwise_map_of_increasing L.clockwise (I := [3,4,5,7,8,9]) (by decide)
  have hwi : w ∈ U.Ω.interval (L.left 5) (L.right 5) := by
    have h' : w ∈ stripOrbitInner hb 4 := by
      rw [stripOrbit,dite_eq_right (by decide : (5 : ℕ) ≠ 0),
        dite_eq_right (by decide : ((4 : Fin 5).succ).val ≠ 0),
        dite_eq_left (show ((4 : Fin 5).succ).val = 5 from rfl)] at hw
      exact hw
    exact ((mem_inner_strip hb 4 w).mp h').resolve_left hw₅
  have hwS : w ∈ S.Ω.interval (L.left 5) (L.right 5) :=
    (show w ∈ S.Ω.interval (L.left 5) (L.right 5) ∩ U.Ω.bar from
      hU.interval_eq (hb 4).1.2.2.1 (hb 4).1.2.2.2 ▸ hwi).1
  obtain ⟨D,b,hD,hDF,hD5,hD3,hDbar,hBloc⟩ := L.far_tunnel_stub hb hz hz₅
  have hDF' : V(D) ⊆ F := hframe.symm ▸ hDF
  have frame_of_rail {i : Fin 6} (hi : i ≠ 0) : V(L.path i) ⊆ F := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact fun s hs => show s ∈ F from hframe.symm ▸
      (show s ∈ U.Ω.bar ∪ ⋃ i : Fin 5, V(L.path i.succ) from Or.inr (mem_iUnion.mpr ⟨j,hs⟩))
  have frame_of_bar {P : Graph V E} (hP : P ≤ U.G) {s : V} (hsP : s ∈ V(P)) (hsB : s ∈ S.Ω.bar) :
      s ∈ F := hframe.symm ▸ (show s ∈ U.Ω.bar ∪ ⋃ i : Fin 5, V(L.path i.succ) from
        Or.inl (hU.1.symm ▸ ⟨hsB,(hP.vertexSet_mono hsP).2⟩))
  have frame_of_ordinary {P : Graph V E} (hP : P ≤ U.G) {s : V} (hsP : s ∈ V(P))
      (hs : s ∈ L.ordinaryFrame) : s ∈ F := by
    rcases hs with h | h
    · exact frame_of_bar hP hsP h
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact frame_of_rail j.property hj
  have notBar {a : V} (ha : a ∈ V(T.middleSection.val) \ {T.p,T.q}) : a ∉ S.Ω.bar := by
    intro h
    rcases (L.bump 5).2 ⟨T.middleSection.property.le.vertexSet_mono ha.1,h⟩ with e | e
    · apply ha.2
      exact Or.inl (show a ∈ ({T.p} : Set V) from T.meetPrefix ▸
        (⟨e.symm ▸ T.leftSection.property.left_mem,ha.1⟩ : a ∈ V(T.leftSection.val) ∩ V(T.middleSection.val)))
    · apply ha.2
      exact Or.inr (show a ∈ ({T.q} : Set V) from T.meetSuffix ▸
        (⟨ha.1,e.symm ▸ T.rightSection.property.right_mem⟩ : a ∈ V(T.middleSection.val) ∩ V(T.rightSection.val)))
  have hx₅ := T.middleSection.property.le.vertexSet_mono T.firstInside.1
  have hy₅ := T.middleSection.property.le.vertexSet_mono T.secondInside.1
  have hleg₁ : V(T.firstLeg.val) ∩ V(L.path 5) ⊆ {T.x} := fun s hs =>
    (T.cleanFirst s hs.1 (frame_of_rail (by decide : (5 : Fin 6) ≠ 0) hs.2)).resolve_right
      (fun e => hz₅ (e ▸ hs.2))
  have hleg₂ : V(T.secondLeg.val) ∩ V(L.path 5) ⊆ {T.y} := fun s hs =>
    (T.cleanSecond s hs.1 (frame_of_rail (by decide : (5 : Fin 6) ≠ 0) hs.2)).resolve_right
      (fun e => hw₅ (e ▸ hs.2))
  obtain ⟨E,hE,hEV,hE5,hET,_⟩ := RailTunnel.extend_leg T.firstLeg.property hD
    T.cleanFirst T.cleanTrunk hDF' hD5
    hx₅ (T.middleSection.property.le.vertexSet_mono T.middleSection.property.left_mem)
    (T.middleSection.property.le.vertexSet_mono T.middleSection.property.right_mem) hleg₁ T.trunkFirst.symm
  have hEbar : V(E) ∩ S.Ω.bar ⊆ {b} := by
    rintro s ⟨hs,hb⟩
    rcases (hEV ▸ hs : s ∈ V(T.firstLeg.val) ∪ V(D)) with h | h
    · rcases T.cleanFirst s h (frame_of_bar T.firstLeg.property.le h hb) with e | e
      · exact (notBar T.firstInside (e ▸ hb)).elim
      · exact hDbar ⟨e.symm ▸ hD.left_mem,hb⟩
    · exact hDbar ⟨h,hb⟩
  have hWbar : V(T.secondLeg.val) ∩ S.Ω.bar ⊆ {w} := by
    rintro s ⟨hs,hb⟩
    exact (T.cleanSecond s hs (frame_of_bar T.secondLeg.property.le hs hb)).resolve_left
      (fun e => notBar T.secondInside (e ▸ hb))
  have hTo : Disjoint (V(T.trunk.val) \ {T.p,T.q}) L.ordinaryFrame := by
    apply Set.disjoint_left.mpr
    rintro s ⟨hs,hsep⟩ hF
    exact hsep (T.cleanTrunk s hs (frame_of_ordinary T.trunk.property.le hs hF))
  have hwInner : w ∈ S.Ω.interval (L.left 3) (L.right 3) :=
    S.Ω.interval_subset_interval_left (S.Ω.mem_interval_of_lt hBase
      (i₁ := 0) (i₂ := 3) (i₃ := 5) (by decide) (by decide) (by simp))
      (S.Ω.interval_subset_interval_right (S.Ω.mem_interval_of_lt hBase
        (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)) hwS)
  have hw3 : w ∉ V(L.path 3) := fun h =>
    ((L.bump 3).2 ⟨h,hwS.1.1⟩).elim (fun e => S.Ω.not_mem_interval_left _ _ (e ▸ hwInner))
      (fun e => S.Ω.not_mem_interval_right _ _ (e ▸ hwInner))
  have hEL3 : Disjoint V(E) V(L.path 3) := by
    rw [hEV]
    refine (Set.disjoint_left.mpr fun s hs h3 => ?_).union_left hD3
    rcases T.cleanFirst s hs (frame_of_rail (by decide : (3 : Fin 6) ≠ 0) h3) with e | e
    · exact disjoint_left.mp (L.disjoint (by decide : (5 : Fin 6) ≠ 3)) hx₅ (e ▸ h3)
    · exact disjoint_left.mp hD3 hD.left_mem (e ▸ h3)
  have hWL3 : Disjoint V(T.secondLeg.val) V(L.path 3) := by
    refine disjoint_left.mpr fun s hs h3 => ?_
    rcases T.cleanSecond s hs (frame_of_rail (by decide : (3 : Fin 6) ≠ 0) h3) with e | e
    · exact disjoint_left.mp (L.disjoint (by decide : (5 : Fin 6) ≠ 3)) hy₅ (e ▸ h3)
    · exact hw3 (e ▸ h3)
  have order := clockwise_insert_between S.Ω (L := [L.left 3,L.left 4]) (M := [L.right 4,L.right 3])
    hBase hwS
  have left_right :
      S.Ω.IsClockwiseSeq [L.left 3,b,L.left 5,w,L.right 5,L.right 3] ∨
      S.Ω.IsClockwiseSeq [L.left 3,L.left 5,w,L.right 5,b,L.right 3] := by
    rcases hBloc with (rfl | h) | (rfl | h)
    · exact Or.inl (order.sublist (by simp))
    · have hs := clockwise_insert_between S.Ω (L := [L.left 3])
        (M := [w,L.right 5,L.right 4,L.right 3]) order h
      exact Or.inl (hs.sublist (by simp))
    · exact Or.inr (order.sublist (by simp))
    · have hs := clockwise_insert_between S.Ω (L := [L.left 3,L.left 4,L.left 5,w]) (M := [L.right 3]) order h
      exact Or.inr (hs.sublist (by simp))
  have hbB : b ∈ S.Ω.bar := left_right.elim (fun h => h.2.1 b (by simp)) (fun h => h.2.1 b (by simp))
  have hbne : b ≠ w := by
    rcases left_right with h | h
    · exact fun e => (List.nodup_cons.mp (List.nodup_cons.mp h.1).2).1 (by simp [e])
    · exact fun e => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp h.1).2).2).1 (by simp [e])
  obtain ⟨J,K,hJ,hK,hJK,hJv,hKv,hJd,hKV⟩ :=
    L.tunnel_reduced_bumps_and_support_after_deletion (by decide : (5 : Fin 6) ≠ 0) hv
      T.leftSection.property T.middleSection.property T.rightSection.property
      T.meetPrefix T.meetSuffix T.disjointEnds T.trunk.property hE.symm T.secondLeg.property
      hTo hE5 hleg₂ hET T.trunkSecond.symm T.firstInside T.secondInside hEbar hWbar hbB hwS.1.1 hbne
  have hK3 : Disjoint V(K) V(L.path 3) :=
    ((hEL3.union_left ((L.disjoint (by decide : (5 : Fin 6) ≠ 3)).mono_left
      T.middleSection.property.le.vertexSet_mono)).union_left hWL3).mono_left hKV
  have hJ3 := hJd 3 (by decide) (by decide)
  rcases left_right with h | h
  · exact ⟨⟨K,J,b,L.left 5,w,L.right 5,hK,reversed_bump hJ,hJK.symm,h⟩,hK3.union_left hJ3,
      fun h => h.elim hKv hJv⟩
  · exact ⟨⟨J,K,L.left 5,w,L.right 5,b,reversed_bump hJ,reversed_bump hK,hJK,h⟩,hJ3.union_left hK3,
      fun h => h.elim hJv hKv⟩


/-- The tunnel cases on the selected side and in the middle of the
transaction after deleting the chosen vertex. -/
def NearVertexTunnelExclusion (S : Society V E) : Prop :=
  ∀ (L : Leap S 5) (v : V),
    v ∈ V(L.path 0) → (L.ExposedAt v ∨ L.OuterContactAt v) → L.NoJumpAfterDeleting v →
    ∀ (hb : ∀ i : Fin 5,
      IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    (j : Fin 5) (z w : V), j ≠ 4 → z ∉ V(L.path j.succ) → w ∉ V(L.path j.succ) →
      z ∈ stripOrbit hb j.castSucc → w ∈ stripOrbit hb j.succ →
      Nonempty (RailTunnel (S.deleteBarVertex v).G (L.path j.succ)
        ((S.deleteBarVertex v).Ω.bar ∪ ⋃ i : Fin 5, V(L.path i.succ))
        (L.left j.succ) (L.right j.succ) z w) → False

/-- In a stable transaction the low-contact cross and all far tunnel
outcomes give a crossing pair on the far side of the central spoke. -/
theorem Leap.far_cross_after_stable_deletion_of_near_tunnel_exclusion (L : Leap S 5)
    (hc : S.IsKConnected 5) (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b)
    (hNear : NearVertexTunnelExclusion S)
    {v : V} {A B : Set V} (R : OrderedLinkage (S.deleteBarVertex v).G A B 5)
    (hb : ∀ i : Fin 5,
      IsBump (S.deleteBarVertex v) (L.path i.succ) (L.left i.succ) (L.right i.succ))
    (hv : v ∈ V(L.path 0)) (hC : L.ExposedAt v ∨ L.OuterContactAt v)
    (hj : L.NoJumpAfterDeleting v) (hAB : A ∪ B = (S.deleteBarVertex v).Ω.bar)
    (hlist : ∀ i, (pathWalkTS (hb i).1.1.symm).support = List.ofFn (R.vertex i))
    (hframe : R.frame = (S.deleteBarVertex v).Ω.bar ∪ ⋃ i : Fin 5, V(L.path i.succ))
    (hstable : V((S.deleteBarVertex v).G) \ R.frame ⊆ R.StableOutside)
    (hchord : ∀ i (p q : Fin (R.length i + 1)), (S.deleteBarVertex v).G.Adj (R.vertex i p) (R.vertex i q) →
      p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1)
    (hnr : ¬ (S.deleteBarVertex v).IsRuralSociety) :
    ∃ X : IntervalCross S (L.left 3) (L.right 3),
      Disjoint (V(X.P) ∪ V(X.Q)) V(L.path 3) ∧ v ∉ V(X.P) ∪ V(X.Q) := by
  let U := S.deleteBarVertex v
  let P (i : Fin 5) := L.path i.succ
  let a (i : Fin 5) := L.left i.succ
  let b (i : Fin 5) := L.right i.succ
  have hcon : U.IsKConnected 4 := connected_after_deleting_vertex ((L.bump 0).1.1.le.vertexSet_mono hv) hc
  have hOrd : Pairwise fun i j => Disjoint V(P i) V(P j) :=
    fun i j h => L.disjoint ((Fin.succ_injective 5).ne h)
  have hRest := delete_restriction S v
  have hJ (i : Fin 5) (Q : Graph V E) (x y : V) (hQ : IsGraphPathWithEnds U.G Q x y)
      (hd : Disjoint V(Q) V(P i)) (hx : x ∈ U.Ω.interval (b i) (a i))
      (hy : y ∈ U.Ω.interval (a i) (b i)) : False :=
    hj i.succ (Fin.succ_ne_zero i) Q x y (hQ.mono (deleteVertices_le _ _))
      (fun h => (hQ.le.vertexSet_mono h).2 rfl) hd
      (show x ∈ S.Ω.interval (b i) (a i) ∩ U.Ω.bar from hRest.interval_eq (hb i).1.2.2.2 (hb i).1.2.2.1 ▸ hx).1
      (show y ∈ S.Ω.interval (a i) (b i) ∩ U.Ω.bar from hRest.interval_eq (hb i).1.2.2.1 (hb i).1.2.2.2 ▸ hy).1
  rcases exists_low_contact_cross_or_tunnel_of_not_rural R P a b (by decide) hcon hb hOrd
      (L.ordinary_order_after_deletion v hb) hJ hAB hframe hlist hstable hchord hnr with
    ⟨i,C,hRim,hCframe,hcount,hDis⟩ | ⟨i,j,z,w,_,hzj,hwj,⟨T⟩,hsides⟩
  · have hCbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ stripOrbit hb i} := by
      rintro x ⟨hx,hxb⟩
      have hxU := hx.elim (fun h => C.pathP.le.vertexSet_mono h) (fun h => C.pathQ.le.vertexSet_mono h)
      exact hCframe ⟨hx,hframe.symm ▸ (show x ∈ U.Ω.bar ∪ ⋃ i : Fin 5, V(P i) from
        Or.inl (hRest.1.symm ▸ ⟨hxb,hxU.2⟩))⟩
    exact L.far_cross_of_small_rim_cross hno hone hv hC hj hb C hRim hCbar hcount hDis
  · obtain ⟨T'⟩ := T.ordinaryRailSections R hb hlist
    have route {z w : V} (hzj : z ∉ V(P j)) (hwj : w ∉ V(P j))
        (T : RailTunnel U.G (P j) R.frame (a j) (b j) z w)
        (hz : z ∈ stripOrbit hb j.castSucc) (hw : w ∈ stripOrbit hb j.succ) :
        ∃ X : IntervalCross S (L.left 3) (L.right 3),
          Disjoint (V(X.P) ∪ V(X.Q)) V(L.path 3) ∧ v ∉ V(X.P) ∪ V(X.Q) := by
      rcases eq_or_ne j 4 with rfl | h
      · exact L.far_cross_of_inner_tunnel hv hb hframe hz hw hzj hwj T
      · exact (hNear L v hv hC hj hb j z w h hzj hwj hz hw ⟨hframe ▸ T⟩).elim
    rcases hsides with ⟨hz,hw⟩ | ⟨hw,hz⟩
    · exact route hzj hwj T' hz hw
    · exact route hwj hzj T'.swapLegs hw hz

/-- A length-five leap with unique exposures at length four is nearly
rural once the near and middle tunnel cases are excluded. The two
deletions use opposite orientations of the same boundary feet. -/
theorem Leap.nearly_rural_of_near_tunnel_exclusion (L : Leap S 5)
    (hc : S.IsKConnected 5) (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b)
    (hNear : NearVertexTunnelExclusion S) : IsNearlyRural S := by
  refine L.nearly_rural_of_far_cross_after_stable_deletion (fun k hk => hc k (by omega)) hno hone ?_
  intro M v A B R hb hv hC hj hAB hlist hframe hstable hchord hnr
  exact M.far_cross_after_stable_deletion_of_near_tunnel_exclusion hc hno hone hNear
    R hb hv hC hj hAB hlist hframe hstable hchord hnr

end Paper2.ExtKNTW18Leaps
