module

public import Paper2.ExtKNTW18Leaps.StableStrip
public import Paper2.ExtKNTW18Leaps.TriangleCrossElimination
import Paper2.ExtKNTW18.Triangle
import GraphMinor.GM06.Section3Basic

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- Properly stabilising the ordinary bumps after triangle-edge
deletion preserves the crossing bump and a middle path from the third
triangle tip. The middle path may acquire an earlier contact. -/
theorem Leap.CircuitFrame.Arcs.exists_stable_triangle_deleted_transaction
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs) (hs : S.G.Simple)
    (hc : S.IsKConnected 6) (hC : IsTriangle S.G F.cycle)
    (hL : L.path 0 = A.crossingBump) :
    let U : Society V E :=
      { S with G := S.G.deleteEdges E(F.cycle)
               finite_E := S.finite_E.subset deleteEdges_le.edgeSet_mono }
    ∃ (M : Leap S 4) (F' : M.CircuitFrame) (A' : F'.Arcs) (X Y : Set V)
      (R : OrderedLinkage U.G X Y 4)
      (hb : ∀ i : Fin 4, IsBump U (M.path i.succ) (M.left i.succ) (M.right i.succ)),
      F'.cycle = F.cycle ∧ M.path 0 = A'.crossingBump ∧ X ∪ Y = U.Ω.bar ∧
      (∀ i, (pathWalkTS (hb i).1.1.symm).support = List.ofFn (R.vertex i)) ∧
      R.frame = U.Ω.bar ∪ ⋃ i : Fin 4, V(M.path i.succ) ∧
      V(U.G) \ R.frame ⊆ R.StableOutside ∧
      ∀ i (p q : Fin (R.length i + 1)), U.G.Adj (R.vertex i p) (R.vertex i q) →
        p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1 := by
  dsimp only
  let U : Society V E :=
    { S with G := S.G.deleteEdges E(F.cycle)
             finite_E := S.finite_E.subset deleteEdges_le.edgeSet_mono }
  have hle : U.G ≤ S.G := deleteEdges_le
  have hconn := connected_after_deleting_triangle hc hC (U := U) rfl rfl
  have hb (i : Fin 4) : IsBump U (L.path i.succ) (L.left i.succ) (L.right i.succ) :=
    ⟨⟨(L.bump i.succ).1.1.of_le
      (A.ordinary_bump_le_triangle_deleted hC hs hL (Fin.succ_ne_zero i)), (L.bump i.succ).1.2⟩,
      (L.bump i.succ).2⟩
  have hcover := triangle_crossing_cover A hC hL
  have hD : ∀ x ∈ V(L.path 0), ∃ a ∈ U.Ω.bar, ∃ W : GraphWalk U.G x a,
      ∀ w ∈ W.support, w ∈ V(L.path 0) := by
    intro x hx
    have anchor {i : Fin 3} (hx : x ∈ V(F.spoke i))
        (hle : V(F.spoke i) ⊆ V(L.path 0)) :
        ∃ W : GraphWalk U.G x (F.root i), ∀ w ∈ W.support, w ∈ V(L.path 0) := by
      have h := (F.path i).1
      have hS := le_deleteEdges_of_vertex_inter_singleton hs h.le F.circuit.1 (F.path i).2.2.subset
      obtain ⟨P,hP,_,hXp⟩ := (h.of_le hS).exists_subpath hx h.left_mem
      obtain ⟨W,_,hW,_⟩ := hXp.2
      refine ⟨W.mono hXp.le,fun w hw => hle (hP.vertexSet_mono ?_)⟩
      have hsupp : w ∈ W.support := GraphWalk.support_mono hXp.le W ▸ hw
      exact hW ▸ (show w ∈ {y | y ∈ W.support} from hsupp)
    rcases (hcover ▸ hx : x ∈ V(F.spoke 0) ∪ V(F.spoke 1)) with h | h
    · have hr : F.root 0 ∈ U.Ω.bar := F.root_zero.symm ▸ (L.bump 0).1.2.2.1
      exact ⟨_,hr,anchor h (hcover.symm ▸ subset_union_left)⟩
    · have hr : F.root 1 ∈ U.Ω.bar := F.root_one.symm ▸ (L.bump 0).1.2.2.2
      exact ⟨_,hr,anchor h (hcover.symm ▸ subset_union_right)⟩
  obtain ⟨R₀,R,Q,hQ,hR₀,_,hproper,hlist,hQdis,hQ₀,hframe,hstable,hchord⟩ :=
    exists_stable_rerouting_of_bumps (fun j hj => hconn j (by omega)) hb
      (fun i j hij => L.disjoint ((Fin.succ_injective _).ne hij))
      (fun i => L.disjoint (Fin.succ_ne_zero i)) hD
  have hQB (i : Fin 4) : IsBump S (Q i) (L.left i.succ) (L.right i.succ) :=
    ⟨⟨(hQ i).1.1.mono hle, (L.bump i.succ).1.2⟩, (hQ i).2⟩
  let M := L.withOrdinaryBumps Q hQB hQdis (fun i => (hQ₀ i).symm)
  obtain ⟨D,z,_,_,_,hPath,hz,hDbar,hD₀,hD₁,hDk,_,_⟩ :=
    exists_third_tip_to_middle_foot A (by decide) hC hs hL
  have hzbar : z ∈ U.Ω.bar := hz.elim (fun h => h.1.1) (fun h => h.1.1)
  have hzterm : z ∈ (U.Ω.bar \ range (fun i : Fin 4 => L.right i.succ)) ∪
      range (fun i : Fin 4 => L.right i.succ) := by
    classical
    by_cases h : z ∈ range (fun i : Fin 4 => L.right i.succ)
    · exact Or.inr h
    · exact Or.inl ⟨hzbar,h⟩
  have hAnchored : ∀ x ∈ V(D), ∃ a ∈ (U.Ω.bar \ range (fun i : Fin 4 => L.right i.succ)) ∪
      range (fun i : Fin 4 => L.right i.succ), ∃ W : GraphWalk U.G x a, ∀ w ∈ W.support, w ∈ V(D) := by
    intro x hx
    obtain ⟨P,hP,_,hXp⟩ := hPath.exists_subpath hx hPath.right_mem
    obtain ⟨W,_,hW,_⟩ := hXp.2
    refine ⟨z,hzterm,W.mono hXp.le,fun w hw => hP.vertexSet_mono ?_⟩
    have hsupp : w ∈ W.support := GraphWalk.support_mono hXp.le W ▸ hw
    exact hW ▸ (show w ∈ {y | y ∈ W.support} from hsupp)
  have keep (i : Fin 4) (hd : Disjoint V(D) V(L.path i.succ)) :
      Disjoint V(D) V(M.path i.succ) := by
    have hR : range (R.vertex i) = V(M.path i.succ) := by
      change range (R.vertex i) = V(Q i)
      rw [vertexSet_eq_support_pathWalkTS (hQ i).1.1.symm,hlist i]
      exact Set.ext fun _ => List.mem_ofFn.symm
    exact (hR ▸ OrderedLinkage.disjoint_spoke_of_proper_reroutings hproper hAnchored i
      ((hR₀ i).symm ▸ hd.symm)).symm
  have hD₁' : Disjoint V(D) V(M.path 1) := keep 0 hD₁
  have hDk' : Disjoint V(D) V(M.path (Fin.last 4)) := keep 3 hDk
  have hDmid : ∀ x ∈ V(D) ∩ M.ordinaryFrame, M.MiddleContact 1 (Fin.last 4) x := by
    rintro x ⟨hx, hF⟩
    rcases hF with h | h
    · exact Or.inl ((hDbar ⟨hx,h⟩ : x = z).symm ▸ hz)
    · obtain ⟨⟨i,hi⟩,hiP⟩ := mem_iUnion.mp h
      have hi₁ : i ≠ 1 := fun e => disjoint_left.mp hD₁' hx (e ▸ hiP)
      have hik : i ≠ Fin.last 4 := fun e => disjoint_left.mp hDk' hx (e ▸ hiP)
      have h₀ := Fin.val_ne_of_ne hi
      have h₁ := Fin.val_ne_of_ne hi₁
      have hlast := Fin.val_ne_of_ne hik
      have hlt := i.isLt
      exact Or.inr ⟨i,by change 1 < i.val; simp at h₀ h₁; omega,
        by change i.val < 4; simp at hlast; omega,hiP⟩
  obtain ⟨F',A',he,hcross⟩ := triangle_frame_after_middle_contact_reroute A hC
    (M := M) rfl rfl hL (hPath.mono hle) (Or.inl hzbar) hD₀ hDmid
  have hbar : (U.Ω.bar \ range (fun i : Fin 4 => L.right i.succ)) ∪
      range (fun i : Fin 4 => L.right i.succ) = U.Ω.bar :=
    sdiff_union_of_subset (fun _ ⟨i,hi⟩ => hi ▸ (hb i).1.2.2.2)
  exact ⟨M,F',A',_,_,R,hQ,he,hcross,hbar,hlist,hframe,hstable,hchord⟩

end Paper2.ExtKNTW18Leaps
