module

public import Paper2.ExtKNTW18.Configurations
public import Mathlib.Combinatorics.Graph.Simple
public import Paper2.ExtKNTW18Leaps.ShortestChain
public import Paper2.ExtKNTW18Leaps.TriangleCrossElimination
import Paper2.ExtKNTW18Leaps.TriangleUpgrade
import Paper2.ExtKNTW18Leaps.VertexTunnelAdapter
import GraphMinor.GM09.Section11b

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

/-- The leap-upgrade obligation for the simple host graphs in the
deep-nest application. -/
def LeapUpgradeAtDepth25Simple : Prop :=
  ∀ {V E : Type} {s : ℕ} (S : Society V E), S.G.Simple → 25 ≤ s → S.IsKConnected 6 →
    IsNestedSociety S s → ExtLinkages.LeapOfFive S →
    IsNearlyRural S ∨
      (∃ (C : Graph V E) (U : Society V E), IsTriangle S.G C ∧
        U.G = S.G.deleteEdges E(C) ∧ U.Ω = S.Ω ∧ U.IsRuralSociety) ∨
      HasSocietyObstruction S

/-- A triangle in a simple host contains every host edge between its
vertices. Deleting its edge set therefore removes all three adjacencies. -/
theorem triangle_edges_eq_induced_edges {V E : Type} {G C : Graph V E}
    (hG : G.Simple) (hC : IsTriangle G C) : E(C) = E(G.induce V(C)) := by
  have hle := hC.1.1
  obtain ⟨a, b, c, e₁, e₂, e₃, _, _, _, _, _, _, hV, _, hl₁, hl₂, hl₃⟩ :=
    hC.exists_verts_and_edges
  apply subset_antisymm
  · intro e he
    obtain ⟨x, y, hxy⟩ := C.exists_isLink_of_mem_edgeSet he
    exact (show (G.induce V(C)).IsLink e x y from
      ⟨hxy.mono hle, hxy.left_mem, hxy.right_mem⟩).edge_mem
  · intro e he
    obtain ⟨x, y, hxy⟩ := (G.induce V(C)).exists_isLink_of_mem_edgeSet he
    obtain ⟨h, hx, hy⟩ := hxy
    have add {f : E} (hf : C.IsLink f x y) : e ∈ E(C) :=
      (hG.eq_of_isLink h (hf.mono hle)).symm ▸ hf.edge_mem
    rw [hV] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hG.toLoopless.not_isLoopAt _ _ h).elim
      | exact add hl₁
      | exact add hl₁.symm
      | exact add hl₂
      | exact add hl₂.symm
      | exact add hl₃
      | exact add hl₃.symm

/-- The two surviving strip-cross exclusions suffice for the simple
leap upgrade. The diverse case and the choice of the deleted vertex
are supplied by the shortest-chain and localisation theorems. -/
theorem leapUpgradeAtDepth25Simple_of_strip_cross_exclusions
    (hvertex : ∀ {V E : Type} (S : Society V E), S.G.Simple → S.IsKConnected 6 →
      ¬ HasSocietyObstruction S →
      (∀ M : Leap S 4, ∀ a b, M.ExposedAt a → M.ExposedAt b → a = b) →
      ∀ (M : Leap S 5) (v : V), v ∈ V(M.path 0) → (M.ExposedAt v ∨ M.OuterContactAt v) →
        M.NoJumpAfterDeleting v →
        ∀ (hb : ∀ j : Fin 5,
          IsBump (S.deleteBarVertex v) (M.path j.succ) (M.left j.succ) (M.right j.succ))
          (i : Fin 6) (T : Society V E), T.G ≤ (S.deleteBarVertex v).G → T.IsKConnected 4 →
          S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar → T.Ω.IsOrbitList (stripOrbit hb i) →
          (∀ j : Fin 5, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(M.path j.succ)) →
          ∀ P Q, ¬ T.IsCross P Q)
    (htriangle : ∀ {V E : Type} (S : Society V E), S.G.Simple → S.IsKConnected 6 →
      ¬ HasSocietyObstruction S → (∀ L : Leap S 4, ¬ L.IsDiverse) →
      ∀ (L : Leap S 4) (F : L.CircuitFrame) (A : F.Arcs), IsTriangle S.G F.cycle →
        L.path 0 = A.crossingBump →
        ∀ (i : Fin 5) (T : Society V E) (P Q : Graph V E),
          T.G ≤ S.G.deleteEdges E(F.cycle) → T.IsKConnected 4 →
          S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar →
          T.Ω.IsOrbitList (stripOrbit (fun j : Fin 4 => L.bump j.succ) i) →
          (∀ j : Fin 4, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(L.path j.succ)) →
          ((i = 0 ∧ 3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path 1)).ncard) ∨
            (i = Fin.last 4 ∧ 3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path (Fin.last 4))).ncard) ∨
            (i ≠ 0 ∧ i ≠ Fin.last 4 ∧ ∃ j : Fin 4, (i = j.castSucc ∨ i = j.succ) ∧
              ((V(P) ∪ V(Q)) ∩ V(L.path j.succ)).Nonempty)) → ¬ T.IsCross P Q) :
    LeapUpgradeAtDepth25Simple := by
  intro V E s S hs _ hc _ hleap
  by_cases ho : HasSocietyObstruction S
  · exact Or.inr (Or.inr ho)
  have hnd (L : Leap S 4) : ¬ L.IsDiverse := Leap.Augmentation.no_diverse_leap_of_four hs hc ho
  by_cases hexp : ∃ (L : Leap S 4) (a b : V), a ≠ b ∧ L.ExposedAt a ∧ L.ExposedAt b
  · obtain ⟨L, a, b, hab, ⟨J, x, hJ⟩, ⟨K, y, hK⟩⟩ := hexp
    obtain ⟨F, A, hC, hzero, _⟩ := L.exists_normalized_triangle_frame (by decide) hs ho (hnd L) hJ hK hab
    let U : Society V E :=
      { S with G := S.G.deleteEdges E(F.cycle)
               finite_E := S.finite_E.subset deleteEdges_le.edgeSet_mono }
    refine Or.inr (Or.inl ⟨F.cycle, U, hC, rfl, rfl, ?_⟩)
    by_contra hn
    obtain ⟨i, T, P, Q, hT, hTc, hTb, hTo, hd, hcross, hcontacts⟩ :=
      A.localize_triangle_deleted_cross_with_border_contacts hc hC hs hzero ho hnd (U := U) rfl rfl hn
    exact htriangle S hs hc ho hnd L F A hC hzero i T P Q hT hTc hTb hTo hd hcontacts hcross
  · apply Or.inl
    by_contra hn
    have hone (M : Leap S 4) (a b : V) (ha : M.ExposedAt a) (hb : M.ExposedAt b) : a = b :=
      by_contra fun he => hexp ⟨M, a, b, he, ha, hb⟩
    obtain ⟨L⟩ := Leap.ofFive hleap
    have hc₅ : S.IsKConnected 5 := fun i hi => hc i (by omega)
    obtain ⟨M, v, _, _, hv, hcontact, hj, hb, i, T, hT, hTc, hTb, hTo, hd, P, Q, hcross⟩ :=
      L.localize_cross_after_chosen_deletion hc₅ ho hone hn
    exact hvertex S hs hc ho hone M v hv hcontact hj hb i T hT hTc hTb hTo hd P Q hcross

/-- The leap upgrade for simple host graphs. A pair of exposures gives
a triangle whose edge deletion is rural. With unique exposures, the
two-pass vertex deletion gives a rural society. -/
theorem leapUpgradeAtDepth25Simple : LeapUpgradeAtDepth25Simple := by
  intro V E s S hs _ hc _ hleap
  by_cases ho : HasSocietyObstruction S
  · exact Or.inr (Or.inr ho)
  have hnd (L : Leap S 4) : ¬ L.IsDiverse := Leap.Augmentation.no_diverse_leap_of_four hs hc ho
  by_cases hexp : ∃ (L : Leap S 4) (a b : V), a ≠ b ∧ L.ExposedAt a ∧ L.ExposedAt b
  · obtain ⟨L,a,b,hab,⟨J,x,hJ⟩,⟨K,y,hK⟩⟩ := hexp
    obtain ⟨F,A,hC,hzero,_⟩ :=
      L.exists_normalized_triangle_frame (by decide) hs ho (hnd L) hJ hK hab
    let U : Society V E :=
      { S with G := S.G.deleteEdges E(F.cycle)
               finite_E := S.finite_E.subset deleteEdges_le.edgeSet_mono }
    exact Or.inr (Or.inl ⟨F.cycle,U,hC,rfl,rfl,
      A.rural_after_exposure_triangle_deletion hs hc hC hzero ho hnd⟩)
  · have hone (M : Leap S 4) (a b : V) (ha : M.ExposedAt a) (hb : M.ExposedAt b) : a = b :=
      by_contra fun he => hexp ⟨M,a,b,he,ha,hb⟩
    obtain ⟨L⟩ := Leap.ofFive hleap
    exact Or.inl (L.nearly_rural_of_near_tunnel_exclusion (fun j hj => hc j (by omega)) ho hone
      (nearVertexTunnelExclusion (S := S) ho hone))

end Paper2.ExtKNTW18Leaps
