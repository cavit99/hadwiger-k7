module

public import Paper2.External
import GraphMinor.Crossing.PlanarEuler

public section

namespace Paper2

open SectionRailBoundary (railCyclicNext)

/-- The cylinder alternative with consecutive rails interpreted cyclically. -/
@[expose] def KNTWbdtw_2_4_cyclic : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ} (R : SectionRailBoundary G k),
    3 ≤ k → R.inducedLinkage.StableBridges → R.PortalFourConnected →
    (k = 3 → R.NoTripleBridge) →
    Nonempty R.CylinderDrawing ∨ R.HasJump railCyclicNext ∨
      R.HasTwist railCyclicNext ∨ R.HasTunnel railCyclicNext

end Paper2

namespace Paper2.ExtBridges

open GraphMinor SimpleGraph Set
open SectionRailBoundary (railLinearNext railCyclicNext)

private def bipartite : SimpleGraph (Fin 6) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ => Ne.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private instance : DecidableRel bipartite.Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

private def left (i : Fin 3) : Fin 6 := if i = 1 then 3 else ⟨2 * i.val, by omega⟩

private def right (i : Fin 3) : Fin 6 := if i = 1 then 2 else ⟨2 * i.val + 1, by omega⟩

private theorem railAdj : ∀ i, bipartite.Adj (left i) (right i) := by decide

private def sectionOnK33 : SectionRailBoundary bipartite 3 where
  vertices := univ
  left := left
  right := right
  walk i := (railAdj i).toWalk
  path i := by simp [Walk.isPath_def, (railAdj i).ne]
  advances i := (railAdj i).ne
  disjoint := by
    have h : ∀ (i j : Fin 3), i ≠ j → ∀ x : Fin 6,
        x = left i ∨ x = right i → ¬ (x = left j ∨ x = right j) := by decide
    intro i j hij
    exact disjoint_left.mpr (by simpa [walkVertices, Adj.toWalk, eq_comm] using h i j hij)
  within _ := subset_univ _

private theorem all_endpoints : ∀ x : Fin 6, ∃ i : Fin 3, left i = x ∨ right i = x := by
  decide

private theorem all_portals (x : Fin 6) : x ∈ sectionOnK33.portals := by
  obtain ⟨i, hleft | hright⟩ := all_endpoints x
  · exact hleft ▸ sectionOnK33.left_mem_portal i
  · exact hright ▸ sectionOnK33.right_mem_portal i

private theorem no_offRail {x : Fin 6} : x ∈ sectionOnK33.rails :=
  sectionOnK33.portals_subset_rails (all_portals x)

private theorem inducedRailEnds (i : Fin 3) {x : sectionOnK33.vertices}
    (hx : x ∈ sectionOnK33.inducedLinkage.rail i) : x.val = left i ∨ x.val = right i := by
  change x ∈ ((sectionOnK33.walk i).induce sectionOnK33.vertices
    (fun _ hz => sectionOnK33.within i hz)).support at hx
  rw [Walk.support_induce, List.mem_attachWith] at hx
  simpa [sectionOnK33, Adj.toWalk, eq_comm] using hx

private theorem stable : sectionOnK33.inducedLinkage.StableBridges := by
  intro i B _ hsub
  cases B with
  | edge u v hadj _ _ unused =>
      have hu := inducedRailEnds i (hsub (show u ∈ ({u, v} : Set _) from by simp))
      have hv := inducedRailEnds i (hsub (show v ∈ ({u, v} : Set _) from by simp))
      have hne : u.val ≠ v.val := (show bipartite.Adj u.val v.val from hadj).ne
      have hEdge : s(u, v) = s(sectionOnK33.inducedLeft i, sectionOnK33.inducedRight i) := by
        apply Sym2.eq_iff.mpr
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact (hne (hu.trans hv.symm)).elim
        · exact Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩
        · exact Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩
        · exact (hne (hu.trans hv.symm)).elim
      apply unused i
      rw [hEdge]
      exact Walk.mem_edgeSet.mpr List.mem_cons_self
  | component C hc =>
      obtain ⟨⟨x, hx⟩⟩ := hc.connected.nonempty
      apply hc.subset hx
      obtain ⟨i, hi | hi⟩ := all_endpoints x.val
      · have he : sectionOnK33.inducedLeft i = x := Subtype.ext hi
        exact he ▸ sectionOnK33.inducedLinkage.rail_subset i (sectionOnK33.inducedLinkage.left_mem i)
      · have he : sectionOnK33.inducedRight i = x := Subtype.ext hi
        exact he ▸ sectionOnK33.inducedLinkage.rail_subset i (sectionOnK33.inducedLinkage.right_mem i)

private theorem railPath_adj {i j : Fin 3} (P : sectionOnK33.RailPath i j) :
    bipartite.Adj P.start P.finish := by
  have hs : P.walk.support ⊆ [P.start, P.finish] := by
    intro x hx
    by_cases hl : x = P.start
    · simp [hl]
    by_cases hr : x = P.finish
    · simp [hr]
    exact (P.off_rails hx hl hr no_offRail).elim
  have hLength := (List.subperm_of_subset P.path.support_nodup hs).length_le
  rw [Walk.length_support] at hLength
  change P.walk.length + 1 ≤ 2 at hLength
  have hne : P.walk.length ≠ 0 := fun hz => P.nontrivial (Walk.eq_of_length_eq_zero hz)
  exact Walk.adj_of_length_eq_one (p := P.walk) (by omega)

private theorem beforeEnds {i : Fin 3} {x y : Fin 6} (h : sectionOnK33.Before i x y) :
    x = left i ∧ y = right i := by
  obtain ⟨a, b, hab, hb, hx, hy⟩ := h
  change b ≤ 1 at hb
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 1 := by omega
  exact ⟨hx.symm, hy.symm⟩

private theorem portalFourConnected : sectionOnK33.PortalFourConnected := fun _ _ _ C => by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  exact ⟨v, hv, all_portals v.val⟩

private theorem noTripleBridge : sectionOnK33.NoTripleBridge := fun C _ _ _ _ _ _ _ _ _ => by
  obtain ⟨v, _⟩ := C.nonempty_supp
  exact v.property.2 no_offRail

private def singleEdge {i j : Fin 3} {u v : Fin 6} (h : bipartite.Adj u v)
    (hu : u ∈ sectionOnK33.rail i) (hv : v ∈ sectionOnK33.rail j) :
    sectionOnK33.RailPath i j where
  start := u
  finish := v
  walk := h.toWalk
  path := by simp [Walk.isPath_def, h.ne]
  nontrivial := h.ne
  start_rail := hu
  finish_rail := hv
  in_section := subset_univ _
  off_rails := by
    intro x hx hxu hxv
    have : x = u ∨ x = v := by simpa [walkVertices, Adj.toWalk] using hx
    exact (this.elim hxu hxv).elim

/-- The three-rail section of `K₃,₃` has a twist between the last and first rails. -/
theorem k33_cyclic_twist : ∃ (G : SimpleGraph (Fin 6)) (R : SectionRailBoundary G 3),
    R.inducedLinkage.StableBridges ∧ R.PortalFourConnected ∧ R.NoTripleBridge ∧
      R.HasTwist railCyclicNext := by
  let R := sectionOnK33
  let P : R.RailPath 2 0 :=
    singleEdge (show bipartite.Adj (left 2) (right 0) by decide)
      (R.left_mem_rail 2) (R.right_mem_rail 0)
  let Q : R.RailPath 2 0 :=
    singleEdge (show bipartite.Adj (right 2) (left 0) by decide)
      (R.right_mem_rail 2) (R.left_mem_rail 0)
  refine ⟨bipartite, R, stable, portalFourConnected, noTripleBridge, 2, 0, Or.inr ⟨rfl, rfl⟩,
    P, Q, ?_, ⟨0, 1, by decide, by decide, rfl, rfl⟩, ⟨0, 1, by decide, by decide, rfl, rfl⟩⟩
  apply Set.disjoint_left.mpr
  have h : ∀ x : Fin 6, x = left 2 ∨ x = right 0 → ¬ (x = right 2 ∨ x = left 0) := by decide
  simpa [P, Q, singleEdge, walkVertices, Adj.toWalk] using h

/-- The cylinder field with linear twist indices fails on three rails of `K₃,₃`.
The middle rail is oriented opposite to the first and last rails. -/
theorem not_kntwbdtw_2_4 : ¬ KNTWbdtw_2_4 := by
  intro input
  rcases input sectionOnK33 (by decide) stable portalFourConnected (fun _ => noTripleBridge) with
    hDrawing | ⟨i, j, hne, hij, hji, _⟩ | ⟨i, j, hij, P, Q, _, hP, hQ⟩ | hTunnel
  · obtain ⟨drawing⟩ := hDrawing
    let a (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩
    let b (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by omega⟩
    have ha : Function.Injective a := by
      intro i j h
      apply Fin.ext
      have hval := congrArg Fin.val h
      dsimp [a] at hval
      omega
    have hb : Function.Injective b := by
      intro i j h
      apply Fin.ext
      have hval := congrArg Fin.val h
      dsimp [b] at hval
      omega
    have hab : ∀ i j, bipartite.Adj (a i) (b j) := by decide
    exact Crossing.not_planar_K33_sets (fun _ => mem_univ _) (fun _ => mem_univ _) ha hb hab
      ⟨drawing.embedding⟩
  · have hnext : ∀ i j : Fin 3, i ≠ j → railCyclicNext i j ∨ railCyclicNext j i := by
      unfold railCyclicNext railLinearNext
      decide
    exact (hnext i j hne).elim hij hji
  · have hbad : ∀ i j : Fin 3, i.val + 1 = j.val → ¬ bipartite.Adj (left i) (right j) := by
      decide
    have hp := railPath_adj P
    rw [(beforeEnds hP).1, (beforeEnds hQ).2] at hp
    exact hbad i j hij hp
  · obtain ⟨_, i, _, _, _, _, _, _, h₁, h₂, _⟩ := hTunnel
    exact sectionOnK33.advances i ((beforeEnds h₂).1.symm.trans (beforeEnds h₁).2)

theorem not_externalInputs : ¬ ExternalInputs := fun input => not_kntwbdtw_2_4 input.KNTWbdtw_2_4

end Paper2.ExtBridges
