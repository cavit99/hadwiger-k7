module

public import Paper2.ExtKNTW18Leaps.DiverseLinkage
public import Paper2.ExtKNTW18Leaps.NearRural
public import Paper2.ExtKNTW18Leaps.RegionLocalization
public import Paper2.ExtKNTW18Leaps.MiddleStrip
public import Paper2.ExtKNTW18Leaps.HighContactStrip
public import Paper2.ExtKNTW18Leaps.TriangleTunnel
import Paper2.ExtKNTW18.Triangle
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section3c
import GraphMinor.GM09.Section11a
import GraphMinor.GM09.Section11b
import GraphMinor.GM14.AnnulusRural
import GraphMinor.GM16.Section5Degree
import Mathlib.Combinatorics.Graph.Simple

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k} {F : L.CircuitFrame}

private theorem frame_has_ordinary (L : Leap S k) : L.ordinaryFrame ⊆ L.frame :=
  union_subset_union Subset.rfl (fun _ h => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i.val, hi⟩)

private theorem frame_eq_ordinary_union_crossing (L : Leap S k) :
    L.frame = L.ordinaryFrame ∪ V(L.path 0) := by
  ext z
  constructor
  · rintro (hz | hz)
    · exact Or.inl (Or.inl hz)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    by_cases e : i = 0
    · exact Or.inr (e ▸ hi)
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, e⟩, hi⟩))
  · rintro (hz | hz)
    · exact frame_has_ordinary L hz
    · exact Or.inr (mem_iUnion.mpr ⟨0, hz⟩)

private theorem path_frame_hit {Q : Graph V E} {a b : V} {U : Set V}
    (hQ₀ : Disjoint (V(Q) \ {a, b}) U) :
    V(Q) ∩ U ⊆ {a, b} := by
  intro z hz
  by_contra h
  exact Set.disjoint_left.mp hQ₀ ⟨hz.1, h⟩ hz.2

private theorem triangle_tip_adj (hC : IsTriangle S.G F.cycle) :
    F.cycle.Adj (F.tip 0) (F.tip 1) := by
  obtain ⟨x, y, z, _, _, _, _, _, _, _, _, _, hV, _, hx, hy, hz⟩ := hC.exists_verts_and_edges
  have hp := (F.path 0).right_mem_Y
  have hq := (F.path 1).right_mem_Y
  rw [hV] at hp hq
  have hpq := F.tip_injective.ne (by decide : (0 : Fin 3) ≠ 1)
  rcases hp with ep | ep | ep <;> rcases hq with eq | eq | eq
  all_goals rw [show F.tip 0 = _ from ep, show F.tip 1 = _ from eq]
  all_goals first
    | exact (hpq (ep.trans eq.symm)).elim
    | exact ⟨_, hx⟩ | exact ⟨_, hx.symm⟩
    | exact ⟨_, hy⟩ | exact ⟨_, hy.symm⟩
    | exact ⟨_, hz⟩ | exact ⟨_, hz.symm⟩

private theorem triangle_vertices_eq_tips (hC : IsTriangle S.G F.cycle) :
    V(F.cycle) = {F.tip 0, F.tip 1, F.tip 2} := by
  have hs : range F.tip ⊆ V(F.cycle) := by
    rintro _ ⟨i, rfl⟩
    exact (F.path i).right_mem_Y
  have hn : (range F.tip).ncard = 3 := by rw [ncard_range_of_injective F.tip_injective, Nat.card_fin]
  have hCn : V(F.cycle).ncard = 3 := by
    obtain ⟨i, j, l, _, _, _, hij, hjl, hil, _, _, _, hV, _, _, _, _⟩ :=
      hC.exists_verts_and_edges
    rw [hV, ncard_insert_of_notMem (by simp [hij, hil]), ncard_pair hjl]
  have he := eq_of_subset_of_ncard_le hs (by rw [hn, hCn]) (S.finite_V.subset F.circuit.1.vertexSet_mono)
  rw [← he]
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact mem_range_self 0
    · exact mem_range_self 1
    · exact mem_range_self 2

private theorem four_le_of_four_mem {X : Set V} (hf : X.Finite) {a b c d : V}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 4 ≤ X.ncard := by
  have hs : ({a, b, c, d} : Set V) ⊆ X := by
    rintro z (rfl | rfl | rfl | rfl) <;> assumption
  have h := ncard_le_ncard hs hf
  rwa [ncard_insert_of_notMem (by simp [hab, hac, had]),
    ncard_insert_of_notMem (by simp [hbc, hbd]), ncard_pair hcd] at h

/-- A bridge between the two crossing spokes, avoiding the third
spoke and the triangle edges, gives a diverse frame in a simple graph. -/
theorem Leap.CircuitFrame.Arcs.isDiverse_of_spoke_bypass (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    {Q : Graph V E} {a b : V}
    (ha : a ∈ V(F.spoke 0)) (hb : b ∈ V(F.spoke 1))
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q a b)
    (hQi : Disjoint (V(Q) \ {a, b}) L.frame)
    (hQ₃ : Disjoint V(Q) V(F.spoke 2)) : L.IsDiverse := by
  have hd {i j : Fin 3} (h : i ≠ j) := F.disjoint h
  have hab : a ≠ b := fun e => Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 1)) ha (e.symm ▸ hb)
  have h₀ := (F.path 0).1
  have h₁ := (F.path 1).1
  have h₂ := (F.path 2).1
  obtain ⟨X, U, hX, hU, hXp, hUp, _, hXU, _⟩ := h₀.exists_split_at ha
  obtain ⟨Y, W, hY, hW, hYp, hWp, _, hYW, _⟩ := h₁.exists_split_at hb
  let H := S.G
  let P := subgraphUnion H A.left A.right
  have hP : IsGraphPathWithEnds H P (F.tip 0) (F.tip 1) :=
    (A.left_path.mono F.circuit.1).subgraphUnion (A.right_path.symm.mono F.circuit.1)
      (subset_antisymm A.left_right
        (singleton_subset_iff.mpr ⟨A.left_path.right_mem, A.right_path.right_mem⟩))
  have hPC : P ≤ F.cycle := by
    exact le_iff_compatible_subset_subset.mpr ⟨Compatible.of_le_le hP.le F.circuit.1,
      union_subset A.left_path.le.vertexSet_mono A.right_path.le.vertexSet_mono,
      edgeSet_subgraphUnion_subset H A.left A.right |>.trans
        (union_subset A.left_path.le.edgeSet_mono A.right_path.le.edgeSet_mono)⟩
  let T₀ := subgraphUnion H U P
  have hT₀ : IsGraphPathWithEnds H T₀ a (F.tip 1) :=
    (hUp.mono h₀.le).subgraphUnion hP
      (subset_antisymm (fun _ h => (F.path 0).eq_right_of_mem_Y
        (hU.vertexSet_mono h.1) (hPC.vertexSet_mono h.2))
        (singleton_subset_iff.mpr ⟨hUp.right_mem, hP.left_mem⟩))
  let T := subgraphUnion H T₀ W
  have hT : IsGraphPathWithEnds H T a b := by
    apply hT₀.subgraphUnion (hWp.symm.mono h₁.le)
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hT₀.right_mem, hWp.right_mem⟩)
    rintro z ⟨h | h, hw⟩
    · exact (Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 1))
        (hU.vertexSet_mono h) (hW.vertexSet_mono hw)).elim
    · exact (F.path 1).eq_right_of_mem_Y (hW.vertexSet_mono hw) (hPC.vertexSet_mono h)
  have hvT : V(T) = (V(U) ∪ V(P)) ∪ V(W) := rfl
  have hPFrame : V(P) ⊆ L.frame ∪ {F.tip 2} := by
    intro z hz
    have hzC := hPC.vertexSet_mono hz
    rw [triangle_vertices_eq_tips hC] at hzC
    rcases hzC with rfl | rfl | rfl
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨0, hL ▸ (show F.tip 0 ∈ V(A.crossingBump) from
        Or.inl (Or.inl h₀.right_mem))⟩))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨0, hL ▸ (show F.tip 1 ∈ V(A.crossingBump) from
        Or.inr h₁.right_mem)⟩))
    · exact Or.inr rfl
  have spoke_frame {i : Fin 3} (hi : i = 0 ∨ i = 1) : V(F.spoke i) ⊆ L.frame := by
    intro z hz
    apply Or.inr
    refine mem_iUnion.mpr ⟨0, ?_⟩
    rw [hL, A.crossingBump_vertices]
    rcases hi with rfl | rfl
    · exact Or.inl (Or.inl hz)
    · exact Or.inr hz
  have hTframe : V(T) ⊆ L.frame ∪ {F.tip 2} := by
    rw [hvT]
    exact union_subset (union_subset ((hU.vertexSet_mono.trans
      (spoke_frame (Or.inl rfl))).trans subset_union_left) hPFrame)
      ((hW.vertexSet_mono.trans (spoke_frame (Or.inr rfl))).trans subset_union_left)
  have hQT : V(Q) ∩ V(T) = {a, b} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      rcases hTframe hz.2 with h | h
      · exact path_frame_hit hQi ⟨hz.1, h⟩
      · exact (Set.disjoint_left.mp hQ₃ hz.1 (h.symm ▸ h₂.right_mem)).elim
    · rintro z (rfl | rfl)
      · exact ⟨hQ.left_mem, hT.left_mem⟩
      · exact ⟨hQ.right_mem, hT.right_mem⟩
  have htip : F.tip 2 ∈ V(T) := Or.inl (Or.inr (Or.inl A.left_path.right_mem))
  have htipa : F.tip 2 ≠ a := fun e =>
    Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 2)) ha (e ▸ h₂.right_mem)
  have htipb : F.tip 2 ≠ b := fun e =>
    Set.disjoint_left.mp (hd (by decide : (1 : Fin 3) ≠ 2)) hb (e ▸ h₂.right_mem)
  have hEQ : Disjoint E(Q) E(T) := by
    refine Set.disjoint_left.mpr fun e heQ heT => ?_
    obtain ⟨x, y, hl⟩ := Q.exists_isLink_of_mem_edgeSet heQ
    have hlT := (hT.le.isLink_iff heT).mpr (hl.mono (hQ.le.trans deleteEdges_le))
    have hx : x ∈ ({a, b} : Set V) := hQT ▸ ⟨hl.left_mem, hlT.left_mem⟩
    have hy : y ∈ ({a, b} : Set V) := hQT ▸ ⟨hl.right_mem, hlT.right_mem⟩
    have hne : x ≠ y := fun e => hG.toLoopless.not_isLoopAt _ _ (e ▸ hlT.mono hT.le)
    have hlab : T.IsLink e a b := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact hlT
      · exact hlT.symm
      · exact (hne rfl).elim
    have hEdge := isGraphPathWithEnds_singleEdgeSubgraph hab hlab
    have heq := eq_of_isGraphPathWithEnds_le hT hT le_rfl
      (hEdge.mono ((singleEdgeSubgraph_le T e).trans hT.le)) (singleEdgeSubgraph_le T e)
    rw [heq, vertexSet_singleEdgeSubgraph_eq_pair hlab] at htip
    exact htip.elim htipa htipb
  let C := subgraphUnion H Q T
  have hCircuit : IsGraphCircuit H C :=
    isGraphCircuit_subgraphUnion (hQ.mono deleteEdges_le) hT hab hQT hEQ
  have hCV : V(C) = V(Q) ∪ V(T) := rfl
  have hxT : F.tip 0 ∈ V(T) := Or.inl (Or.inl hUp.right_mem)
  have hyT : F.tip 1 ∈ V(T) := Or.inr hWp.right_mem
  have hcard : 4 ≤ V(C).ncard := by
    have hf := S.finite_V.subset hCircuit.1.vertexSet_mono
    by_cases e : F.tip 0 = a
    · by_cases e' : F.tip 1 = b
      · obtain ⟨f, hfC⟩ := triangle_tip_adj hC
        obtain ⟨g, _, z, hg⟩ := (hQ.mono deleteEdges_le).exists_inc_left_of_ne hab
        have hz_a : z ≠ a := fun ez => hG.toLoopless.not_isLoopAt _ _ (ez ▸ hg.mono (hQ.le.trans deleteEdges_le))
        have hz_b : z ≠ b := fun ez => by
          have hl : S.G.IsLink f a b := e ▸ e' ▸ hfC.mono F.circuit.1
          have hgS := hg.mono (hQ.le.trans deleteEdges_le)
          have hgf := hG.eq_of_isLink (ez ▸ hgS) hl
          exact (hQ.le.edgeSet_mono hg.edge_mem).2 (hgf.symm ▸ hfC.edge_mem)
        have hz_w : z ≠ F.tip 2 := fun ez =>
          Set.disjoint_left.mp hQ₃ hg.right_mem (ez.symm ▸ h₂.right_mem)
        exact four_le_of_four_mem hf (Or.inl hQ.left_mem) (Or.inl hQ.right_mem)
          (Or.inr htip) (Or.inl hg.right_mem) hab htipa.symm hz_a.symm htipb.symm hz_b.symm hz_w.symm
      · exact four_le_of_four_mem hf (Or.inr hyT) (Or.inl hQ.right_mem)
          (Or.inl hQ.left_mem) (Or.inr htip) e'
          (fun ez => Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 1)) ha (ez ▸ h₁.right_mem))
          (fun ez => Set.disjoint_left.mp (hd (by decide : (1 : Fin 3) ≠ 2)) h₁.right_mem (ez ▸ h₂.right_mem))
          hab.symm htipb.symm htipa.symm
    · exact four_le_of_four_mem hf (Or.inr hxT) (Or.inl hQ.left_mem)
        (Or.inl hQ.right_mem) (Or.inr htip) e
        (fun ez => Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 1)) h₀.right_mem (ez ▸ hb))
        (fun ez => Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 2)) h₀.right_mem (ez ▸ h₂.right_mem))
        hab htipa.symm htipb.symm
  have hCcontact : V(C) ∩ L.ordinaryFrame ⊆ {a, b, F.tip 2} := by
    rintro z ⟨hq | ((hu | hp) | hw), ho⟩
    · rcases path_frame_hit hQi ⟨hq, frame_has_ordinary L ho⟩ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hz := (F.path 0).eq_left_of_mem_X (hU.vertexSet_mono hu) ho
      have h := hXU ▸ (show z ∈ V(X) ∩ V(U) from ⟨hz.symm ▸ hXp.left_mem, hu⟩)
      exact Or.inl h
    · obtain ⟨i, rfl⟩ := F.cycle_contact ⟨hPC.vertexSet_mono hp, ho⟩
      fin_cases i
      · have hz := (F.path 0).eq_left_of_mem_X h₀.right_mem ho
        exact Or.inl (show F.tip 0 ∈ ({a} : Set V) from hXU ▸
          (show F.tip 0 ∈ V(X) ∩ V(U) from ⟨hz.symm ▸ hXp.left_mem, hUp.right_mem⟩))
      · have hz := (F.path 1).eq_left_of_mem_X h₁.right_mem ho
        exact Or.inr (Or.inl (show F.tip 1 ∈ ({b} : Set V) from hYW ▸
          (show F.tip 1 ∈ V(Y) ∩ V(W) from ⟨hz.symm ▸ hYp.left_mem, hWp.right_mem⟩)))
      · exact Or.inr (Or.inr rfl)
    · have hz := (F.path 1).eq_left_of_mem_X (hW.vertexSet_mono hw) ho
      exact Or.inr (Or.inl (show z ∈ ({b} : Set V) from hYW ▸
        (show z ∈ V(Y) ∩ V(W) from ⟨hz.symm ▸ hYp.left_mem, hw⟩)))
  have meet_left : V(X) ∩ V(C) = {a} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hXp.right_mem, Or.inl hQ.left_mem⟩)
    rintro z ⟨hx, hq | ((hu | hp) | hw)⟩
    · exact (path_frame_hit hQi ⟨hq, spoke_frame (Or.inl rfl) (hX.vertexSet_mono hx)⟩).resolve_right
        (fun e => Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 1)) (e ▸ hX.vertexSet_mono hx) hb)
    · exact hXU ▸ (show z ∈ V(X) ∩ V(U) from ⟨hx, hu⟩)
    · have e := (F.path 0).eq_right_of_mem_Y (hX.vertexSet_mono hx) (hPC.vertexSet_mono hp)
      exact hXU ▸ (show z ∈ V(X) ∩ V(U) from ⟨hx, e.symm ▸ hUp.right_mem⟩)
    · exact (Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 1))
        (hX.vertexSet_mono hx) (hW.vertexSet_mono hw)).elim
  have meet_right : V(Y) ∩ V(C) = {b} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hYp.right_mem, Or.inl hQ.right_mem⟩)
    rintro z ⟨hy, hq | ((hu | hp) | hw)⟩
    · exact (path_frame_hit hQi ⟨hq, spoke_frame (Or.inr rfl) (hY.vertexSet_mono hy)⟩).resolve_left
        (fun e => Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 1)) ha (e ▸ hY.vertexSet_mono hy))
    · exact (Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 1))
        (hU.vertexSet_mono hu) (hY.vertexSet_mono hy)).elim
    · have e := (F.path 1).eq_right_of_mem_Y (hY.vertexSet_mono hy) (hPC.vertexSet_mono hp)
      exact hYW ▸ (show z ∈ V(Y) ∩ V(W) from ⟨hy, e.symm ▸ hWp.right_mem⟩)
    · exact hYW ▸ (show z ∈ V(Y) ∩ V(W) from ⟨hy, hw⟩)
  have meet_third : V(F.spoke 2) ∩ V(C) = {F.tip 2} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h₂.right_mem, Or.inr htip⟩)
    rintro z ⟨hr, hq | ((hu | hp) | hw)⟩
    · exact (Set.disjoint_left.mp hQ₃ hq hr).elim
    · exact (Set.disjoint_left.mp (hd (by decide : (0 : Fin 3) ≠ 2)) (hU.vertexSet_mono hu) hr).elim
    · exact (F.path 2).eq_right_of_mem_Y hr (hPC.vertexSet_mono hp)
    · exact (Set.disjoint_left.mp (hd (by decide : (1 : Fin 3) ≠ 2)) (hW.vertexSet_mono hw) hr).elim
  have left_ord : V(X) ∩ L.ordinaryFrame = {L.left 0} :=
    subset_antisymm (fun _ h => ((F.path 0).eq_left_of_mem_X (hX.vertexSet_mono h.1) h.2).trans F.root_zero)
      (singleton_subset_iff.mpr ⟨F.root_zero ▸ hXp.left_mem, F.root_zero ▸ (F.path 0).left_mem_X⟩)
  have right_ord : V(Y) ∩ L.ordinaryFrame = {L.right 0} :=
    subset_antisymm (fun _ h => ((F.path 1).eq_left_of_mem_X (hY.vertexSet_mono h.1) h.2).trans F.root_one)
      (singleton_subset_iff.mpr ⟨F.root_one ▸ hYp.left_mem, F.root_one ▸ (F.path 1).left_mem_X⟩)
  exact ⟨C, X, Y, F.spoke 2, a, b, F.tip 2, F.root 2, hCircuit, hcard, hCcontact,
    ⟨F.root_zero ▸ hXp.mono h₀.le, left_ord, meet_left⟩,
    ⟨F.root_one ▸ hYp.mono h₁.le, right_ord, meet_right⟩,
    ⟨h₂, (F.path 2).2.1, meet_third⟩, F.root_two,
    (hd (by decide : (0 : Fin 3) ≠ 1)).mono hX.vertexSet_mono hY.vertexSet_mono,
    (hd (by decide : (0 : Fin 3) ≠ 2)).mono_left hX.vertexSet_mono,
    (hd (by decide : (1 : Fin 3) ≠ 2)).mono_left hY.vertexSet_mono⟩

/-- A path surviving triangle deletion that links the crossing bump to
the third spoke gives a surviving exposure in the retained frame. -/
theorem Leap.CircuitFrame.Arcs.exposure_of_triangle_deleted_bridge_meeting_spoke
    (A : F.Arcs) (hG : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    {Q : Graph V E} {a b : V} (ha : a ∈ V(L.path 0))
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q a b)
    (hQi : Disjoint (V(Q) \ {a, b}) L.frame) (hQ₂ : (V(Q) ∩ V(F.spoke 2)).Nonempty) :
    ∃ P, P ≤ S.G.deleteEdges E(F.cycle) ∧ L.IsExposurePath P a (F.root 2) := by
  have hc : Disjoint V(F.spoke 2) V(L.path 0) := by
    rw [hL, A.crossingBump_vertices]
    refine ((F.disjoint (by decide : (2 : Fin 3) ≠ 0)).union_right ?_).union_right
      (F.disjoint (by decide : (2 : Fin 3) ≠ 1))
    exact disjoint_left.mpr fun z hz h => A.third_tip_not_mem_crossing
      ((F.path 2).eq_right_of_mem_Y hz (A.crossing_path.le.vertexSet_mono h) ▸ h)
  have hRf : V(F.spoke 2) ∩ L.frame ⊆ {F.root 2} := by
    rw [frame_eq_ordinary_union_crossing]
    rintro z ⟨hz, ho | ho⟩
    · exact (F.path 2).eq_left_of_mem_X hz ho
    · exact (Set.disjoint_left.mp hc hz ho).elim
  have hRle : F.spoke 2 ≤ S.G.deleteEdges E(F.cycle) := by
    have hR := (F.path 2).1.le
    refine le_iff_compatible_subset_subset.mpr ⟨Compatible.of_le_le hR deleteEdges_le, hR.vertexSet_mono, ?_⟩
    intro e he
    refine ⟨hR.edgeSet_mono he, fun heC => ?_⟩
    obtain ⟨x, y, hl⟩ := (F.spoke 2).exists_isLink_of_mem_edgeSet he
    have hlC := (F.circuit.1.isLink_iff heC).mpr (hl.mono hR)
    have hx := (F.path 2).eq_right_of_mem_Y hl.left_mem hlC.left_mem
    have hy := (F.path 2).eq_right_of_mem_Y hl.right_mem hlC.right_mem
    exact hG.toLoopless.not_isLoopAt _ _ (hx ▸ hy ▸ hl.mono hR)
  obtain ⟨z, hz, D, U, _, _, hD, hU, _, hDU, _, _⟩ :=
    hQ.exists_first_split_at_mem hQ₂
  obtain ⟨K, _, hK, _, hKp, _, _, _, _⟩ := (F.path 2).1.exists_split_at hz.2
  have hK' := hKp.symm.mono hRle
  have hD' := hD.mono hQ.le
  obtain ⟨P, hP, hPs⟩ := Society.exists_path_subset_union_of_paths hD' hK'
  refine ⟨P, hP.le, ⟨ha, hP.mono deleteEdges_le, ?_, F.root_two⟩⟩
  refine Set.disjoint_left.mpr fun v hv hf => ?_
  rcases hPs hv.1 with hd | hk
  · rcases path_frame_hit hQi ⟨hD.le.vertexSet_mono hd, hf⟩ with rfl | he
    · exact hv.2 (Or.inl rfl)
    · have ez : v ∈ ({z} : Set V) := hDU ▸
        (show v ∈ V(D) ∩ V(U) from ⟨hd, he.symm ▸ hU.right_mem⟩)
      exact hv.2 (Or.inr (hRf ⟨ez.symm ▸ hz.2, hf⟩))
  · exact hv.2 (Or.inr (hRf ⟨hK.vertexSet_mono hk, hf⟩))

/-- In the triangle case, a surviving bridge cannot join the two
crossing spokes. Contact with the third spoke exposes the crossing
bump, and avoiding it yields a diverse circuit. -/
theorem Leap.CircuitFrame.Arcs.no_spoke_bypass_of_triangle_deleted
    (A : F.Arcs) (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hnd : ¬ L.IsDiverse)
    (hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z)
    {Q : Graph V E} {a b : V} (ha : a ∈ V(F.spoke 0)) (hb : b ∈ V(F.spoke 1))
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q a b)
    (hQi : Disjoint (V(Q) \ {a, b}) L.frame) : False := by
  by_cases hdis : Disjoint V(Q) V(F.spoke 2)
  · exact hnd (A.isDiverse_of_spoke_bypass hC hG hL ha hb hQ hQi hdis)
  · have ha₀ : a ∈ V(L.path 0) := by rw [hL, A.crossingBump_vertices]; exact Or.inl (Or.inl ha)
    obtain ⟨P, hP, hPe⟩ := A.exposure_of_triangle_deleted_bridge_meeting_spoke hG hL ha₀ hQ hQi
      (not_disjoint_iff_nonempty_inter.mp hdis)
    exact hNo P _ _ hP hPe

private theorem ordinary_contact_cases (L : Leap S k)
    (h₁ : (0 : Fin (k + 1)) < 1) (h₁k : (1 : Fin (k + 1)) < Fin.last k)
    {b : V} (hb : b ∈ L.ordinaryFrame) (hbk : b ∉ V(L.path (Fin.last k))) :
    b ∈ V(L.path 1) ∨ L.MiddleContact 1 (Fin.last k) b ∨
      b ∈ S.Ω.interval (L.right 1) (L.left 1) ∨
      b ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)) := by
  classical
  rcases hb with hb | hb
  · let hK := L.bump (Fin.last k)
    have ne_l : b ≠ L.left (Fin.last k) := fun e => hbk (e.symm ▸ hK.1.1.left_mem)
    have ne_r : b ≠ L.right (Fin.last k) := fun e => hbk (e.symm ▸ hK.1.1.right_mem)
    rcases S.Ω.mem_interval_or_interval_swap hK.1.2.2.1 hK.1.2.2.2 hb hK.1.2.1 ne_l ne_r with hin | hout
    · exact Or.inr (Or.inr (Or.inr hin))
    have hclk : S.Ω.IsClockwiseSeq
        [L.left 1, L.left (Fin.last k), L.right (Fin.last k), L.right 1] :=
      clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1, leapLeft (Fin.last k), leapRight (Fin.last k), leapRight 1])
        (List.isChain_iff_pairwise.mp (by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          have hs := h₁.trans h₁k
          simp only [Fin.lt_def, Leap.left_val, Leap.right_val h₁.ne',
            Leap.right_val hs.ne', Fin.val_zero, Fin.val_last] at *
          omega))
    have hv : L.right 1 ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) :=
      S.Ω.mem_interval_rotate_left
      (S.Ω.mem_interval_of_lt hclk (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    have hu : L.left 1 ∈ S.Ω.interval (L.right 1) (L.left (Fin.last k)) :=
      S.Ω.mem_interval_rotate_right
      (S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp))
    rw [S.Ω.interval_eq_union_of_mem hv] at hout
    rcases hout with (h | h) | h
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl ((show b = L.right 1 from h).symm ▸ (L.bump 1).1.1.right_mem)
    rw [S.Ω.interval_eq_union_of_mem hu] at h
    rcases h with (h | h) | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl ((show b = L.left 1 from h).symm ▸ (L.bump 1).1.1.left_mem)
    · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hb
    by_cases e : j.val = 1
    · exact Or.inl (e ▸ hj)
    have ej : j.val ≠ Fin.last k := fun e => hbk (e ▸ hj)
    have hj₁ : 1 < j.val := by
      have hpos : 0 < (1 : Fin (k + 1)).val := h₁
      have hlast : (1 : Fin (k + 1)).val < k := h₁k
      have hval : (1 : Fin (k + 1)).val = 1 := by
        change 1 % (k + 1) = 1
        exact Nat.mod_eq_of_lt (by omega)
      have hn : 0 < j.val.val := Nat.pos_of_ne_zero (fun h => j.property (Fin.ext h))
      have hni := fun hw : j.val.val = 1 => e (Fin.ext (hw.trans hval.symm))
      change (1 : Fin (k + 1)).val < j.val.val
      omega
    exact Or.inr (Or.inl (Or.inr ⟨j.val, hj₁, (Fin.le_last _).lt_of_ne ej, hj⟩))

/-- The two crossing spokes contain all vertices of the crossing bump
when the circuit is a triangle. -/
theorem triangle_crossing_cover (A : F.Arcs) (hC : IsTriangle S.G F.cycle)
    (hL : L.path 0 = A.crossingBump) : V(L.path 0) = V(F.spoke 0) ∪ V(F.spoke 1) := by
  rw [hL, A.crossingBump_vertices]
  refine subset_antisymm ?_ (union_subset (subset_union_left.trans subset_union_left) subset_union_right)
  rintro z ((hz | hz) | hz)
  · exact Or.inl hz
  · have hm := A.crossing_path.le.vertexSet_mono hz
    rw [triangle_vertices_eq_tips hC] at hm
    rcases hm with rfl | rfl | rfl
    · exact Or.inl (F.path 0).1.right_mem
    · exact Or.inr (F.path 1).1.right_mem
    · exact (A.third_tip_not_mem_crossing hz).elim
  · exact Or.inr hz

private theorem same_two_vertex_paths {P Q : Graph V E} {a b : V} (hs : S.G.Simple) (hne : a ≠ b)
    (hP : IsGraphPathWithEnds S.G P a b) (hQ : IsGraphPathWithEnds S.G Q a b)
    (hp : V(P) ⊆ {a, b}) (hq : V(Q) ⊆ {a, b}) : P = Q := by
  have edge {T : Graph V E} (hT : IsGraphPathWithEnds S.G T a b) (hV : V(T) ⊆ {a, b}) :
      ∃ e, T.IsLink e a b ∧ V(T) = {a, b} ∧ E(T) = {e} := by
    obtain ⟨e, _, z, hl⟩ := hT.exists_inc_left_of_ne hne
    have he : z = b := (hV hl.right_mem).resolve_left
      (fun e => hs.toLoopless.not_isLoopAt _ _ (e ▸ hl.mono hT.le))
    have hl' := he ▸ hl
    have H := isGraphPathWithEnds_singleEdgeSubgraph hne hl'
    have hL := singleEdgeSubgraph_le T e
    have hEq := eq_of_isGraphPathWithEnds_le hT hT le_rfl (H.mono (hL.trans hT.le)) hL
    exact ⟨e, hl', hEq ▸ vertexSet_singleEdgeSubgraph_eq_pair hl',
      hEq ▸ edgeSet_singleEdgeSubgraph hl'.edge_mem⟩
  obtain ⟨e, he, hPV, hPE⟩ := edge hP hp
  obtain ⟨f, hf, hQV, hQE⟩ := edge hQ hq
  have hef := hs.eq_of_isLink (he.mono hP.le) (hf.mono hQ.le)
  exact (Compatible.of_le_le hP.le hQ.le).ext (hPV.trans hQV.symm) (by rw [hPE, hQE, hef])

/-- Two exposed vertices of a nondiverse leap determine a triangle
frame whose crossing arc agrees with the original crossing bump.
No exposure in this frame survives the triangle edge deletion. -/
theorem Leap.exists_normalized_triangle_frame (L : Leap S k) (hk : 4 ≤ k)
    (hs : S.G.Simple) (ho : ¬ HasSocietyObstruction S) (hnd : ¬ L.IsDiverse)
    {J K : Graph V E} {x y a b : V}
    (hJ : L.IsExposurePath J x a) (hK : L.IsExposurePath K y b) (hxy : x ≠ y) :
    ∃ (F : L.CircuitFrame) (A : F.Arcs), IsTriangle S.G F.cycle ∧ L.path 0 = A.crossingBump ∧
      ∀ P u v, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P u v := by
  obtain ⟨C, X, Y, R, M, w, p, q, hpq, hC, hM, hCM, hCF, hXL, hYL,
    hX, hY, hR, hXY, hXR, hYR, e, f, he, hf, heC, hfC, hSurvive⟩ :=
    L.triangle_meets_all_exposures hk hs ho hnd hJ hK hxy
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by change 0 < (1 : Fin (k + 1)).val; omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change (1 : Fin (k + 1)).val < k
    omega
  have ha₀ : a ∉ V(L.path 0) := by
    rcases hJ.contact with hm | ⟨i, hi, _, ha⟩
    · exact (L.middle_boundary_not_mem_extremes h₁ h₁k hm).2.1
    · exact disjoint_left.mp (L.disjoint (h₁.trans hi).ne') ha
  have hw₀ : w ∉ V(L.path 0) := by
    intro h
    have hwf : w ∈ L.frame := Or.inr (mem_iUnion.mpr ⟨0, h⟩)
    rcases path_frame_hit hJ.interior ⟨he.right_mem, hwf⟩ with e | e
    · exact hs.toLoopless.not_isLoopAt _ _ (e ▸ he.mono hJ.path.le)
    · exact ha₀ (e ▸ h)
  have have_noexposure : ∀ P u v, P ≤ S.G.deleteEdges E(C) → ¬ L.IsExposurePath P u v := by
    intro P u v hP hexp
    rcases hSurvive P u v hexp with ⟨_, hh⟩ | ⟨_, hh⟩
    · exact (hP.edgeSet_mono hh).2 heC
    · exact (hP.edgeSet_mono hh).2 hfC
  suffices build : ∀ {X Y : Graph V E} {x y : V},
      X ≤ L.path 0 → Y ≤ L.path 0 →
      IsFromToPathWithEnds S.G X L.ordinaryFrame V(C) (L.left 0) x →
      IsFromToPathWithEnds S.G Y L.ordinaryFrame V(C) (L.right 0) y →
      Disjoint V(X) V(Y) → Disjoint V(X) V(R) → Disjoint V(Y) V(R) →
      V(C) ∩ L.ordinaryFrame ⊆ {x, y, w} →
      IsGraphPathWithEnds (L.path 0) M x y →
      ∃ (F : L.CircuitFrame) (A : F.Arcs), IsTriangle S.G F.cycle ∧ L.path 0 = A.crossingBump ∧
        ∀ P u v, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P u v by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact build hXL hYL hX hY hXY hXR hYR hCF hM
    · have he : ({x, y, w} : Set V) = {y, x, w} := insert_comm x y {w}
      exact build hYL hXL hY hX hXY.symm hYR hXR (he ▸ hCF) hM.symm
  intro X' Y' x' y' hXL' hYL' hX' hY' hXY' hXR' hYR' hCF' hM'
  let F : L.CircuitFrame :=
    { cycle := C
      spoke := ![X', Y', R]
      root := ![L.left 0, L.right 0, a]
      tip := ![x', y', w]
      circuit := hC.1
      path := by
        intro i
        fin_cases i
        · exact hX'
        · exact hY'
        · exact hR
      disjoint := by
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim
          | exact hXY' | exact hXY'.symm
          | exact hXR' | exact hXR'.symm
          | exact hYR' | exact hYR'.symm
      root_zero := rfl
      root_one := rfl
      root_two := hJ.contact
      cycle_contact := by
        intro z hz
        rcases hCF' hz with rfl | rfl | rfl
        · exact mem_range_self 0
        · exact mem_range_self 1
        · exact mem_range_self 2 }
  obtain ⟨A⟩ := F.exists_arcs
  have hx'y' : x' ≠ y' := fun e => disjoint_left.mp hXY' hX'.1.right_mem (e.symm ▸ hY'.1.right_mem)
  have hMpair : V(M) ⊆ {x', y'} := by
    intro z hz
    have h := (hCM.symm ▸ hz : z ∈ V(C) ∩ V(L.path 0))
    have hV : z ∈ ({x',y',w} : Set V) := triangle_vertices_eq_tips (F := F) hC ▸ h.1
    exact hV.elim Or.inl (fun h' => Or.inr (h'.resolve_right (fun e => hw₀ (e ▸ h.2))))
  have hApair : V(A.crossing) ⊆ {x', y'} := by
    intro z hz
    have hV : z ∈ ({x',y',w} : Set V) :=
      triangle_vertices_eq_tips (F := F) hC ▸ A.crossing_path.le.vertexSet_mono hz
    exact hV.elim Or.inl (fun h' => Or.inr (h'.resolve_right (fun e => by
      have he : z = F.tip 2 := e
      exact A.third_tip_not_mem_crossing (he ▸ hz))))
  have hEqA : A.crossing = M := same_two_vertex_paths hs hx'y'
    (A.crossing_path.mono hC.1.1) (hM'.mono (L.bump 0).1.1.le) hApair hMpair
  have hA₀ := hEqA.symm ▸ hM'.le
  have hP₀ := (L.bump 0).1.1.le
  have hAL : A.crossingBump ≤ L.path 0 := by
    change subgraphUnion S.G (subgraphUnion S.G X' A.crossing) Y' ≤ L.path 0
    have hXA := subgraphUnion_le hX'.1.le (hA₀.trans hP₀)
    exact (subgraphUnion_le_iff hXA hY'.1.le hP₀).mpr
      ⟨(subgraphUnion_le_iff hX'.1.le (hA₀.trans hP₀) hP₀).mpr ⟨hXL', hA₀⟩, hYL'⟩
  refine ⟨F, A, hC, ?_, have_noexposure⟩
  exact eq_of_isGraphPathWithEnds_le (L.bump 0).1.1 (L.bump 0).1.1 le_rfl A.crossingBump_path hAL

/-- After deleting a triangle, the right crossing spoke has no clean
bridge to a frame contact outside its own side of the innermost bump. -/
theorem Leap.CircuitFrame.Arcs.triangle_deleted_bridge_from_right
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hnd : ¬ L.IsDiverse) (hno : ¬ HasSocietyObstruction S)
    (hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z)
    {Q : Graph V E} {a b : V} (ha : a ∈ V(F.spoke 1)) (hb : b ∈ L.frame)
    (hbk : b ∉ V(L.path (Fin.last k)))
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q a b)
    (hQi : Disjoint (V(Q) \ {a, b}) L.frame) :
    b ∈ V(F.spoke 1) ∨ b ∈ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)) := by
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by change 0 < (1 : Fin (k + 1)).val; omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change (1 : Fin (k + 1)).val < k
    omega
  by_cases h₁b : b ∈ V(F.spoke 1)
  · exact Or.inl h₁b
  have ha₀ : a ∈ V(L.path 0) := by rw [hL, A.crossingBump_vertices]; exact Or.inr ha
  have hcross := triangle_crossing_cover A hC hL
  have hb₀ : b ∉ V(L.path 0) := by
    intro h
    rw [hcross] at h
    rcases h with h | h
    · exact A.no_spoke_bypass_of_triangle_deleted hC hG hL hnd hNo h ha hQ.symm
        (by simpa only [pair_comm a b] using hQi)
    · exact h₁b h
  have ho : b ∈ L.ordinaryFrame := by
    rw [frame_eq_ordinary_union_crossing] at hb
    exact hb.resolve_right hb₀
  have hQR : Disjoint V(Q) V(F.spoke 2) := by
    by_contra h
    obtain ⟨P, hP, hPe⟩ := A.exposure_of_triangle_deleted_bridge_meeting_spoke hG hL ha₀ hQ hQi
      (not_disjoint_iff_nonempty_inter.mp h)
    exact hNo _ _ _ hP hPe
  have hQtip : F.tip 0 ∉ V(Q) := by
    intro h
    have htip₀ : F.tip 0 ∈ V(L.path 0) := hcross.symm ▸ Or.inl (F.path 0).1.right_mem
    rcases path_frame_hit hQi ⟨h, Or.inr (mem_iUnion.mpr ⟨0, htip₀⟩)⟩ with e | e
    · exact Set.disjoint_left.mp (F.disjoint (by decide : (0 : Fin 3) ≠ 1))
        (F.path 0).1.right_mem (e.symm ▸ ha)
    · exact hb₀ (e ▸ htip₀)
  obtain ⟨H, hp, hpV, hpF⟩ := A.leftAttachment
  have hHQ : Disjoint V(Q) V(H) := by
    refine Set.disjoint_left.mpr fun z hQ hH => ?_
    rcases hpV hH with h | h
    · have h' := A.left_path.le.vertexSet_mono h
      rw [triangle_vertices_eq_tips hC] at h'
      rcases h' with rfl | rfl | rfl
      · exact hQtip hQ
      · exact A.second_tip_not_mem_left h
      · exact Set.disjoint_left.mp hQR hQ (F.path 2).1.right_mem
    · exact Set.disjoint_left.mp hQR hQ h
  have hHi : Disjoint (V(H) \ {F.tip 0, F.root 2}) L.frame :=
    Set.disjoint_left.mpr fun z hz hf => hz.2 (hpF ⟨hz.1, by rwa [← hL, ← frame_eq_ordinary_union_crossing]⟩)
  have hArc := A.crossing_path.le.trans F.circuit.1
  have hUnion := subgraphUnion_le (F.path 0).1.le hArc
  have hleft : IsGraphPathWithEnds (L.path 0) (F.spoke 0) (L.left 0) (F.tip 0) := by
    rw [← F.root_zero, hL]
    exact (F.path 0).1.of_le
      ((le_subgraphUnion_left (F.path 0).1.le hArc).trans (le_subgraphUnion_left hUnion (F.path 1).1.le))
  have hY : IsGraphPathWithEnds (L.path 0) (F.spoke 1) (L.right 0) (F.tip 1) := by
    rw [← F.root_one, hL]
    exact (F.path 1).1.of_le (le_subgraphUnion_right hUnion (F.path 1).1.le)
  obtain ⟨Y, _, hYle, _, hYp, _, _, _, _⟩ := hY.exists_split_at ha
  have hY' := hYp.mono hY.le
  have hYX := (F.disjoint (by decide : (1 : Fin 3) ≠ 0)).mono_left hYle.vertexSet_mono
  rcases ordinary_contact_cases L h₁ h₁k ho hbk with hb₁ | hmid | hout | hin
  · exact (hno (L.obstruction_of_outside_and_middle_attachments h₁ h₁k hY' hleft hYX
      (hQ.mono deleteEdges_le) hp hHQ hb₁ F.root_two hQi hHi)).elim
  · exact (hNo _ _ _ hQ.le ⟨ha₀, hQ.mono deleteEdges_le, hQi, hmid⟩).elim
  · exfalso
    cases k with
    | zero => omega
    | succ m =>
      exact hno (L.obstruction_of_outer_gap_attachment (by omega) hY' hleft hYX
        (hQ.mono deleteEdges_le) hp hHQ hQi hHi hout hb₀ F.root_two)
  · exact Or.inr hin

private theorem flip_frame (L : Leap S k) : L.flip.frame = L.frame := by
  rw [frame_eq_ordinary_union_crossing, frame_eq_ordinary_union_crossing,
    L.flip_ordinaryFrame, L.flip_crossing.1]

private theorem middleContact_of_flip (L : Leap S k) (hk : 4 ≤ k) {z : V}
    (hz : L.flip.MiddleContact 1 (Fin.last k) z) : L.MiddleContact 1 (Fin.last k) z := by
  have h₁ : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rcases hz with h | ⟨i, h₁i, hik, hi⟩
  · left
    unfold Leap.middleBoundary at *
    rw [(L.flip_outside (by omega)).2.1, (L.flip_outside (by omega)).2.2,
      (L.flip_inside (by omega)).2.1, (L.flip_inside (by omega)).2.2] at h
    exact h.elim Or.inr Or.inl
  · have hi₀ : i ≠ 0 := fun e => (Fin.zero_le 1).not_gt (e ▸ h₁i)
    have hi₁ : 1 < i.val := by simpa only [Fin.lt_def, h₁] using h₁i
    have hik' : i.val < k := hik
    have hval : (Leap.mirror i).val = k + 1 - i.val := by
      change (-i).val = _
      rw [Fin.val_neg, ite_eq_right hi₀]
    refine Or.inr ⟨Leap.mirror i, ?_, ?_, hi⟩
    · change (1 : Fin (k + 1)).val < (Leap.mirror i).val
      omega
    · change (Leap.mirror i).val < k
      omega

/-- Reversing the crossing bump changes its orientation and retains
its underlying graph. -/
theorem flip_crossingBump (A : F.Arcs) (hk : 3 ≤ k) :
    (A.flipArcs hk).crossingBump = A.crossingBump := by
  have hf₀ : Leap.CircuitFrame.flipTipIndex 0 = 1 := by decide
  have hf₁ : Leap.CircuitFrame.flipTipIndex 1 = 0 := by decide
  simp only [Leap.CircuitFrame.Arcs.crossingBump, Leap.CircuitFrame.Arcs.flipArcs,
    Leap.CircuitFrame.flipFrame,
    Function.comp_apply, hf₀, hf₁]
  have hA := A.crossing_path.le.trans F.circuit.1
  have hX := (F.path 0).1.le
  have hY := (F.path 1).1.le
  have hAX := subgraphUnion_le hX hA
  have hAY := subgraphUnion_le hY hA
  refine (Compatible.of_le_le (subgraphUnion_le hAY hX) (subgraphUnion_le hAX hY)).ext ?_ ?_
  · simp only [vertexSet_subgraphUnion]
    ac_rfl
  · simp only [edgeSet_subgraphUnion hAY hX, edgeSet_subgraphUnion hAX hY,
      edgeSet_subgraphUnion hY hA, edgeSet_subgraphUnion hX hA]
    ac_rfl

/-- The mirrored bridge restriction for the crossing spoke at the first
crossing foot. -/
theorem Leap.CircuitFrame.Arcs.triangle_deleted_bridge_from_left
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    (hno : ¬ HasSocietyObstruction S)
    (hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z)
    {Q : Graph V E} {a b : V} (ha : a ∈ V(F.spoke 0)) (hb : b ∈ L.frame)
    (hb₁ : b ∉ V(L.path 1))
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q a b)
    (hQi : Disjoint (V(Q) \ {a, b}) L.frame) :
    b ∈ V(F.spoke 0) ∨ b ∈ S.Ω.interval (L.right 1) (L.left 1) := by
  have hk₃ : 3 ≤ k := by omega
  have hf₁ : CircuitFrame.flipTipIndex 1 = 0 := by decide
  have hA : L.flip.path 0 = (A.flipArcs hk₃).crossingBump :=
    L.flip_crossing.1.trans (hL.trans (flip_crossingBump A hk₃).symm)
  have hNo' : ∀ P a z, P ≤ S.G.deleteEdges E((F.flipFrame hk₃).cycle) → ¬ L.flip.IsExposurePath P a z := by
    intro P a z hP hZ
    exact hNo P a z hP ⟨L.flip_crossing.1 ▸ hZ.start,
      hZ.path, flip_frame L ▸ hZ.interior, middleContact_of_flip L hk hZ.contact⟩
  have hfa : a ∈ V((F.flipFrame hk₃).spoke 1) := by
    change a ∈ V(F.spoke (CircuitFrame.flipTipIndex 1))
    rwa [hf₁]
  have h := (A.flipArcs hk₃).triangle_deleted_bridge_from_right hk hC hG hA
    (hnd L.flip) hno hNo' hfa ((flip_frame L).symm ▸ hb)
    ((L.flip_inside hk₃).1.symm ▸ hb₁) hQ ((flip_frame L).symm ▸ hQi)
  change b ∈ V(F.spoke (CircuitFrame.flipTipIndex 1)) ∨
    b ∈ S.Ω.interval (L.flip.left (Fin.last k)) (L.flip.right (Fin.last k)) at h
  rwa [hf₁, (L.flip_inside hk₃).2.1, (L.flip_inside hk₃).2.2] at h

private theorem crossing_feet_on_sides (L : Leap S k) {i : Fin (k + 1)} (hi : i ≠ 0) :
    L.left 0 ∈ S.Ω.interval (L.right i) (L.left i) ∧
    L.right 0 ∈ S.Ω.interval (L.left i) (L.right i) := by
  have ord : S.Ω.IsClockwiseSeq [L.left 0,L.left i,L.right 0,L.right i] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0, leapLeft i, leapRight 0, leapRight i])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        have hipos := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
        have := i.isLt
        simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val hi, Fin.val_zero]
        omega))
  have h₀ := S.Ω.mem_interval_of_lt ord (i₁ := 0) (i₂ := 1) (i₃ := 3)
    (by decide) (by decide) (by simp)
  exact ⟨S.Ω.mem_interval_rotate_right h₀,
    S.Ω.mem_interval_of_lt ord (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)⟩

private theorem nested_feet_order (L : Leap S k) {i j : Fin (k + 1)} (hi : i ≠ 0) (hij : i < j) :
    S.Ω.IsClockwiseSeq [L.left i,L.left j,L.right j,L.right i] := by
  have hj : j ≠ 0 := fun e => (Fin.zero_le i).not_gt (e ▸ hij)
  exact clockwise_map_of_increasing L.clockwise
    (I := [leapLeft i, leapLeft j, leapRight j, leapRight i])
    (List.isChain_iff_pairwise.mp (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      have := j.isLt
      simp only [Fin.lt_def, Leap.left_val, Leap.right_val hi, Leap.right_val hj] at *
      omega))

private theorem extreme_gaps_nested (L : Leap S k) (hk : 4 ≤ k) {i : Fin (k + 1)} (hi : i ≠ 0) :
    S.Ω.interval (L.right 1) (L.left 1) ⊆ S.Ω.interval (L.right i) (L.left i) ∧
    S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)) ⊆
      S.Ω.interval (L.left i) (L.right i) := by
  have hval : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hpos : (0 : Fin (k + 1)) < 1 := by change 0 < (1 : Fin (k + 1)).val; omega
  constructor
  · by_cases e : i = 1
    · subst i; exact Subset.rfl
    have hv : i.val ≠ 1 := fun h => e (Fin.ext (h.trans hval.symm))
    have hp : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have h₁i : 1 < i := by change (1 : Fin (k + 1)).val < i.val; omega
    have hclk := nested_feet_order L hpos.ne' h₁i
    have hz : L.right 1 ∈ S.Ω.interval (L.right i) (L.left i) :=
      S.Ω.mem_interval_rotate_left
        (S.Ω.mem_interval_of_lt hclk (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    have hs : L.left 1 ∈ S.Ω.interval (L.right 1) (L.left i) :=
      S.Ω.mem_interval_rotate_right
        (S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp))
    exact (S.Ω.interval_subset_interval_left hs).trans (S.Ω.interval_subset_interval_right hz)
  · by_cases e : i = Fin.last k
    · subst i; exact Subset.rfl
    have hclk := nested_feet_order L hi ((Fin.le_last _).lt_of_ne e)
    have hl : L.left (Fin.last k) ∈ S.Ω.interval (L.left i) (L.right i) :=
      S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
    have hr : L.right (Fin.last k) ∈ S.Ω.interval (L.left (Fin.last k)) (L.right i) :=
      S.Ω.mem_interval_of_lt hclk (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    exact (S.Ω.interval_subset_interval_left hr).trans (S.Ω.interval_subset_interval_right hl)

private theorem inside_stub_avoids_outer (L : Leap S k) (hk : 4 ≤ k)
    {i : Fin (k + 1)} (hi : i ≠ 0) {b : V}
    (h : L.StubSide i (L.left i) (L.right i) b) :
    b ∉ V(L.path 1) ∧ b ∉ S.Ω.interval (L.right 1) (L.left 1) := by
  obtain ⟨T, z, hT, _, hiT, hz⟩ := h
  have hval : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_⟩
  · intro hb
    by_cases e : i = 1
    · exact disjoint_left.mp hiT hT.path.left_mem (e.symm ▸ hb)
    have hv : i.val ≠ 1 := fun h => e (Fin.ext (h.trans hval.symm))
    have hp : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have h₁ : (0 : Fin (k + 1)) < 1 := by change 0 < (1 : Fin (k + 1)).val; omega
    have h₁i : 1 < i := by change (1 : Fin (k + 1)).val < i.val; omega
    have hz₁ := hT.touches 1 (fun hd => disjoint_left.mp hd hT.path.left_mem hb)
    exact L.outside_bump_excludes_inner_region h₁ h₁i hz₁ (Or.inr (Or.inr hz))
  · intro hb
    have he : b = z := hT.clean ⟨hT.path.left_mem, hb.1.1⟩
    exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hz
      (he ▸ (extreme_gaps_nested L hk hi).1 hb)

private theorem outside_stub_avoids_inner (L : Leap S k) (hk : 4 ≤ k)
    {i : Fin (k + 1)} (hi : i ≠ 0) {b : V}
    (h : L.StubSide i (L.right i) (L.left i) b) :
    b ∉ V(L.path (Fin.last k)) ∧
      b ∉ S.Ω.interval (L.left (Fin.last k)) (L.right (Fin.last k)) := by
  obtain ⟨T, z, hT, _, hiT, hz⟩ := h
  refine ⟨?_, ?_⟩
  · intro hb
    by_cases e : i = Fin.last k
    · exact disjoint_left.mp hiT hT.path.left_mem (e.symm ▸ hb)
    have hz₁ := hT.touches (Fin.last k) (fun hd => disjoint_left.mp hd hT.path.left_mem hb)
    exact L.inside_bump_excludes_outer_region ((Fin.zero_le i).lt_of_ne hi.symm)
      ((Fin.le_last _).lt_of_ne e) hz₁ (Or.inr (Or.inr hz))
  · intro hb
    have he : b = z := hT.clean ⟨hT.path.left_mem, hb.1.1⟩
    exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hz
      (he ▸ (extreme_gaps_nested L hk hi).2 hb)

private theorem triangle_deleted_connects_no_opposite_contacts
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    (hno : ¬ HasSocietyObstruction S)
    (hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z)
    {i : Fin (k + 1)} (hi : i ≠ 0) {Q : Graph V E} {a b : V}
    (haF : a ∈ L.frame) (hbF : b ∈ L.frame)
    (ha : a ∈ V(F.spoke 0) ∨ L.StubSide i (L.right i) (L.left i) a)
    (hb : b ∈ V(F.spoke 1) ∨ L.StubSide i (L.left i) (L.right i) b)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q a b)
    (hQi : Disjoint (V(Q) \ {a, b}) L.frame) : False := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact A.no_spoke_bypass_of_triangle_deleted hC hG hL (hnd L) hNo ha hb hQ hQi
  · have hn := inside_stub_avoids_outer L hk hi hb
    have h := A.triangle_deleted_bridge_from_left hk hC hG hL hnd hno hNo ha hbF hn.1 hQ hQi
    rcases h with h | h
    · obtain ⟨T, _, hT, hd, _, _⟩ := hb
      exact disjoint_left.mp hd hT.path.left_mem (hL ▸ (show b ∈ V(A.crossingBump) from Or.inl (Or.inl h)))
    · exact hn.2 h
  · have hn := outside_stub_avoids_inner L hk hi ha
    have h := A.triangle_deleted_bridge_from_right hk hC hG hL (hnd L) hno hNo hb haF hn.1
      hQ.symm (by simpa only [pair_comm a b] using hQi)
    rcases h with h | h
    · obtain ⟨T, _, hT, hd, _, _⟩ := ha
      exact disjoint_left.mp hd hT.path.left_mem (hL ▸ (show a ∈ V(A.crossingBump) from Or.inr h))
    · exact hn.2 h
  · obtain ⟨X, x, hX, hX₀, hXi, hx⟩ := ha
    obtain ⟨Y, y, hY, hY₀, hYi, hy⟩ := hb
    exact hno (L.obstruction_of_frame_bridge (by omega) hi (hQ.mono deleteEdges_le) hQi
      hX hY hX₀ hY₀ hXi hYi (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hy, hx⟩)))

/-- Deleting the exposure triangle separates the two sides of every
ordinary bump in the complement of that bump. The crossing spokes lie
on their respective sides. In particular, no transaction jump survives. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_path_across_ordinary_bump
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    (hno : ¬ HasSocietyObstruction S)
    (hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z)
    {i : Fin (k + 1)} (hi : i ≠ 0) {Q : Graph V E} {a b : V}
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q a b)
    (hQd : Disjoint V(Q) V(L.path i))
    (ha : a ∈ V(F.spoke 0) ∨ a ∈ S.Ω.interval (L.right i) (L.left i))
    (hb : b ∈ V(F.spoke 1) ∨ b ∈ S.Ω.interval (L.left i) (L.right i)) : False := by
  let U := {x ∈ L.frame | x ∈ V(F.spoke 0) ∨ L.StubSide i (L.right i) (L.left i) x}
  let W := {x ∈ L.frame | x ∈ V(F.spoke 1) ∨ L.StubSide i (L.left i) (L.right i) x}
  have hcover := triangle_crossing_cover A hC hL
  have feet := crossing_feet_on_sides L hi
  have hU {x : V} (h : x ∈ V(F.spoke 0)) : x ∈ U :=
    ⟨Or.inr (mem_iUnion.mpr ⟨0, hcover.symm ▸ Or.inl h⟩), Or.inl h⟩
  have hW {x : V} (h : x ∈ V(F.spoke 1)) : x ∈ W :=
    ⟨Or.inr (mem_iUnion.mpr ⟨0, hcover.symm ▸ Or.inr h⟩), Or.inl h⟩
  have stub {x z y : V} (hx : x ∈ V(Q)) (hs : x ∈ S.Ω.interval z y)
      (h₀ : x ∉ V(L.path 0)) : L.StubSide i z y x := by
    obtain ⟨P, hP, hPV⟩ := L.jump_stub_at_boundary hs.1.1
    exact ⟨P, x, hP, hPV ▸ disjoint_singleton_left.mpr h₀,
      hPV ▸ disjoint_singleton_left.mpr (disjoint_left.mp hQd hx), hs⟩
  have haU : a ∈ U := by
    rcases ha with h | h
    · exact hU h
    by_cases h₀ : a ∈ V(L.path 0)
    · rcases (L.bump 0).2 ⟨h₀, h.1.1⟩ with he | he
      · apply hU
        have e : a = L.left 0 := he
        rw [e, ← F.root_zero]
        exact (F.path 0).1.left_mem
      · exact (disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h
          ((show a = L.right 0 from he).symm ▸ feet.2)).elim
    · exact ⟨Or.inl h.1.1, Or.inr (stub hQ.left_mem h h₀)⟩
  have hbW : b ∈ W := by
    rcases hb with h | h
    · exact hW h
    by_cases h₀ : b ∈ V(L.path 0)
    · rcases (L.bump 0).2 ⟨h₀, h.1.1⟩ with he | he
      · exact (disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h
          ((show b = L.left 0 from he).symm ▸ feet.1)).elim
      · apply hW
        have e : b = L.right 0 := he
        rw [e, ← F.root_one]
        exact (F.path 1).1.left_mem
    · exact ⟨Or.inl h.1.1, Or.inr (stub hQ.right_mem h h₀)⟩
  obtain ⟨x, hx, y, hy, T, hT, hTw⟩ := hQ.exists_isFromToPathWithEnds haU hbW
  have hTi : Disjoint (V(T) \ {x, y}) L.frame := by
    refine disjoint_left.mpr fun z hz hf => ?_
    have finish (hm : z ∈ U ∨ z ∈ W) : False := by
      rcases hm with h | h
      · exact hz.2 (Or.inl (hTw.eq_left_of_mem_X hz.1 h))
      · exact hz.2 (Or.inr (hTw.eq_right_of_mem_Y hz.1 h))
    by_cases h₀ : z ∈ V(L.path 0)
    · exact finish ((show z ∈ V(F.spoke 0) ∪ V(F.spoke 1) from hcover ▸ h₀).elim
        (fun h => Or.inl (hU h)) (fun h => Or.inr (hW h)))
    · have hni := disjoint_left.mp hQd (hT.vertexSet_mono hz.1)
      exact finish ((L.frame_contact_has_side_stub hi hf h₀ hni).elim
        (fun h => Or.inl ⟨hf, Or.inr h⟩) (fun h => Or.inr ⟨hf, Or.inr h⟩))
  exact triangle_deleted_connects_no_opposite_contacts A hk hC hG hL hnd hno hNo hi
    hx.1 hy.1 hx.2 hy.2 hTw.1 hTi

private theorem no_triangle_deleted_middle_cross_of_side_access
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    (hno : ¬ HasSocietyObstruction S)
    (hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P a c)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q b d)
    (hPc : V(P) ∩ S.Ω.bar ⊆ {a, c}) (hQc : V(Q) ∩ S.Ω.bar ⊆ {b, d})
    (hside : ∀ T ∈ ({P, Q} : Set (Graph V E)), ∀ x ∈ V(T), x ∈ V(L.path 0) →
      (∃ u R, u ∈ S.Ω.interval (L.left 1) (L.right 1) ∧
        IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) R x u ∧ Disjoint V(R) V(L.path 1)) ∧
      (∃ u R, u ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) ∧
        IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) R x u ∧ Disjoint V(R) V(L.path (Fin.last k))))
    (hPQ : Disjoint V(P) V(Q))
    (hclock : S.Ω.IsClockwiseSeq [L.left 0, a, b, L.right 0, c, d]) : False := by
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro e
    have he := congrArg Fin.val e
    change 1 % (k + 1) = 0 at he
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hk₀ : Fin.last k ≠ 0 := fun e => by
    have h := congrArg Fin.val e
    change k = 0 at h
    omega
  have hf {T : Graph V E} (hT : T ∈ ({P, Q} : Set (Graph V E))) :
      Disjoint V(T) V(L.path 0) := by
    refine disjoint_left.mpr fun x hx hx₀ => ?_
    obtain ⟨h₁s, hks⟩ := hside T hT x hx hx₀
    rw [triangle_crossing_cover A hC hL] at hx₀
    rcases hx₀ with hx₀ | hx₀
    · obtain ⟨u, R, hu, hR, hd⟩ := h₁s
      exact A.no_triangle_deleted_path_across_ordinary_bump hk hC hG hL hnd hno hNo h₁
        hR hd (Or.inl hx₀) (Or.inr hu)
    · obtain ⟨u, R, hu, hR, hd⟩ := hks
      exact A.no_triangle_deleted_path_across_ordinary_bump hk hC hG hL hnd hno hNo hk₀
        hR.symm hd (Or.inr hu) (Or.inl hx₀)
  have hPf := hf (Or.inl rfl)
  have hQf := hf (Or.inr rfl)
  have hbar : ∀ x ∈ [L.left 0, a, b, L.right 0, c, d], x ∈ S.Ω.bar := hclock.2.1
  have hP' : IsBump S P a c := ⟨⟨hP.mono deleteEdges_le, fun e =>
    (List.nodup_cons.mp (List.nodup_cons.mp hclock.1).2).1 (e.symm ▸ (by simp)),
    hbar _ (by simp), hbar _ (by simp)⟩, hPc⟩
  have hQ' : IsBump S Q b d := ⟨⟨hQ.mono deleteEdges_le, fun e =>
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hclock.1).2).2).1 (e.symm ▸ (by simp)),
    hbar _ (by simp), hbar _ (by simp)⟩, hQc⟩
  apply hno
  refine Or.inr (Or.inl ⟨![L.left 0,a,b], ![L.right 0,c,d], ![L.path 0,P,Q], hclock, ?_, ?_⟩)
  · intro i
    fin_cases i
    · exact L.bump 0
    · exact hP'
    · exact hQ'
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact hPf | exact hPf.symm
      | exact hQf | exact hQf.symm
      | exact hPQ | exact hPQ.symm

/-- A middle-region cross disjoint from the two extreme bumps cannot survive
triangle deletion. The extreme separations leave the original crossing bump
disjoint from both paths, forming three crossed paths. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_middle_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    (hno : ¬ HasSocietyObstruction S)
    (hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P a c)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q b d)
    (hPc : V(P) ∩ S.Ω.bar ⊆ {a, c}) (hQc : V(Q) ∩ S.Ω.bar ⊆ {b, d})
    (ha₁ : a ∈ S.Ω.interval (L.left 1) (L.right 1))
    (hb₁ : b ∈ S.Ω.interval (L.left 1) (L.right 1))
    (hak : a ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)))
    (hbk : b ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)))
    (hP₁ : Disjoint V(P) V(L.path 1)) (hPk : Disjoint V(P) V(L.path (Fin.last k)))
    (hQ₁ : Disjoint V(Q) V(L.path 1)) (hQk : Disjoint V(Q) V(L.path (Fin.last k)))
    (hPQ : Disjoint V(P) V(Q))
    (hclock : S.Ω.IsClockwiseSeq [L.left 0, a, b, L.right 0, c, d]) : False := by
  refine no_triangle_deleted_middle_cross_of_side_access A hk hC hG hL hnd hno hNo hP hQ
    hPc hQc ?_ hPQ hclock
  have cut {R B : Graph V E} {u v x : V} (h : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) R u v)
      (hx : x ∈ V(R)) (hd : Disjoint V(R) V(B)) :
      ∃ J, IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) J x u ∧ Disjoint V(J) V(B) := by
    obtain ⟨J, hJR, _, hJ⟩ := h.exists_subpath hx h.left_mem
    exact ⟨J, hJ, hd.mono_left hJR.vertexSet_mono⟩
  rintro T (rfl | rfl) x hx _
  · exact ⟨⟨a, (cut hP hx hP₁).imp (fun _ h => ⟨ha₁,h⟩)⟩,
      ⟨a, (cut hP hx hPk).imp (fun _ h => ⟨hak,h⟩)⟩⟩
  · exact ⟨⟨b, (cut hQ hx hQ₁).imp (fun _ h => ⟨hb₁,h⟩)⟩,
      ⟨b, (cut hQ hx hQk).imp (fun _ h => ⟨hbk,h⟩)⟩⟩

private theorem arc_gives_exposure (A : F.Arcs) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) {P : Graph V E} {i : Fin 3}
    (hP : IsGraphPathWithEnds F.cycle P (F.tip i) (F.tip 2))
    (hV : V(P) ⊆ {F.tip i, F.tip 2}) (hi : i = 0 ∨ i = 1) :
    ∃ J e, L.IsExposurePath J (F.tip i) (F.root 2) ∧
      J.IsLink e (F.tip i) (F.tip 2) ∧ e ∈ E(F.cycle) := by
  have hs₀ : F.tip i ∈ V(L.path 0) := by
    rw [hL, A.crossingBump_vertices]
    rcases hi with rfl | rfl
    · exact Or.inl (Or.inl (F.path 0).1.right_mem)
    · exact Or.inr (F.path 1).1.right_mem
  have hs₂ : F.tip 2 ∉ V(L.path 0) := by
    rw [hL, A.crossingBump_vertices]
    rintro ((h | h) | h)
    · exact disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 0)) (F.path 2).1.right_mem h
    · exact A.third_tip_not_mem_crossing h
    · exact disjoint_left.mp (F.disjoint (by decide : (2 : Fin 3) ≠ 1)) (F.path 2).1.right_mem h
  have hneq : F.tip i ≠ F.tip 2 := fun e => hs₂ (e ▸ hs₀)
  have hS := (F.path 2).1.symm
  have hSR : Disjoint V(F.spoke 2) V(L.path 0) := by
    rw [hL, A.crossingBump_vertices]
    refine ((F.disjoint (by decide : (2 : Fin 3) ≠ 0)).union_right ?_).union_right
      (F.disjoint (by decide : (2 : Fin 3) ≠ 1))
    exact disjoint_left.mpr fun x hx h =>
      A.third_tip_not_mem_crossing ((F.path 2).eq_right_of_mem_Y hx (A.crossing_path.le.vertexSet_mono h) ▸ h)
  let J := subgraphUnion S.G P (F.spoke 2)
  have hJ : IsGraphPathWithEnds S.G J (F.tip i) (F.root 2) :=
    (hP.mono F.circuit.1).subgraphUnion hS
      (subset_antisymm (fun _ h => (F.path 2).eq_right_of_mem_Y h.2 (hP.le.vertexSet_mono h.1))
        (singleton_subset_iff.mpr ⟨hP.right_mem, hS.left_mem⟩))
  obtain ⟨e, _, z, hl⟩ := hP.exists_inc_left_of_ne hneq
  have eZ : z = F.tip 2 := (hV hl.right_mem).resolve_left
    (fun e => hs.toLoopless.not_isLoopAt _ _ (e ▸ hl.mono (hP.le.trans F.circuit.1)))
  have heJ : J.IsLink e (F.tip i) (F.tip 2) := by
    have h := eZ ▸ hl
    exact h.mono (le_subgraphUnion_left (hP.le.trans F.circuit.1) hS.le)
  refine ⟨J, e, ⟨hs₀, hJ, ?_, F.root_two⟩, heJ, hP.le.edgeSet_mono hl.edge_mem⟩
  refine disjoint_left.mpr fun x hx hf => ?_
  rw [frame_eq_ordinary_union_crossing] at hf
  rcases hx.1 with hP' | hR'
  · rcases hV hP' with rfl | rfl
    · exact hx.2 (Or.inl rfl)
    · rcases hf with hf | hf
      · exact hx.2 (Or.inr ((F.path 2).eq_left_of_mem_X hS.left_mem hf))
      · exact hs₂ hf
  · rcases hf with hf | hf
    · exact hx.2 (Or.inr ((F.path 2).eq_left_of_mem_X hR' hf))
    · exact disjoint_left.mp hSR hR' hf

/-- For any normalized triangle frame, absence of diversity forces
every exposure to use one of the two triangle edges to the third tip. -/
theorem Leap.CircuitFrame.Arcs.no_exposure_after_triangle_deletion (A : F.Arcs)
    (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ¬ L.IsDiverse)
    {Q : Graph V E} {x a : V} (hQ : Q ≤ S.G.deleteEdges E(F.cycle)) :
    ¬ L.IsExposurePath Q x a := by
  have hleft : V(A.left) ⊆ {F.tip 0, F.tip 2} := by
    intro z hz
    have hf := A.left_path.le.vertexSet_mono hz
    rw [triangle_vertices_eq_tips hC] at hf
    rcases hf with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (A.second_tip_not_mem_left hz).elim
    · exact Or.inr rfl
  have hright : V(A.right) ⊆ {F.tip 1, F.tip 2} := by
    intro z hz
    have hf := A.right_path.le.vertexSet_mono hz
    rw [triangle_vertices_eq_tips hC] at hf
    rcases hf with rfl | rfl | rfl
    · exact (A.first_tip_not_mem_right hz).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨J, e, hJ, he, heC⟩ := arc_gives_exposure A hs hL A.left_path hleft (Or.inl rfl)
  obtain ⟨K, f, hK, hf, hfC⟩ := arc_gives_exposure A hs hL A.right_path hright (Or.inr rfl)
  intro hQa
  rcases L.exposures_use_triangle_edges hk hs hno hnd hJ hK
      (F.tip_injective.ne (by decide : (0 : Fin 3) ≠ 1)) he hf hQa with ⟨_, he'⟩ | ⟨_, hf'⟩
  · exact (hQ.edgeSet_mono he').2 heC
  · exact (hQ.edgeSet_mono hf').2 hfC

/-- A rerouting preserving the crossing bump and a middle route from
the third tip retains a circuit frame on the original triangle. -/
theorem triangle_frame_after_middle_contact_reroute
    (A : F.Arcs) (hC : IsTriangle S.G F.cycle)
    {M : Leap S k} (hleft : M.left 0 = L.left 0) (hright : M.right 0 = L.right 0)
    (hcross : M.path 0 = A.crossingBump)
    {D : Graph V E} {z : V} (hD : IsGraphPathWithEnds S.G D (F.tip 2) z)
    (hz : z ∈ M.ordinaryFrame) (hD₀ : Disjoint V(D) V(M.path 0))
    (hDmid : ∀ x ∈ V(D) ∩ M.ordinaryFrame, M.MiddleContact 1 (Fin.last k) x) :
    ∃ (F' : M.CircuitFrame) (A' : F'.Arcs),
      F'.cycle = F.cycle ∧ M.path 0 = A'.crossingBump := by
  obtain ⟨w, hw, v, hv, R, hRD, hR⟩ :=
    hD.exists_isFromToPathWithEnds (X := {F.tip 2}) (Y := M.ordinaryFrame) (mem_singleton _) hz
  have hw' : w = F.tip 2 := hw
  subst w
  have hRmid := hDmid v ⟨hRD.vertexSet_mono hR.1.right_mem, hv⟩
  have old_le {i : Fin 3} (hi : i = 0 ∨ i = 1) : V(F.spoke i) ⊆ V(M.path 0) := by
    rw [hcross, A.crossingBump_vertices]
    rcases hi with rfl | rfl
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right
  have hR₀ := hD₀.mono_left hRD.vertexSet_mono
  have hRC : V(R) ∩ V(F.cycle) = {F.tip 2} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hR.1.left_mem, (F.path 2).right_mem_Y⟩)
    rintro x ⟨hx, hc⟩
    rw [triangle_vertices_eq_tips hC] at hc
    rcases hc with rfl | rfl | rfl
    · exact (disjoint_left.mp hR₀ hx (old_le (Or.inl rfl) (F.path 0).1.right_mem)).elim
    · exact (disjoint_left.mp hR₀ hx (old_le (Or.inr rfl) (F.path 1).1.right_mem)).elim
    · exact rfl
  have old_ends {x : V} (hx : x ∈ V(M.path 0)) (hf : x ∈ M.ordinaryFrame) :
      x ∈ ({M.left 0, M.right 0} : Set V) := by
    rcases hf with hb | h
    · exact (M.bump 0).2 ⟨hx, hb⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact (disjoint_left.mp (M.disjoint i.property) hi hx).elim
  have hX := (F.path 0).1
  have hY := (F.path 1).1
  have hXl : M.left 0 = F.root 0 := hleft.trans F.root_zero.symm
  have hYr : M.right 0 = F.root 1 := hright.trans F.root_one.symm
  have hX' : IsFromToPathWithEnds S.G (F.spoke 0) M.ordinaryFrame V(F.cycle)
      (M.left 0) (F.tip 0) := by
    refine ⟨hXl.symm ▸ hX, subset_antisymm ?_ (singleton_subset_iff.mpr ?_), (F.path 0).2.2⟩
    · rintro x ⟨hx, hf⟩
      exact (old_ends (old_le (Or.inl rfl) hx) hf).resolve_right (fun e =>
        disjoint_left.mp (F.disjoint (by decide : (0 : Fin 3) ≠ 1)) hx
          ((e.trans hYr).symm ▸ hY.left_mem))
    · exact ⟨hXl.symm ▸ hX.left_mem, Or.inl (M.bump 0).1.2.2.1⟩
  have hY' : IsFromToPathWithEnds S.G (F.spoke 1) M.ordinaryFrame V(F.cycle)
      (M.right 0) (F.tip 1) := by
    refine ⟨hYr.symm ▸ hY, subset_antisymm ?_ (singleton_subset_iff.mpr ?_), (F.path 1).2.2⟩
    · rintro x ⟨hx, hf⟩
      exact (old_ends (old_le (Or.inr rfl) hx) hf).resolve_left (fun e =>
        disjoint_left.mp (F.disjoint (by decide : (1 : Fin 3) ≠ 0)) hx
          ((e.trans hXl).symm ▸ hX.left_mem))
    · exact ⟨hYr.symm ▸ hY.left_mem, Or.inl (M.bump 0).1.2.2.2⟩
  let F' : M.CircuitFrame :=
    { cycle := F.cycle
      spoke := ![F.spoke 0, F.spoke 1, R]
      root := ![M.left 0, M.right 0, v]
      tip := F.tip
      circuit := F.circuit
      path := by
        intro i
        fin_cases i
        · exact hX'
        · exact hY'
        · exact ⟨hR.1.symm, hR.2.2, hRC⟩
      disjoint := by
        have hRX : Disjoint V(R) V(F.spoke 0) := hR₀.mono_right (old_le (Or.inl rfl))
        have hRY : Disjoint V(R) V(F.spoke 1) := hR₀.mono_right (old_le (Or.inr rfl))
        have hXY := F.disjoint (by decide : (0 : Fin 3) ≠ 1)
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first
          | exact (hij rfl).elim
          | exact hRX | exact hRX.symm | exact hRY | exact hRY.symm | exact hXY | exact hXY.symm
      root_zero := rfl
      root_one := rfl
      root_two := hRmid
      cycle_contact := by
        rintro x ⟨hx, _⟩
        rw [triangle_vertices_eq_tips hC] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_range_self 0
        · exact mem_range_self 1
        · exact mem_range_self 2 }
  let A' : F'.Arcs :=
    ⟨A.crossing, A.left, A.right, A.crossing_path, A.left_path, A.right_path,
      A.crossing_left, A.crossing_right, A.left_right, A.cover⟩
  exact ⟨F', A', rfl, hcross⟩

/-- A rerouting that keeps the crossing bump and retains a middle
contact for the third tip also keeps the triangle jump exclusion.
The contact path may first meet the new ordinary frame before its end. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_jump_after_middle_rerouting
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {M : Leap S k} (hleft : M.left 0 = L.left 0) (hright : M.right 0 = L.right 0)
    (hcross : M.path 0 = A.crossingBump)
    {D : Graph V E} {z : V} (hD : IsGraphPathWithEnds S.G D (F.tip 2) z)
    (hz : z ∈ M.ordinaryFrame) (hD₀ : Disjoint V(D) V(M.path 0))
    (hDmid : ∀ x ∈ V(D) ∩ M.ordinaryFrame, M.MiddleContact 1 (Fin.last k) x)
    {i : Fin (k + 1)} (hi : i ≠ 0) {Q : Graph V E} {a b : V}
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q a b)
    (hQi : Disjoint V(Q) V(M.path i))
    (ha : a ∈ S.Ω.interval (M.right i) (M.left i))
    (hb : b ∈ S.Ω.interval (M.left i) (M.right i)) : False := by
  obtain ⟨F', A', he, hA'⟩ :=
    triangle_frame_after_middle_contact_reroute A hC hleft hright hcross hD hz hD₀ hDmid
  have hC' : IsTriangle S.G F'.cycle := he.symm ▸ hC
  exact A'.no_triangle_deleted_path_across_ordinary_bump hk hC' hs hA' hnd hno
    (fun P _ _ hP => A'.no_exposure_after_triangle_deletion hk hC' hs hA' hno (hnd M) hP)
    hi (he.symm ▸ hQ) hQi (Or.inr ha) (Or.inr hb)

/-- In a simple host, subgraphs sharing at most one vertex have
disjoint edge sets. -/
theorem le_deleteEdges_of_vertex_inter_singleton (hs : S.G.Simple)
    {P C : Graph V E} (hP : P ≤ S.G) (hC : C ≤ S.G) {w : V}
    (hPC : V(P) ∩ V(C) ⊆ {w}) : P ≤ S.G.deleteEdges E(C) := by
  refine le_iff_compatible_subset_subset.mpr ⟨Compatible.of_le_le hP deleteEdges_le, hP.vertexSet_mono, ?_⟩
  intro e he
  refine ⟨hP.edgeSet_mono he, fun heC => ?_⟩
  obtain ⟨x, y, hl⟩ := P.exists_isLink_of_mem_edgeSet he
  have hlC := (hC.isLink_iff heC).mpr (hl.mono hP)
  have hx : x = w := hPC ⟨hl.left_mem, hlC.left_mem⟩
  have hy : y = w := hPC ⟨hl.right_mem, hlC.right_mem⟩
  exact hs.toLoopless.not_isLoopAt _ _ (hx ▸ hy ▸ hl.mono hP)

/-- The third spoke reaches a middle boundary foot after triangle
deletion. Only the bump bearing its root may be needed for the route. -/
theorem exists_third_tip_to_middle_foot (A : F.Arcs)
    (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple) (hL : L.path 0 = A.crossingBump) :
    ∃ (D : Graph V E) (z : V) (j : Fin (k + 1)), 1 < j ∧ j < Fin.last k ∧
      IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) D (F.tip 2) z ∧
      z ∈ L.middleBoundary 1 (Fin.last k) ∧ V(D) ∩ S.Ω.bar ⊆ {z} ∧
      Disjoint V(D) V(L.path 0) ∧ Disjoint V(D) V(L.path 1) ∧
      Disjoint V(D) V(L.path (Fin.last k)) ∧ Disjoint V(D) V(L.path j) ∧
      ((∃ i, 1 < i ∧ i < Fin.last k ∧ (z = L.left i ∨ z = L.right i) ∧
          V(D) ⊆ V(F.spoke 2) ∪ V(L.path i)) ∨
        (D = F.spoke 2 ∧ ∀ i, i ≠ 0 → Disjoint V(D) V(L.path i))) := by
  have hv1 : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by change 0 < (1 : Fin (k + 1)).val; omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change (1 : Fin (k + 1)).val < k
    omega
  have h₀k := h₁.trans h₁k
  have hR := (F.path 2).1
  have hRdel := le_deleteEdges_of_vertex_inter_singleton hs hR.le F.circuit.1
    (w := F.tip 2) (F.path 2).2.2.subset
  have hRx : Disjoint V(F.spoke 2) V(L.path 0) := by
    rw [hL, A.crossingBump_vertices]
    refine ((F.disjoint (by decide : (2 : Fin 3) ≠ 0)).union_right ?_).union_right
      (F.disjoint (by decide : (2 : Fin 3) ≠ 1))
    exact disjoint_left.mpr fun x hx h =>
      A.third_tip_not_mem_crossing ((F.path 2).eq_right_of_mem_Y hx (A.crossing_path.le.vertexSet_mono h) ▸ h)
  have hRj {j : Fin (k + 1)} (hj : j ≠ 0) (hr : F.root 2 ∉ V(L.path j)) :
      Disjoint V(F.spoke 2) V(L.path j) := by
    refine disjoint_left.mpr fun x hx hjx => ?_
    have e := (F.path 2).eq_left_of_mem_X hx (Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, hjx⟩))
    exact hr (e ▸ hjx)
  have hr_ext : F.root 2 ∉ V(L.path 1) ∧ F.root 2 ∉ V(L.path (Fin.last k)) := by
    rcases F.root_two with hm | ⟨i, hi, hik, h⟩
    · have e := (L.middle_boundary_not_mem_extremes h₁ h₁k hm).2.2
      exact e
    · exact ⟨disjoint_left.mp (L.disjoint hi.ne.symm) h, disjoint_left.mp (L.disjoint hik.ne) h⟩
  let i₂ : Fin (k + 1) := ⟨2, by omega⟩
  let i₃ : Fin (k + 1) := ⟨3, by omega⟩
  have hi₂ : 1 < i₂ ∧ i₂ < Fin.last k := by
    change (1 : Fin (k + 1)).val < 2 ∧ 2 < k
    omega
  have hi₃ : 1 < i₃ ∧ i₃ < Fin.last k := by
    change (1 : Fin (k + 1)).val < 3 ∧ 3 < k
    omega
  have finish {P : Graph V E} {z : V} {j : Fin (k + 1)}
      (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P (F.root 2) z)
      (hz : z ∈ L.middleBoundary 1 (Fin.last k)) (hPc : V(P) ∩ S.Ω.bar ⊆ {z})
      (hP₀ : Disjoint V(P) V(L.path 0)) (hP₁ : Disjoint V(P) V(L.path 1))
      (hPk : Disjoint V(P) V(L.path (Fin.last k))) (hPj : Disjoint V(P) V(L.path j))
      (hj₁ : 1 < j) (hjk : j < Fin.last k) (hrj : F.root 2 ∉ V(L.path j)) :
      ∃ D, IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) D (F.tip 2) z ∧
        V(D) ∩ S.Ω.bar ⊆ {z} ∧ Disjoint V(D) V(L.path 0) ∧ Disjoint V(D) V(L.path 1) ∧
        Disjoint V(D) V(L.path (Fin.last k)) ∧ Disjoint V(D) V(L.path j) ∧
        V(D) ⊆ V(F.spoke 2) ∪ V(P) := by
    obtain ⟨D, hD, hDs⟩ := Society.exists_path_subset_union_of_paths (hR.symm.of_le hRdel) hP
    refine ⟨D, hD, ?_, (hRx.union_left hP₀).mono_left hDs,
      ((hRj h₁.ne' hr_ext.1).union_left hP₁).mono_left hDs,
      ((hRj h₀k.ne' hr_ext.2).union_left hPk).mono_left hDs,
      ((hRj (h₁.trans hj₁).ne' hrj).union_left hPj).mono_left hDs, hDs⟩
    intro x hx
    rcases hDs hx.1 with h | h
    · have e := (F.path 2).eq_left_of_mem_X h (Or.inl hx.2)
      exact hPc ⟨e.symm ▸ hP.left_mem, hx.2⟩
    · exact hPc ⟨h, hx.2⟩
  by_cases hit : ∃ i : Fin (k + 1), 1 < i ∧ i < Fin.last k ∧ F.root 2 ∈ V(L.path i)
  · obtain ⟨i, h₁i, hik, hi⟩ := hit
    have hi₀ := (h₁.trans h₁i).ne'
    obtain ⟨P, z, hP, hPi, hz⟩ := L.exists_jump_stub hi
    have hclk : S.Ω.IsClockwiseSeq
        [L.left 1, L.left i, L.left (Fin.last k), L.right (Fin.last k), L.right i, L.right 1] :=
      clockwise_map_of_increasing L.clockwise
        (I := [leapLeft 1, leapLeft i, leapLeft (Fin.last k), leapRight (Fin.last k), leapRight i, leapRight 1])
        (List.isChain_iff_pairwise.mp (by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          simp only [Fin.lt_def, Leap.left_val, Leap.right_val h₁.ne',
            Leap.right_val hi₀, Leap.right_val h₀k.ne', Fin.val_zero, Fin.val_last] at *
          omega))
    have hzmid : z ∈ L.middleBoundary 1 (Fin.last k) := by
      rcases hz with rfl | rfl
      · exact Or.inl (S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 2)
          (by decide) (by decide) (by simp))
      · exact Or.inr (S.Ω.mem_interval_of_lt hclk (i₁ := 3) (i₂ := 4) (i₃ := 5)
          (by decide) (by decide) (by simp))
    have hPdel := le_deleteEdges_of_vertex_inter_singleton hs hP.path.le F.circuit.1 (w := F.tip 2)
      (fun x hx => by
        have h' := hx.2
        rw [triangle_vertices_eq_tips hC] at h'
        rcases h' with rfl | rfl | rfl
        · exact (disjoint_left.mp (L.disjoint hi₀) (hPi.vertexSet_mono hx.1) (hL ▸
            (show F.tip 0 ∈ V(A.crossingBump) from Or.inl (Or.inl (F.path 0).1.right_mem)))).elim
        · exact (disjoint_left.mp (L.disjoint hi₀) (hPi.vertexSet_mono hx.1) (hL ▸
            (show F.tip 1 ∈ V(A.crossingBump) from Or.inr (F.path 1).1.right_mem))).elim
        · exact rfl)
    have choose_unused {j : Fin (k + 1)} (hj : j ≠ i) (hj₁ : 1 < j) (hjk : j < Fin.last k) :
        ∃ (D : Graph V E) (z : V) (j : Fin (k + 1)), 1 < j ∧ j < Fin.last k ∧
          IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) D (F.tip 2) z ∧
          z ∈ L.middleBoundary 1 (Fin.last k) ∧ V(D) ∩ S.Ω.bar ⊆ {z} ∧
          Disjoint V(D) V(L.path 0) ∧ Disjoint V(D) V(L.path 1) ∧
          Disjoint V(D) V(L.path (Fin.last k)) ∧ Disjoint V(D) V(L.path j) ∧
          ((∃ i, 1 < i ∧ i < Fin.last k ∧ (z = L.left i ∨ z = L.right i) ∧
              V(D) ⊆ V(F.spoke 2) ∪ V(L.path i)) ∨
            (D = F.spoke 2 ∧ ∀ i, i ≠ 0 → Disjoint V(D) V(L.path i))) := by
      have hd {j : Fin (k + 1)} (h : i ≠ j) := (L.disjoint h).mono_left hPi.vertexSet_mono
      obtain ⟨D, hD, hDs, hD₀, hD₁, hDk, hDj, hDv⟩ := finish (hP.path.of_le hPdel) hzmid hP.clean
        (hd hi₀) (hd h₁i.ne.symm) (hd hik.ne) (hd hj.symm) hj₁ hjk
        (fun h => disjoint_left.mp (L.disjoint hj.symm) hi h)
      exact ⟨D, z, j, hj₁, hjk, hD, hzmid, hDs, hD₀, hD₁, hDk, hDj,
        Or.inl ⟨i, h₁i, hik, hz, hDv.trans (union_subset_union subset_rfl hPi.vertexSet_mono)⟩⟩
    by_cases hh : i₂ = i
    · exact choose_unused (fun e => by
        have h : i₃.val = i₂.val := congrArg Fin.val (e.trans hh.symm)
        change 3 = 2 at h
        omega) hi₃.1 hi₃.2
    · exact choose_unused hh hi₂.1 hi₂.2
  · have hz : F.root 2 ∈ L.middleBoundary 1 (Fin.last k) := F.root_two.resolve_right hit
    obtain ⟨hzbar, hz₀, hz₁, hzk⟩ := L.middle_boundary_not_mem_extremes h₁ h₁k hz
    have hz₂ : F.root 2 ∉ V(L.path i₂) := fun h => hit ⟨i₂, hi₂.1, hi₂.2, h⟩
    refine ⟨F.spoke 2, F.root 2, i₂, hi₂.1, hi₂.2, hR.symm.of_le hRdel, hz,
      fun _ h => (F.path 2).eq_left_of_mem_X h.1 (Or.inl h.2), hRx,
      hRj h₁.ne' hz₁, hRj h₀k.ne' hzk, hRj (h₁.trans hi₂.1).ne' hz₂, Or.inr ⟨rfl, ?_⟩⟩
    intro i hi
    apply hRj hi
    by_cases hi₁ : i = 1
    · exact hi₁.symm ▸ hz₁
    by_cases hik : i = Fin.last k
    · exact hik.symm ▸ hzk
    have hlt : 1 < i := by
      have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have hne : i.val ≠ 1 := fun e => hi₁ (Fin.ext (e.trans hv1.symm))
      change (1 : Fin (k + 1)).val < i.val
      omega
    exact fun h => hit ⟨i, hlt, (Fin.le_last _).lt_of_ne hik, h⟩

private theorem reverse_bump {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _).subset⟩

/-- A middle cross with two feet on each boundary arc cannot survive
triangle deletion, even when its paths have terminal stubs on the
extreme bumps. Each path can pursue its opposite foot off either stub. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_middle_coterminal_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hG : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    (hno : ¬ HasSocietyObstruction S)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P a c)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q b d)
    (hPc : V(P) ∩ S.Ω.bar ⊆ {a, c}) (hQc : V(Q) ∩ S.Ω.bar ⊆ {b, d})
    (hc₁ : c ∈ S.Ω.interval (L.left 1) (L.right 1))
    (hb₁ : b ∈ S.Ω.interval (L.left 1) (L.right 1))
    (hak : a ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)))
    (hdk : d ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)))
    (hP₁ : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hPk : IsCoterminalOn (L.path (Fin.last k)) P (L.left (Fin.last k)) (L.right (Fin.last k)) a c)
    (hQ₁ : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hQk : IsCoterminalOn (L.path (Fin.last k)) Q (L.left (Fin.last k)) (L.right (Fin.last k)) b d)
    (hPQ : Disjoint V(P) V(Q))
    (hclock : S.Ω.IsClockwiseSeq [L.left 0, a, b, L.right 0, c, d]) : False := by
  have hNo : ∀ R a z, R ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath R a z :=
    fun _ _ _ hR => A.no_exposure_after_triangle_deletion hk hC hG hL hno (hnd L) hR
  refine no_triangle_deleted_middle_cross_of_side_access A hk hC hG hL hnd hno hNo hP hQ
    hPc hQc ?_ hPQ hclock
  have avoid {R : Graph V E} {u v w : V} {i : Fin (k + 1)}
      (hi : (0 : Fin (k + 1)) ≠ i) (h : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) R u v)
      (hco : IsCoterminalOn (L.path i) R (L.left i) (L.right i) u v)
      (hu : u ∈ S.Ω.bar) (hue : u ∉ ({L.left i, L.right i} : Set V))
      (hw : w ∈ V(R)) (hw₀ : w ∈ V(L.path 0)) :
      ∃ J, IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) J w u ∧ Disjoint V(J) V(L.path i) := by
    obtain ⟨J, _, hJ, hJd⟩ := coterminal_subpath_avoiding_border h hco
      (fun h => hue ((L.bump i).2 ⟨h, hu⟩)) hw (disjoint_left.mp (L.disjoint hi) hw₀)
    exact ⟨J, hJ, hJd⟩
  have h₁ : (0 : Fin (k + 1)) ≠ 1 := by
    intro e
    have h := congrArg Fin.val e
    change 0 = 1 % (k + 1) at h
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega
  have hk₀ : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro e
    have h := congrArg Fin.val e
    change 0 = k at h
    omega
  rintro T (rfl | rfl) w hw hw₀
  · exact ⟨⟨c, (avoid h₁ hP.symm (coterminal_swap hP₁) hc₁.1.1 hc₁.1.2 hw hw₀).imp
        (fun _ h => ⟨hc₁,h⟩)⟩,
      ⟨a, (avoid hk₀ hP hPk hak.1.1 (fun h => hak.1.2 (pair_comm _ _ ▸ h)) hw hw₀).imp
        (fun _ h => ⟨hak,h⟩)⟩⟩
  · exact ⟨⟨b, (avoid h₁ hQ hQ₁ hb₁.1.1 hb₁.1.2 hw hw₀).imp
        (fun _ h => ⟨hb₁,h⟩)⟩,
      ⟨d, (avoid hk₀ hQ.symm (coterminal_swap hQk) hdk.1.1
        (fun h => hdk.1.2 (pair_comm _ _ ▸ h)) hw hw₀).imp (fun _ h => ⟨hdk,h⟩)⟩⟩

private theorem outer_bumps_order (L : Leap S k)
    (h₁ : (0 : Fin (k + 1)) < 1)
    {j : Fin (k + 1)} (hj₁ : 1 < j) (hjk : j < Fin.last k) :
    S.Ω.IsClockwiseSeq [L.right 1,L.left 1,L.left j,L.left (Fin.last k),
      L.right 0,L.right (Fin.last k),L.right j] := by
  have h₀j := h₁.trans hj₁
  have h₀k := h₀j.trans hjk
  have order : S.Ω.IsClockwiseSeq
      [L.left 1,L.left j,L.left (Fin.last k),L.right 0,L.right (Fin.last k),L.right j,L.right 1] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 1, leapLeft j, leapLeft (Fin.last k), leapRight 0,
        leapRight (Fin.last k), leapRight j, leapRight 1])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val h₁.ne',
          Leap.right_val h₀j.ne', Leap.right_val h₀k.ne', Fin.val_zero, Fin.val_last] at *
        omega))
  exact order.append_comm (L₂ := [L.right 1])

private theorem no_triangle_deleted_outer_cross_of_side_access
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P a c)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q b d)
    (hPc : V(P) ∩ S.Ω.bar ⊆ {a, c}) (hQc : V(Q) ∩ S.Ω.bar ⊆ {b, d})
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hPco : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hQco : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hb : b ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hc : c ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hPQ : Disjoint V(P) V(Q))
    (horder : ∀ {W : List V}, S.Ω.IsClockwiseSeq (L.right 1 :: L.left 1 :: W) →
      S.Ω.IsClockwiseSeq ([a,b,c,d] ++ W)) : False := by
  let u := L.left 1
  let v := L.right 1
  let r := L.right 0
  let s := L.left (Fin.last k)
  let t := L.right (Fin.last k)
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₁ : (0 : Fin (k + 1)) < 1 := by change 0 < (1 : Fin (k + 1)).val; omega
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change (1 : Fin (k + 1)).val < k
    omega
  have h₀k := h₁.trans h₁k
  obtain ⟨D, z, j, hj₁, hjk, hD, hz, hDbar, hD₀, hD₁, hDk, hDj, _⟩ :=
    exists_third_tip_to_middle_foot A hk hC hs hL
  let u' := L.left j
  let v' := L.right j
  have h₀j := h₁.trans hj₁
  have base := outer_bumps_order L h₁ hj₁ hjk
  have order := horder base
  have hclock : S.Ω.IsClockwiseSeq [a,b,c,d] := order.sublist (List.prefix_append _ _).sublist
  have hPa : IsBump S P a c := ⟨⟨hP.mono deleteEdges_le, fun e =>
      (List.nodup_cons.mp hclock.1).1 (e.symm ▸ (by simp)),
      hclock.2.1 a (by simp), hc.1.1⟩, hPc⟩
  have hQa : IsBump S Q b d := ⟨⟨hQ.mono deleteEdges_le, fun e =>
      (List.nodup_cons.mp (List.nodup_cons.mp hclock.1).2).1 (e.symm ▸ (by simp)),
      hb.1.1, hclock.2.1 d (by simp)⟩, hQc⟩
  have hNo : ∀ P a b, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a b :=
    fun _ _ _ hP => A.no_exposure_after_triangle_deletion hk hC hs hL hno (hnd L) hP
  have hz_in : z ∈ S.Ω.interval u v := by
    have hclk := nested_feet_order L h₁.ne' h₁k
    rcases hz with hp | hq
    · exact S.Ω.interval_subset_interval_left (S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)) hp
    · exact S.Ω.interval_subset_interval_right (S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)) hq
  have forbidY {T : Graph V E} {x y : V}
      (hT : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T x y)
      (hx : x ∈ S.Ω.interval v u) (hTk : Disjoint V(T) V(L.path (Fin.last k))) :
      Disjoint V(T) V(F.spoke 1) := by
    refine disjoint_left.mpr fun w hw ht => ?_
    obtain ⟨R, hRT, _, hR⟩ := hT.exists_subpath hT.left_mem hw
    exact A.no_triangle_deleted_path_across_ordinary_bump hk hC hs hL hnd hno hNo
      h₀k.ne' hR (hTk.mono_left hRT.vertexSet_mono)
      (Or.inr ((extreme_gaps_nested L hk h₀k.ne').1 hx)) (Or.inl ht)
  have forbidD {T : Graph V E} {x y : V}
      (hT : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T x y)
      (hx : x ∈ S.Ω.interval v u)
      (hT₁ : IsCoterminalOn (L.path 1) T u v x y) :
      Disjoint V(T) V(D) := by
    refine disjoint_left.mpr fun w hw hd => ?_
    have hx₁ : x ∉ V(L.path 1) := fun h => hx.1.2 (pair_comm _ _ ▸ (L.bump 1).2 ⟨h, hx.1.1⟩)
    obtain ⟨P₁, _, hP₁p, hP₁d⟩ := coterminal_subpath_avoiding_border hT hT₁ hx₁ hw
      (disjoint_left.mp hD₁ hd)
    obtain ⟨D₁, hD₁le, _, hD₁p⟩ := hD.exists_subpath hd hD.right_mem
    obtain ⟨N, hN, hNs⟩ := Society.exists_path_subset_union_of_paths hP₁p.symm hD₁p
    have hd' := (hP₁d.union_left
      (hD₁.mono_left hD₁le.vertexSet_mono)).mono_left hNs
    exact A.no_triangle_deleted_path_across_ordinary_bump hk hC hs hL hnd hno hNo
      h₁.ne' hN hd' (Or.inr hx) (Or.inr hz_in)
  have P_Y := forbidY hP.symm hc (hPord _ h₀k.ne' h₁k.ne')
  have Q_Y := forbidY hQ hb (hQord _ h₀k.ne' h₁k.ne')
  have P_D := forbidD hP.symm hc (coterminal_swap hPco)
  have Q_D := forbidD hQ hb hQco
  have hY : IsGraphPathWithEnds S.G (F.spoke 1) r (F.tip 1) := by
    change IsGraphPathWithEnds S.G (F.spoke 1) (L.right 0) (F.tip 1)
    rw [← F.root_one]
    exact (F.path 1).1
  have hAr : V(A.right) ⊆ V(F.spoke 1) ∪ V(D) := by
    intro x hx
    have hf := A.right_path.le.vertexSet_mono hx
    rw [triangle_vertices_eq_tips hC] at hf
    rcases hf with rfl | rfl | rfl
    · exact (A.first_tip_not_mem_right hx).elim
    · exact Or.inl hY.right_mem
    · exact Or.inr hD.left_mem
  obtain ⟨J, hJ, hJs⟩ := Society.exists_path_subset_union_of_paths hY (A.right_path.mono F.circuit.1)
  obtain ⟨H, hH, hHs⟩ := Society.exists_path_subset_union_of_paths hJ (hD.mono deleteEdges_le)
  have hHsub : V(H) ⊆ V(F.spoke 1) ∪ V(D) := hHs.trans
    (union_subset (hJs.trans (union_subset subset_union_left hAr)) subset_union_right)
  have hzinfo := L.middle_boundary_not_mem_extremes h₁ h₁k hz
  have hH' : IsBump S H r z := by
    refine ⟨⟨hH, fun e => hzinfo.2.1 (e ▸ (L.bump 0).1.1.right_mem), (L.bump 0).1.2.2.2, hzinfo.1⟩, ?_⟩
    intro x hx
    rcases hHsub hx.1 with h | h
    · exact Or.inl (((F.path 1).eq_left_of_mem_X h (Or.inl hx.2)).trans F.root_one)
    · exact Or.inr (hDbar ⟨h, hx.2⟩)
  have hYsub : V(F.spoke 1) ⊆ V(L.path 0) := by
    rw [hL, A.crossingBump_vertices]
    exact subset_union_right
  have hHk : Disjoint V(H) V(L.path (Fin.last k)) :=
    (((L.disjoint h₀k.ne).mono_left hYsub).union_left hDk).mono_left hHsub
  have hHj : Disjoint V(H) V(L.path j) :=
    (((L.disjoint h₀j.ne).mono_left hYsub).union_left hDj).mono_left hHsub
  have hPH := P_Y.union_right P_D |>.mono_right hHsub
  have hQH := Q_Y.union_right Q_D |>.mono_right hHsub
  have hPj : Disjoint (V(L.path j) \ {v',u'}) V(P) :=
    (hPord j h₀j.ne' hj₁.ne').symm.mono_left sdiff_subset
  have hQj : Disjoint (V(L.path j) \ {v',u'}) V(Q) :=
    (hQord j h₀j.ne' hj₁.ne').symm.mono_left sdiff_subset
  have hJH : Disjoint (V(L.path j) \ {v',u'}) V(H) := hHj.symm.mono_left sdiff_subset
  have hJk : Disjoint (V(L.path j) \ {v',u'}) V(L.path (Fin.last k)) :=
    (L.disjoint hjk.ne).mono_left sdiff_subset
  have bare : S.Ω.IsClockwiseSeq [v,u,s,r,t] := base.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have connector {p q x y : V} {Ω : CyclicPerm V}
      (hx : x ∈ Ω.interval p q) (he : x ≠ y) :
      x ∈ closedSocietyInterval Ω p q \ {q, y, p} := by
    refine ⟨Or.inr hx, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact hx.1.2 (Or.inr rfl)
    · exact he rfl
    · exact hx.1.2 (Or.inl rfl)
  apply hno
  refine Or.inr (Or.inr (Or.inr ?_))
  rcases hz with hzu | hzv
  · have hlast : S.Ω.IsClockwiseSeq [a,b,c,d,z,s,r,t] :=
      horder (clockwise_insert_between S.Ω (L := [v]) (M := [r,t]) bare hzu)
    have hvb : v' ∈ S.Ω.interval t b := S.Ω.mem_interval_rotate_left
      (S.Ω.mem_interval_of_lt order (i₁ := 1) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
    have hud : u' ∈ S.Ω.interval d s :=
      S.Ω.mem_interval_of_lt order (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
    have hvc : v' ≠ c := fun e => disjoint_left.mp (hPord j h₀j.ne' hj₁.ne') hP.right_mem
      (e ▸ (L.bump j).1.1.right_mem)
    have hur : u' ≠ r := by
      intro e
      have he : L.left j = L.right 0 := e
      have hm : L.left j ∈ V(L.path 0) := by rw [he]; exact (L.bump 0).1.1.right_mem
      exact disjoint_left.mp (L.disjoint h₀j.ne') (L.bump j).1.1.left_mem hm
    exact separated_doublecross_of_free_connector (Or.inl rfl) hlast hPa hQa (reverse_bump hH')
      (L.bump (Fin.last k)) hPQ hPH (hPord _ h₀k.ne' h₁k.ne') hQH (hQord _ h₀k.ne' h₁k.ne') hHk
      (L.bump j).1.1.symm
      (let h := connector hvb hvc; ⟨Or.inr h.1, h.2⟩)
      (let h := connector hud hur; ⟨Or.inr h.1, fun hz => h.2
        (hz.elim (fun e => Or.inr (Or.inr e)) (fun hz => hz.elim (fun e => Or.inr (Or.inl e)) Or.inl))⟩)
      hPj hQj hJH hJk
  · have rot : S.Ω.IsClockwiseSeq [t,z,v,u,s,r] :=
      clockwise_insert_in_gap S.Ω (bare.append_comm (L₂ := [t])) hzv
    have hlast : S.Ω.IsClockwiseSeq [a,b,c,d,s,r,t,z] := horder
      (rot.append_comm (L₁ := [t,z]))
    have krev := clockwise_reverse _ hlast
    have hrev : S.Ω.reverse.IsClockwiseSeq [d,c,b,a,z,t,r,s] := by
      change S.Ω.reverse.IsClockwiseSeq ([z,t,r,s] ++ [d,c,b,a]) at krev
      exact krev.append_comm
    have hreverse (x y : V) : S.Ω.reverse.interval x y = S.Ω.interval y x :=
      GraphMinor.GM14.interval_reverse S.Ω x y
    have huc : u' ∈ S.Ω.reverse.interval s c := by
      rw [hreverse]
      exact S.Ω.mem_interval_of_lt order (i₁ := 2) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
    have hva : v' ∈ S.Ω.reverse.interval a t := by
      rw [hreverse]
      exact S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt order
        (i₁ := 0) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
    have hub : u' ≠ b := fun e => disjoint_left.mp (hQord j h₀j.ne' hj₁.ne') hQ.left_mem
      (e ▸ (L.bump j).1.1.left_mem)
    have hvr : v' ≠ r := by
      intro e
      have he : L.right j = L.right 0 := e
      have hm : L.right j ∈ V(L.path 0) := by rw [he]; exact (L.bump 0).1.1.right_mem
      exact disjoint_left.mp (L.disjoint h₀j.ne') (L.bump j).1.1.right_mem hm
    have sw {T : Graph V E} (h : Disjoint (V(L.path j) \ {v',u'}) V(T)) :
        Disjoint (V(L.path j) \ {u',v'}) V(T) := by
      rw [pair_comm u' v']
      exact h
    exact separated_doublecross_of_free_connector (Or.inr rfl) hrev (reverse_bump hQa)
      (reverse_bump hPa) (reverse_bump hH') (reverse_bump (L.bump (Fin.last k)))
      hPQ.symm hQH (hQord _ h₀k.ne' h₁k.ne') hPH (hPord _ h₀k.ne' h₁k.ne') hHk
      (L.bump j).1.1
      (let h := connector huc hub; ⟨Or.inr h.1, h.2⟩)
      (let h := connector hva hvr; ⟨Or.inr h.1, fun hz => h.2
        (hz.elim (fun e => Or.inr (Or.inr e)) (fun hz => hz.elim (fun e => Or.inr (Or.inl e)) Or.inl))⟩)
      (sw hQj) (sw hPj) (sw hJH) (sw hJk)

/-- An exterior cross with a terminal stub on the bordering bump is
still excluded after triangle deletion. The two middle feet in the
closed exterior boundary arc give access to the cross off that bump. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_outer_coterminal_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P a c)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q b d)
    (hPc : V(P) ∩ S.Ω.bar ⊆ {a, c}) (hQc : V(Q) ∩ S.Ω.bar ⊆ {b, d})
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(L.path i))
    (hPco : IsCoterminalOn (L.path 1) P (L.left 1) (L.right 1) a c)
    (hQco : IsCoterminalOn (L.path 1) Q (L.left 1) (L.right 1) b d)
    (hPQ : Disjoint V(P) V(Q))
    (horder : [a,b,c,d] <+ [L.right 1] ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1 ++ [L.left 1]) : False := by
  have hv := (L.bump 1).1.2.2.2
  have hu := (L.bump 1).1.2.2.1
  obtain ⟨hb, hc⟩ := middle_feet_of_closed_interval_sublist S.Ω hv hu (L.bump 1).1.2.1.symm horder
  refine no_triangle_deleted_outer_cross_of_side_access A hk hC hs hL hno hnd hP hQ hPc hQc
    hPord hQord hPco hQco hb hc hPQ (fun {W} hw => ?_)
  have ho := clockwise_refine_interval S.Ω hv hu hw
  exact ho.sublist (List.Sublist.append horder (List.Sublist.refl W))

/-- An exterior cross avoiding all ordinary bumps cannot survive
deletion of the exposure triangle. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_outer_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P a c)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q b d)
    (hPc : V(P) ∩ S.Ω.bar ⊆ {a, c}) (hQc : V(Q) ∩ S.Ω.bar ⊆ {b, d})
    (hPord : ∀ i, i ≠ 0 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → Disjoint V(Q) V(L.path i))
    (hPQ : Disjoint V(P) V(Q))
    (horder : S.Ω.IsClockwiseSeq [L.right 1,a,b,c,d,L.left 1]) : False := by
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro he
    have e := congrArg Fin.val he
    change 1 % (k + 1) = 0 at e
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  have hb := S.Ω.mem_interval_of_lt horder
    (i₁ := 0) (i₂ := 2) (i₃ := 5) (by decide) (by decide) (by simp)
  have hc := S.Ω.mem_interval_of_lt horder
    (i₁ := 0) (i₂ := 3) (i₃ := 5) (by decide) (by decide) (by simp)
  refine no_triangle_deleted_outer_cross_of_side_access A hk hC hs hL hno hnd hP hQ hPc hQc
    (fun i hi _ => hPord i hi) (fun i hi _ => hQord i hi) (Or.inl (hPord _ h₁))
    (Or.inl (hQord _ h₁)) hb hc hPQ (fun {W} hw => ?_)
  have hd := S.Ω.mem_interval_of_lt horder
    (i₁ := 0) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
  have hc' := S.Ω.mem_interval_of_lt horder
    (i₁ := 0) (i₂ := 3) (i₃ := 4) (by decide) (by decide) (by simp)
  have hb' := S.Ω.mem_interval_of_lt horder
    (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have ha := S.Ω.mem_interval_of_lt horder
    (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
  have order := clockwise_insert_in_gap S.Ω (clockwise_insert_in_gap S.Ω
    (clockwise_insert_in_gap S.Ω (clockwise_insert_in_gap S.Ω hw hd) hc') hb') ha
  exact order.sublist
    (List.Sublist.cons _ ((List.Sublist.refl [a,b,c,d]).append ((List.Sublist.refl W).cons (L.left 1))))

/-- The innermost strict regional cross is excluded by reversing the ordinary
bump numbering and exchanging the two feet of each bump. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_inner_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) (hno : ¬ HasSocietyObstruction S)
    (hnd : ∀ M : Leap S k, ¬ M.IsDiverse) {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P a c)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q b d)
    (hPc : V(P) ∩ S.Ω.bar ⊆ {a,c}) (hQc : V(Q) ∩ S.Ω.bar ⊆ {b,d})
    (hPord : ∀ i, i ≠ 0 → Disjoint V(P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → Disjoint V(Q) V(L.path i))
    (hPQ : Disjoint V(P) V(Q))
    (horder : S.Ω.IsClockwiseSeq [L.left (Fin.last k),a,b,c,d,L.right (Fin.last k)]) : False := by
  have hk₃ : 3 ≤ k := by omega
  have hA : L.flip.path 0 = (A.flipArcs hk₃).crossingBump :=
    L.flip_crossing.1.trans (hL.trans (flip_crossingBump A hk₃).symm)
  have hmirror (i : Fin (k + 1)) (hi : i ≠ 0) : Leap.mirror i ≠ 0 :=
    Leap.mirror_injective.ne hi |>.trans_eq (by simp [Leap.mirror])
  have order : S.Ω.IsClockwiseSeq [L.flip.right 1,a,b,c,d,L.flip.left 1] := by
    rw [(L.flip_outside hk₃).2.1, (L.flip_outside hk₃).2.2]
    exact horder
  exact (A.flipArcs hk₃).no_triangle_deleted_outer_cross hk hC hs hA hno hnd hP hQ hPc hQc
    (fun i hi => hPord (Leap.mirror i) (hmirror i hi))
    (fun i hi => hQord (Leap.mirror i) (hmirror i hi)) hPQ order

/-- An ordinary bump survives deletion of the triangle in the normalised
frame, since it can meet only the third tip of that triangle. -/
theorem Leap.CircuitFrame.Arcs.ordinary_bump_le_triangle_deleted
    (A : F.Arcs) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump) {i : Fin (k + 1)} (hi : i ≠ 0) :
    L.path i ≤ S.G.deleteEdges E(F.cycle) := by
  have tip₀ : F.tip 0 ∈ V(L.path 0) := by
    rw [hL, A.crossingBump_vertices]
    exact Or.inl (Or.inl (F.path 0).1.right_mem)
  have tip₁ : F.tip 1 ∈ V(L.path 0) := by
    rw [hL, A.crossingBump_vertices]
    exact Or.inr (F.path 1).1.right_mem
  refine le_deleteEdges_of_vertex_inter_singleton hs (L.bump i).1.1.le F.circuit.1
    (w := F.tip 2) ?_
  rintro x ⟨hx, ht⟩
  rw [triangle_vertices_eq_tips hC] at ht
  rcases ht with rfl | rfl | rfl
  · exact (disjoint_left.mp (L.disjoint hi) hx tip₀).elim
  · exact (disjoint_left.mp (L.disjoint hi) hx tip₁).elim
  · exact mem_singleton _

/-- A cross on the outer strip rim of the triangle-deleted society must
have at least three contacts with the bordering bump. Compressing at most
two contacts yields an exterior coterminal cross in the original society. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_outer_rim_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {U : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (W : GraphWalk (L.path 1) (L.left 1) (L.right 1)) (hW : W.IsSimple)
    (hWV : V(L.path 1) = {x | x ∈ W.support})
    (C : RimCross U.G (W.support ++ S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1))
    (hRim : (W.support ++ S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1).Nodup)
    (hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆
      {x | x ∈ W.support ++ S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1})
    (hPord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C.P) V(L.path i))
    (hQord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(C.Q) V(L.path i))
    (hcount : ((V(C.P) ∪ V(C.Q)) ∩ V(L.path 1)).ncard ≤ 2) : False := by
  let u := L.left 1
  let v := L.right 1
  let I := S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1
  have h₁ : (1 : Fin (k + 1)) ≠ 0 := by
    intro he
    have e := congrArg Fin.val he
    change 1 % (k + 1) = 0 at e
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  have hP := L.bump 1
  have hb : IsBump U (L.path 1) u v :=
    ⟨⟨⟨hG.symm ▸ A.ordinary_bump_le_triangle_deleted hC hs hL h₁, hP.1.1.2⟩,
      hP.1.2.1, hΩ.symm ▸ hP.1.2.2.1, hΩ.symm ▸ hP.1.2.2.2⟩, hΩ.symm ▸ hP.2⟩
  let C' : RimCross U.G ([] ++ W.support ++ I) :=
    ⟨C.P, C.Q, C.a, C.b, C.c, C.d, C.pathP, C.pathQ, C.disjoint,
      by simpa only [List.nil_append] using C.ordered,
      by simpa only [List.nil_append] using C.cleanP,
      by simpa only [List.nil_append] using C.cleanQ⟩
  obtain ⟨D, _, hDP, _, hDQ, hDPco, hDQco⟩ := C'.compress_bump hb W hW hWV
    (by simpa only [List.nil_append] using hRim) hcount
  have in_rim {x : V} (hx : x ∈ V(C.P) ∪ V(C.Q) ∪ V(L.path 1)) (hxB : x ∈ S.Ω.bar) :
      x ∈ [u,v] ++ I := by
    by_cases hxP : x ∈ V(L.path 1)
    · rcases hP.2 ⟨hxP, hxB⟩ with rfl | rfl <;> simp [u, v]
    · have hm := List.mem_append.mp (hbar ⟨hx.resolve_right hxP, hxB⟩)
      exact List.mem_append_right _ (hm.resolve_left (fun h => hxP (hWV.symm ▸ h)))
  have hDPclean : V(D.P) ∩ S.Ω.bar ⊆ {D.a,D.c} := by
    intro x hx
    exact D.cleanP ⟨hx.1, in_rim ((hDP hx.1).elim (fun h => Or.inl (Or.inl h)) Or.inr) hx.2⟩
  have hDQclean : V(D.Q) ∩ S.Ω.bar ⊆ {D.b,D.d} := by
    intro x hx
    exact D.cleanQ ⟨hx.1, in_rim ((hDQ hx.1).elim (fun h => Or.inl (Or.inr h)) Or.inr) hx.2⟩
  have hDPord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(D.P) V(L.path i) := ((hPord i hi hi₁).union_left (L.disjoint hi₁.symm)).mono_left hDP
  have hDQord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(D.Q) V(L.path i) := ((hQord i hi hi₁).union_left (L.disjoint hi₁.symm)).mono_left hDQ
  have hDord : [D.a,D.b,D.c,D.d] <+ u :: v :: I := D.ordered
  rcases List.sublist_cons_iff.mp hDord with hD | ⟨N, he, hN⟩
  · exact A.no_triangle_deleted_outer_coterminal_cross hk hC hs hL hno hnd
      (hG ▸ D.pathP) (hG ▸ D.pathQ) hDPclean hDQclean hDPord hDQord hDPco hDQco D.disjoint
      (hD.trans (List.prefix_append _ _).sublist)
  · obtain ⟨ha, rfl⟩ := List.cons.inj he
    have hOrder : [D.b,D.c,D.d,D.a] <+ [v] ++ I ++ [u] := ha.symm ▸
      List.Sublist.append hN (List.Sublist.refl [u])
    exact A.no_triangle_deleted_outer_coterminal_cross hk hC hs hL hno hnd
      (hG ▸ D.pathQ) (hG ▸ D.pathP.symm) hDQclean (by simpa only [pair_comm] using hDPclean)
      hDQord hDPord hDQco (coterminal_swap hDPco) D.disjoint.symm hOrder

/-- In an outer strip with the induced boundary order, every cross in the
triangle-deleted society has at least three vertices on its bordering bump. -/
theorem Leap.CircuitFrame.Arcs.three_outer_bump_contacts_of_triangle_deleted_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {U T : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (hT : T.G ≤ U.G) (hTbar : S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar)
    (hTo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(T.G) V(L.path i))
    (hRim : T.Ω.IsOrbitList ((pathWalkTS (L.bump 1).1.1.symm).support ++
      S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1))
    {P Q : Graph V E} (hcross : T.IsCross P Q) :
    3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path 1)).ncard := by
  let W := pathWalkTS (L.bump 1).1.1.symm
  let I := S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1
  obtain ⟨C, hC'⟩ := RimCross.of_cross_in_orbit hT hRim hcross
  have hsub : V(C.P) ∪ V(C.Q) ⊆ V(P) ∪ V(Q) := by
    rcases hC' with h | h
    · exact union_subset_union h.1.vertexSet_mono h.2.vertexSet_mono
    · exact (union_subset_union h.1.vertexSet_mono h.2.vertexSet_mono).trans (union_comm _ _).subset
  obtain ⟨_, _, _, _, _, hp, hq, _⟩ := hcross
  have hPU := hp.1.le.vertexSet_mono
  have hQU := hq.1.le.vertexSet_mono
  have hCsub := hsub.trans (union_subset hPU hQU)
  have hbar : (V(C.P) ∪ V(C.Q)) ∩ S.Ω.bar ⊆ {x | x ∈ W.support ++ I} :=
    fun _ hx => hRim.2.2.1.symm ▸ hTbar ⟨hx.2, hCsub hx.1⟩
  have hPord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(C.P) V(L.path i) := (hTo i hi hi₁).mono_left (subset_union_left.trans hCsub)
  have hQord (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(C.Q) V(L.path i) := (hTo i hi hi₁).mono_left (subset_union_right.trans hCsub)
  by_contra! hcount
  have hfin : ((V(P) ∪ V(Q)) ∩ V(L.path 1)).Finite :=
    T.finite_V.subset (inter_subset_left.trans (union_subset hPU hQU))
  have hsmall := ncard_le_ncard (inter_subset_inter_left _ hsub) hfin
  exact A.no_triangle_deleted_outer_rim_cross hk hC hs hL hno hnd hG hΩ W
    (isSimple_pathWalkTS _) (vertexSet_eq_support_pathWalkTS _) C hRim.1 hbar hPord hQord (by omega)

/-- In an inner strip with the induced boundary order, every cross in the
triangle-deleted society has at least three vertices on its bordering bump. -/
theorem Leap.CircuitFrame.Arcs.three_inner_bump_contacts_of_triangle_deleted_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {U T : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (hT : T.G ≤ U.G) (hTbar : S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar)
    (hTo : ∀ i, i ≠ 0 → i ≠ Fin.last k → Disjoint V(T.G) V(L.path i))
    (hRim : T.Ω.IsOrbitList ((pathWalkTS (L.bump (Fin.last k)).1.1).support ++
      S.Ω.intervalList (L.bump (Fin.last k)).1.2.2.1 (L.bump (Fin.last k)).1.2.2.2))
    {P Q : Graph V E} (hcross : T.IsCross P Q) :
    3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path (Fin.last k))).ncard := by
  have hk₃ : 3 ≤ k := by omega
  obtain ⟨hpath, hright, hleft⟩ := L.flip_outside hk₃
  have hA : L.flip.path 0 = (A.flipArcs hk₃).crossingBump :=
    L.flip_crossing.1.trans (hL.trans (flip_crossingBump A hk₃).symm)
  have hflipOrd (i : Fin (k + 1)) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
      Disjoint V(T.G) V(L.flip.path i) := by
    have hm₀ : Leap.mirror (0 : Fin (k + 1)) = 0 := by simp [Leap.mirror]
    have hm₁ : Leap.mirror (1 : Fin (k + 1)) = Fin.last k := by
      apply Fin.ext
      change (-(1 : Fin (k + 1))).val = k
      have hne : (1 : Fin (k + 1)) ≠ 0 := by
        intro h
        have he := congrArg Fin.val h
        change 1 % (k + 1) = 0 at he
        rw [Nat.mod_eq_of_lt (by omega)] at he
        omega
      rw [Fin.val_neg, ite_eq_right hne, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      omega
    exact hTo _ (hm₀ ▸ Leap.mirror_injective.ne hi) (hm₁ ▸ Leap.mirror_injective.ne hi₁)
  have hRim' : T.Ω.IsOrbitList ((pathWalkTS (L.flip.bump 1).1.1.symm).support ++
      S.Ω.intervalList (L.flip.bump 1).1.2.2.2 (L.flip.bump 1).1.2.2.1) := by
    convert hRim using 2
    · congr 2
      apply proof_irrel_heq
    · congr 1
  rw [← hpath]
  exact (A.flipArcs hk₃).three_outer_bump_contacts_of_triangle_deleted_cross hk hC hs hA hno hnd
    hG hΩ hT hTbar hflipOrd hRim' hcross

private theorem no_triangle_deleted_jump_with_fixed_extremes
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {M : Leap S k} (hfeet : M.feet = L.feet) (hcross : M.path 0 = L.path 0)
    (hout : M.path 1 = L.path 1) (hin : M.path (Fin.last k) = L.path (Fin.last k))
    {i : Fin (k + 1)} (hi : i ≠ 0) {R : Graph V E} {u v : V}
    (hR : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) R u v)
    (hRi : Disjoint V(R) V(M.path i))
    (hu : u ∈ S.Ω.interval (L.right i) (L.left i))
    (hv : v ∈ S.Ω.interval (L.left i) (L.right i)) : False := by
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < 1 % (k + 1)
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  have h₁k : (1 : Fin (k + 1)) < Fin.last k := by
    change 1 % (k + 1) < k
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h₀k := h₁.trans h₁k
  obtain ⟨D, z, j, hj₁, hjk, hD, hz, _, hD₀, hD₁, hDk, _, _⟩ :=
    exists_third_tip_to_middle_foot A hk hC hs hL
  have hNo : ∀ P a b, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a b :=
    fun _ _ _ hP => A.no_exposure_after_triangle_deletion hk hC hs hL hno (hnd L) hP
  have hz₁ : z ∈ S.Ω.interval (L.left 1) (L.right 1) := by
    have hclk := nested_feet_order L h₁.ne' h₁k
    rcases hz with h | h
    · exact S.Ω.interval_subset_interval_left (S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)) h
    · exact S.Ω.interval_subset_interval_right (S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)) h
  have hzk : z ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) := by
    have hclk := (nested_feet_order L h₁.ne' h₁k).append_comm
      (L₁ := [L.left 1, L.left (Fin.last k)]) (L₂ := [L.right (Fin.last k), L.right 1])
    rcases hz with h | h
    · exact S.Ω.interval_subset_interval_right (S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)) h
    · exact S.Ω.interval_subset_interval_left (S.Ω.mem_interval_of_lt hclk
        (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)) h
  refine A.no_triangle_deleted_jump_after_middle_rerouting hk hC hs hno hnd
    (by simp only [Leap.left, hfeet]) (by simp only [Leap.right, hfeet]) (hcross.trans hL)
    (hD.mono deleteEdges_le) (Or.inl hz₁.1.1) (hcross.symm ▸ hD₀) ?_ hi hR hRi
    (by simpa only [Leap.left, Leap.right, hfeet] using hu)
    (by simpa only [Leap.left, Leap.right, hfeet] using hv)
  rintro w ⟨hw, hwF⟩
  rcases ordinary_contact_cases M h₁ h₁k hwF
      (fun h => disjoint_left.mp hDk hw (hin ▸ h)) with h | h | h | h
  · exact (disjoint_left.mp hD₁ hw (hout ▸ h)).elim
  · exact h
  · obtain ⟨P, hP, _, hPath⟩ := hD.exists_subpath hw hD.right_mem
    exact (A.no_triangle_deleted_path_across_ordinary_bump hk hC hs hL hnd hno hNo h₁.ne'
      hPath (hD₁.mono_left hP.vertexSet_mono)
      (Or.inr (by simpa only [Leap.left, Leap.right, hfeet] using h)) (Or.inr hz₁)).elim
  · obtain ⟨P, hP, _, hPath⟩ := hD.exists_subpath hD.right_mem hw
    exact (A.no_triangle_deleted_path_across_ordinary_bump hk hC hs hL hnd hno hNo h₀k.ne'
      hPath (hDk.mono_left hP.vertexSet_mono)
      (Or.inr hzk) (Or.inr (by simpa only [Leap.left, Leap.right, hfeet] using h))).elim

/-- A replacement beneath a middle bump cannot release a path between
its two boundary sides. The other two extreme bumps retain the route
from the third triangle tip to the middle, so the new leap also has
the triangle-deleted jump exclusion. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_tunnel_under_middle_bump
    (A : F.Arcs) (hk : 4 ≤ k) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {i : Fin (k + 1)} (hi : 1 < i) (hik : i < Fin.last k)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path i) X (L.left i) p)
    (hm : IsGraphPathWithEnds (L.path i) Y p q)
    (hq : IsGraphPathWithEnds (L.path i) Z q (L.right i))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q})
    (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path i) ⊆ {x}) (hQ₂f : V(Q₂) ∩ V(L.path i) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (ha : a ∈ S.Ω.interval (L.right i) (L.left i))
    (hb : b ∈ S.Ω.interval (L.left i) (L.right i)) : False := by
  classical
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < 1 % (k + 1)
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  have hi₀ := (h₁.trans hi).ne'
  have h₀k := (h₁.trans (hi.trans hik)).ne'
  let U := S.G.deleteEdges E(F.cycle)
  have hI := A.ordinary_bump_le_triangle_deleted hC hs hL hi₀
  have hOrd {j : Fin (k + 1)} (hj : j ≠ 0) : V(L.path j) ⊆ L.ordinaryFrame :=
    fun _ hw => Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,hw⟩)
  have hQd {j : Fin (k + 1)} (hj : j ≠ 0) (hji : j ≠ i) :
      Disjoint V(Q₀) V(L.path j) := by
    refine disjoint_left.mpr fun w hw hwP => ?_
    by_cases he : w ∈ ({p,q} : Set V)
    · rcases he with rfl | rfl
      · exact disjoint_left.mp (L.disjoint hji) hwP (hp.le.vertexSet_mono hp.right_mem)
      · exact disjoint_left.mp (L.disjoint hji) hwP (hq.le.vertexSet_mono hq.left_mem)
    · exact disjoint_left.mp hQ₀f ⟨hw, he⟩ (hOrd hj hwP)
  have hQ₀x : Disjoint V(Q₀) V(L.path 0) := by
    refine disjoint_left.mpr fun w hw hw₀ => ?_
    obtain ⟨T, hT, _, hTp⟩ := hQ₀.exists_subpath hw hQ₀.left_mem
    obtain ⟨J, z, hJ, hJle, hz⟩ := L.exists_jump_stub (i := i) (hp.le.vertexSet_mono hp.right_mem)
    obtain ⟨D, hD, hDV⟩ := Society.exists_path_subset_union_of_paths hTp (hJ.path.of_le (hJle.trans hI))
    have hDord {j : Fin (k + 1)} (hj : j ≠ 0) (hji : j ≠ i) : Disjoint V(D) V(L.path j) :=
      (((hQd hj hji).mono_left hT.vertexSet_mono).union_left
        ((L.disjoint hji.symm).mono_left hJle.vertexSet_mono)).mono_left hDV
    have hz₁ : z ∈ S.Ω.interval (L.left 1) (L.right 1) := by
      have hc := nested_feet_order L h₁.ne' hi
      rcases hz with rfl | rfl
      · exact S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
      · exact S.Ω.mem_interval_of_lt hc (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    have hzk : z ∈ S.Ω.interval (L.right (Fin.last k)) (L.left (Fin.last k)) := by
      have hc := nested_feet_order L hi₀ hik
      rcases hz with rfl | rfl
      · exact S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hc
          (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
      · exact S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt hc
          (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    have hNo : ∀ P a b, P ≤ U → ¬ L.IsExposurePath P a b :=
      fun _ _ _ hP => A.no_exposure_after_triangle_deletion hk hC hs hL hno (hnd L) hP
    rw [triangle_crossing_cover A hC hL] at hw₀
    rcases hw₀ with hw₀ | hw₀
    · exact A.no_triangle_deleted_path_across_ordinary_bump hk hC hs hL hnd hno hNo h₁.ne'
        hD (hDord h₁.ne' hi.ne) (Or.inl hw₀) (Or.inr hz₁)
    · exact A.no_triangle_deleted_path_across_ordinary_bump hk hC hs hL hnd hno hNo h₀k
        hD.symm (hDord h₀k hik.ne') (Or.inr hzk) (Or.inl hw₀)
  have hMeetX : V(X) ∩ V(Q₀) = {p} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hp.right_mem,hQ₀.left_mem⟩)
    rintro w ⟨hwX,hwQ⟩
    by_cases he : w ∈ ({p,q} : Set V)
    · exact he.resolve_right (fun e => disjoint_left.mp hXZ (e ▸ hwX) hq.left_mem)
    · exact (disjoint_left.mp hQ₀f ⟨hwQ,he⟩ (hOrd hi₀ (hp.le.vertexSet_mono hwX))).elim
  have hMeetZ : V(Q₀) ∩ V(Z) = {q} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hQ₀.right_mem,hq.left_mem⟩)
    rintro w ⟨hwQ,hwZ⟩
    by_cases he : w ∈ ({p,q} : Set V)
    · exact he.resolve_left (fun e => disjoint_left.mp hXZ hp.right_mem (e ▸ hwZ))
    · exact (disjoint_left.mp hQ₀f ⟨hwQ,he⟩ (hOrd hi₀ (hq.le.vertexSet_mono hwZ))).elim
  let J := subgraphUnion U X Q₀
  let N := subgraphUnion U J Z
  have hJ : IsGraphPathWithEnds U J (L.left i) q := (hp.mono hI).subgraphUnion hQ₀ hMeetX
  have hN : IsGraphPathWithEnds U N (L.left i) (L.right i) := hJ.subgraphUnion (hq.mono hI)
    (subset_antisymm (fun _ hw => (show _ ∈ V(X) ∨ _ ∈ V(Q₀) from hw.1).elim
      (fun h => (disjoint_left.mp hXZ h hw.2).elim) (fun h => hMeetZ ▸ ⟨h,hw.2⟩))
      (singleton_subset_iff.mpr ⟨hJ.right_mem,hq.left_mem⟩))
  have hNb : IsBump S N (L.left i) (L.right i) := by
    refine ⟨⟨hN.mono deleteEdges_le, (L.bump i).1.2⟩, ?_⟩
    rintro w ⟨((h | h) | h), hw⟩
    · exact (L.bump i).2 ⟨hp.le.vertexSet_mono h, hw⟩
    · by_cases he : w ∈ ({p,q} : Set V)
      · exact (L.bump i).2 ⟨he.elim (fun e => e.symm ▸ hp.le.vertexSet_mono hp.right_mem)
          (fun e => e.symm ▸ hq.le.vertexSet_mono hq.left_mem), hw⟩
      · exact (disjoint_left.mp hQ₀f ⟨h,he⟩ (Or.inl hw)).elim
    · exact (L.bump i).2 ⟨hq.le.vertexSet_mono h, hw⟩
  have hNd (j : Fin (k + 1)) (hji : j ≠ i) : Disjoint V(N) V(L.path j) := by
    have hQ : Disjoint V(Q₀) V(L.path j) := if h : j = 0 then h.symm ▸ hQ₀x else hQd h hji
    exact (((L.disjoint hji.symm).mono_left hp.le.vertexSet_mono).union_left hQ).union_left
      ((L.disjoint hji.symm).mono_left hq.le.vertexSet_mono)
  let M : Leap S k :=
    { feet := L.feet
      path := Function.update L.path i N
      clockwise := L.clockwise
      bump := fun j => by
        by_cases hj : j = i
        · subst j
          simpa using hNb
        · simpa [Function.update_of_ne hj] using L.bump j
      disjoint := fun j l hjl => by
        by_cases hj : j = i
        · subst j
          simpa [Function.update_of_ne hjl.symm] using hNd l hjl.symm
        · by_cases hl : l = i
          · subst l
            simpa [Function.update_of_ne hj] using (hNd j hj).symm
          · simpa [Function.update_of_ne hj, Function.update_of_ne hl] using L.disjoint hjl }
  have hYd : Disjoint (V(Y) \ {p,q}) V(N) := by
    refine disjoint_left.mpr fun w hw hwN => ?_
    rcases hwN with (h | h) | h
    · exact hw.2 (Or.inl (show w ∈ ({p} : Set V) from hXY ▸ ⟨h,hw.1⟩))
    · exact disjoint_left.mp hQ₀f ⟨h, hw.2⟩ (hOrd hi₀ (hm.le.vertexSet_mono hw.1))
    · exact hw.2 (Or.inr (show w ∈ ({q} : Set V) from hYZ ▸ ⟨hw.1,h⟩))
  obtain ⟨B, hB, _, hBp⟩ := hm.exists_subpath hx.1 hy.1
  have hBavoid : V(B) ⊆ V(Y) \ {p,q} := by
    by_cases e : x = y
    · subst y
      let W : GraphWalk Y x x := .nil hx.1
      have hW : W.IsSimple := List.nodup_singleton _
      have hEq := eq_of_isGraphPathWithEnds_le hm hBp hB
        ((isGraphPathWithEnds_walkSubgraph hW).mono hm.le) (walkSubgraph_le W)
      rw [hEq, vertexSet_walkSubgraph]
      simpa [W] using hx
    · obtain ⟨A', B', K, u, v, he, hA', hB', hK, _, hKA, hKB⟩ :=
        path_sections_at_distinct_vertices hm hx.1 hy.1 e
      have hEq := eq_of_isGraphPathWithEnds_le hm hBp hB (hK.mono hm.le) hK.le
      rw [hEq]
      refine fun w hw => ⟨hK.le.vertexSet_mono hw, ?_⟩
      have hu : u ∉ V(K) := fun h => hx.2
        ((show u = x from hKA ⟨h,hA'.right_mem⟩).symm ▸
          (he.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1) : u ∈ ({p,q} : Set V)))
      have hv : v ∉ V(K) := fun h => hy.2
        ((show v = y from hKB ⟨h,hB'.right_mem⟩).symm ▸
          (he.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2) : v ∈ ({p,q} : Set V)))
      rintro (rfl | rfl) <;> rcases he with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
      · exact hu (he₁.symm ▸ hw)
      · exact hv (he₂.symm ▸ hw)
      · exact hv (he₂.symm ▸ hw)
      · exact hu (he₁.symm ▸ hw)
  have hQdN {R : Graph V E} {w : V} (hw : w ∈ V(Y) \ {p,q})
      (hR : V(R) ∩ V(L.path i) ⊆ {w}) (hRQ : Disjoint V(R) V(Q₀)) : Disjoint V(R) V(N) := by
    refine disjoint_left.mpr fun v hv hvN => ?_
    rcases hvN with (h | h) | h
    · have he := hR ⟨hv,hp.le.vertexSet_mono h⟩
      exact disjoint_left.mp hYd hw (Or.inl (Or.inl (he ▸ h)))
    · exact disjoint_left.mp hRQ hv h
    · have he := hR ⟨hv,hq.le.vertexSet_mono h⟩
      exact disjoint_left.mp hYd hw (Or.inr (he ▸ h))
  obtain ⟨K, hK, hKs⟩ := Society.exists_path_subset_union_of_paths hQ₁ (hBp.mono hI)
  obtain ⟨R, hR, hRs⟩ := Society.exists_path_subset_union_of_paths hK hQ₂
  have hRD : Disjoint V(R) V(N) :=
    (((hQdN hx hQ₁f hQ₁d).union_left (hYd.mono_left hBavoid)).mono_left hKs |>.union_left
      (hQdN hy hQ₂f hQ₂d)).mono_left hRs
  exact no_triangle_deleted_jump_with_fixed_extremes A hk hC hs hL hno hnd
    (M := M) rfl (Function.update_of_ne hi₀.symm _ _) (Function.update_of_ne hi.ne _ _)
    (Function.update_of_ne hik.ne' _ _) hi₀ hR (by simpa [M] using hRD) ha hb

/-- A nonrural society after deletion of the exposure triangle has a cross
in one strip of the original ordinary transaction. Each ordinary bump is
retained, and the triangle deletion separates its two sides. -/
theorem Leap.CircuitFrame.Arcs.localize_triangle_deleted_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hc : S.IsKConnected 6) (hC : IsTriangle S.G F.cycle)
    (hs : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {U : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (hnr : ¬ U.IsRuralSociety) :
    ∃ (i : Fin (k + 1)) (T : Society V E), T.G ≤ U.G ∧ T.IsKConnected 4 ∧
      S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧
      T.Ω.bar = stripBoundary (S := S) (fun j : Fin k => L.path j.succ)
        (fun j => L.left j.succ) (fun j => L.right j.succ) i ∧
      (∀ j : Fin k, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(L.path j.succ)) ∧
      ∃ P Q, T.IsCross P Q := by
  have hd := connected_after_deleting_triangle hc hC hG hΩ
  have hne (j : Fin k) : j.succ ≠ 0 := by simp
  have hb (j : Fin k) : IsBump U (L.path j.succ) (L.left j.succ) (L.right j.succ) := by
    have h := L.bump j.succ
    exact ⟨⟨⟨hG.symm ▸ A.ordinary_bump_le_triangle_deleted hC hs hL (hne j), h.1.1.2⟩,
      h.1.2.1, hΩ.symm ▸ h.1.2.2.1, hΩ.symm ▸ h.1.2.2.2⟩, hΩ.symm ▸ h.2⟩
  have jump (j : Fin k) (Q : Graph V E) (a b : V) (hQ : IsGraphPathWithEnds U.G Q a b)
      (hQd : Disjoint V(Q) V(L.path j.succ))
      (ha : a ∈ U.Ω.interval (L.right j.succ) (L.left j.succ))
      (hb : b ∈ U.Ω.interval (L.left j.succ) (L.right j.succ)) : False :=
    A.no_triangle_deleted_path_across_ordinary_bump hk hC hs hL hnd hno
      (fun P _ _ hP => A.no_exposure_after_triangle_deletion hk hC hs hL hno (hnd L) hP)
      (hne j) (hG ▸ hQ) hQd (Or.inr (hΩ ▸ ha)) (Or.inr (hΩ ▸ hb))
  obtain ⟨i, T, hT, hTc, hTb, hTs, hTo, hcross⟩ :=
    exists_cross_in_strip_of_not_rural U (fun j : Fin k => L.path j.succ)
      (fun j => L.left j.succ) (fun j => L.right j.succ) hd hb
      (fun _ _ h => L.disjoint (Fin.succ_injective _ |>.ne h))
      (fun i j hij => hΩ.symm ▸ nested_feet_order L (hne i) (Fin.succ_lt_succ_iff.mpr hij))
      jump hnr
  refine ⟨i, T, hT, hTc, hΩ ▸ hTb, ?_, hTo, hcross⟩
  rw [hTs]
  unfold stripBoundary
  rw [hΩ]


/-- Triangle-deleted nonrurality yields a cross with the precise strip
boundary order and avoids every ordinary bump other than its borders. -/
theorem Leap.CircuitFrame.Arcs.localize_ordered_triangle_deleted_cross
    (A : F.Arcs) (hk : 4 ≤ k) (hc : S.IsKConnected 6) (hC : IsTriangle S.G F.cycle)
    (hs : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {U : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (hnr : ¬ U.IsRuralSociety) :
    ∃ (i : Fin (k + 1)) (T : Society V E), T.G ≤ U.G ∧ T.IsKConnected 4 ∧
      S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧
      T.Ω.IsOrbitList (stripOrbit (fun j : Fin k => L.bump j.succ) i) ∧
      (∀ j : Fin k, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(L.path j.succ)) ∧
      ∃ P Q, T.IsCross P Q := by
  have hd := connected_after_deleting_triangle hc hC hG hΩ
  have hne (j : Fin k) : j.succ ≠ 0 := by simp
  have hb (j : Fin k) : IsBump U (L.path j.succ) (L.left j.succ) (L.right j.succ) := by
    have h := L.bump j.succ
    exact ⟨⟨⟨hG.symm ▸ A.ordinary_bump_le_triangle_deleted hC hs hL (hne j), h.1.1.2⟩,
      h.1.2.1, hΩ.symm ▸ h.1.2.2.1, hΩ.symm ▸ h.1.2.2.2⟩, hΩ.symm ▸ h.2⟩
  have jump (j : Fin k) (Q : Graph V E) (a b : V) (hQ : IsGraphPathWithEnds U.G Q a b)
      (hQd : Disjoint V(Q) V(L.path j.succ))
      (ha : a ∈ U.Ω.interval (L.right j.succ) (L.left j.succ))
      (hb : b ∈ U.Ω.interval (L.left j.succ) (L.right j.succ)) : False :=
    A.no_triangle_deleted_path_across_ordinary_bump hk hC hs hL hnd hno
      (fun P _ _ hP => A.no_exposure_after_triangle_deletion hk hC hs hL hno (hnd L) hP)
      (hne j) (hG ▸ hQ) hQd (Or.inr (hΩ ▸ ha)) (Or.inr (hΩ ▸ hb))
  obtain ⟨i, T, hT, hTc, hTb, _, hRim, hTo, hcross⟩ :=
    exists_ordered_cross_in_strip_of_not_rural U (fun j : Fin k => L.path j.succ)
      (fun j => L.left j.succ) (fun j => L.right j.succ) hd hb
      (fun _ _ h => L.disjoint (Fin.succ_injective _ |>.ne h))
      (fun i j hij => hΩ.symm ▸ nested_feet_order L (hne i) (Fin.succ_lt_succ_iff.mpr hij))
      jump hnr
  have hn : k ≠ 0 := by omega
  refine ⟨i, T, hT, hTc, hΩ ▸ hTb, ?_, hTo, hcross⟩
  have eqRim : stripOrbit hb i = stripOrbit (fun j : Fin k => L.bump j.succ) i := by
    unfold stripOrbit
    simp only [dite_eq_right hn]
    split
    · unfold stripOrbitOuter
      exact congrArg₂ List.append rfl (intervalList_congr hΩ)
    · split
      · unfold stripOrbitInner
        exact congrArg₂ List.append rfl (intervalList_congr hΩ)
      · unfold stripOrbitBetween
        apply congrArg₂ List.append _ (intervalList_congr hΩ)
        apply congrArg₂ List.append _ rfl
        exact congrArg₂ List.append rfl (intervalList_congr hΩ)
  exact eqRim ▸ hRim hn


/-- After triangle deletion a nonrural society has a middle-strip cross,
or a cross in an extreme strip with at least three contacts on its
bordering bump. The paths retain their exact strip boundary order. -/
theorem Leap.CircuitFrame.Arcs.localize_triangle_deleted_cross_with_end_contact_bounds
    (A : F.Arcs) (hk : 4 ≤ k) (hc : S.IsKConnected 6) (hC : IsTriangle S.G F.cycle)
    (hs : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S k, ¬ M.IsDiverse)
    {U : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (hnr : ¬ U.IsRuralSociety) :
    ∃ (i : Fin (k + 1)) (T : Society V E) (P Q : Graph V E),
      T.G ≤ U.G ∧ T.IsKConnected 4 ∧ S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧
      T.Ω.IsOrbitList (stripOrbit (fun j : Fin k => L.bump j.succ) i) ∧
      (∀ j : Fin k, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(L.path j.succ)) ∧
      T.IsCross P Q ∧
      (i = 0 → 3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path 1)).ncard) ∧
      (i = Fin.last k → 3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path (Fin.last k))).ncard) := by
  obtain ⟨i,T,hT,hTc,hTbar,hRim,hTo,P,Q,hcross⟩ :=
    A.localize_ordered_triangle_deleted_cross hk hc hC hs hL hno hnd hG hΩ hnr
  have hn : k ≠ 0 := by omega
  have h₁v : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have lift (j : Fin (k + 1)) (hj : j ≠ 0) :
      ∃ l : Fin k, l.succ = j := by
    have hp : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
    exact ⟨⟨j.val - 1, by have := j.isLt; omega⟩, Fin.ext (by
      change j.val - 1 + 1 = j.val
      omega)⟩
  refine ⟨i,T,P,Q,hT,hTc,hTbar,hRim,hTo,hcross,?_,?_⟩
  · rintro rfl
    have hd (j : Fin (k + 1)) (h0 : j ≠ 0) (h1 : j ≠ 1) : Disjoint V(T.G) V(L.path j) := by
      obtain ⟨l,rfl⟩ := lift j h0
      refine hTo l (fun h => h1 (Fin.ext ?_)) (Fin.succ_ne_zero l).symm
      have he := congrArg Fin.val h
      change 0 = l.val at he
      change l.val + 1 = (1 : Fin (k + 1)).val
      omega
    have hOrb : T.Ω.IsOrbitList ((pathWalkTS (L.bump 1).1.1.symm).support ++
        S.Ω.intervalList (L.bump 1).1.2.2.2 (L.bump 1).1.2.2.1) := by
      have he : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin k).succ = 1 := Fin.ext h₁v.symm
      rw [stripOrbit, dite_eq_right hn, dite_eq_left (show (0 : Fin (k + 1)).val = 0 from rfl),
        stripOrbitOuter] at hRim
      let rim (j : Fin (k + 1)) := (pathWalkTS (L.bump j).1.1.symm).support ++
        S.Ω.intervalList (L.bump j).1.2.2.2 (L.bump j).1.2.2.1
      change T.Ω.IsOrbitList (rim _) at hRim ⊢
      exact (congrArg rim he) ▸ hRim
    exact A.three_outer_bump_contacts_of_triangle_deleted_cross hk hC hs hL hno hnd hG hΩ hT hTbar
      hd hOrb hcross
  · rintro rfl
    have hd (j : Fin (k + 1)) (h0 : j ≠ 0) (hk : j ≠ Fin.last k) : Disjoint V(T.G) V(L.path j) := by
      obtain ⟨l,rfl⟩ := lift j h0
      exact hTo l (fun h => by
        have he := congrArg Fin.val h
        change k = l.val at he
        exact (ne_of_gt l.isLt) he) hk.symm
    have hOrb : T.Ω.IsOrbitList ((pathWalkTS (L.bump (Fin.last k)).1.1).support ++
        S.Ω.intervalList (L.bump (Fin.last k)).1.2.2.1 (L.bump (Fin.last k)).1.2.2.2) := by
      have he : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by
        change k - 1 + 1 = k
        omega)
      rw [stripOrbit, dite_eq_right hn, dite_eq_right (show (Fin.last k).val ≠ 0 from hn),
        dite_eq_left (show (Fin.last k).val = k from rfl), stripOrbitInner] at hRim
      let rim (j : Fin (k + 1)) := (pathWalkTS (L.bump j).1.1).support ++
        S.Ω.intervalList (L.bump j).1.2.2.1 (L.bump j).1.2.2.2
      change T.Ω.IsOrbitList (rim _) at hRim ⊢
      exact (congrArg rim he) ▸ hRim
    exact A.three_inner_bump_contacts_of_triangle_deleted_cross hk hC hs hL hno hnd hG hΩ hT hTbar
      hd hOrb hcross

/-- The middle strips of the triangle-deleted society have no cross
whose two paths avoid every ordinary bump. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_strict_middle_strip_cross
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {U T : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle))
    (hT : T.G ≤ U.G) (hTbar : S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar)
    (i : Fin 3)
    (hRim : T.Ω.IsOrbitList (stripOrbitBetween (fun j : Fin 4 => L.bump j.succ) i.castSucc i.succ))
    {P Q : Graph V E} (hcross : T.IsCross P Q)
    (hPord : ∀ j, j ≠ 0 → Disjoint V(P) V(L.path j))
    (hQord : ∀ j, j ≠ 0 → Disjoint V(Q) V(L.path j)) : False := by
  obtain ⟨C,hC'⟩ := RimCross.of_cross_in_orbit hT hRim hcross
  obtain ⟨_, _, _, _, _, hp, hq, _⟩ := hcross
  have hCsub : V(C.P) ∪ V(C.Q) ⊆ V(T.G) := by
    rcases hC' with ⟨hP,hQ⟩ | ⟨hP,hQ⟩
    · exact union_subset (hP.trans hp.1.le).vertexSet_mono (hQ.trans hq.1.le).vertexSet_mono
    · exact union_subset (hP.trans hq.1.le).vertexSet_mono (hQ.trans hp.1.le).vertexSet_mono
  have hCdP (j : Fin 5) (hj : j ≠ 0) : Disjoint V(C.P) V(L.path j) :=
    hC'.elim (fun h => (hPord j hj).mono_left h.1.vertexSet_mono)
      (fun h => (hQord j hj).mono_left h.1.vertexSet_mono)
  have hCdQ (j : Fin 5) (hj : j ≠ 0) : Disjoint V(C.Q) V(L.path j) :=
    hC'.elim (fun h => (hQord j hj).mono_left h.2.vertexSet_mono)
      (fun h => (hPord j hj).mono_left h.2.vertexSet_mono)
  have noCrossingBump {B : Graph V E} {a b : V}
      (hB : IsGraphPathWithEnds U.G B a b) (ha : a ∈ [C.a,C.b,C.c,C.d])
      (hBord : ∀ j, j ≠ 0 → Disjoint V(B) V(L.path j)) : Disjoint V(B) V(L.path 0) := by
    have hside := C.strict_middle_foot_sides L i hCdP hCdQ ha
    have noExposure : ∀ Y a b, Y ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath Y a b :=
      fun _ _ _ hY => A.no_exposure_after_triangle_deletion (by decide) hC hs hL hno (hnd L) hY
    refine Set.disjoint_left.mpr fun x hx h0 => ?_
    obtain ⟨R, hR, _, hR'⟩ := hB.exists_subpath hB.left_mem hx
    rw [triangle_crossing_cover A hC hL] at h0
    rcases h0 with h0 | h0
    · exact A.no_triangle_deleted_path_across_ordinary_bump (by decide) hC hs hL hnd hno noExposure
        (by decide : (1 : Fin 5) ≠ 0) (hG ▸ hR'.symm)
        ((hBord 1 (by decide)).mono_left hR.vertexSet_mono) (Or.inl h0) (Or.inr hside.1)
    · exact A.no_triangle_deleted_path_across_ordinary_bump (by decide) hC hs hL hnd hno noExposure
        (by decide : Fin.last 4 ≠ 0) (hG ▸ hR')
        ((hBord (Fin.last 4) (by decide)).mono_left hR.vertexSet_mono) (Or.inr hside.2) (Or.inl h0)
  have hP₀ := noCrossingBump C.pathP (by simp) hCdP
  have hQ₀ := noCrossingBump C.pathQ (by simp) hCdQ
  have hU : U.G ≤ S.G := hG.symm ▸ deleteEdges_le
  let D : RimCross S.G (stripOrbitBetween (fun j : Fin 4 => L.bump j.succ) i.castSucc i.succ) :=
    ⟨C.P,C.Q,C.a,C.b,C.c,C.d,C.pathP.mono hU,C.pathQ.mono hU,C.disjoint,C.ordered,C.cleanP,C.cleanQ⟩
  exact hno (L.obstruction_of_strict_middle_strip_cross i D hRim.1
    (fun x hx => hRim.2.2.1.symm ▸ hTbar ⟨hx.2,hCsub hx.1⟩)
    (fun j => if hj : j = 0 then hj.symm ▸ hP₀ else hCdP j hj)
    (fun j => if hj : j = 0 then hj.symm ▸ hQ₀ else hCdQ j hj))


/-- For a length-four leap, a cross surviving triangle deletion has
three contacts with a bordering bump in an end strip, or at least
one contact with a bordering bump in a middle strip. -/
theorem Leap.CircuitFrame.Arcs.localize_triangle_deleted_cross_with_border_contacts
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hc : S.IsKConnected 6) (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {U : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (hnr : ¬ U.IsRuralSociety) :
    ∃ (i : Fin 5) (T : Society V E) (P Q : Graph V E),
      T.G ≤ U.G ∧ T.IsKConnected 4 ∧ S.Ω.bar ∩ V(T.G) ⊆ T.Ω.bar ∧
      T.Ω.IsOrbitList (stripOrbit (fun j : Fin 4 => L.bump j.succ) i) ∧
      (∀ j : Fin 4, i ≠ j.castSucc → i ≠ j.succ → Disjoint V(T.G) V(L.path j.succ)) ∧
      T.IsCross P Q ∧
      ((i = 0 ∧ 3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path 1)).ncard) ∨
        (i = Fin.last 4 ∧ 3 ≤ ((V(P) ∪ V(Q)) ∩ V(L.path (Fin.last 4))).ncard) ∨
        (i ≠ 0 ∧ i ≠ Fin.last 4 ∧ ∃ j : Fin 4, (i = j.castSucc ∨ i = j.succ) ∧
          ((V(P) ∪ V(Q)) ∩ V(L.path j.succ)).Nonempty)) := by
  obtain ⟨i,T,P,Q,hT,hTc,hTbar,hRim,hTo,hcross,hout,hin⟩ :=
    A.localize_triangle_deleted_cross_with_end_contact_bounds (by decide) hc hC hs hL hno hnd hG hΩ hnr
  refine ⟨i,T,P,Q,hT,hTc,hTbar,hRim,hTo,hcross,?_⟩
  by_cases h0 : i = 0
  · exact Or.inl ⟨h0,hout h0⟩
  by_cases hk : i = Fin.last 4
  · exact Or.inr (Or.inl ⟨hk,hin hk⟩)
  refine Or.inr (Or.inr ⟨h0,hk,?_⟩)
  by_contra! hEmpty
  obtain ⟨_,_,_,_,_,hP,hQ,_⟩ := (show T.IsCross P Q from hcross)
  have hRim' : ∃ j : Fin 3, T.Ω.IsOrbitList
      (stripOrbitBetween (fun r : Fin 4 => L.bump r.succ) j.castSucc j.succ) := by
    have h0v : i.val ≠ 0 := fun h => h0 (Fin.ext h)
    have h4v : i.val ≠ 4 := fun h => hk (Fin.ext h)
    let j : Fin 3 := ⟨i.val - 1, by have := i.isLt; omega⟩
    have he : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin 4) = j.castSucc := rfl
    have he' : (⟨i.val, by have := i.isLt; omega⟩ : Fin 4) = j.succ := by
      apply Fin.ext
      change i.val = i.val - 1 + 1
      omega
    refine ⟨j,?_⟩
    rw [stripOrbit, dite_eq_right (by decide : (4 : ℕ) ≠ 0), dite_eq_right h0v, dite_eq_right h4v,
      he, he'] at hRim
    exact hRim
  obtain ⟨j,hj⟩ := hRim'
  have hDis (r : Fin 5) (hr : r ≠ 0) : Disjoint (V(P) ∪ V(Q)) V(L.path r) := by
    have hrv : 0 < r.val := Nat.pos_of_ne_zero fun h => hr (Fin.ext h)
    let l : Fin 4 := ⟨r.val - 1, by have := r.isLt; omega⟩
    have he : l.succ = r := Fin.ext (by change r.val - 1 + 1 = r.val; omega)
    rw [← he]
    by_cases hl : i = l.castSucc ∨ i = l.succ
    · exact Set.disjoint_iff_inter_eq_empty.mpr (hEmpty l hl)
    · push Not at hl
      exact (hTo l hl.1 hl.2).mono_left (union_subset hP.1.le.vertexSet_mono hQ.1.le.vertexSet_mono)
  exact A.no_triangle_deleted_strict_middle_strip_cross hC hs hL hno hnd hG hT hTbar j hj hcross
    (fun r hr => (hDis r hr).mono_left subset_union_left)
    (fun r hr => (hDis r hr).mono_left subset_union_right)

private theorem outer_arc_of_second_bump_inside_outer_arc_of_last (L : Leap S 4) :
    S.Ω.interval (L.right 2) (L.left 2) ⊆ S.Ω.interval (L.right 4) (L.left 4) := by
  have hclk := nested_feet_order L (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) < 4)
  have hz : L.right 2 ∈ S.Ω.interval (L.right 4) (L.left 4) :=
    S.Ω.mem_interval_rotate_left
      (S.Ω.mem_interval_of_lt hclk (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
  have hs : L.left 2 ∈ S.Ω.interval (L.right 2) (L.left 4) :=
    S.Ω.mem_interval_rotate_right
      (S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp))
  exact (S.Ω.interval_subset_interval_left hs).trans (S.Ω.interval_subset_interval_right hz)

private theorem obstruction_of_cross_outside_second_bump_closed {L : Leap S 4}
    {C P Q : Graph V E} {z a b c d : V}
    (hC : IsBump S C z (L.right 0)) (hz : z ∈ S.Ω.interval (L.right 2) (L.left 2))
    (hC₂ : Disjoint V(C) V(L.path 2)) (hC₃ : Disjoint V(C) V(L.path 3))
    (hC₄ : Disjoint V(C) V(L.path 4))
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPC : Disjoint V(P) V(C)) (hQC : Disjoint V(Q) V(C))
    (hP₃ : Disjoint V(P) V(L.path 3)) (hP₄ : Disjoint V(P) V(L.path 4))
    (hQ₃ : Disjoint V(Q) V(L.path 3)) (hQ₄ : Disjoint V(Q) V(L.path 4))
    (horder : [a,b,c,d] <+ [L.right 2] ++
      S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 ++ [L.left 2]) :
    HasSocietyObstruction S := by
  obtain ⟨M,hM₀,_,hM₂,hM₃,hMl,hMr,hList⟩ :=
    L.restrict_outer_bump_with_crossing hC hz hC₂ hC₃ hC₄
  refine M.obstruction_of_disjoint_exterior_cross (by decide) hP hQ hPQ (hM₀.symm ▸ hPC)
    (hM₀.symm ▸ hQC) ?_ ?_ ?_
  · intro i h₀ h₁
    fin_cases i
    · exact (h₀ rfl).elim
    · exact (h₁ rfl).elim
    · exact hM₂.symm ▸ hP₃
    · exact hM₃.symm ▸ hP₄
  · intro i h₀ h₁
    fin_cases i
    · exact (h₀ rfl).elim
    · exact (h₁ rfl).elim
    · exact hM₂.symm ▸ hQ₃
    · exact hM₃.symm ▸ hQ₄
  · rw [hList,hMl,hMr]
    exact horder

private theorem obstruction_of_cross_outside_second_bump {L : Leap S 4}
    {C P Q : Graph V E} {z a b c d : V}
    (hC : IsBump S C z (L.right 0)) (hz : z ∈ S.Ω.interval (L.right 2) (L.left 2))
    (hC₂ : Disjoint V(C) V(L.path 2)) (hC₃ : Disjoint V(C) V(L.path 3))
    (hC₄ : Disjoint V(C) V(L.path 4))
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hPC : Disjoint V(P) V(C)) (hQC : Disjoint V(Q) V(C))
    (hP₃ : Disjoint V(P) V(L.path 3)) (hP₄ : Disjoint V(P) V(L.path 4))
    (hQ₃ : Disjoint V(Q) V(L.path 3)) (hQ₄ : Disjoint V(Q) V(L.path 4))
    (horder : [a,b,c,d] <+
      S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1) :
    HasSocietyObstruction S :=
  obstruction_of_cross_outside_second_bump_closed hC hz hC₂ hC₃ hC₄ hP hQ hPQ hPC hQC
    hP₃ hP₄ hQ₃ hQ₄ ((List.Sublist.cons _ horder).trans (List.prefix_append _ _).sublist)

private theorem separated_doublecross_of_tunnel_cross {P Q H N B : Graph V E}
    {a b c d z u r v p q : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d)
    (hH : IsBump S H r z) (hN : IsBump S N u v) (hB : IsBump S B p q)
    (hPQ : Disjoint V(P) V(Q))
    (hPH : Disjoint V(P) V(H)) (hQH : Disjoint V(Q) V(H))
    (hPN : Disjoint V(P) V(N)) (hQN : Disjoint V(Q) V(N))
    (hHN : Disjoint V(H) V(N))
    (hPB : Disjoint V(P) V(B)) (hQB : Disjoint V(Q) V(B))
    (hBH : Disjoint (V(B) \ {p,q}) V(H)) (hNB : Disjoint V(N) V(B))
    (hpr : p ≠ r) (hqr : q ≠ r)
    (horder : S.Ω.IsClockwiseSeq [a,b,c,d,p,u,r,v,q])
    (hzorder : S.Ω.IsClockwiseSeq [a,b,c,d,z,u,r,v] ∨
      S.Ω.IsClockwiseSeq [a,b,c,d,u,r,v,z]) : HasSeparatedDoublecross S := by
  have connector {s t x y : V} {Ω : CyclicPerm V}
      (hx : x ∈ Ω.interval s t) (he : x ≠ y) :
      x ∈ closedSocietyInterval Ω s t \ {t, y, s} := by
    refine ⟨Or.inr hx, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact hx.1.2 (Or.inr rfl)
    · exact he rfl
    · exact hx.1.2 (Or.inl rfl)
  rcases hzorder with hzorder | hzorder
  · have hqb : q ∈ S.Ω.interval v b := S.Ω.mem_interval_rotate_left
      (S.Ω.mem_interval_of_lt horder (i₁ := 1) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
    have hpd : p ∈ S.Ω.interval d u :=
      S.Ω.mem_interval_of_lt horder (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
    have hqc : q ≠ c := fun e => disjoint_left.mp hPB hP.1.1.right_mem (e ▸ hB.1.1.right_mem)
    have hBrev : V(B) \ {q,p} ⊆ V(B) \ {p,q} := by rw [pair_comm q p]
    exact separated_doublecross_of_free_connector (Or.inl rfl) hzorder hP hQ (reverse_bump hH)
      hN hPQ hPH hPN hQH hQN hHN hB.1.1.symm
      (let h := connector hqb hqc; ⟨Or.inr h.1, h.2⟩)
      (let h := connector hpd hpr; ⟨Or.inr h.1, fun hz => h.2
        (hz.elim (fun e => Or.inr (Or.inr e)) (fun hz => hz.elim (fun e => Or.inr (Or.inl e)) Or.inl))⟩)
      (hPB.symm.mono_left sdiff_subset) (hQB.symm.mono_left sdiff_subset)
      (hBH.mono_left hBrev)
      (hNB.symm.mono_left sdiff_subset)
  · have krev := clockwise_reverse _ hzorder
    have hrev : S.Ω.reverse.IsClockwiseSeq [d,c,b,a,z,v,r,u] := by
      change S.Ω.reverse.IsClockwiseSeq ([z,v,r,u] ++ [d,c,b,a]) at krev
      exact krev.append_comm
    have hreverse (x y : V) : S.Ω.reverse.interval x y = S.Ω.interval y x :=
      GraphMinor.GM14.interval_reverse S.Ω x y
    have hp : p ∈ S.Ω.reverse.interval u c := by
      rw [hreverse]
      exact S.Ω.mem_interval_of_lt horder (i₁ := 2) (i₂ := 4) (i₃ := 5)
        (by decide) (by decide) (by simp)
    have hq : q ∈ S.Ω.reverse.interval a v := by
      rw [hreverse]
      exact S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt horder
        (i₁ := 0) (i₂ := 7) (i₃ := 8) (by decide) (by decide) (by simp))
    have hpb : p ≠ b := fun e => disjoint_left.mp hQB hQ.1.1.left_mem (e ▸ hB.1.1.left_mem)
    exact separated_doublecross_of_free_connector (Or.inr rfl) hrev (reverse_bump hQ)
      (reverse_bump hP) (reverse_bump hH) (reverse_bump hN)
      hPQ.symm hQH hQN hPH hPN hHN hB.1.1
      (let h := connector hp hpb; ⟨Or.inr h.1, h.2⟩)
      (let h := connector hq hqr; ⟨Or.inr h.1, fun hz => h.2
        (hz.elim (fun e => Or.inr (Or.inr e)) (fun hz => hz.elim (fun e => Or.inr (Or.inl e)) Or.inl))⟩)
      (hQB.symm.mono_left sdiff_subset) (hPB.symm.mono_left sdiff_subset)
      hBH (hNB.symm.mono_left sdiff_subset)

/-- A triangle-deleted cross in the enlarged exterior strip after
dropping the outside bump must meet the exterior crossing spoke,
and is disjoint from the interior crossing spoke. -/
theorem Leap.CircuitFrame.Arcs.triangle_deleted_cross_outside_second_bump
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) P a c)
    (hQ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q b d)
    (hPB : IsBump S P a c) (hQB : IsBump S Q b d)
    (hPQ : Disjoint V(P) V(Q))
    (hP₃ : Disjoint V(P) V(L.path 3)) (hP₄ : Disjoint V(P) V(L.path 4))
    (hQ₃ : Disjoint V(Q) V(L.path 3)) (hQ₄ : Disjoint V(Q) V(L.path 4))
    (horder : [a,b,c,d] <+
      S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1) :
    ((V(P) ∪ V(Q)) ∩ V(F.spoke 0)).Nonempty ∧
      Disjoint (V(P) ∪ V(Q)) V(F.spoke 1) := by
  have exterior {z : V} (hz : z ∈ [a,b,c,d]) :
      z ∈ S.Ω.interval (L.right 4) (L.left 4) :=
    outer_arc_of_second_bump_inside_outer_arc_of_last L
      ((S.Ω.mem_intervalList_iff _ _ (L.bump 2).1.2.1.symm _).mp (horder.subset hz))
  have hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z :=
    fun _ _ _ hP => A.no_exposure_after_triangle_deletion (by decide) hC hs hL hno (hnd L) hP
  have avoid {T : Graph V E} {x y : V}
      (hT : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T x y)
      (hx : x ∈ S.Ω.interval (L.right 4) (L.left 4))
      (hd : Disjoint V(T) V(L.path 4)) :
      Disjoint V(T) V(F.spoke 1) := by
    refine disjoint_left.mpr fun w hw hws => ?_
    obtain ⟨D,hD,_,hDp⟩ := hT.exists_subpath hT.left_mem hw
    exact A.no_triangle_deleted_path_across_ordinary_bump (by decide) hC hs hL hnd hno hNo
      (by decide : (4 : Fin 5) ≠ 0) hDp (hd.mono_left hD.vertexSet_mono) (Or.inr hx) (Or.inl hws)
  have hX := avoid hP (exterior (by simp)) hP₄
  have hY := avoid hQ (exterior (by simp)) hQ₄
  refine ⟨not_disjoint_iff_nonempty_inter.mp ?_, hX.union_left hY⟩
  intro hd
  have cover := triangle_crossing_cover A hC hL
  have hPC : Disjoint V(P) V(L.path 0) := cover ▸ (hd.mono_left subset_union_left).union_right hX
  have hQC : Disjoint V(Q) V(L.path 0) := cover ▸ (hd.mono_left subset_union_right).union_right hY
  exact hno (obstruction_of_cross_outside_second_bump (L.bump 0)
    (crossing_feet_on_sides L (by decide : (2 : Fin 5) ≠ 0)).1
    (L.disjoint (by decide : (0 : Fin 5) ≠ 2))
    (L.disjoint (by decide : (0 : Fin 5) ≠ 3))
    (L.disjoint (by decide : (0 : Fin 5) ≠ 4))
    hPB hQB hPQ hPC hQC hP₃ hP₄ hQ₃ hQ₄ horder)

private theorem Leap.second_exterior_order (L : Leap S 4) {a b c d : V}
    (h : [a,b,c,d] <+ S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1) :
    S.Ω.IsClockwiseSeq [a,b,c,d,L.left 2,L.left 3,L.left 4,L.right 0,
      L.right 4,L.right 3,L.right 2] := by
  have hBase : S.Ω.IsClockwiseSeq [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3,L.right 2] :=
    clockwise_map_of_increasing L.clockwise (I := [2,3,4,5,6,7,8]) (by decide)
  have hStart : S.Ω.IsClockwiseSeq (L.right 2 :: L.left 2 ::
      [L.left 3,L.left 4,L.right 0,L.right 4,L.right 3]) := hBase.append_comm (L₂ := [L.right 2])
  have hRef := clockwise_refine_interval S.Ω (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 hStart
  simp only [List.append_assoc,List.singleton_append] at hRef
  have hFull : S.Ω.IsClockwiseSeq
      [L.right 2,a,b,c,d,L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3] :=
    hRef.sublist (by
      change (L.right 2 :: ([a,b,c,d] ++ [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3])) <+
        L.right 2 :: (S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 ++
          [L.left 2,L.left 3,L.left 4,L.right 0,L.right 4,L.right 3])
      exact List.Sublist.cons_cons _ (h.append (List.Sublist.refl _)))
  exact hFull.append_comm (L₁ := [L.right 2])

private theorem Leap.middle_foot_after_outer_bump (L : Leap S 4) {z : V}
    (hz : z ∈ L.middleBoundary 1 (Fin.last 4))
    (hOut : z ∉ S.Ω.interval (L.right 2) (L.left 2)) :
    z = L.left 2 ∨ z = L.right 2 ∨
      z ∈ S.Ω.interval (L.left 2) (L.left 4) ∨
      z ∈ S.Ω.interval (L.right 4) (L.right 2) := by
    have h12 := nested_feet_order L (by decide : (1 : Fin 5) ≠ 0) (by decide : (1 : Fin 5) < 2)
    have h24 := nested_feet_order L (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) < 4)
    have hu := S.Ω.mem_interval_of_lt h24 (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
    have hv := S.Ω.mem_interval_of_lt h24 (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    have hup := S.Ω.mem_interval_of_lt h12 (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
    have hvp := S.Ω.mem_interval_of_lt h12 (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    rcases hz with h | h
    · have hu' : L.left 2 ∈ S.Ω.interval (L.left 1) (L.left 4) :=
        S.Ω.mem_interval_left_of_mem_interval_right hup hu
      change z ∈ S.Ω.interval (L.left 1) (L.left 4) at h
      rw [S.Ω.interval_eq_union_of_mem hu'] at h
      rcases h with (h | h) | h
      · exact (hOut (S.Ω.interval_subset_interval_right (S.Ω.mem_interval_rotate_right hup) h)).elim
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · have hv' : L.right 2 ∈ S.Ω.interval (L.right 4) (L.right 1) :=
        S.Ω.mem_interval_right_of_mem_interval_left hvp hv
      change z ∈ S.Ω.interval (L.right 4) (L.right 1) at h
      rw [S.Ω.interval_eq_union_of_mem hv'] at h
      rcases h with (h | h) | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact (hOut (S.Ω.interval_subset_interval_left (S.Ω.mem_interval_rotate_left hvp) h)).elim
private theorem Leap.middle_foot_order_after_outer_bump (L : Leap S 4) {a b c d z : V}
    (h : [a,b,c,d] <+ S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1)
    (hz : z ∈ L.middleBoundary 1 (Fin.last 4))
    (hOut : z ∉ S.Ω.interval (L.right 2) (L.left 2)) :
    S.Ω.IsClockwiseSeq [a,b,c,d,z,L.left 4,L.right 0,L.right 4] ∨
      S.Ω.IsClockwiseSeq [a,b,c,d,L.left 4,L.right 0,L.right 4,z] := by
  have hRot := L.second_exterior_order h
  have hTop : S.Ω.IsClockwiseSeq [a,b,c,d,L.left 2,L.left 4,L.right 0,L.right 4] :=
    hRot.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hBottom : S.Ω.IsClockwiseSeq [a,b,c,d,L.left 4,L.right 0,L.right 4,L.right 2] :=
    hRot.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  rcases L.middle_foot_after_outer_bump hz hOut with rfl | rfl | h | h
  · exact Or.inl hTop
  · exact Or.inr hBottom
  · have hor := clockwise_insert_between S.Ω (L := [a,b,c,d]) (M := [L.right 0,L.right 4]) hTop h
    exact Or.inl (hor.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  · have hor := clockwise_insert_between S.Ω (L := [a,b,c,d,L.left 4,L.right 0]) (M := []) hBottom h
    exact Or.inr (hor.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))

private theorem Leap.middle_bump_index_eq_two_or_three {j : Fin 5}
    (hj₁ : 1 < j) (hjk : j < Fin.last 4) : j = 2 ∨ j = 3 := by
  fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | omega

private theorem Leap.no_middle_bump_foot_in_second_exterior (L : Leap S 4) {i : Fin 5}
    (hi₁ : 1 < i) (hik : i < Fin.last 4) {z : V}
    (hz : z ∈ S.Ω.interval (L.right 2) (L.left 2)) :
    z ≠ L.left i ∧ z ≠ L.right i := by
  rcases middle_bump_index_eq_two_or_three hi₁ hik with rfl | rfl
  · exact ⟨fun e => hz.1.2 (Or.inr e),fun e => hz.1.2 (Or.inl e)⟩
  · have hn := nested_feet_order L (by decide : (2 : Fin 5) ≠ 0) (by decide : (2 : Fin 5) < 3)
    have hA := S.Ω.mem_interval_of_lt hn (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
    have hB := S.Ω.mem_interval_of_lt hn (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    exact ⟨fun e => disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hz (e ▸ hA),
      fun e => disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hz (e ▸ hB)⟩

/-- An exterior cross left by dropping the first bump meets the third
spoke. A disjoint route through that spoke gives a replacement crossing
or a separated doublecross. -/
theorem Leap.CircuitFrame.Arcs.triangle_deleted_cross_outside_second_bump_meets_third
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S)
    {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hR₁ : Disjoint (V(P) ∪ V(Q)) V(F.spoke 1))
    (hP₂ : Disjoint V(P) V(L.path 2)) (hP₃ : Disjoint V(P) V(L.path 3))
    (hP₄ : Disjoint V(P) V(L.path 4))
    (hQ₂ : Disjoint V(Q) V(L.path 2)) (hQ₃ : Disjoint V(Q) V(L.path 3))
    (hQ₄ : Disjoint V(Q) V(L.path 4))
    (horder : [a,b,c,d] <+
      S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1) :
    ((V(P) ∪ V(Q)) ∩ V(F.spoke 2)).Nonempty := by
  apply not_disjoint_iff_nonempty_inter.mp
  intro hR₂
  obtain ⟨D,z,j,hj₁,hjk,hD,hz,hDbar,_,_,hDk,hDj,hDstub⟩ :=
    exists_third_tip_to_middle_foot A (by decide) hC hs hL
  have avoidD {T : Graph V E} (hT : Disjoint V(T) V(F.spoke 2))
      (hT₂ : Disjoint V(T) V(L.path 2)) (hT₃ : Disjoint V(T) V(L.path 3)) :
      Disjoint V(T) V(D) := by
    rcases hDstub with ⟨i,hi₁,hik,_,hDv⟩ | ⟨rfl,_⟩
    · rcases middle_bump_index_eq_two_or_three hi₁ hik with rfl | rfl
      · exact (hT.union_right hT₂).mono_right hDv
      · exact (hT.union_right hT₃).mono_right hDv
    · exact hT
  have hPD := avoidD (hR₂.mono_left subset_union_left) hP₂ hP₃
  have hQD := avoidD (hR₂.mono_left subset_union_right) hQ₂ hQ₃
  let r := L.right 0
  have hY : IsGraphPathWithEnds S.G (F.spoke 1) r (F.tip 1) := by
    change IsGraphPathWithEnds S.G (F.spoke 1) (L.right 0) (F.tip 1)
    rw [← F.root_one]
    exact (F.path 1).1
  have hAr : V(A.right) ⊆ V(F.spoke 1) ∪ V(D) := by
    intro w hw
    have hf := A.right_path.le.vertexSet_mono hw
    rw [triangle_vertices_eq_tips hC] at hf
    rcases hf with rfl | rfl | rfl
    · exact (A.first_tip_not_mem_right hw).elim
    · exact Or.inl hY.right_mem
    · exact Or.inr hD.left_mem
  obtain ⟨J,hJ,hJs⟩ := Society.exists_path_subset_union_of_paths hY (A.right_path.mono F.circuit.1)
  obtain ⟨H,hH,hHs⟩ := Society.exists_path_subset_union_of_paths hJ (hD.mono deleteEdges_le)
  have hHs' : V(H) ⊆ V(F.spoke 1) ∪ V(D) := hHs.trans
    (union_subset (hJs.trans (union_subset subset_union_left hAr)) subset_union_right)
  have hzinfo := L.middle_boundary_not_mem_extremes (by decide : (0 : Fin 5) < 1)
    (by decide : (1 : Fin 5) < Fin.last 4) hz
  have hHB : IsBump S H r z := by
    refine ⟨⟨hH, fun e => hzinfo.2.1 (e ▸ (L.bump 0).1.1.right_mem), (L.bump 0).1.2.2.2, hzinfo.1⟩, ?_⟩
    intro x hx
    rcases hHs' hx.1 with h | h
    · exact Or.inl (((F.path 1).eq_left_of_mem_X h (Or.inl hx.2)).trans F.root_one)
    · exact Or.inr (hDbar ⟨h,hx.2⟩)
  have hYdis {i : Fin 5} (hi : i ≠ 0) : Disjoint V(F.spoke 1) V(L.path i) :=
    (L.disjoint hi.symm).mono_left ((triangle_crossing_cover A hC hL).symm ▸ subset_union_right)
  have hHk : Disjoint V(H) V(L.path 4) := ((hYdis (by decide)).union_left hDk).mono_left hHs'
  have hPH := ((hR₁.mono_left subset_union_left).union_right hPD).mono_right hHs'
  have hQH := ((hR₁.mono_left subset_union_right).union_right hQD).mono_right hHs'
  by_cases hOut : z ∈ S.Ω.interval (L.right 2) (L.left 2)
  · have hDord : ∀ i, i ≠ 0 → Disjoint V(D) V(L.path i) :=
      hDstub.elim (fun ⟨i,hi₁,hik,e,_⟩ =>
        let h := L.no_middle_bump_foot_in_second_exterior hi₁ hik hOut
        (e.elim h.1 h.2).elim) And.right
    have avoid (i : Fin 5) (hi : i ≠ 0) : Disjoint V(H) V(L.path i) :=
      ((hYdis hi).union_left (hDord i hi)).mono_left hHs'
    exact hno (obstruction_of_cross_outside_second_bump (reverse_bump hHB) hOut
      (avoid 2 (by decide)) (avoid 3 (by decide)) hHk hP hQ hPQ hPH hQH hP₃ hP₄ hQ₃ hQ₄ horder)
  · have hRot := L.second_exterior_order horder
    have hZ := L.middle_foot_order_after_outer_bump horder hz hOut
    have hj := middle_bump_index_eq_two_or_three hj₁ hjk
    have hj₀ : j ≠ 0 := hj.elim (fun e => e ▸ (by decide)) (fun e => e ▸ (by decide))
    have hHj := ((hYdis hj₀).union_left hDj).mono_left hHs'
    have finish (hPj : Disjoint V(P) V(L.path j)) (hQj : Disjoint V(Q) V(L.path j))
        (hJ : S.Ω.IsClockwiseSeq [a,b,c,d,L.left j,L.left 4,r,L.right 4,L.right j]) : False :=
      hno (Or.inr (Or.inr (Or.inr (separated_doublecross_of_tunnel_cross hP hQ hHB
        (L.bump 4) (L.bump j) hPQ hPH hQH hP₄ hQ₄ hHk hPj hQj (hHj.symm.mono_left sdiff_subset)
        (L.disjoint hjk.ne')
        (fun e => disjoint_left.mp hHj hHB.1.1.left_mem (e ▸ (L.bump j).1.1.left_mem))
        (fun e => disjoint_left.mp hHj hHB.1.1.left_mem (e ▸ (L.bump j).1.1.right_mem)) hJ hZ))))
    rcases hj with rfl | rfl
    · exact finish hP₂ hQ₂ (hRot.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    · exact finish hP₃ hQ₃ (hRot.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))

/-- The interior of a triangle-deleted trunk cannot meet both the
exterior crossing spoke and the third spoke. Such a path would give
a surviving exposure by following the third spoke back to its root. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_trunk_touching_both_spokes
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple)
    (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ¬ L.IsDiverse)
    {T : Graph V E} {a b x y : V}
    (hT : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T a b)
    (hTi : Disjoint (V(T) \ {a,b}) L.ordinaryFrame)
    (hx : x ∈ V(T) \ {a,b}) (hy : y ∈ V(T) \ {a,b})
    (hx₀ : x ∈ V(F.spoke 0)) (hy₂ : y ∈ V(F.spoke 2)) : False := by
  obtain ⟨B,hB,_,hBv⟩ := exists_path_in_path_interior hT hx hy
  have hR := (F.path 2).1
  have hRdel := le_deleteEdges_of_vertex_inter_singleton hs hR.le F.circuit.1
    (w := F.tip 2) (F.path 2).2.2.subset
  obtain ⟨D,hD,_,hDpath⟩ := (hR.of_le hRdel).exists_subpath hy₂ hR.left_mem
  obtain ⟨J,hJ,hJv⟩ := Society.exists_path_subset_union_of_paths hB hDpath
  have hJend : V(J) ∩ L.ordinaryFrame ⊆ {F.root 2} := by
    rintro w ⟨hw,hf⟩
    rcases hJv hw with hw | hw
    · exact (disjoint_left.mp hTi (hBv hw) hf).elim
    · exact (F.path 2).eq_left_of_mem_X (hD.vertexSet_mono hw) hf
  have hxP : x ∈ V(L.path 0) := (triangle_crossing_cover A hC hL).symm ▸ Or.inl hx₀
  obtain ⟨v,hv,w,hw,K,hK,hKp⟩ := hJ.exists_isFromToPathWithEnds
    (X := V(L.path 0)) (Y := L.ordinaryFrame) hxP (F.path 2).left_mem_X
  have hw' : w = F.root 2 := hJend ⟨hK.vertexSet_mono hKp.1.right_mem,hw⟩
  subst w
  refine A.no_exposure_after_triangle_deletion (by decide) hC hs hL hno hnd hKp.1.le
    ⟨hv,hKp.1.mono deleteEdges_le, ?_, F.root_two⟩
  rw [frame_eq_ordinary_union_crossing]
  apply Set.disjoint_left.mpr
  rintro w hw (he | he)
  · exact hw.2 (Or.inr (hKp.eq_right_of_mem_Y hw.1 he))
  · exact hw.2 (Or.inl (hKp.eq_left_of_mem_X hw.1 he))

private theorem Leap.no_two_exposures_with_triangle_shortcut (M : Leap S 4)
    (hs : S.G.Simple) (hno : ¬ HasSocietyObstruction S) (hnd : ¬ M.IsDiverse)
    {J K W : Graph V E} {v p t w a b : V} {e f g : E} (hvp : v ≠ p)
    (hJ : M.IsExposurePath J v a) (hK : M.IsExposurePath K p b)
    (hW : IsGraphPathWithEnds (M.path 0) W v p)
    (he : W.IsLink e v t) (hf : J.IsLink f v w)
    (hg : S.G.IsLink g t w) (hgK : g ∉ E(K)) : False := by
  obtain ⟨C, X, Y, R, D, w', l, r, _, hC, hD, hCD, _, _, _, hX, hY, hR,
    hXY, hXR, hYR, e', f', he', hf', _, _, _⟩ :=
    M.triangle_meets_all_exposures (by decide) hs hno hnd hJ hK hvp
  have hww : w' = w :=
    GraphMinor.GM16.path_start_neighbors_subsingleton hJ.path ⟨e',he'⟩ ⟨f,hf⟩
  have hw₀ : w' ∉ V(M.path 0) := by
    intro hw
    have hbar : a ∉ V(M.path 0) := by
      rcases hJ.contact with ha | ⟨i,hi,_,ha⟩
      · exact (M.middle_boundary_not_mem_extremes (by decide : (0 : Fin 5) < 1)
          (by decide : (1 : Fin 5) < Fin.last 4) ha).2.1
      · exact disjoint_left.mp (M.disjoint ((by decide : (0 : Fin 5) < 1).trans hi).ne') ha
    have hwf : w' ∈ M.frame := Or.inr (mem_iUnion.mpr ⟨0,hw⟩)
    rcases path_frame_hit hJ.interior ⟨he'.right_mem,hwf⟩ with hh | hh
    · exact hs.toLoopless.not_isLoopAt _ _ (hh ▸ he'.mono hJ.path.le)
    · exact hbar (hh ▸ hw)
  have hCcard : V(C).ncard = 3 := by
    obtain ⟨i,j,h,_,_,_,hij,hjh,hih,_,_,_,hV,_,_,_,_⟩ := hC.exists_verts_and_edges
    rw [hV,ncard_insert_of_notMem (by simp [hij,hih]),ncard_pair hjh]
  have hCsub : ({v,p,w'} : Set V) ⊆ V(C) := by
    rintro z (rfl | rfl | rfl)
    · exact hX.right_mem_Y
    · exact hY.right_mem_Y
    · exact hR.right_mem_Y
  have hvw : v ≠ w' := fun e => disjoint_left.mp hXR hX.1.right_mem (e.symm ▸ hR.1.right_mem)
  have hpw : p ≠ w' := fun e => disjoint_left.mp hYR hY.1.right_mem (e.symm ▸ hR.1.right_mem)
  have heq : ({v,p,w'} : Set V) = V(C) := by
    apply eq_of_subset_of_ncard_le hCsub _ (S.finite_V.subset hC.1.1.vertexSet_mono)
    rw [hCcard,ncard_insert_of_notMem (by simp [hvp,hvw]),ncard_pair hpw]
  have hWD := eq_of_isGraphPathWithEnds_le (M.bump 0).1.1
    (hW.mono (M.bump 0).1.1.le) hW.le (hD.mono (M.bump 0).1.1.le) hD.le
  have htm : t ∈ V(D) := hWD ▸ he.right_mem
  have ht : t = p := by
    have hm : t ∈ V(C) ∩ V(M.path 0) := hCD.symm ▸ htm
    rcases (heq.symm ▸ hm.1 : t ∈ ({v,p,w'} : Set V)) with h | h | h
    · exact (hs.toLoopless.not_isLoopAt _ _ (h ▸ he.mono (hW.le.trans (M.bump 0).1.1.le))).elim
    · exact h
    · exact (hw₀ (h ▸ hm.2)).elim
  have hgf : g = f' := hs.eq_of_isLink (ht ▸ hww.symm ▸ hg) (hf'.mono hK.path.le)
  exact hgK (hgf.symm ▸ hf'.edge_mem)

private theorem Leap.CircuitFrame.first_cross_hit_from_other_tip {L : Leap S 4}
    (F : L.CircuitFrame) {i : Fin 3} {B : Graph V E} {U : Set V}
    (hB : IsGraphPathWithEnds F.cycle B (F.tip 1) (F.tip i))
    (hBv : V(B) ⊆ {F.tip 1,F.tip i}) (h₁ : F.tip 1 ∉ U)
    (hHit : (U ∩ V(F.spoke i)).Nonempty) :
    ∃ R p, IsGraphPathWithEnds S.G R (F.tip 1) p ∧ B ≤ R ∧
      V(R) ⊆ {F.tip 1} ∪ V(F.spoke i) ∧ V(R) ∩ U = {p} ∧
      V(R) ∩ L.ordinaryFrame ⊆ {F.tip 1,p} := by
  let A := (F.path i).1.symm
  obtain ⟨p,hp,hpi⟩ := hHit
  obtain ⟨P,hPA,_,hP⟩ := A.exists_subpath A.left_mem hpi
  obtain ⟨s,hs,q,hq,T,hTP,hT⟩ := hP.exists_isFromToPathWithEnds
    (X := {F.tip i}) (Y := U) (mem_singleton _) hp
  have hs' : s = F.tip i := hs
  subst s
  have hTle := hTP.trans hPA
  have hroot (hr : F.root i ∈ V(T)) : F.root i = q := by
    obtain ⟨P,Q,_,_,hP,hQ,_,hPQ,_⟩ := A.exists_split_at (hTle.vertexSet_mono hT.1.right_mem)
    have heq := eq_of_isGraphPathWithEnds_le A hT.1 hTle (hP.mono A.le) hP.le
    exact show F.root i ∈ ({q} : Set V) from hPQ ▸ ⟨heq ▸ hr,hQ.right_mem⟩
  have hBT : V(B) ∩ V(T) = {F.tip i} := subset_antisymm
    (fun _ h => (F.path i).eq_right_of_mem_Y (hTle.vertexSet_mono h.2) (hB.le.vertexSet_mono h.1))
    (singleton_subset_iff.mpr ⟨hB.right_mem,hT.1.left_mem⟩)
  let R := subgraphUnion S.G B T
  have hB' := hB.mono F.circuit.1
  have hR := hB'.subgraphUnion hT.1 hBT
  have hBR : B ≤ R := le_subgraphUnion_left hB'.le hT.1.le
  have hRsub : V(R) ⊆ {F.tip 1} ∪ V(F.spoke i) := by
    rintro w (hw | hw)
    · exact (hBv hw).elim Or.inl (fun e => Or.inr (e.symm ▸ A.left_mem))
    · exact Or.inr (hTle.vertexSet_mono hw)
  refine ⟨R,q,hR,hBR,hRsub,subset_antisymm ?_
    (singleton_subset_iff.mpr ⟨hR.right_mem,hq⟩),?_⟩
  · rintro w ⟨hw | hw,hUw⟩
    · rcases hBv hw with rfl | rfl
      · exact (h₁ hUw).elim
      · exact hT.eq_right_of_mem_Y hT.1.left_mem hUw
    · exact hT.eq_right_of_mem_Y hw hUw
  · rintro w ⟨hw | hw,hfw⟩
    · rcases hBv hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (let e := (F.path i).eq_left_of_mem_X A.left_mem hfw
          e.trans (hroot (e ▸ hT.1.left_mem)))
    · have e := (F.path i).eq_left_of_mem_X (hTle.vertexSet_mono hw) hfw
      exact Or.inr (e.trans (hroot (e ▸ hw)))

private theorem Leap.no_triangle_deleted_same_released_arm (L : Leap S 4)
    (hs : S.G.Simple) (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {Δ J K R U W X Y D : Graph V E} {a b v x y t w : V} {e f g : E}
    (hJ : IsBump S J (L.left 1) (L.right 1)) (hK : IsGraphPathWithEnds S.G K a b)
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b})
    (hKdel : K ≤ S.G.deleteEdges E(Δ)) (hgΔ : g ∈ E(Δ))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : L.MiddleContact 1 (Fin.last 4) b)
    (hR : IsGraphPathWithEnds (L.path 0) R (L.right 0) v)
    (hRbar : V(R) ∩ S.Ω.bar ⊆ {L.right 0})
    (hU : IsGraphPathWithEnds S.G U v x) (hW : IsGraphPathWithEnds S.G W v y)
    (hUbar : V(U) ∩ L.ordinaryFrame ⊆ {v,x}) (hWbar : V(W) ∩ L.ordinaryFrame ⊆ {v,y})
    (he : U.IsLink e v t) (hf : W.IsLink f v w) (hg : S.G.IsLink g t w)
    (hX : IsGraphPathWithEnds K X x a) (hY : IsGraphPathWithEnds K Y y b)
    (hD : IsGraphPathWithEnds K D x y) (hXY : Disjoint V(X) V(Y))
    (hDX : V(D) ∩ V(X) ⊆ {x}) (hDY : V(D) ∩ V(Y) ⊆ {y})
    (hRU : V(R) ∩ V(U) ⊆ {v}) (hRW : V(R) ∩ V(W) ⊆ {v})
    (hUW : V(U) ∩ V(W) ⊆ {v})
    (hRJ : Disjoint V(R) V(J)) (hRK : Disjoint V(R) V(K))
    (hUJ : Disjoint V(U) V(J)) (hWJ : Disjoint V(W) V(J))
    (hUK : V(U) ∩ V(K) ⊆ {x}) (hWK : V(W) ∩ V(K) ⊆ {y})
    (hJK : Disjoint V(J) V(K))
    (hJord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(J) V(L.path i))
    (hKord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint (V(K) \ {b}) V(L.path i)) : False := by
  have hRP := hR.mono (L.bump 0).1.1.le
  have hXP := hX.mono hK.le
  have hYP := hY.mono hK.le
  have hxK := hX.le.vertexSet_mono hX.left_mem
  have hyK := hY.le.vertexSet_mono hY.left_mem
  have hXK : V(X) ⊆ V(K) \ {b} := fun z hz =>
    ⟨hX.le.vertexSet_mono hz,fun e => disjoint_left.mp hXY (e ▸ hz) hY.right_mem⟩
  have hvx : v ≠ x := fun e => disjoint_left.mp hRK hR.right_mem (e.symm ▸ hxK)
  have rBar (hv : v ∈ S.Ω.bar) : v = L.right 0 := hRbar ⟨hR.right_mem,hv⟩
  have hXbar : V(X) ∩ S.Ω.bar ⊆ {a} := by
    rintro z ⟨hz,hzbar⟩
    rcases hKbar ⟨hX.le.vertexSet_mono hz,hzbar⟩ with h | rfl
    · exact h
    · exact (disjoint_left.mp hXY hz hY.right_mem).elim
  have hYbar : V(Y) ∩ S.Ω.bar ⊆ {b} := by
    rintro z ⟨hz,hzbar⟩
    rcases hKbar ⟨hY.le.vertexSet_mono hz,hzbar⟩ with rfl | h
    · exact (disjoint_left.mp hXY hX.right_mem hz).elim
    · exact h
  let T := subgraphUnion S.G R U
  let C := subgraphUnion S.G T X
  have hT : IsGraphPathWithEnds S.G T (L.right 0) x := hRP.subgraphUnion hU
    (subset_antisymm hRU (singleton_subset_iff.mpr ⟨hR.right_mem,hU.left_mem⟩))
  have hC : IsGraphPathWithEnds S.G C (L.right 0) a := hT.subgraphUnion hXP
    (subset_antisymm (fun z hz => (show z ∈ V(R) ∨ z ∈ V(U) from hz.1).elim
      (fun h => (disjoint_left.mp hRK h (hX.le.vertexSet_mono hz.2)).elim)
      (fun h => hUK ⟨h,hX.le.vertexSet_mono hz.2⟩))
      (singleton_subset_iff.mpr ⟨hT.right_mem,hX.left_mem⟩))
  have hCV : V(C) = (V(R) ∪ V(U)) ∪ V(X) := rfl
  have hCB : IsBump S C a (L.right 0) := by
    refine ⟨⟨hC.symm,fun e => disjoint_left.mp hRK hR.left_mem
      (e ▸ hK.left_mem),ha.1.1,(L.bump 0).1.2.2.2⟩,?_⟩
    rintro z ⟨hz,hzbar⟩
    rw [hCV] at hz
    rcases hz with (hz | hz) | hz
    · exact Or.inr (hRbar ⟨hz,hzbar⟩)
    · rcases hUbar ⟨hz,Or.inl hzbar⟩ with rfl | rfl
      · exact Or.inr (rBar hzbar)
      · exact Or.inl (hXbar ⟨hX.left_mem,hzbar⟩)
    · exact Or.inl (hXbar ⟨hz,hzbar⟩)
  have hCJ := ((hRJ.union_left hUJ).union_left (hJK.symm.mono_left hX.le.vertexSet_mono))
  have avoid {P : Graph V E} {p : V} (hP : V(P) ∩ L.ordinaryFrame ⊆ {v,p})
      (hp : p ∈ V(K)) {i : Fin 5} (hi : i ≠ 0) (hi₁ : i ≠ 1) {z : V}
      (hz : z ∈ V(P)) (hzB : z ∉ ({b} : Set V)) (hzI : z ∈ V(L.path i)) : False := by
    have h := hP ⟨hz,Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hzI⟩)⟩
    rcases h with h | h
    · exact disjoint_left.mp (L.disjoint hi.symm) (hR.le.vertexSet_mono hR.right_mem) (h ▸ hzI)
    · exact disjoint_left.mp (hKord i hi hi₁) ⟨hp,h ▸ hzB⟩ (h ▸ hzI)
  have hUb : b ∉ V(U) := fun h =>
    (hXK hX.left_mem).2 (hUK ⟨h,hY.le.vertexSet_mono hY.right_mem⟩ ▸ mem_singleton b)
  have against (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(U) V(L.path i) :=
    Set.disjoint_left.mpr fun _ hz h => avoid hUbar hxK hi hi₁ hz (fun e => hUb (e ▸ hz)) h
  have hCord (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(C) V(L.path i) :=
    hCV ▸ ((((L.disjoint hi.symm).mono_left hR.le.vertexSet_mono).union_left
      (against i hi hi₁)).union_left ((hKord i hi hi₁).mono_left hXK))
  obtain ⟨M,hM₀,hM₁,hM₂,hM₃,hM₄,hMid⟩ := L.replace_outer_bump_and_crossing hCB hJ ha hb hCJ
    (hCord 2 (by decide) (by decide)) (hCord 3 (by decide) (by decide)) (hCord 4 (by decide) (by decide))
    (hJord 2 (by decide) (by decide)) (hJord 3 (by decide) (by decide)) (hJord 4 (by decide) (by decide))
  have hR₀ : V(R) ⊆ V(C) := hCV.symm ▸ subset_union_left.trans subset_union_left
  have hU₁ : U ≤ C := (le_subgraphUnion_right hRP.le hU.le).trans (le_subgraphUnion_left hT.le hXP.le)
  have hJU : V(Y) ∩ V(U) = ∅ := by
    apply Set.disjoint_iff_inter_eq_empty.mp
    exact Set.disjoint_left.mpr fun z hz hzu =>
      disjoint_left.mp hXY ((hUK ⟨hzu,hY.le.vertexSet_mono hz⟩).symm ▸ hX.left_mem) hz
  have hWX : Disjoint V(W) V(X) :=
    Set.disjoint_left.mpr fun z hz hzx =>
      disjoint_left.mp hXY hzx ((hWK ⟨hz,hX.le.vertexSet_mono hzx⟩).symm ▸ hY.left_mem)
  let J' := subgraphUnion S.G W Y
  let K' := subgraphUnion K D Y
  have hJ' : IsGraphPathWithEnds S.G J' v b := hW.subgraphUnion hYP
    (subset_antisymm (fun _ h => hWK ⟨h.1,hY.le.vertexSet_mono h.2⟩)
      (singleton_subset_iff.mpr ⟨hW.right_mem,hY.left_mem⟩))
  have hK' : IsGraphPathWithEnds K K' x b := (hD.mono le_rfl).subgraphUnion (hY.mono le_rfl)
    (subset_antisymm hDY (singleton_subset_iff.mpr ⟨hD.right_mem,hY.left_mem⟩))
  have hJ'C : V(J') ∩ V(C) ⊆ {v} := by
    rw [hCV]
    rintro z ⟨hz | hz, (hzr | hzu) | hzx⟩
    · exact hRW ⟨hzr,hz⟩
    · exact hUW ⟨hzu,hz⟩
    · exact (disjoint_left.mp hWX hz hzx).elim
    · exact (disjoint_left.mp hRK hzr (hY.le.vertexSet_mono hz)).elim
    · exact ((Set.disjoint_iff_inter_eq_empty.mpr hJU).notMem_of_mem_left hz hzu).elim
    · exact (disjoint_left.mp hXY hzx hz).elim
  have hK'C : V(K') ∩ V(C) ⊆ {x} := by
    rw [hCV]
    rintro z ⟨hz, (hzr | hzu) | hzx⟩
    · exact (disjoint_left.mp hRK hzr (hK'.le.vertexSet_mono hz)).elim
    · exact hUK ⟨hzu,hK'.le.vertexSet_mono hz⟩
    · exact (show z ∈ V(D) ∨ z ∈ V(Y) from hz).elim (fun h => hDX ⟨h,hzx⟩)
        (fun h => (disjoint_left.mp hXY hzx h).elim)
  have hJ'bar : V(J') ∩ S.Ω.bar ⊆ {v,b} := by
    rintro z ⟨hz | hz,hzbar⟩
    · rcases hWbar ⟨hz,Or.inl hzbar⟩ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hYbar ⟨hY.left_mem,hzbar⟩)
    · exact Or.inr (hYbar ⟨hz,hzbar⟩)
  have hK'bar : V(K') ∩ S.Ω.bar ⊆ {x,b} := by
    rintro z ⟨hz,hzbar⟩
    rcases hKbar ⟨hK'.le.vertexSet_mono hz,hzbar⟩ with rfl | h
    · exact Or.inl (hK'C ⟨hz,hCV.symm ▸ Or.inr hX.right_mem⟩)
    · exact Or.inr h
  have frame_path {P : Graph V E} {s : V} (hP : IsGraphPathWithEnds S.G P s b)
      (hsC : s ∈ V(C)) (hPC : V(P) ∩ V(C) ⊆ {s}) (hPbar : V(P) ∩ S.Ω.bar ⊆ {s,b})
      (hPJ : Disjoint V(P) V(J))
      (hP₂ : Disjoint (V(P) \ {s,b}) V(L.path 2)) (hP₃ : Disjoint (V(P) \ {s,b}) V(L.path 3))
      (hP₄ : Disjoint (V(P) \ {s,b}) V(L.path 4)) : M.IsExposurePath P s b := by
    refine ⟨hM₀.symm ▸ hsC,hP,Set.disjoint_left.mpr ?_,hMid⟩
    rintro z hz (h | h)
    · exact hz.2 (hPbar ⟨hz.1,h⟩)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      fin_cases i
      · exact hz.2 (Or.inl (hPC ⟨hz.1,hM₀ ▸ hi⟩))
      · exact disjoint_left.mp hPJ hz.1 (hM₁ ▸ hi)
      · exact disjoint_left.mp hP₂ hz (hM₂ ▸ hi)
      · exact disjoint_left.mp hP₃ hz (hM₃ ▸ hi)
      · exact disjoint_left.mp hP₄ hz (hM₄ ▸ hi)
  have hJ'Ord (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint (V(J') \ {v,b}) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hiZ => ?_
    have hzB : z ∉ ({b} : Set V) := fun h => hz.2 (Or.inr h)
    rcases hz.1 with h | h
    · exact avoid hWbar hyK hi hi₁ h hzB hiZ
    · exact disjoint_left.mp (hKord i hi hi₁) ⟨hY.le.vertexSet_mono h,hzB⟩ hiZ
  have hK'v : V(K') \ {x,b} ⊆ V(K) \ {b} :=
    fun _ hz => ⟨hK'.le.vertexSet_mono hz.1,fun e => hz.2 (Or.inr e)⟩
  have hK'Ord (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint (V(K') \ {x,b}) V(L.path i) :=
    (hKord i hi hi₁).mono_left hK'v
  have hJ'exp := frame_path hJ' (hR₀ hR.right_mem) hJ'C hJ'bar
    (hWJ.union_left (hJK.symm.mono_left hY.le.vertexSet_mono))
    (hJ'Ord 2 (by decide) (by decide)) (hJ'Ord 3 (by decide) (by decide)) (hJ'Ord 4 (by decide) (by decide))
  have hK'exp := frame_path (hK'.mono hK.le) (hU₁.vertexSet_mono hU.right_mem) hK'C hK'bar
    (hJK.symm.mono_left hK'.le.vertexSet_mono)
    (hK'Ord 2 (by decide) (by decide)) (hK'Ord 3 (by decide) (by decide)) (hK'Ord 4 (by decide) (by decide))
  exact M.no_two_exposures_with_triangle_shortcut hs hno (hnd M) hvx hJ'exp hK'exp
    (hU.of_le (hM₀.symm ▸ hU₁)) he (hf.mono (le_subgraphUnion_left hW.le hYP.le)) hg
    (fun hgK => (hKdel.edgeSet_mono (hK'.le.edgeSet_mono hgK)).2 hgΔ)

private theorem Leap.turtle_of_exterior_tunnel_hits_distinct (L : Leap S 4)
    {P Q R U W : Graph V E} {a b c d v p q : V}
    (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
    (hP₄ : Disjoint V(P) V(L.path 4)) (hQ₄ : Disjoint V(Q) V(L.path 4))
    (hR : IsGraphPathWithEnds (L.path 0) R (L.right 0) v)
    (hRPQ : Disjoint V(R) (V(P) ∪ V(Q))) (hRbar : V(R) ∩ S.Ω.bar ⊆ {L.right 0})
    (hp : p ∈ V(P)) (hq : q ∈ V(Q))
    (hU : IsGraphPathWithEnds S.G U v p) (hW : IsGraphPathWithEnds S.G W v q)
    (hRU : V(R) ∩ V(U) ⊆ {v}) (hRW : V(R) ∩ V(W) ⊆ {v})
    (hUcross : V(U) ∩ (V(P) ∪ V(Q)) ⊆ {p}) (hWcross : V(W) ∩ (V(P) ∪ V(Q)) ⊆ {q})
    (hUbar : V(U) ∩ L.ordinaryFrame ⊆ {v,p}) (hWbar : V(W) ∩ L.ordinaryFrame ⊆ {v,q})
    (hOrd : S.Ω.IsClockwiseSeq [a,b,c,d,L.left 4,L.right 4]) :
    HasSocietyObstruction S := by
  have join {T : Graph V E} {z : V} (hT : IsGraphPathWithEnds S.G T v z)
      (hz₄ : z ∉ V(L.path 4)) (hRT : V(R) ∩ V(T) ⊆ {v})
      (hTcross : V(T) ∩ (V(P) ∪ V(Q)) ⊆ {z}) (hTbar : V(T) ∩ L.ordinaryFrame ⊆ {v,z}) :
      ∃ A, IsGraphPathWithEnds S.G A (L.right 0) z ∧
        Disjoint (V(A) \ {L.right 0,z}) (V(P) ∪ V(Q) ∪ V(L.path 4) ∪ S.Ω.bar) := by
    let A := subgraphUnion S.G R T
    have hA : IsGraphPathWithEnds S.G A (L.right 0) z :=
      (hR.mono (L.bump 0).1.1.le).subgraphUnion hT
        (subset_antisymm hRT (singleton_subset_iff.mpr ⟨hR.right_mem,hT.left_mem⟩))
    refine ⟨A,hA,Set.disjoint_left.mpr ?_⟩
    rintro x ⟨hxR | hxT,hx⟩ ((hh | hh) | hh)
    · exact disjoint_left.mp hRPQ hxR hh
    · exact disjoint_left.mp (L.disjoint (by decide : (0 : Fin 5) ≠ 4)) (hR.le.vertexSet_mono hxR) hh
    · exact hx (Or.inl (hRbar ⟨hxR,hh⟩))
    · exact hx (Or.inr (hTcross ⟨hxT,hh⟩))
    · rcases hTbar ⟨hxT,Or.inr (mem_iUnion.mpr ⟨⟨4,by decide⟩,hh⟩)⟩ with rfl | rfl
      · exact disjoint_left.mp (L.disjoint (by decide : (0 : Fin 5) ≠ 4))
          (hR.le.vertexSet_mono hR.right_mem) hh
      · exact hz₄ hh
    · rcases hTbar ⟨hxT,Or.inl hh⟩ with rfl | rfl
      · exact hx (Or.inl (hRbar ⟨hR.right_mem,hh⟩))
      · exact hx (Or.inr rfl)
  obtain ⟨A,hA,hAi⟩ := join hU (disjoint_left.mp hP₄ hp) hRU hUcross hUbar
  obtain ⟨B,hB,hBi⟩ := join hW (disjoint_left.mp hQ₄ hq) hRW hWcross hWbar
  exact turtle_of_paths_to_distinct_legs hOrd hP hQ (L.bump 4) hPQ hP₄ hQ₄
    (crossing_feet_on_sides L (by decide : (4 : Fin 5) ≠ 0)).2 hp hq hA hB hAi hBi

private theorem path_link_of_two_vertices {G T : Graph V E} {u v : V}
    (hG : G.Simple) (hT : IsGraphPathWithEnds G T u v) (hne : u ≠ v)
    (hV : V(T) ⊆ {u,v}) : T.Adj u v := by
  obtain ⟨e,_,x,hx⟩ := hT.exists_inc_left_of_ne hne
  rcases hV hx.right_mem with h | h
  · exact (hG.toLoopless.not_isLoopAt _ _ (h ▸ hx.mono hT.le)).elim
  · exact ⟨e,h ▸ hx⟩

private theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_exterior_tunnel_with_contacts
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {J K T : Graph V E} {a b u w : V}
    (hK : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) K a b)
    (hJB : IsBump S J (L.left 1) (L.right 1)) (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b})
    (hb : L.MiddleContact 1 (Fin.last 4) b)
    (hJK : Disjoint V(J) V(K))
    (hJord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(J) V(L.path i))
    (hKord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint (V(K) \ {b}) V(L.path i))
    (hT : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T u w)
    (hTclean : Disjoint (V(T) \ {u,w}) L.ordinaryFrame)
    (hu : u ∈ V(L.path 1)) (hw : w ∈ V(L.path 1))
    (hJT : V(J) ⊆ V(L.path 1) ∪ V(T))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hfirst : ((V(J) ∪ V(K)) ∩ V(F.spoke 0)).Nonempty ∧
      Disjoint (V(J) ∪ V(K)) V(F.spoke 1))
    (hthird : ((V(J) ∪ V(K)) ∩ V(F.spoke 2)).Nonempty)
    (distinct : ∀ {R D E' : Graph V E} {x y : V},
      IsGraphPathWithEnds (L.path 0) R (L.right 0) (F.tip 1) →
      Disjoint V(R) (V(J) ∪ V(K)) → V(R) ∩ S.Ω.bar ⊆ {L.right 0} →
      IsGraphPathWithEnds S.G D (F.tip 1) x → IsGraphPathWithEnds S.G E' (F.tip 1) y →
      V(R) ∩ V(D) ⊆ {F.tip 1} → V(R) ∩ V(E') ⊆ {F.tip 1} →
      V(D) ∩ (V(J) ∪ V(K)) ⊆ {x} → V(E') ∩ (V(J) ∪ V(K)) ⊆ {y} →
      V(D) ∩ L.ordinaryFrame ⊆ {F.tip 1,x} → V(E') ∩ L.ordinaryFrame ⊆ {F.tip 1,y} →
      x ∈ V(J) → y ∈ V(K) → False) : False := by
  let v := F.tip 1
  have hv : v ∉ V(J) ∪ V(K) := fun h => disjoint_left.mp hfirst.2 h (F.path 1).1.right_mem
  have hCross : V(A.crossing) ⊆ {F.tip 1,F.tip 0} := by
    intro z hz
    have hzT := A.crossing_path.le.vertexSet_mono hz
    rw [triangle_vertices_eq_tips hC] at hzT
    rcases hzT with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact (A.third_tip_not_mem_crossing hz).elim
  have hRight : V(A.right) ⊆ {F.tip 1,F.tip 2} := by
    intro z hz
    have hzT := A.right_path.le.vertexSet_mono hz
    rw [triangle_vertices_eq_tips hC] at hzT
    rcases hzT with rfl | rfl | rfl
    · exact (A.first_tip_not_mem_right hz).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨U,p,hU,hCrossU,hUv,hUK,hUF⟩ :=
    F.first_cross_hit_from_other_tip A.crossing_path.symm hCross hv hfirst.1
  obtain ⟨W,q,hW,hRightW,hWv,hWK,hWF⟩ :=
    F.first_cross_hit_from_other_tip A.right_path hRight hv hthird
  let R := F.spoke 1
  have hRle : R ≤ L.path 0 := hL.symm ▸ (show R ≤ A.crossingBump from
    le_subgraphUnion_right (subgraphUnion_le (F.path 0).1.le
      (A.crossing_path.le.trans F.circuit.1)) (F.path 1).1.le)
  have hR : IsGraphPathWithEnds (L.path 0) R (L.right 0) v := by
    rw [← F.root_one]
    exact (F.path 1).1.of_le hRle
  have hRbar : V(R) ∩ S.Ω.bar ⊆ {L.right 0} :=
    fun _ h => ((F.path 1).eq_left_of_mem_X h.1 (Or.inl h.2)).trans F.root_one
  have hRU : V(R) ∩ V(U) ⊆ {v} := by
    rintro z ⟨hz,hzU⟩
    rcases hUv hzU with h | h
    · exact h
    · exact (disjoint_left.mp (F.disjoint (by decide : (1 : Fin 3) ≠ 0)) hz h).elim
  have hRW : V(R) ∩ V(W) ⊆ {v} := by
    rintro z ⟨hz,hzW⟩
    rcases hWv hzW with h | h
    · exact h
    · exact (disjoint_left.mp (F.disjoint (by decide : (1 : Fin 3) ≠ 2)) hz h).elim
  have hUW : V(U) ∩ V(W) ⊆ {v} := by
    rintro z ⟨hzU,hzW⟩
    rcases hUv hzU with h | h
    · exact h
    · rcases hWv hzW with h' | h'
      · exact h'
      · exact (disjoint_left.mp (F.disjoint (by decide : (0 : Fin 3) ≠ 2)) h h').elim
  have hp : p ∈ V(J) ∪ V(K) := (show p ∈ V(U) ∩ (V(J) ∪ V(K)) from hUK.symm ▸ mem_singleton p).2
  have hq : q ∈ V(J) ∪ V(K) := (show q ∈ V(W) ∩ (V(J) ∪ V(K)) from hWK.symm ▸ mem_singleton q).2
  have hp₀ : p ∈ V(F.spoke 0) := (hUv hU.right_mem).resolve_left (fun e => hv ((show p = v from e) ▸ hp))
  have hq₂ : q ∈ V(F.spoke 2) := (hWv hW.right_mem).resolve_left (fun e => hv ((show q = v from e) ▸ hq))
  have hpq : p ≠ q := fun e => disjoint_left.mp (F.disjoint (by decide : (0 : Fin 3) ≠ 2)) hp₀ (e.symm ▸ hq₂)
  rcases hp with hpJ | hpK <;> rcases hq with hqJ | hqK
  · have not_left (i : Fin 3) : Disjoint V(F.spoke i) V(L.path 1) :=
      F.spoke_disjoint_outside (by decide) i
    have hpT : p ∈ V(T) \ {u,w} :=
      ⟨(hJT hpJ).resolve_left (disjoint_left.mp (not_left 0) hp₀),
        fun e => disjoint_left.mp (not_left 0) hp₀ (e.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hw))⟩
    have hqT : q ∈ V(T) \ {u,w} :=
      ⟨(hJT hqJ).resolve_left (disjoint_left.mp (not_left 2) hq₂),
        fun e => disjoint_left.mp (not_left 2) hq₂ (e.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hw))⟩
    exact A.no_triangle_deleted_trunk_touching_both_spokes hC hs hL hno (hnd L) hT hTclean hpT hqT hp₀ hq₂
  · exact distinct hR hfirst.2.symm hRbar hU hW hRU hRW hUK.subset hWK.subset hUF hWF hpJ hqK
  · exact distinct hR hfirst.2.symm hRbar hW hU hRW hRU hWK.subset hUK.subset hWF hUF hqJ hpK
  · have avoidJ {D : Graph V E} {x : V} (hD : V(D) ∩ (V(J) ∪ V(K)) ⊆ {x}) (hx : x ∈ V(K)) :
        Disjoint V(D) V(J) :=
      Set.disjoint_left.mpr fun z hz hzJ => disjoint_left.mp hJK (hD ⟨hz,Or.inl hzJ⟩ ▸ hzJ) hx
    have hUK' : V(U) ∩ V(K) ⊆ {p} := fun _ h => hUK.subset ⟨h.1,Or.inr h.2⟩
    have hWK' : V(W) ∩ V(K) ⊆ {q} := fun _ h => hWK.subset ⟨h.1,Or.inr h.2⟩
    have hLeft : V(A.left) ⊆ {F.tip 0,F.tip 2} := by
      intro z hz
      have hzT := A.left_path.le.vertexSet_mono hz
      rw [triangle_vertices_eq_tips hC] at hzT
      rcases hzT with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (A.second_tip_not_mem_left hz).elim
      · exact Or.inr rfl
    obtain ⟨e,he⟩ := path_link_of_two_vertices hs (A.crossing_path.symm.mono F.circuit.1)
      (F.tip_injective.ne (by decide)) hCross
    obtain ⟨f,hf⟩ := path_link_of_two_vertices hs (A.right_path.mono F.circuit.1)
      (F.tip_injective.ne (by decide)) hRight
    obtain ⟨g,hg⟩ := path_link_of_two_vertices hs (A.left_path.mono F.circuit.1)
      (F.tip_injective.ne (by decide)) hLeft
    have hgΔ := A.left_path.le.edgeSet_mono hg.edge_mem
    obtain ⟨X,Y,D,x,y,hxy,hX,hY,hD,hXY,hDX,hDY⟩ :=
      path_sections_at_distinct_vertices hK hpK hqK hpq
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact L.no_triangle_deleted_same_released_arm hs hno hnd hJB (hK.mono deleteEdges_le) hKbar hK.le hgΔ ha hb hR hRbar
        hU hW hUF hWF (he.mono hCrossU) (hf.mono hRightW) (hg.mono (A.left_path.le.trans F.circuit.1))
        hX hY hD hXY hDX hDY hRU hRW hUW (hfirst.2.symm.mono_right subset_union_left)
        (hfirst.2.symm.mono_right subset_union_right) (avoidJ hUK.subset hpK) (avoidJ hWK.subset hqK)
        hUK' hWK' hJK hJord hKord
    · exact L.no_triangle_deleted_same_released_arm hs hno hnd hJB (hK.mono deleteEdges_le) hKbar hK.le hgΔ ha hb hR hRbar
        hW hU hWF hUF (hf.mono hRightW) (he.mono hCrossU) (hg.symm.mono (A.left_path.le.trans F.circuit.1))
        hY hX hD.symm hXY.symm hDY hDX hRW hRU (inter_comm _ _ ▸ hUW)
        (hfirst.2.symm.mono_right subset_union_left) (hfirst.2.symm.mono_right subset_union_right)
        (avoidJ hWK.subset hqK) (avoidJ hUK.subset hpK) hWK' hUK' hJK hJord
        hKord

private theorem Leap.CircuitFrame.Arcs.no_cross_from_outer_triangle_deleted_tunnel
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {J K T : Graph V E} {a b u w : V}
    (hJ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) J (L.left 1) (L.right 1))
    (hK : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) K a b)
    (hJB : IsBump S J (L.left 1) (L.right 1)) (hKB : IsBump S K a b)
    (hJK : Disjoint V(J) V(K))
    (hJord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(J) V(L.path i))
    (hKord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(K) V(L.path i))
    (hT : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T u w)
    (hTclean : Disjoint (V(T) \ {u,w}) L.ordinaryFrame)
    (hu : u ∈ V(L.path 1)) (hw : w ∈ V(L.path 1))
    (hJT : V(J) ⊆ V(L.path 1) ∪ V(T))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : b ∈ S.Ω.interval (L.left 1) (L.left 2) ∪ S.Ω.interval (L.right 2) (L.right 1)) :
    False := by
  have hJ₂ := hJord 2 (by decide) (by decide)
  have hJ₃ := hJord 3 (by decide) (by decide)
  have hJ₄ := hJord 4 (by decide) (by decide)
  have hK₂ := hKord 2 (by decide) (by decide)
  have hK₃ := hKord 3 (by decide) (by decide)
  have hK₄ := hKord 4 (by decide) (by decide)
  let I := S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1
  have hOrder : [L.right 1,a,L.left 1,b] <+ I ∨ [b,L.right 1,a,L.left 1] <+ I := by
    rcases L.outer_tunnel_clockwise ha hb with h | h
    · exact Or.inl (sublist_intervalList_of_clockwise _ _ (L.bump 2).1.2.1.symm (h.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
    · exact Or.inr (sublist_intervalList_of_clockwise _ _ (L.bump 2).1.2.1.symm (h.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  have hJ' := reverse_bump hJB
  have hK' := reverse_bump hKB
  have hfirst : ((V(J) ∪ V(K)) ∩ V(F.spoke 0)).Nonempty ∧
      Disjoint (V(J) ∪ V(K)) V(F.spoke 1) := by
    rcases hOrder with h | h
    · exact A.triangle_deleted_cross_outside_second_bump hC hs hL hno hnd
        hJ.symm hK hJ' hKB hJK hJ₃ hJ₄ hK₃ hK₄ h
    · rw [union_comm]
      exact A.triangle_deleted_cross_outside_second_bump hC hs hL hno hnd
        hK.symm hJ.symm hK' hJ' hJK.symm hK₃ hK₄ hJ₃ hJ₄ h
  have hthird : ((V(J) ∪ V(K)) ∩ V(F.spoke 2)).Nonempty := by
    rcases hOrder with h | h
    · exact A.triangle_deleted_cross_outside_second_bump_meets_third hC hs hL hno
        hJ' hKB hJK hfirst.2 hJ₂ hJ₃ hJ₄ hK₂ hK₃ hK₄ h
    · rw [union_comm]
      exact A.triangle_deleted_cross_outside_second_bump_meets_third hC hs hL hno
        hK' hJ' hJK.symm ((union_comm _ _) ▸ hfirst.2) hK₂ hK₃ hK₄ hJ₂ hJ₃ hJ₄ h
  refine A.no_triangle_deleted_exterior_tunnel_with_contacts hs hC hL hno hnd hK hJB hKB.2
    (L.middle_contact_of_second_strip_foot hb) hJK hJord
    (fun i hi h₁ => (hKord i hi h₁).mono_left sdiff_subset) hT hTclean hu hw hJT ha hfirst hthird ?_
  intro R D E' x y hR hRdis hRbar hD hE hDR hER hDC hEC hDF hEF hxJ hyK
  have order {a b c d : V} (h : [a,b,c,d] <+
      S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1) :
      S.Ω.IsClockwiseSeq [a,b,c,d,L.left 4,L.right 4] :=
    (L.second_exterior_order h).sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  rcases hOrder with h | h
  · exact hno (L.turtle_of_exterior_tunnel_hits_distinct hJ' hKB hJK hJ₄ hK₄ hR hRdis
      hRbar hxJ hyK hD hE hDR hER hDC hEC hDF hEF (order h))
  · exact hno (L.turtle_of_exterior_tunnel_hits_distinct hK' hJ' hJK.symm hK₄ hJ₄ hR
      ((union_comm _ _) ▸ hRdis)
      hRbar hyK hxJ hE hD hER hDR ((union_comm _ _) ▸ hEC) ((union_comm _ _) ▸ hDC) hEF hDF (order h))

/-- In triangle deletion, an exterior tunnel through the first bump
with legs ending on the two boundary arcs cannot survive. The released
path and the rerouted bump form a cross outside the second bump. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_tunnel_under_outer_bump
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path 1) X (L.left 1) p)
    (hm : IsGraphPathWithEnds (L.path 1) Y p q)
    (hq : IsGraphPathWithEnds (L.path 1) Z q (L.right 1))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q})
    (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path 1) ⊆ {x}) (hQ₂f : V(Q₂) ∩ V(L.path 1) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hQ₁ord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q₁) V(L.path i))
    (hQ₂ord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q₂) V(L.path i))
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : b ∈ S.Ω.interval (L.left 1) (L.left 2) ∪ S.Ω.interval (L.right 2) (L.right 1)) :
    False := by
  have hI := A.ordinary_bump_le_triangle_deleted hC hs hL (by decide : (1 : Fin 5) ≠ 0)
  obtain ⟨J,K,hJ,hK,hJK,hJv,hKv⟩ := L.tunnel_paths (by decide) hI hp hm hq hXY hYZ hXZ
    hQ₀ hQ₁ hQ₂ hQ₀f hQ₁f hQ₂f hQ₁d hQ₂d hx hy
  have hpI := hp.le.vertexSet_mono hp.right_mem
  have hqI := hq.le.vertexSet_mono hq.left_mem
  have hJT : V(J) ⊆ V(L.path 1) ∪ V(Q₀) := by
    rw [hJv]
    rintro z ((h | h) | h)
    · exact Or.inl (hp.le.vertexSet_mono h)
    · exact Or.inr h
    · exact Or.inl (hq.le.vertexSet_mono h)
  have hJB : IsBump S J (L.left 1) (L.right 1) := by
    refine ⟨⟨hJ.mono deleteEdges_le,(L.bump 1).1.2⟩,?_⟩
    rintro z ⟨hz,hzbar⟩
    rcases hJT hz with hi | hq
    · exact (L.bump 1).2 ⟨hi,hzbar⟩
    · by_cases e : z ∈ ({p,q} : Set V)
      · exact (L.bump 1).2 ⟨e.elim (fun e => e.symm ▸ hpI) (fun e => e.symm ▸ hqI),hzbar⟩
      · exact (disjoint_left.mp hQ₀f ⟨hq,e⟩ (Or.inl hzbar)).elim
  have hbbar := hb.elim (fun h => h.1.1) (fun h => h.1.1)
  have hne : a ≠ b := by
    have hOrder := L.outer_tunnel_clockwise ha hb
    rcases hOrder with h | h
    · intro e
      subst b
      exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp h.1).2).2).1 (by simp)
    · intro e
      subst b
      exact (List.nodup_cons.mp (List.nodup_cons.mp h.1).2).1 (by simp)
  have hKB : IsBump S K a b := by
    refine ⟨⟨hK.mono deleteEdges_le,hne,ha.1.1,hbbar⟩,?_⟩
    rintro z ⟨hz,hzbar⟩
    rcases hKv hz with (hz | hz) | hz
    · exact Or.inl (hQ₁bar ⟨hz,hzbar⟩)
    · rcases (L.bump 1).2 ⟨hm.le.vertexSet_mono hz.1,hzbar⟩ with e | e
      · exact (hz.2 (Or.inl (show z ∈ ({p} : Set V) from hXY ▸ ⟨e.symm ▸ hp.left_mem,hz.1⟩))).elim
      · exact (hz.2 (Or.inr (show z ∈ ({q} : Set V) from hYZ ▸ ⟨hz.1,e.symm ▸ hq.right_mem⟩))).elim
    · exact Or.inr (hQ₂bar ⟨hz,hzbar⟩)
  have hJord (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(J) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hiZ => ?_
    rcases hJT hz with h | h
    · exact disjoint_left.mp (L.disjoint hi₁.symm) h hiZ
    · by_cases e : z ∈ ({p,q} : Set V)
      · exact disjoint_left.mp (L.disjoint hi₁.symm)
          (e.elim (fun e => e.symm ▸ hpI) (fun e => e.symm ▸ hqI)) hiZ
      · exact disjoint_left.mp hQ₀f ⟨h,e⟩ (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hiZ⟩))
  have hKord (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(K) V(L.path i) :=
    (((hQ₁ord i hi hi₁).union_left ((L.disjoint hi₁.symm).mono_left (sdiff_subset.trans hm.le.vertexSet_mono))).union_left
      (hQ₂ord i hi hi₁)).mono_left hKv
  exact A.no_cross_from_outer_triangle_deleted_tunnel hs hC hL hno hnd hJ hK hJB hKB hJK
    hJord hKord hQ₀ hQ₀f hpI hqI hJT ha hb

/-- The corresponding tunnel through the last bump is excluded by
reversing the ordinary bumps and interchanging the crossing feet. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_tunnel_under_inner_bump
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path 4) X (L.left 4) p)
    (hm : IsGraphPathWithEnds (L.path 4) Y p q)
    (hq : IsGraphPathWithEnds (L.path 4) Z q (L.right 4))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q})
    (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path 4) ⊆ {x}) (hQ₂f : V(Q₂) ∩ V(L.path 4) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hQ₁ord : ∀ i, i ≠ 0 → i ≠ 4 → Disjoint V(Q₁) V(L.path i))
    (hQ₂ord : ∀ i, i ≠ 0 → i ≠ 4 → Disjoint V(Q₂) V(L.path i))
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (ha : a ∈ S.Ω.interval (L.left 4) (L.right 4))
    (hb : b ∈ S.Ω.interval (L.left 3) (L.left 4) ∪ S.Ω.interval (L.right 4) (L.right 3)) :
    False := by
  have hA : L.flip.path 0 = (A.flipArcs (by decide)).crossingBump :=
    L.flip_crossing.1.trans (hL.trans (flip_crossingBump A (by decide)).symm)
  have transport {P : Graph V E}
      (hP : ∀ i, i ≠ 0 → i ≠ 4 → Disjoint V(P) V(L.path i))
      (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(P) V(L.flip.path i) := by
    apply hP (Leap.mirror i)
    · intro h
      apply hi (Leap.mirror_injective (h.trans (show Leap.mirror (0 : Fin 5) = 0 from rfl).symm))
    · intro h
      apply hi₁ (Leap.mirror_injective (h.trans (show Leap.mirror (1 : Fin 5) = 4 from rfl).symm))
  exact (A.flipArcs (by decide)).no_triangle_deleted_tunnel_under_outer_bump hs hC hA hno hnd
    hq.symm hm.symm hp.symm ((inter_comm _ _).trans hYZ) ((inter_comm _ _).trans hXY) hXZ.symm
    hQ₀.symm hQ₁ hQ₂ (L.flip_ordinaryFrame.symm ▸ (pair_comm p q ▸ hQ₀f))
    hQ₁f hQ₂f hQ₁d hQ₂d (transport hQ₁ord) (transport hQ₂ord)
    hQ₁bar hQ₂bar (pair_comm p q ▸ hx) (pair_comm p q ▸ hy) ha
    (hb.elim Or.inr Or.inl)

private theorem Leap.coterminal_released_path (L : Leap S 4)
    {K B : Graph V E} {a b z : V} (hK : IsGraphPathWithEnds S.G K a b)
    (hB : IsGraphPathWithEnds (L.path 2) B b z)
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b}) (hKB : V(K) ∩ V(L.path 2) ⊆ {b})
    (hBbar : V(B) ∩ S.Ω.bar ⊆ {z})
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) (hz : z ∈ S.Ω.bar) :
    IsBump S (subgraphUnion S.G K B) a z := by
  have hB' := hB.mono (L.bump 2).1.1.le
  have hPath := hK.subgraphUnion hB'
    (subset_antisymm (fun _ h => hKB ⟨h.1,hB.le.vertexSet_mono h.2⟩)
      (singleton_subset_iff.mpr ⟨hK.right_mem,hB.left_mem⟩))
  refine ⟨⟨hPath,?_,ha.1.1,hz⟩,?_⟩
  · intro e
    have hz₂ : z ∈ V(L.path 2) := hB.le.vertexSet_mono hB.right_mem
    have hclk := nested_feet_order L (by decide : (1 : Fin 5) ≠ 0) (by decide : (1 : Fin 5) < 2)
    have hzi : z ∈ S.Ω.interval (L.left 1) (L.right 1) := by
      rcases (L.bump 2).2 ⟨hz₂,hz⟩ with rfl | rfl
      · exact S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
      · exact S.Ω.mem_interval_of_lt hclk (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    exact disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha (e.symm ▸ hzi)
  · rintro v ⟨h | h,hbar⟩
    · rcases hKbar ⟨h,hbar⟩ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hBbar ⟨hB.left_mem,hbar⟩)
    · exact Or.inr (hBbar ⟨h,hbar⟩)

private theorem Leap.coterminal_outer_cross_order (L : Leap S 4) {a : V}
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) :
    let I := [L.right 2] ++ S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 ++ [L.left 2]
    [L.right 2,L.right 1,a,L.left 1] <+ I ∧ [L.right 1,a,L.left 1,L.left 2] <+ I := by
  have hbase := L.outer_cross_to_second_feet_clockwise ha
  have hm : [L.right 1,a,L.left 1] <+
      S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 :=
    sublist_intervalList_of_clockwise _ _ (L.bump 2).1.2.1.symm (hbase.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  exact ⟨(List.Sublist.cons_cons _ hm).trans (List.prefix_append _ _).sublist,
    List.Sublist.cons _ (hm.append (List.Sublist.refl _))⟩

private theorem Leap.CircuitFrame.Arcs.coterminal_exterior_tunnel_cross_meets_spoke_zero
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hs : S.G.Simple) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {J K : Graph V E} {a b : V}
    (hJ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) J (L.left 1) (L.right 1))
    (hK : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) K a b)
    (hJB : IsBump S J (L.left 1) (L.right 1))
    (hJK : Disjoint V(J) V(K))
    (hJ₂ : Disjoint V(J) V(L.path 2)) (hJ₃ : Disjoint V(J) V(L.path 3))
    (hJ₄ : Disjoint V(J) V(L.path 4))
    (hK₃ : Disjoint V(K) V(L.path 3)) (hK₄ : Disjoint V(K) V(L.path 4))
    (hb : b ∈ V(L.path 2)) (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b})
    (hKB : V(K) ∩ V(L.path 2) ⊆ {b})
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) :
    ((V(J) ∪ V(K)) ∩ V(F.spoke 0)).Nonempty ∧
      Disjoint (V(J) ∪ V(K)) V(F.spoke 1) := by
  have hbase := L.outer_cross_to_second_feet_clockwise ha
  have hv₁ : L.right 1 ∈ S.Ω.interval (L.right 4) (L.left 4) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hbase
      (i₁ := 1) (i₂ := 6) (i₃ := 8) (by decide) (by decide) (by simp))
  have ha₄ : a ∈ S.Ω.interval (L.right 4) (L.left 4) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hbase
      (i₁ := 2) (i₂ := 6) (i₃ := 8) (by decide) (by decide) (by simp))
  have hNo : ∀ P a z, P ≤ S.G.deleteEdges E(F.cycle) → ¬ L.IsExposurePath P a z :=
    fun _ _ _ hP => A.no_exposure_after_triangle_deletion (by decide) hC hs hL hno (hnd L) hP
  have avoid {T : Graph V E} {x y : V}
      (hT : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T x y)
      (hx : x ∈ S.Ω.interval (L.right 4) (L.left 4))
      (hd : Disjoint V(T) V(L.path 4)) :
      Disjoint V(T) V(F.spoke 1) := by
    refine disjoint_left.mpr fun w hw hws => ?_
    obtain ⟨D,hD,_,hDp⟩ := hT.exists_subpath hT.left_mem hw
    exact A.no_triangle_deleted_path_across_ordinary_bump (by decide) hC hs hL hnd hno hNo
      (by decide : (4 : Fin 5) ≠ 0) hDp (hd.mono_left hD.vertexSet_mono) (Or.inr hx) (Or.inl hws)
  have hJsp := avoid hJ.symm hv₁ hJ₄
  have hKsp := avoid hK ha₄ hK₄
  refine ⟨not_disjoint_iff_nonempty_inter.mp ?_,hJsp.union_left hKsp⟩
  intro hd
  have cover := triangle_crossing_cover A hC hL
  have hJ₀ : Disjoint V(J) V(L.path 0) := cover ▸ (hd.mono_left subset_union_left).union_right hJsp
  have hK₀ : Disjoint V(K) V(L.path 0) := cover ▸ (hd.mono_left subset_union_right).union_right hKsp
  have hz := (crossing_feet_on_sides L (by decide : (2 : Fin 5) ≠ 0)).1
  obtain ⟨hClockR,hClockL⟩ := L.coterminal_outer_cross_order ha
  by_cases er : b = L.right 2
  · subst b
    have hUne : a ≠ L.right 2 := fun e => (List.nodup_cons.mp hbase.1).1 (e ▸ (by simp))
    have hK' : IsBump S K (L.right 2) a := reverse_bump
      ⟨⟨hK.mono deleteEdges_le,hUne,ha.1.1,(L.bump 2).1.2.2.2⟩,hKbar⟩
    exact hno (obstruction_of_cross_outside_second_bump_closed (L.bump 0) hz
      (L.disjoint (by decide : (0 : Fin 5) ≠ 2))
      (L.disjoint (by decide : (0 : Fin 5) ≠ 3))
      (L.disjoint (by decide : (0 : Fin 5) ≠ 4))
      hK' (reverse_bump hJB) hJK.symm hK₀ hJ₀ hK₃ hK₄ hJ₃ hJ₄ hClockR)
  obtain ⟨X,Y,hX,_,hXp,hYp,_,hXY,_⟩ := (L.bump 2).1.1.exists_split_at hb
  have hXbar : V(X) ∩ S.Ω.bar ⊆ {L.left 2} := by
    rintro z ⟨hz,hzbar⟩
    rcases (L.bump 2).2 ⟨hX.vertexSet_mono hz,hzbar⟩ with h | rfl
    · exact h
    · exact (er (show L.right 2 ∈ ({b} : Set V) from hXY ▸ ⟨hz,hYp.right_mem⟩).symm).elim
  have hK' := L.coterminal_released_path (hK.mono deleteEdges_le) hXp.symm hKbar hKB
    hXbar ha (L.bump 2).1.2.2.1
  have hJX := hJ₂.mono_right hX.vertexSet_mono
  have hK'₀ := hK₀.union_left ((L.disjoint (by decide : (2 : Fin 5) ≠ 0)).mono_left hX.vertexSet_mono)
  have hK'₃ := hK₃.union_left ((L.disjoint (by decide : (2 : Fin 5) ≠ 3)).mono_left hX.vertexSet_mono)
  have hK'₄ := hK₄.union_left ((L.disjoint (by decide : (2 : Fin 5) ≠ 4)).mono_left hX.vertexSet_mono)
  exact hno (obstruction_of_cross_outside_second_bump_closed (L.bump 0) hz
    (L.disjoint (by decide : (0 : Fin 5) ≠ 2))
    (L.disjoint (by decide : (0 : Fin 5) ≠ 3))
    (L.disjoint (by decide : (0 : Fin 5) ≠ 4))
    (reverse_bump hJB) hK' (hJK.union_right hJX) hJ₀ hK'₀ hJ₃ hJ₄ hK'₃ hK'₄ hClockL)

private theorem Leap.CircuitFrame.Arcs.extend_third_tip_path_to_right_foot
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs) (hC : IsTriangle S.G F.cycle)
    {D : Graph V E} {z : V} (hD : IsGraphPathWithEnds S.G D (F.tip 2) z)
    (hz : z ∈ S.Ω.bar) (hzr : z ≠ L.right 0) (hDbar : V(D) ∩ S.Ω.bar ⊆ {z})
    (hDR : Disjoint V(D) V(F.spoke 1)) :
    ∃ H, IsBump S H (L.right 0) z ∧ V(H) = V(F.spoke 1) ∪ V(D) := by
  have hY : IsGraphPathWithEnds S.G (F.spoke 1) (L.right 0) (F.tip 1) := by
    rw [← F.root_one]
    exact (F.path 1).1
  have hAr : V(A.right) ⊆ V(F.spoke 1) ∪ V(D) := by
    intro w hw
    have hf := A.right_path.le.vertexSet_mono hw
    rw [triangle_vertices_eq_tips hC] at hf
    rcases hf with rfl | rfl | rfl
    · exact (A.first_tip_not_mem_right hw).elim
    · exact Or.inl hY.right_mem
    · exact Or.inr hD.left_mem
  let J := subgraphUnion S.G (F.spoke 1) A.right
  have hJ : IsGraphPathWithEnds S.G J (L.right 0) (F.tip 2) := hY.subgraphUnion
    (A.right_path.mono F.circuit.1)
    (subset_antisymm (fun _ h => (F.path 1).eq_right_of_mem_Y h.1 (A.right_path.le.vertexSet_mono h.2))
      (singleton_subset_iff.mpr ⟨hY.right_mem,A.right_path.left_mem⟩))
  let H := subgraphUnion S.G J D
  have hH : IsGraphPathWithEnds S.G H (L.right 0) z := hJ.subgraphUnion hD
    (subset_antisymm (fun _ h => (show _ ∈ V(F.spoke 1) ∨ _ ∈ V(A.right) from h.1).elim
      (fun h' => (disjoint_left.mp hDR h.2 h').elim) (fun h' => by
        have hV := A.right_path.le.vertexSet_mono h'
        rw [triangle_vertices_eq_tips hC] at hV
        rcases hV with rfl | rfl | rfl
        · exact (A.first_tip_not_mem_right h').elim
        · exact (disjoint_left.mp hDR h.2 hY.right_mem).elim
        · exact rfl))
      (singleton_subset_iff.mpr ⟨hJ.right_mem,hD.left_mem⟩))
  have hHs' : V(H) = V(F.spoke 1) ∪ V(D) := by
    refine subset_antisymm ?_ ?_
    · exact union_subset (union_subset subset_union_left hAr) subset_union_right
    · exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  refine ⟨H,⟨⟨hH,hzr.symm,(L.bump 0).1.2.2.2,hz⟩,?_⟩,hHs'⟩
  rintro x ⟨hx,hbar⟩
  rw [hHs'] at hx
  rcases hx with h | h
  · exact Or.inl (((F.path 1).eq_left_of_mem_X h (Or.inl hbar)).trans F.root_one)
  · exact Or.inr (hDbar ⟨h,hbar⟩)

private theorem Leap.separated_doublecross_of_coterminal_outer_stub
    (L : Leap S 4) {J K B H T : Graph V E} {a b w z t : V}
    (hJ : IsBump S J (L.left 1) (L.right 1))
    (hK : IsGraphPathWithEnds S.G K a b)
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b}) (hKB : V(K) ∩ V(L.path 2) ⊆ {b})
    (hB : IsGraphPathWithEnds (L.path 2) B b w)
    (hBbar : V(B) ∩ S.Ω.bar ⊆ {w})
    (hH : IsBump S H (L.right 0) z)
    (hT : IsGraphPathWithEnds (L.path 2) T b t)
    (hTB : V(T) ∩ V(B) ⊆ {b}) (hTH : V(T) ∩ V(H) ⊆ {t})
    (hJK : Disjoint V(J) V(K)) (hJH : Disjoint V(J) V(H)) (hKH : Disjoint V(K) V(H))
    (hJ₂ : Disjoint V(J) V(L.path 2)) (hBH : Disjoint V(B) V(H))
    (hJ₄ : Disjoint V(J) V(L.path 4)) (hK₄ : Disjoint V(K) V(L.path 4))
    (hH₄ : Disjoint V(H) V(L.path 4))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hside : (w = L.right 2 ∧ z ∈ S.Ω.interval (L.left 1) (L.left 4) ∧
        (t = L.left 2 ∨ t ∈ V(H))) ∨
      (w = L.left 2 ∧ z ∈ S.Ω.interval (L.right 4) (L.right 1) ∧
        (t = L.right 2 ∨ t ∈ V(H)))) : HasSeparatedDoublecross S := by
  let P := subgraphUnion S.G K B
  have hBase := L.outer_cross_to_second_feet_clockwise ha
  have hPJ : Disjoint V(P) V(J) := hJK.symm.union_left (hJ₂.symm.mono_left hB.le.vertexSet_mono)
  have hP₄ : Disjoint V(P) V(L.path 4) :=
    hK₄.union_left ((L.disjoint (by decide : (2 : Fin 5) ≠ 4)).mono_left hB.le.vertexSet_mono)
  have hPH : Disjoint V(P) V(H) := hKH.union_left hBH
  have hTP : Disjoint (V(T) \ {b,t}) V(P) := Set.disjoint_left.mpr fun x hx hxP => by
    rcases hxP with h | h
    · exact hx.2 (Or.inl (hKB ⟨h,hT.le.vertexSet_mono hx.1⟩))
    · exact hx.2 (Or.inl (hTB ⟨hx.1,h⟩))
  have hTJ : Disjoint (V(T) \ {b,t}) V(J) := hJ₂.symm.mono_left
    (sdiff_subset.trans hT.le.vertexSet_mono)
  have hT₄ : Disjoint (V(T) \ {b,t}) V(L.path 4) :=
    (L.disjoint (by decide : (2 : Fin 5) ≠ 4)).mono_left (sdiff_subset.trans hT.le.vertexSet_mono)
  have hTH' : Disjoint (V(T) \ {b,t}) V(H) :=
    Set.disjoint_left.mpr fun z hz hh => hz.2 (Or.inr (hTH ⟨hz.1,hh⟩))
  have hbP : b ∈ V(P) := Or.inl hK.right_mem
  have b_ne {z : V} (hz : z ∉ V(L.path 2)) : b ≠ z :=
    fun e => hz (e ▸ hB.le.vertexSet_mono hB.left_mem)
  have t_ne {z : V} (hz : z ∉ V(L.path 2)) : t ≠ z :=
    fun e => hz (e ▸ hT.le.vertexSet_mono hT.right_mem)
  have hl₁ : L.left 1 ∉ V(L.path 2) :=
    disjoint_left.mp (L.disjoint (by decide : (1 : Fin 5) ≠ 2)) (L.bump 1).1.1.left_mem
  have hr₁ : L.right 1 ∉ V(L.path 2) :=
    disjoint_left.mp (L.disjoint (by decide : (1 : Fin 5) ≠ 2)) (L.bump 1).1.1.right_mem
  have hl₄ : L.left 4 ∉ V(L.path 2) :=
    disjoint_left.mp (L.disjoint (by decide : (4 : Fin 5) ≠ 2)) (L.bump 4).1.1.left_mem
  have hr₄ : L.right 4 ∉ V(L.path 2) :=
    disjoint_left.mp (L.disjoint (by decide : (4 : Fin 5) ≠ 2)) (L.bump 4).1.1.right_mem
  have hr₀ : L.right 0 ∉ V(L.path 2) :=
    disjoint_left.mp (L.disjoint (by decide : (0 : Fin 5) ≠ 2)) (L.bump 0).1.1.right_mem
  have ha₂ : a ∉ V(L.path 2) := by
    intro h
    have hz := (L.bump 2).2 ⟨h,ha.1.1⟩
    rcases hz with h | h
    · exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hBase.1).2).2).1 (h ▸ (by simp))
    · exact (List.nodup_cons.mp hBase.1).1 (h.symm ▸ (by simp))
  have hT' := hT.mono (L.bump 2).1.1.le
  rcases hside with ⟨rfl,hz,ht⟩ | ⟨rfl,hz,ht⟩
  · have hP : IsBump S P a (L.right 2) :=
      L.coterminal_released_path hK hB hKbar hKB hBbar ha (L.bump 2).1.2.2.2
    have h : S.Ω.IsClockwiseSeq [L.right 2,L.right 1,a,L.left 1,L.left 4,L.right 0,L.right 4] :=
      hBase.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    have ord := clockwise_insert_between S.Ω (L := [L.right 2,L.right 1,a])
      (M := [L.right 0,L.right 4]) h hz
    have ht' : t ∈ V(H) ∪ closedSocietyInterval S.Ω (L.left 1) (L.left 4) := by
      rcases ht with rfl | ht
      · exact Or.inr (Or.inr (S.Ω.mem_interval_of_lt hBase
          (i₁ := 3) (i₂ := 4) (i₃ := 6) (by decide) (by decide) (by simp)))
      · exact Or.inl ht
    exact separated_doublecross_of_free_connector (Or.inl rfl) ord (reverse_bump hP)
      (reverse_bump hJ) (reverse_bump hH) (L.bump 4) hPJ hPH hP₄ hJH hJ₄ hH₄ hT'
      ⟨Or.inl hbP,fun e => e.elim (b_ne hr₁) (fun e => e.elim (b_ne ha₂) (b_ne hr₄))⟩
      ⟨ht',fun e => e.elim (t_ne hl₁) (fun e => e.elim (t_ne hr₀) (t_ne hl₄))⟩
      hTP hTJ hTH' hT₄
  · have hP : IsBump S P a (L.left 2) :=
      L.coterminal_released_path hK hB hKbar hKB hBbar ha (L.bump 2).1.2.2.1
    have hh : S.Ω.IsClockwiseSeq [L.right 1,a,L.left 1,L.left 2,L.left 4,L.right 0,L.right 4] :=
      hBase.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    have hrev := clockwise_reverse S.Ω hh
    have h : S.Ω.reverse.IsClockwiseSeq
        [L.left 2,L.left 1,a,L.right 1,L.right 4,L.right 0,L.left 4] :=
      (show S.Ω.reverse.IsClockwiseSeq ([L.right 4,L.right 0,L.left 4] ++
        [L.left 2,L.left 1,a,L.right 1]) from hrev).append_comm
    have hreverse (x y : V) : S.Ω.reverse.interval x y = S.Ω.interval y x :=
      GraphMinor.GM14.interval_reverse S.Ω x y
    have hz' : z ∈ S.Ω.reverse.interval (L.right 1) (L.right 4) := by rwa [hreverse]
    have ord := clockwise_insert_between S.Ω.reverse (L := [L.left 2,L.left 1,a])
      (M := [L.right 0,L.left 4]) h hz'
    have ht' : t ∈ V(H) ∪ closedSocietyInterval S.Ω.reverse (L.right 1) (L.right 4) := by
      rcases ht with rfl | ht
      · right
        right
        rw [hreverse]
        exact S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hBase
          (i₁ := 0) (i₂ := 1) (i₃ := 8) (by decide) (by decide) (by simp))
      · exact Or.inl ht
    exact separated_doublecross_of_free_connector (Or.inr rfl) ord (reverse_bump hP)
      hJ (reverse_bump hH) (reverse_bump (L.bump 4)) hPJ hPH hP₄ hJH hJ₄ hH₄ hT'
      ⟨Or.inl hbP,fun e => e.elim (b_ne hl₁) (fun e => e.elim (b_ne ha₂) (b_ne hl₄))⟩
      ⟨ht',fun e => e.elim (t_ne hr₁) (fun e => e.elim (t_ne hr₀) (t_ne hr₄))⟩
      hTP hTJ hTH' hT₄

private theorem Leap.sections_to_both_feet (L : Leap S 4) {i : Fin 5} {b : V}
    (hb : b ∈ V(L.path i)) :
    ∃ X Y, IsGraphPathWithEnds (L.path i) X b (L.left i) ∧
      IsGraphPathWithEnds (L.path i) Y b (L.right i) ∧ V(X) ∩ V(Y) = {b} ∧
      (b ≠ L.right i → V(X) ∩ S.Ω.bar ⊆ {L.left i}) ∧
      (b ≠ L.left i → V(Y) ∩ S.Ω.bar ⊆ {L.right i}) := by
  obtain ⟨X,Y,hX,hY,hXp,hYp,_,hXY,_⟩ := (L.bump i).1.1.exists_split_at hb
  refine ⟨X,Y,hXp.symm,hYp,hXY,?_,?_⟩
  · rintro hne x ⟨hx,hxbar⟩
    rcases (L.bump i).2 ⟨hX.vertexSet_mono hx,hxbar⟩ with h | rfl
    · exact h
    · exact (hne (show L.right i ∈ ({b} : Set V) from hXY ▸ ⟨hx,hYp.right_mem⟩).symm).elim
  · rintro hne x ⟨hx,hxbar⟩
    rcases (L.bump i).2 ⟨hY.vertexSet_mono hx,hxbar⟩ with rfl | h
    · exact (hne (show L.left i ∈ ({b} : Set V) from hXY ▸ ⟨hXp.left_mem,hx⟩).symm).elim
    · exact h

private theorem Leap.CircuitFrame.Arcs.extend_third_tip_to_foot_through_stub
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    {i : Fin 5} (hi : i ≠ 0) {B : Graph V E} {z : V}
    (hB : IsGraphPathWithEnds (L.path i) B (F.root 2) z)
    (hz : z ∈ S.Ω.bar) (hzr : z ≠ L.right 0) (hBbar : V(B) ∩ S.Ω.bar ⊆ {z}) :
    ∃ H, IsBump S H (L.right 0) z ∧ V(H) = (V(F.spoke 1) ∪ V(F.spoke 2)) ∪ V(B) := by
  let D := subgraphUnion S.G (F.spoke 2) B
  have hD : IsGraphPathWithEnds S.G D (F.tip 2) z :=
    (F.path 2).1.symm.subgraphUnion (hB.mono (L.bump i).1.1.le)
      (subset_antisymm (fun _ h => (F.path 2).eq_left_of_mem_X h.1
        (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hB.le.vertexSet_mono h.2⟩)))
        (singleton_subset_iff.mpr ⟨(F.path 2).1.left_mem,hB.left_mem⟩))
  have hDbar : V(D) ∩ S.Ω.bar ⊆ {z} := by
    rintro x ⟨hx | hx,hxbar⟩
    · have e := (F.path 2).eq_left_of_mem_X hx (Or.inl hxbar)
      exact hBbar ⟨e.symm ▸ hB.left_mem,hxbar⟩
    · exact hBbar ⟨hx,hxbar⟩
  have hDR : Disjoint V(D) V(F.spoke 1) :=
    (F.disjoint (by decide : (2 : Fin 3) ≠ 1)).union_left
      (((L.disjoint hi).mono_left hB.le.vertexSet_mono).mono_right
        ((triangle_crossing_cover A hC hL).symm ▸ subset_union_right))
  obtain ⟨H,hH,hHv⟩ := A.extend_third_tip_path_to_right_foot hC hD hz hzr hDbar hDR
  exact ⟨H,hH,hHv.trans (union_assoc _ _ _).symm⟩

private theorem Leap.CircuitFrame.spoke_meets_bump_only_at_root {L : Leap S 4}
    (F : L.CircuitFrame) (i : Fin 3) {j : Fin 5} (hj : j ≠ 0) :
    V(F.spoke i) ∩ V(L.path j) ⊆ {F.root i} :=
  fun _ h => (F.path i).eq_left_of_mem_X h.1 (Or.inr (mem_iUnion.mpr ⟨⟨j,hj⟩,h.2⟩))

private theorem Leap.CircuitFrame.Arcs.coterminal_outer_cross_obstruction_of_root_on_second
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    {J K : Graph V E} {a b : V}
    (hJ : IsBump S J (L.left 1) (L.right 1)) (hK : IsGraphPathWithEnds S.G K a b)
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b}) (hKB : V(K) ∩ V(L.path 2) ⊆ {b})
    (hb : b ∈ V(L.path 2)) (hr : F.root 2 ∈ V(L.path 2))
    (hJK : Disjoint V(J) V(K))
    (hJ₂ : Disjoint V(J) V(L.path 2)) (hJ₄ : Disjoint V(J) V(L.path 4))
    (hK₄ : Disjoint V(K) V(L.path 4))
    (hR₁ : Disjoint (V(J) ∪ V(K)) V(F.spoke 1))
    (hR₂ : Disjoint (V(J) ∪ V(K)) V(F.spoke 2))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) : HasSeparatedDoublecross S := by
  have hne : b ≠ F.root 2 := fun e =>
    disjoint_left.mp hR₂ (Or.inr hK.right_mem) (e.symm ▸ (F.path 2).1.left_mem)
  obtain ⟨B,E',T,w,z,hwz,hB,hE,hT,hBE,hTB,hTE⟩ :=
    path_sections_at_distinct_vertices (L.bump 2).1.1 hb hr hne
  have hBbar : V(B) ∩ S.Ω.bar ⊆ {w} := by
    rintro x ⟨hx,hxbar⟩
    rcases (L.bump 2).2 ⟨hB.le.vertexSet_mono hx,hxbar⟩ with h | h
    · rcases hwz with ⟨hw,_⟩ | ⟨_,hz⟩
      · exact h.trans hw.symm
      · exact (disjoint_left.mp hBE hx ((h.trans hz.symm).symm ▸ hE.right_mem)).elim
    · rcases hwz with ⟨_,hz⟩ | ⟨hw,_⟩
      · exact (disjoint_left.mp hBE hx ((h.trans hz.symm).symm ▸ hE.right_mem)).elim
      · exact h.trans hw.symm
  have hEbar : V(E') ∩ S.Ω.bar ⊆ {z} := by
    rintro x ⟨hx,hxbar⟩
    rcases (L.bump 2).2 ⟨hE.le.vertexSet_mono hx,hxbar⟩ with h | h
    · rcases hwz with ⟨hw,_⟩ | ⟨_,hz⟩
      · exact (disjoint_left.mp hBE ((h.trans hw.symm).symm ▸ hB.right_mem) hx).elim
      · exact h.trans hz.symm
    · rcases hwz with ⟨_,hz⟩ | ⟨hw,_⟩
      · exact h.trans hz.symm
      · exact (disjoint_left.mp hBE ((h.trans hw.symm).symm ▸ hB.right_mem) hx).elim
  have hzbar : z ∈ S.Ω.bar :=
    hwz.elim (fun h => h.2.symm ▸ (L.bump 2).1.2.2.2) (fun h => h.2.symm ▸ (L.bump 2).1.2.2.1)
  have hzr : z ≠ L.right 0 := fun e =>
    disjoint_left.mp (L.disjoint (by decide : (2 : Fin 5) ≠ 0)) (hE.le.vertexSet_mono hE.right_mem)
      (e.symm ▸ (L.bump 0).1.1.right_mem)
  obtain ⟨H,hH,hHv⟩ := A.extend_third_tip_to_foot_through_stub hC hL (by decide) hE hzbar hzr hEbar
  have hJH : Disjoint V(J) V(H) := hHv ▸ (((hR₁.mono_left subset_union_left).union_right
    (hR₂.mono_left subset_union_left)).union_right (hJ₂.mono_right hE.le.vertexSet_mono))
  have hKE : Disjoint V(K) V(E') := Set.disjoint_left.mpr fun x hx he =>
    disjoint_left.mp hBE hB.left_mem (hKB ⟨hx,hE.le.vertexSet_mono he⟩ ▸ he)
  have hKH : Disjoint V(K) V(H) := hHv ▸ (((hR₁.mono_left subset_union_right).union_right
    (hR₂.mono_left subset_union_right)).union_right hKE)
  have hR₁ord {i : Fin 5} (hi : i ≠ 0) : Disjoint V(F.spoke 1) V(L.path i) :=
    (L.disjoint hi.symm).mono_left ((triangle_crossing_cover A hC hL).symm ▸ subset_union_right)
  have hH₄ : Disjoint V(H) V(L.path 4) := by
    rw [hHv]
    refine ((hR₁ord (by decide : (4 : Fin 5) ≠ 0)).union_left ?_).union_left
      ((L.disjoint (by decide : (2 : Fin 5) ≠ 4)).mono_left hE.le.vertexSet_mono)
    exact Set.disjoint_left.mpr fun x hx h4 =>
      disjoint_left.mp (L.disjoint (by decide : (2 : Fin 5) ≠ 4)) hr
        ((show x = F.root 2 from F.spoke_meets_bump_only_at_root 2
          (by decide : (4 : Fin 5) ≠ 0) ⟨hx,h4⟩) ▸ h4)
  have hBH : Disjoint V(B) V(H) := by
    rw [hHv]
    refine (((hR₁ord (by decide : (2 : Fin 5) ≠ 0)).symm.mono_left
      hB.le.vertexSet_mono).union_right ?_).union_right hBE
    exact Set.disjoint_left.mpr fun x hx h2 =>
      disjoint_left.mp hBE ((F.spoke_meets_bump_only_at_root 2 (by decide : (2 : Fin 5) ≠ 0)
        ⟨h2,hB.le.vertexSet_mono hx⟩ : x = F.root 2) ▸ hx) hE.left_mem
  have hTH : V(T) ∩ V(H) ⊆ {F.root 2} := by
    rw [hHv]
    rintro x ⟨hx,(hs | hs) | hs⟩
    · exact (disjoint_left.mp (hR₁ord (by decide : (2 : Fin 5) ≠ 0)) hs (hT.le.vertexSet_mono hx)).elim
    · exact F.spoke_meets_bump_only_at_root 2 (by decide : (2 : Fin 5) ≠ 0) ⟨hs,hT.le.vertexSet_mono hx⟩
    · exact hTE ⟨hx,hs⟩
  have hrH : F.root 2 ∈ V(H) := hHv.symm ▸ Or.inl (Or.inr (F.path 2).1.left_mem)
  have hSide : (w = L.right 2 ∧ z ∈ S.Ω.interval (L.left 1) (L.left 4) ∧
      (F.root 2 = L.left 2 ∨ F.root 2 ∈ V(H))) ∨
    (w = L.left 2 ∧ z ∈ S.Ω.interval (L.right 4) (L.right 1) ∧
      (F.root 2 = L.right 2 ∨ F.root 2 ∈ V(H))) := by
    have hBase := L.outer_cross_to_second_feet_clockwise ha
    rcases hwz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hBase
        (i₁ := 0) (i₂ := 1) (i₃ := 8) (by decide) (by decide) (by simp)),Or.inr hrH⟩
    · exact Or.inl ⟨rfl,S.Ω.mem_interval_of_lt hBase (i₁ := 3) (i₂ := 4) (i₃ := 6)
        (by decide) (by decide) (by simp),Or.inr hrH⟩
  exact L.separated_doublecross_of_coterminal_outer_stub hJ hK hKbar hKB hB hBbar
    hH hT hTB hTH hJK hJH hKH hJ₂ hBH hJ₄ hK₄ hH₄ ha hSide

private theorem Leap.coterminal_outer_cross_extension (L : Leap S 4)
    {K : Graph V E} {a b : V} (hK : IsGraphPathWithEnds S.G K a b)
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b}) (hKB : V(K) ∩ V(L.path 2) ⊆ {b})
    (hb : b ∈ V(L.path 2)) (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) :
    ∃ P w, IsBump S P a w ∧ (w = L.right 2 ∨ w = L.left 2) ∧
      K ≤ P ∧ V(P) ⊆ V(K) ∪ V(L.path 2) := by
  obtain ⟨X,Y,hX,hY,_,hXbar,hYbar⟩ := L.sections_to_both_feet hb
  have build {Z : Graph V E} {w : V} (hZ : IsGraphPathWithEnds (L.path 2) Z b w)
      (hw : w ∈ S.Ω.bar) (he : w = L.right 2 ∨ w = L.left 2)
      (hZv : V(Z) ∩ S.Ω.bar ⊆ {w}) :
      ∃ P w, IsBump S P a w ∧ (w = L.right 2 ∨ w = L.left 2) ∧ K ≤ P ∧
        V(P) ⊆ V(K) ∪ V(L.path 2) :=
    ⟨subgraphUnion S.G K Z,w,L.coterminal_released_path hK hZ hKbar hKB hZv ha hw,he,
      le_subgraphUnion_left hK.le (hZ.le.trans (L.bump 2).1.1.le),
      union_subset_union subset_rfl hZ.le.vertexSet_mono⟩
  by_cases er : b = L.right 2
  · exact build hY (L.bump 2).1.2.2.2 (Or.inl rfl)
      (hYbar (er.trans_ne (L.bump 2).1.2.1.symm))
  · exact build hX (L.bump 2).1.2.2.1 (Or.inr rfl) (hXbar er)

private theorem Leap.CircuitFrame.Arcs.coterminal_outer_cross_obstruction_of_boundary_root
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    {J K : Graph V E} {a b : V}
    (hJ : IsBump S J (L.left 1) (L.right 1)) (hK : IsGraphPathWithEnds S.G K a b)
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b}) (hKB : V(K) ∩ V(L.path 2) ⊆ {b})
    (hb : b ∈ V(L.path 2))
    (hRoot : F.root 2 ∈ L.middleBoundary 1 (Fin.last 4)) (hRoot₂ : F.root 2 ∉ V(L.path 2))
    (hJK : Disjoint V(J) V(K))
    (hJ₂ : Disjoint V(J) V(L.path 2)) (hJ₃ : Disjoint V(J) V(L.path 3))
    (hJ₄ : Disjoint V(J) V(L.path 4))
    (hK₃ : Disjoint V(K) V(L.path 3)) (hK₄ : Disjoint V(K) V(L.path 4))
    (hR₁ : Disjoint (V(J) ∪ V(K)) V(F.spoke 1))
    (hR₂ : Disjoint (V(J) ∪ V(K)) V(F.spoke 2))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) : HasSocietyObstruction S := by
  let z := F.root 2
  let r := L.right 0
  have hz := L.middle_boundary_not_mem_extremes (by decide : (0 : Fin 5) < 1)
    (by decide : (1 : Fin 5) < Fin.last 4) hRoot
  have hzr : z ≠ r := fun e => hz.2.1 ((show L.right 0 = F.root 2 from e.symm) ▸ (L.bump 0).1.1.right_mem)
  obtain ⟨H,hH,hHv⟩ := A.extend_third_tip_path_to_right_foot hC (F.path 2).1.symm hz.1 hzr
    (fun _ h => (F.path 2).eq_left_of_mem_X h.1 (Or.inl h.2)) (F.disjoint (by decide : (2 : Fin 3) ≠ 1))
  have hR₁ord {i : Fin 5} (hi : i ≠ 0) : Disjoint V(F.spoke 1) V(L.path i) :=
    (L.disjoint hi.symm).mono_left ((triangle_crossing_cover A hC hL).symm ▸ subset_union_right)
  have hHord {i : Fin 5} (hi : i ≠ 0) (hzi : z ∉ V(L.path i)) : Disjoint V(H) V(L.path i) := by
    rw [hHv]
    apply (hR₁ord hi).union_left
    exact Set.disjoint_left.mpr fun x hx hI =>
      hzi ((show x = z from F.spoke_meets_bump_only_at_root 2 hi ⟨hx,hI⟩) ▸ hI)
  have hH₂ := hHord (i := 2) (by decide) hRoot₂
  have hH₄ := hHord (i := 4) (by decide) hz.2.2.2
  have hJH : Disjoint V(J) V(H) := hHv ▸ ((hR₁.mono_left subset_union_left).union_right
    (hR₂.mono_left subset_union_left))
  have hKH : Disjoint V(K) V(H) := hHv ▸ ((hR₁.mono_left subset_union_right).union_right
    (hR₂.mono_left subset_union_right))
  obtain ⟨P,w,hP,hw,_,hPv⟩ := L.coterminal_outer_cross_extension hK hKbar hKB hb ha
  have hJP : Disjoint V(J) V(P) := (hJK.union_right hJ₂).mono_right hPv
  have hPH : Disjoint V(P) V(H) := (hKH.union_left hH₂.symm).mono_left hPv
  have hP₃ : Disjoint V(P) V(L.path 3) :=
    (hK₃.union_left (L.disjoint (by decide : (2 : Fin 5) ≠ 3))).mono_left hPv
  have hP₄ : Disjoint V(P) V(L.path 4) :=
    (hK₄.union_left (L.disjoint (by decide : (2 : Fin 5) ≠ 4))).mono_left hPv
  have hConn : Disjoint (V(L.path 3) \ {L.left 3,L.right 3}) V(H) := by
    rw [hHv]
    refine ((hR₁ord (by decide : (3 : Fin 5) ≠ 0)).symm.mono_left sdiff_subset).union_right ?_
    refine Set.disjoint_left.mpr fun x hx hx₃ => ?_
    have e := F.spoke_meets_bump_only_at_root 2 (by decide : (3 : Fin 5) ≠ 0) ⟨hx₃,hx.1⟩
    exact hx.2 ((L.bump 3).2 ⟨hx.1,e.symm ▸ hz.1⟩)
  have hl₃ : L.left 3 ≠ r := by
    intro e
    have h : L.left 3 ∈ V(L.path 0) := by rw [e]; exact (L.bump 0).1.1.right_mem
    exact disjoint_left.mp (L.disjoint (by decide : (3 : Fin 5) ≠ 0)) (L.bump 3).1.1.left_mem h
  have hr₃ : L.right 3 ≠ r := by
    intro e
    have h : L.right 3 ∈ V(L.path 0) := by rw [e]; exact (L.bump 0).1.1.right_mem
    exact disjoint_left.mp (L.disjoint (by decide : (3 : Fin 5) ≠ 0)) (L.bump 3).1.1.right_mem h
  have hBase : S.Ω.IsClockwiseSeq [L.right 2,L.left 2,L.left 3,L.left 4,r,L.right 4,L.right 3] :=
    (show S.Ω.IsClockwiseSeq ([L.left 2,L.left 3,L.left 4,r,L.right 4,L.right 3] ++ [L.right 2]) from
      clockwise_map_of_increasing L.clockwise (I := [2,3,4,5,6,7,8]) (by decide)).append_comm
  have solve {P Q : Graph V E} {a b c d : V}
      (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
      (hPH : Disjoint V(P) V(H)) (hQH : Disjoint V(Q) V(H))
      (hP₃ : Disjoint V(P) V(L.path 3)) (hQ₃ : Disjoint V(Q) V(L.path 3))
      (hP₄ : Disjoint V(P) V(L.path 4)) (hQ₄ : Disjoint V(Q) V(L.path 4))
      (ho : [a,b,c,d] <+ [L.right 2] ++ S.Ω.intervalList (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 ++ [L.left 2]) :
      HasSocietyObstruction S := by
    by_cases hOut : z ∈ S.Ω.interval (L.right 2) (L.left 2)
    · have hz₃ : z ∉ V(L.path 3) := fun h =>
        let hn := L.no_middle_bump_foot_in_second_exterior (by decide : (1 : Fin 5) < 3)
          (by decide : (3 : Fin 5) < Fin.last 4) hOut
        ((L.bump 3).2 ⟨h,hz.1⟩).elim hn.1 hn.2
      exact obstruction_of_cross_outside_second_bump_closed (reverse_bump hH) hOut hH₂
        (hHord (by decide) hz₃) hH₄ hP hQ hPQ hPH hQH hP₃ hP₄ hQ₃ hQ₄ ho
    · have ordered {W : List V} (hW : S.Ω.IsClockwiseSeq (L.right 2 :: L.left 2 :: W)) :
          S.Ω.IsClockwiseSeq ([a,b,c,d] ++ W) :=
        (clockwise_refine_interval S.Ω (L.bump 2).1.2.2.2 (L.bump 2).1.2.2.1 hW).sublist
          (ho.append (List.Sublist.refl W))
      have hc := ordered hBase
      have hZ : S.Ω.IsClockwiseSeq [a,b,c,d,z,L.left 4,r,L.right 4] ∨
          S.Ω.IsClockwiseSeq [a,b,c,d,L.left 4,r,L.right 4,z] := by
        rcases L.middle_foot_after_outer_bump hRoot hOut with h | h | h | h
        · exact (hRoot₂ (h.symm ▸ (L.bump 2).1.1.left_mem)).elim
        · exact (hRoot₂ (h.symm ▸ (L.bump 2).1.1.right_mem)).elim
        · have hTop : S.Ω.IsClockwiseSeq [L.right 2,L.left 2,L.left 4,r,L.right 4] :=
            hBase.sublist (by
              repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
          exact Or.inl (ordered (clockwise_insert_between S.Ω (L := [L.right 2]) (M := [r,L.right 4]) hTop h))
        · have hBottom : S.Ω.IsClockwiseSeq [L.right 4,L.right 2,L.left 2,L.left 4,r] :=
            (show S.Ω.IsClockwiseSeq ([L.right 2,L.left 2,L.left 4,r] ++ [L.right 4]) from
              hBase.sublist (by
                repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)).append_comm
          have hh := clockwise_insert_in_gap S.Ω hBottom h
          have hh' : S.Ω.IsClockwiseSeq (L.right 2 :: L.left 2 :: [L.left 4,r,L.right 4,z]) :=
            (show S.Ω.IsClockwiseSeq ([L.right 4,z] ++ [L.right 2,L.left 2,L.left 4,r]) from hh).append_comm
          exact Or.inr (ordered hh')
      exact Or.inr (Or.inr (Or.inr (separated_doublecross_of_tunnel_cross hP hQ hH (L.bump 4)
        (L.bump 3) hPQ hPH hQH hP₄ hQ₄ hH₄ hP₃ hQ₃ hConn
        (L.disjoint (by decide : (4 : Fin 5) ≠ 3)) hl₃ hr₃ hc hZ)))
  obtain ⟨hClockR,hClockL⟩ := L.coterminal_outer_cross_order ha
  rcases hw with rfl | rfl
  · exact solve (reverse_bump hP) (reverse_bump hJ) hJP.symm hPH hJH hP₃ hJ₃ hP₄ hJ₄ hClockR
  · exact solve (reverse_bump hJ) hP hJP hJH hPH hJ₃ hP₃ hJ₄ hP₄ hClockL

private theorem Leap.CircuitFrame.Arcs.coterminal_outer_cross_obstruction_of_internal_third_root
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    {J K : Graph V E} {a b : V}
    (hJ : IsBump S J (L.left 1) (L.right 1)) (hK : IsGraphPathWithEnds S.G K a b)
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b}) (hKB : V(K) ∩ V(L.path 2) ⊆ {b})
    (hb : b ∈ V(L.path 2))
    (hRoot : F.root 2 ∈ V(L.path 3)) (hRootbar : F.root 2 ∉ S.Ω.bar)
    (hJK : Disjoint V(J) V(K))
    (hJ₂ : Disjoint V(J) V(L.path 2)) (hJ₃ : Disjoint V(J) V(L.path 3))
    (hJ₄ : Disjoint V(J) V(L.path 4))
    (hK₃ : Disjoint V(K) V(L.path 3)) (hK₄ : Disjoint V(K) V(L.path 4))
    (hR₁ : Disjoint (V(J) ∪ V(K)) V(F.spoke 1))
    (hR₂ : Disjoint (V(J) ∪ V(K)) V(F.spoke 2))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) : HasSeparatedDoublecross S := by
  obtain ⟨X,Y,hX,hY,hXY,hXbar,hYbar⟩ := L.sections_to_both_feet hb
  obtain ⟨U,W,hU,hW,_,hUbar,hWbar⟩ := L.sections_to_both_feet hRoot
  have hRootl : F.root 2 ≠ L.left 3 := fun e => hRootbar (e.symm ▸ (L.bump 3).1.2.2.1)
  have hRootr : F.root 2 ≠ L.right 3 := fun e => hRootbar (e.symm ▸ (L.bump 3).1.2.2.2)
  have finish {B E' T : Graph V E} {w z t : V}
      (hB : IsGraphPathWithEnds (L.path 2) B b w) (hBbar : V(B) ∩ S.Ω.bar ⊆ {w})
      (hE : IsGraphPathWithEnds (L.path 3) E' (F.root 2) z) (hEbar : V(E') ∩ S.Ω.bar ⊆ {z})
      (hz : z ∈ S.Ω.bar)
      (hT : IsGraphPathWithEnds (L.path 2) T b t) (hTB : V(T) ∩ V(B) ⊆ {b})
      (hSide : (w = L.right 2 ∧ z ∈ S.Ω.interval (L.left 1) (L.left 4) ∧ t = L.left 2) ∨
        (w = L.left 2 ∧ z ∈ S.Ω.interval (L.right 4) (L.right 1) ∧ t = L.right 2)) :
      HasSeparatedDoublecross S := by
    have hzr : z ≠ L.right 0 := fun e =>
      disjoint_left.mp (L.disjoint (by decide : (3 : Fin 5) ≠ 0))
        (hE.le.vertexSet_mono hE.right_mem) (e.symm ▸ (L.bump 0).1.1.right_mem)
    obtain ⟨H,hH,hHv⟩ := A.extend_third_tip_to_foot_through_stub hC hL (by decide) hE hz hzr hEbar
    have hJH : Disjoint V(J) V(H) := hHv ▸ (((hR₁.mono_left subset_union_left).union_right
      (hR₂.mono_left subset_union_left)).union_right (hJ₃.mono_right hE.le.vertexSet_mono))
    have hKH : Disjoint V(K) V(H) := hHv ▸ (((hR₁.mono_left subset_union_right).union_right
      (hR₂.mono_left subset_union_right)).union_right (hK₃.mono_right hE.le.vertexSet_mono))
    have hAvoid {i : Fin 5} (hi : i ≠ 0) (hi₃ : i ≠ 3) : Disjoint V(H) V(L.path i) := by
      rw [hHv]
      have hs₁ : Disjoint V(F.spoke 1) V(L.path i) :=
        (L.disjoint hi.symm).mono_left ((triangle_crossing_cover A hC hL).symm ▸ subset_union_right)
      have hs₂ : Disjoint V(F.spoke 2) V(L.path i) :=
        Set.disjoint_left.mpr fun x hx hI =>
          disjoint_left.mp (L.disjoint hi₃.symm) hRoot
            ((show x = F.root 2 from F.spoke_meets_bump_only_at_root 2 hi ⟨hx,hI⟩) ▸ hI)
      exact (hs₁.union_left hs₂).union_left ((L.disjoint hi₃.symm).mono_left hE.le.vertexSet_mono)
    have hH₂ := hAvoid (i := 2) (by decide) (by decide)
    have hH₄ := hAvoid (i := 4) (by decide) (by decide)
    have hBH := hH₂.symm.mono_left hB.le.vertexSet_mono
    have hTH : V(T) ∩ V(H) ⊆ {t} := fun _ h =>
      (disjoint_left.mp hH₂ h.2 (hT.le.vertexSet_mono h.1)).elim
    exact L.separated_doublecross_of_coterminal_outer_stub hJ hK hKbar hKB hB hBbar
      hH hT hTB hTH hJK hJH hKH hJ₂ hBH hJ₄ hK₄ hH₄ ha
      (hSide.imp (fun h => ⟨h.1,h.2.1,Or.inl h.2.2⟩) (fun h => ⟨h.1,h.2.1,Or.inl h.2.2⟩))
  have hBase := L.outer_cross_to_second_feet_clockwise ha
  by_cases er : b = L.right 2
  · exact finish hY (hYbar (er.trans_ne (L.bump 2).1.2.1.symm)) hU (hUbar hRootr)
      (L.bump 3).1.2.2.1 hX hXY.subset (Or.inl ⟨rfl,
        S.Ω.mem_interval_of_lt hBase (i₁ := 3) (i₂ := 5) (i₃ := 6) (by decide) (by decide) (by simp),
        rfl⟩)
  · exact finish hX (hXbar er) hW (hWbar hRootl) (L.bump 3).1.2.2.2 hY
      ((inter_comm _ _).trans hXY).subset (Or.inr ⟨rfl,
        S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt hBase
          (i₁ := 1) (i₂ := 8) (i₃ := 9) (by decide) (by decide) (by simp)),rfl⟩)

/-- When the released path ends on the second bump, the two arms of
the resulting coterminal exterior cross still have to reach the third
spoke before any terminal stub is appended. -/
theorem Leap.CircuitFrame.Arcs.coterminal_exterior_tunnel_cross_meets_spoke_two
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S)
    {J K : Graph V E} {a b : V}
    (hJ : IsBump S J (L.left 1) (L.right 1)) (hK : IsGraphPathWithEnds S.G K a b)
    (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b}) (hKB : V(K) ∩ V(L.path 2) ⊆ {b})
    (hb : b ∈ V(L.path 2))
    (hJK : Disjoint V(J) V(K))
    (hJ₂ : Disjoint V(J) V(L.path 2)) (hJ₃ : Disjoint V(J) V(L.path 3))
    (hJ₄ : Disjoint V(J) V(L.path 4))
    (hK₃ : Disjoint V(K) V(L.path 3)) (hK₄ : Disjoint V(K) V(L.path 4))
    (hR₁ : Disjoint (V(J) ∪ V(K)) V(F.spoke 1))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) :
    ((V(J) ∪ V(K)) ∩ V(F.spoke 2)).Nonempty := by
  apply not_disjoint_iff_nonempty_inter.mp
  intro hR₂
  by_cases hr₂ : F.root 2 ∈ V(L.path 2)
  · exact hno (Or.inr (Or.inr (Or.inr (A.coterminal_outer_cross_obstruction_of_root_on_second
      hC hL hJ hK hKbar hKB hb hr₂ hJK hJ₂ hJ₄ hK₄ hR₁ hR₂ ha))))
  have boundary (hBoundary : F.root 2 ∈ L.middleBoundary 1 (Fin.last 4)) : False :=
    hno (A.coterminal_outer_cross_obstruction_of_boundary_root hC hL hJ hK hKbar hKB hb
      hBoundary hr₂ hJK hJ₂ hJ₃ hJ₄ hK₃ hK₄ hR₁ hR₂ ha)
  rcases F.root_two with h | ⟨i,hi,hik,h⟩
  · exact boundary h
  rcases middle_bump_index_eq_two_or_three hi hik with rfl | rfl
  · exact hr₂ h
  by_cases hrBar : F.root 2 ∈ S.Ω.bar
  · have hclock := outer_bumps_order L (by decide) (by decide : (1 : Fin 5) < 3)
      (by decide : (3 : Fin 5) < Fin.last 4)
    apply boundary
    rcases (L.bump 3).2 ⟨h,hrBar⟩ with e | e
    · exact Or.inl (e.symm ▸ S.Ω.mem_interval_of_lt hclock
        (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
    · exact Or.inr (e.symm ▸ S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt hclock
        (i₁ := 0) (i₂ := 5) (i₃ := 6) (by decide) (by decide) (by simp)))
  · exact hno (Or.inr (Or.inr (Or.inr (A.coterminal_outer_cross_obstruction_of_internal_third_root
      hC hL hJ hK hKbar hKB hb h hrBar hJK hJ₂ hJ₃ hJ₄ hK₃ hK₄ hR₁ hR₂ ha))))

private theorem Leap.CircuitFrame.Arcs.no_coterminal_cross_from_outer_triangle_deleted_tunnel
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {J K T : Graph V E} {a b u w : V}
    (hJ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) J (L.left 1) (L.right 1))
    (hK : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) K a b)
    (hJB : IsBump S J (L.left 1) (L.right 1)) (hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b})
    (hJK : Disjoint V(J) V(K))
    (hJord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(J) V(L.path i))
    (hKord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint (V(K) \ {b}) V(L.path i))
    (hT : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T u w)
    (hTclean : Disjoint (V(T) \ {u,w}) L.ordinaryFrame)
    (hu : u ∈ V(L.path 1)) (hw : w ∈ V(L.path 1))
    (hJT : V(J) ⊆ V(L.path 1) ∪ V(T))
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1)) (hb : b ∈ V(L.path 2)) :
    False := by
  have hJ₂ := hJord 2 (by decide) (by decide)
  have hJ₃ := hJord 3 (by decide) (by decide)
  have hJ₄ := hJord 4 (by decide) (by decide)
  have avoid {i : Fin 5} (hi : i ≠ 0) (hi₁ : i ≠ 1) (hi₂ : i ≠ 2) :
      Disjoint V(K) V(L.path i) :=
    Set.disjoint_left.mpr fun z hz hI =>
      disjoint_left.mp (hKord i hi hi₁)
        ⟨hz,fun e => disjoint_left.mp (L.disjoint hi₂.symm) hb (e ▸ hI)⟩ hI
  have hK₃ := avoid (i := 3) (by decide) (by decide) (by decide)
  have hK₄ := avoid (i := 4) (by decide) (by decide) (by decide)
  have hKB : V(K) ∩ V(L.path 2) ⊆ {b} := by
    rintro z ⟨hz,hi⟩
    by_contra he
    exact disjoint_left.mp (hKord 2 (by decide) (by decide)) ⟨hz,he⟩ hi
  have hfirst := A.coterminal_exterior_tunnel_cross_meets_spoke_zero hC hs hL hno hnd
    hJ hK hJB hJK hJ₂ hJ₃ hJ₄ hK₃ hK₄ hb hKbar hKB ha
  have hthird := A.coterminal_exterior_tunnel_cross_meets_spoke_two hC hL hno
    hJB (hK.mono deleteEdges_le) hKbar hKB hb hJK hJ₂ hJ₃ hJ₄ hK₃ hK₄ hfirst.2 ha
  have hMid : L.MiddleContact 1 (Fin.last 4) b := Or.inr ⟨2,by decide,by decide,hb⟩
  refine A.no_triangle_deleted_exterior_tunnel_with_contacts hs hC hL hno hnd hK hJB hKbar hMid
    hJK hJord hKord hT hTclean hu hw hJT ha hfirst hthird ?_
  intro R D E' x y hR hRdis hRbar hD hE hDR hER hDC hEC hDF hEF hxJ hyK
  obtain ⟨P,w',hP,hw',hKP,hPv⟩ := L.coterminal_outer_cross_extension (hK.mono deleteEdges_le)
    hKbar hKB hb ha
  have hJP := (hJK.union_right hJ₂).mono_right hPv
  have hP₄ := (hK₄.union_left (L.disjoint (by decide : (2 : Fin 5) ≠ 4))).mono_left hPv
  have hR₂ := (L.disjoint (by decide : (0 : Fin 5) ≠ 2)).mono_left hR.le.vertexSet_mono
  have hRdis' : Disjoint V(R) (V(J) ∪ V(P)) :=
    (hRdis.union_right hR₂).mono_right (fun _ h => h.elim (fun h => Or.inl (Or.inl h))
      (fun h => (hPv h).elim (fun h => Or.inl (Or.inr h)) Or.inr))
  have preserve {B : Graph V E} {v : V} (hBF : V(B) ∩ L.ordinaryFrame ⊆ {F.tip 1,v})
      (hBC : V(B) ∩ (V(J) ∪ V(K)) ⊆ {v}) :
      V(B) ∩ (V(J) ∪ V(P)) ⊆ {v} := by
    rintro z ⟨hz,h | h⟩
    · exact hBC ⟨hz,Or.inl h⟩
    · rcases hPv h with h | h
      · exact hBC ⟨hz,Or.inr h⟩
      · rcases hBF ⟨hz,Or.inr (mem_iUnion.mpr ⟨⟨2,by decide⟩,h⟩)⟩ with e | e
        · exact (disjoint_left.mp hR₂ hR.right_mem (e ▸ h)).elim
        · exact e
  have hDC' := preserve hDF hDC
  have hEC' := preserve hEF hEC
  have hyP := hKP.vertexSet_mono hyK
  have hBase := L.outer_cross_to_second_feet_clockwise ha
  rcases hw' with rfl | rfl
  · have hOrd : S.Ω.IsClockwiseSeq [L.right 2,L.right 1,a,L.left 1,L.left 4,L.right 4] :=
      hBase.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact hno (L.turtle_of_exterior_tunnel_hits_distinct (reverse_bump hP) (reverse_bump hJB)
      hJP.symm hP₄ hJ₄ hR ((union_comm _ _) ▸ hRdis') hRbar hyP hxJ hE hD hER hDR
      ((union_comm _ _) ▸ hEC') ((union_comm _ _) ▸ hDC') hEF hDF hOrd)
  · have hOrd : S.Ω.IsClockwiseSeq [L.right 1,a,L.left 1,L.left 2,L.left 4,L.right 4] :=
      hBase.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    exact hno (L.turtle_of_exterior_tunnel_hits_distinct (reverse_bump hJB) hP
      hJP hJ₄ hP₄ hR hRdis' hRbar hxJ hyP hD hE hDR hER hDC' hEC' hDF hEF hOrd)

/-- The exterior tunnel is also excluded when its inner leg ends on
the second ordinary bump. The released path can be extended along a
terminal section for the exterior cross. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_tunnel_under_outer_bump_with_adjacent_contact
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path 1) X (L.left 1) p)
    (hm : IsGraphPathWithEnds (L.path 1) Y p q)
    (hq : IsGraphPathWithEnds (L.path 1) Z q (L.right 1))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q})
    (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path 1) ⊆ {x}) (hQ₂f : V(Q₂) ∩ V(L.path 1) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hQ₁ord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q₁) V(L.path i))
    (hQ₂ord : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint (V(Q₂) \ {b}) V(L.path i))
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : b ∈ V(L.path 2)) :
    False := by
  have hI := A.ordinary_bump_le_triangle_deleted hC hs hL (by decide : (1 : Fin 5) ≠ 0)
  obtain ⟨J,K,hJ,hK,hJK,hJv,hKv⟩ := L.tunnel_paths (by decide) hI hp hm hq hXY hYZ hXZ
    hQ₀ hQ₁ hQ₂ hQ₀f hQ₁f hQ₂f hQ₁d hQ₂d hx hy
  have hpI := hp.le.vertexSet_mono hp.right_mem
  have hqI := hq.le.vertexSet_mono hq.left_mem
  have hJT : V(J) ⊆ V(L.path 1) ∪ V(Q₀) := by
    rw [hJv]
    rintro z ((h | h) | h)
    · exact Or.inl (hp.le.vertexSet_mono h)
    · exact Or.inr h
    · exact Or.inl (hq.le.vertexSet_mono h)
  have hJB : IsBump S J (L.left 1) (L.right 1) := by
    refine ⟨⟨hJ.mono deleteEdges_le,(L.bump 1).1.2⟩,?_⟩
    rintro z ⟨hz,hzbar⟩
    rcases hJT hz with hi | hq
    · exact (L.bump 1).2 ⟨hi,hzbar⟩
    · by_cases e : z ∈ ({p,q} : Set V)
      · exact (L.bump 1).2 ⟨e.elim (fun e => e.symm ▸ hpI) (fun e => e.symm ▸ hqI),hzbar⟩
      · exact (disjoint_left.mp hQ₀f ⟨hq,e⟩ (Or.inl hzbar)).elim
  have hKbar : V(K) ∩ S.Ω.bar ⊆ {a,b} := by
    rintro z ⟨hz,hzbar⟩
    rcases hKv hz with (hz | hz) | hz
    · exact Or.inl (hQ₁bar ⟨hz,hzbar⟩)
    · rcases (L.bump 1).2 ⟨hm.le.vertexSet_mono hz.1,hzbar⟩ with e | e
      · exact (hz.2 (Or.inl (show z ∈ ({p} : Set V) from hXY ▸ ⟨e.symm ▸ hp.left_mem,hz.1⟩))).elim
      · exact (hz.2 (Or.inr (show z ∈ ({q} : Set V) from hYZ ▸ ⟨hz.1,e.symm ▸ hq.right_mem⟩))).elim
    · exact Or.inr (hQ₂bar ⟨hz,hzbar⟩)
  have hJord (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(J) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hiZ => ?_
    rcases hJT hz with h | h
    · exact disjoint_left.mp (L.disjoint hi₁.symm) h hiZ
    · by_cases e : z ∈ ({p,q} : Set V)
      · exact disjoint_left.mp (L.disjoint hi₁.symm)
          (e.elim (fun e => e.symm ▸ hpI) (fun e => e.symm ▸ hqI)) hiZ
      · exact disjoint_left.mp hQ₀f ⟨h,e⟩ (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hiZ⟩))
  have hKord (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint (V(K) \ {b}) V(L.path i) := by
    refine Set.disjoint_left.mpr fun z hz hiZ => ?_
    rcases hKv hz.1 with (h | h) | h
    · exact disjoint_left.mp (hQ₁ord i hi hi₁) h hiZ
    · exact disjoint_left.mp (L.disjoint hi₁.symm) (hm.le.vertexSet_mono h.1) hiZ
    · exact disjoint_left.mp (hQ₂ord i hi hi₁) ⟨h,hz.2⟩ hiZ
  exact A.no_coterminal_cross_from_outer_triangle_deleted_tunnel hs hC hL hno hnd hJ hK hJB hKbar hJK
    hJord hKord hQ₀ hQ₀f hpI hqI hJT ha hb

/-- The coterminal exterior tunnel through the last bump is excluded
by reversing the ordinary bump order. -/
theorem Leap.CircuitFrame.Arcs.no_triangle_deleted_tunnel_under_inner_bump_with_adjacent_contact
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path 4) X (L.left 4) p)
    (hm : IsGraphPathWithEnds (L.path 4) Y p q)
    (hq : IsGraphPathWithEnds (L.path 4) Z q (L.right 4))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q})
    (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path 4) ⊆ {x}) (hQ₂f : V(Q₂) ∩ V(L.path 4) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hQ₁ord : ∀ i, i ≠ 0 → i ≠ 4 → Disjoint V(Q₁) V(L.path i))
    (hQ₂ord : ∀ i, i ≠ 0 → i ≠ 4 → Disjoint (V(Q₂) \ {b}) V(L.path i))
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (ha : a ∈ S.Ω.interval (L.left 4) (L.right 4))
    (hb : b ∈ V(L.path 3)) :
    False := by
  have hA : L.flip.path 0 = (A.flipArcs (by decide)).crossingBump :=
    L.flip_crossing.1.trans (hL.trans (flip_crossingBump A (by decide)).symm)
  have transport {W : Set V}
      (hP : ∀ i, i ≠ 0 → i ≠ 4 → Disjoint W V(L.path i))
      (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint W V(L.flip.path i) := by
    apply hP (Leap.mirror i)
    · intro h
      apply hi (Leap.mirror_injective (h.trans (show Leap.mirror (0 : Fin 5) = 0 from rfl).symm))
    · intro h
      apply hi₁ (Leap.mirror_injective (h.trans (show Leap.mirror (1 : Fin 5) = 4 from rfl).symm))
  exact (A.flipArcs (by decide)).no_triangle_deleted_tunnel_under_outer_bump_with_adjacent_contact hs hC hA hno hnd
    hq.symm hm.symm hp.symm ((inter_comm _ _).trans hYZ) ((inter_comm _ _).trans hXY) hXZ.symm
    hQ₀.symm hQ₁ hQ₂ (L.flip_ordinaryFrame.symm ▸ (pair_comm p q ▸ hQ₀f))
    hQ₁f hQ₂f hQ₁d hQ₂d (transport hQ₁ord) (transport hQ₂ord)
    hQ₁bar hQ₂bar (pair_comm p q ▸ hx) (pair_comm p q ▸ hy) ha
    hb

end Paper2.ExtKNTW18Leaps
