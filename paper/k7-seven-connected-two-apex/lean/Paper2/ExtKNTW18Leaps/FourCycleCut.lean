module

public import Paper2.ExtKNTW18Leaps.FourCycle
import Paper2.ExtKNTW18Leaps.StableTransaction
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.Leap.CircuitFrame

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k}

/-- In the four-vertex case a path from the free circuit vertex past
the three tips and a ray end gives either a second ray or a first
contact on a spoke. One additional vertex can be excluded. -/
theorem rayPair_or_spoke_contact (F : L.CircuitFrame) (hk : 4 ≤ k)
    (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S)
    {D : Graph V E} {c x v : V} (hD : F.Ray D c x) (h₄ : V(F.cycle).ncard = 4)
    (hv : v ∈ V(S.G)) (hcv : c ≠ v) :
    Nonempty F.RayPair ∨
      ∃ (Q : Graph V E) (u : V) (i : Fin 3),
        u ∈ V(F.spoke i) ∧ u ≠ v ∧ u ∉ range F.tip ∧
        IsGraphPathWithEnds S.G Q c u ∧ V(Q) ∩ V(F.cycle) ⊆ {c} ∧
        (∀ j, V(Q) ∩ V(F.spoke j) ⊆ {u}) ∧ V(Q) ∩ L.ordinaryFrame ⊆ {u} := by
  let Z : Set V := insert v (insert x (range F.tip))
  have hcF := hD.path.left_mem_X
  have hc₀ : c ∉ range F.tip := by
    rintro ⟨i, rfl⟩
    exact Set.disjoint_left.mp (hD.disjoint i) hD.path.1.left_mem (F.path i).1.right_mem
  have hx : x ≠ c := fun e => Set.disjoint_left.mp (F.cycle_disjoint_outside (by omega))
    (e.symm ▸ hcF) hD.outside
  have hcZ : c ∉ Z := fun h => h.elim hcv (fun h => h.elim (fun e => hx e.symm) hc₀)
  have hZF : Z ⊆ V(S.G) := by
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    · exact hv
    · exact hD.path.1.le.vertexSet_mono hD.path.1.right_mem
    · exact (F.path i).1.le.vertexSet_mono (F.path i).1.right_mem
  have hZcard : Z.ncard < 6 := by
    have htip : (range F.tip).ncard = 3 := by rw [ncard_range_of_injective F.tip_injective, Nat.card_fin]
    have hₓ := ncard_insert_le x (range F.tip)
    have hᵥ := ncard_insert_le v (insert x (range F.tip))
    change (insert v (insert x (range F.tip))).ncard < 6
    omega
  have hC : V(F.cycle) = insert c (range F.tip) := by
    symm
    refine eq_of_subset_of_ncard_le (insert_subset hcF ?_) ?_ (S.finite_V.subset F.circuit.1.vertexSet_mono)
    · rintro z ⟨i, rfl⟩
      exact (F.path i).right_mem_Y
    · rw [ncard_insert_of_notMem hc₀, ncard_range_of_injective F.tip_injective, Nat.card_fin, h₄]
  obtain ⟨y, hy, W, hW⟩ := OrderedLinkage.exists_walk_to_boundary hc hZF hZcard
    (F.circuit.1.vertexSet_mono hcF) hcZ
  obtain ⟨T, hT, hTs, _⟩ := exists_isGraphPathWithEnds_of_walk W
  let Y := L.ordinaryFrame ∪ ⋃ i, V(F.spoke i)
  obtain ⟨u, hu, Q, _, hQT, _, hQ, _, _, _, _, hQY⟩ :=
    hT.exists_first_split_at_mem (Y := Y) ⟨y, hT.right_mem, Or.inl (Or.inl hy)⟩
  have hq := hQ.mono hT.le
  have hQZ : Disjoint V(Q) Z := Set.disjoint_left.mpr fun z hz => hW z (hTs (hQT.vertexSet_mono hz))
  have huZ := Set.disjoint_left.mp hQZ hq.right_mem
  have hcycle : V(Q) ∩ V(F.cycle) ⊆ {c} := by
    rintro z ⟨hz, hf⟩
    rcases (hC ▸ hf : z ∈ insert c (range F.tip)) with rfl | h
    · rfl
    · exact (Set.disjoint_left.mp hQZ hz (Or.inr (Or.inr h))).elim
  have hhit : V(Q) ∩ Y ⊆ {u} := by
    intro z hz
    by_contra hn
    exact Set.disjoint_left.mp hQY ⟨hz.1, hn⟩ hz.2
  by_cases huS : u ∈ ⋃ i, V(F.spoke i)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp huS
    exact Or.inr ⟨Q, u, i, hi, fun e => huZ (Or.inl e), fun h => huZ (Or.inr (Or.inr h)),
      hq, hcycle, fun j _ hz => hhit ⟨hz.1, Or.inr (mem_iUnion.mpr ⟨j, hz.2⟩)⟩,
      fun _ hz => hhit ⟨hz.1, Or.inl hz.2⟩⟩
  have huF : u ∈ L.ordinaryFrame := hu.2.resolve_right huS
  have hQpath : IsFromToPathWithEnds S.G Q V(F.cycle) L.ordinaryFrame c u :=
    ⟨hq, subset_antisymm hcycle (singleton_subset_iff.mpr ⟨hq.left_mem, hcF⟩),
      subset_antisymm (fun _ hz => hhit ⟨hz.1, Or.inl hz.2⟩) (singleton_subset_iff.mpr ⟨hq.right_mem, huF⟩)⟩
  have hdis (i : Fin 3) : Disjoint V(Q) V(F.spoke i) :=
    Set.disjoint_left.mpr fun _ hz hp =>
      huS ((hhit ⟨hz, Or.inr (mem_iUnion.mpr ⟨i, hp⟩)⟩ : _ = u) ▸ mem_iUnion.mpr ⟨i, hp⟩)
  obtain ⟨A⟩ := F.exists_arcs
  have hk' : 3 ≤ k := by omega
  rcases F.extreme_or_boundary_contact hk hno hQpath hdis with hout | hin | hbo | hbi
  · exact Or.inl (F.rayPair_of_rays hD ⟨hQpath, hdis, hout⟩ (fun e => huZ (Or.inr (Or.inl e.symm))))
  · exact (A.no_opposite_rays hk hno hD hQpath hdis hin).elim
  · exact (hno (A.obstruction_of_outer_boundary_ray hk' hQpath hdis hbo)).elim
  · exact (hno (A.obstruction_of_inner_boundary_ray hk' hQpath hdis hbi)).elim

/-- Excluding the vertex next to the tip of the second spoke forces
any retained contact on that spoke to lie at least two edges from
its tip. A trivial spoke imposes no such contact. -/
theorem exists_cut_vertex_of_second_spoke (F : L.CircuitFrame) :
    ∃ v ∈ V(F.spoke 1), ∀ u ∈ V(F.spoke 1), u ≠ F.tip 1 → u ≠ v →
      (F.spoke 1).Adj (F.tip 1) v := by
  have cut {t r : V} (W : GraphWalk (F.spoke 1) t r)
      (hV : V(F.spoke 1) = {z | z ∈ W.support}) :
      ∃ v ∈ V(F.spoke 1), ∀ u ∈ V(F.spoke 1), u ≠ t → u ≠ v → (F.spoke 1).Adj t v := by
    cases W with
    | nil hv =>
      refine ⟨t, hv, fun u hu hne _ => ?_⟩
      have : u ∈ {z | z ∈ (GraphWalk.nil hv).support} := hV ▸ hu
      exact (hne (by simpa using this)).elim
    | @cons _ v _ e he W =>
      exact ⟨v, he.right_mem, fun _ _ _ _ => ⟨e, he⟩⟩
  obtain ⟨_, W, _, hV, _⟩ := (F.path 1).1.symm
  exact cut W hV

/-- Every diverse leap of length at least four in an obstruction-free
simple 6-connected society can be oriented with two distinct exterior
ray ends. A four-vertex circuit either already has the second ray or
has a spoke ear that allows a circuit of at least five vertices. -/
theorem exists_rayPair_of_diverse (hk : 4 ≤ k) (hs : S.G.Simple)
    (hc : S.IsKConnected 6) (hno : ¬ HasSocietyObstruction S) (h : L.IsDiverse) :
    ∃ (M : Leap S k) (F : M.CircuitFrame), 4 ≤ V(F.cycle).ncard ∧ Nonempty F.RayPair := by
  obtain ⟨M, F, D, c, x, hC, hD⟩ := exists_outside_ray hk hc hno h
  suffices large : ∀ {N : Leap S k} (G : N.CircuitFrame), 5 ≤ V(G.cycle).ncard →
      ∃ (M : Leap S k) (F : M.CircuitFrame), 4 ≤ V(F.cycle).ncard ∧ Nonempty F.RayPair by
    by_cases h₅ : 5 ≤ V(F.cycle).ncard
    · exact large F h₅
    have h₄ : V(F.cycle).ncard = 4 := by omega
    obtain ⟨v, hv, hpred⟩ := F.exists_cut_vertex_of_second_spoke
    have hvS := (F.path 1).1.le.vertexSet_mono hv
    have hcv : c ≠ v := fun e => Set.disjoint_left.mp (hD.disjoint 1) hD.path.1.left_mem (e.symm ▸ hv)
    rcases F.rayPair_or_spoke_contact hk hc hno hD h₄ hvS hcv with hpair |
      ⟨Q, u, i, hu, huv, hut, hQ, hQC, hQS, hQF⟩
    · exact ⟨M, F, hC, hpair⟩
    obtain ⟨A⟩ := F.exists_arcs
    have hcA := A.outside_ray_on_left (by omega) hno hD
    have hct : c ∉ range F.tip := by
      rintro ⟨j, rfl⟩
      exact Set.disjoint_left.mp (hD.disjoint j) hD.path.1.left_mem (F.path j).1.right_mem
    obtain ⟨F', hc'⟩ := A.larger_frame_of_four_cycle_ear hs h₄ hcA hct ⟨hQ, hQC, hQS, hQF⟩ hu
      (fun e => hut ⟨i, e.symm⟩) (fun h => by
        subst i
        exact ⟨v, hpred u hu (fun e => hut ⟨1, e.symm⟩) huv, fun e => huv e.symm⟩)
    exact large F' hc'
  intro N G h₅
  obtain ⟨M', F', he, hp⟩ := G.exists_rayPair_of_five_vertices hk hc hno h₅
  exact ⟨M', F', he.symm ▸ (show 4 ≤ V(G.cycle).ncard from by omega), hp⟩

end Paper2.ExtKNTW18Leaps.Leap.CircuitFrame
