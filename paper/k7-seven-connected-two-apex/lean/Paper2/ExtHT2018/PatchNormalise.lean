module

public import Paper2.ExtHT2018.NormaliseSameSegment
public import Paper2.ExtHT2018.CycleOrientation
public import Paper2.ExtHT2018.SegmentTraversal
public import Paper2.ExtHT2018.SegmentFactor
public import Paper2.ExtHT2018.SegmentProjection
public import Paper2.ExtHT2018.PatchCrossPaths

/-! Reorient a crossed patch at a leg lying in one segment. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set GraphMinor

variable {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {G : SimpleGraph V}

/-- In a subdivision with rigid bridges, a crossed assigned patch yields
a weakly free cross, a tripod, a split minor or a cubic twin minor. -/
theorem normalise_crossed_patch (M : Subdivision F G) {C : F.Subgraph} (hc : IsCircuit C)
    (hdeg : ∀ a : U, 3 ≤ (F.neighborSet a).ncard)
    (hrigid : ∀ B, IsBridge (M.image ⊤) B → M.RigidBridge B)
    (assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph)
    (hAssign : ∀ B, B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts)
    {r₀ : V} (R₀ : G.Walk r₀ r₀) (hR₀ : R₀.IsCycle) (hR₀C : R₀.toSubgraph = M.image C)
    (hcross : HP25.IsCrossed (bridgePatch assign (M.image C)).spanningCoe R₀.support.dropLast) :
    M.HasCleanWeaklyFreeCross C ∨ Nonempty (M.Tripod) ∨ ∃ a : U,
      (∃ S : Split F a, IsMinor S.graph G) ∨
        (F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G := by
  classical
  obtain ⟨hT,hTV,hTE⟩ := cycleList_of_cycle_walk R₀ hR₀
    (hR₀C.symm ▸ (le_sup_left : M.image C ≤ bridgePatch assign (M.image C)))
  rw [hR₀C] at hTV hTE
  have hCS := M.image_le_top C
  obtain ⟨x,y,k,l,p,q,hCross,hpS,hqS,B,D,hB,hD,hpB,hqD⟩ :=
    crossed_patch_has_clean_legs hCS assign hAssign hT.2.1 hTV hTE hcross
  have hcyc : CyclicFour (M.image C) x k y l :=
    hR₀C ▸ cyclicFour_of_cross_on_cycle_walk R₀ hR₀ p q hCross
  by_cases h : ∀ ⦃a b : U⦄ (e : C.Adj a b),
      ¬ (x ∈ (M.path (C.adj_sub e)).support ∧ y ∈ (M.path (C.adj_sub e)).support) ∧
      ¬ (k ∈ (M.path (C.adj_sub e)).support ∧ l ∈ (M.path (C.adj_sub e)).support)
  · exact Or.inl ⟨x,k,y,l,p,q,hcyc,hCross.2.1.1,hCross.2.2.1.1,hCross.2.2.2,hpS,hqS,h⟩
  have bad : ∃ (a b : U) (e : C.Adj a b),
      (x ∈ (M.path (C.adj_sub e)).support ∧ y ∈ (M.path (C.adj_sub e)).support) ∨
      (k ∈ (M.path (C.adj_sub e)).support ∧ l ∈ (M.path (C.adj_sub e)).support) := by
    by_contra hn
    apply h
    intro a b e
    exact ⟨fun hp => hn ⟨a,b,e,Or.inl hp⟩,fun hq => hn ⟨a,b,e,Or.inr hq⟩⟩
  obtain ⟨a,b,e,hbad⟩ := bad
  let E := M.path (C.adj_sub e)
  have hE : E.toSubgraph ≤ M.image C :=
    ⟨fun _ hz => Or.inr ⟨a,b,e,(Walk.mem_verts_toSubgraph E).mp hz⟩,fun _ _ he => ⟨a,b,e,he⟩⟩
  have hab := M.branch.injective.ne e.ne
  obtain ⟨L,hR,hRC⟩ := (M.image_isCircuit hc).exists_cycle_starting_with_path E (M.isPath (C.adj_sub e)) hE hab
  let R := E.append L
  let clean {s t : V} (w : G.Walk s t) := ∀ z ∈ w.support, z ∈ (M.image ⊤).verts → z = s ∨ z = t
  let carried {s t : V} (w : G.Walk s t) :=
    ∃ B : {B : G.Subgraph // IsBridge (M.image ⊤) B}, assign B = M.image C ∧ w.toSubgraph ≤ B.val
  have revClean {s t : V} (w : G.Walk s t) (h : clean w) : clean w.reverse := by
    intro z hz hzS
    rw [Walk.support_reverse,List.mem_reverse] at hz
    exact (h z hz hzS).symm
  have revCarried {s t : V} (w : G.Walk s t) (h : carried w) : carried w.reverse := by
    obtain ⟨B,hB,hW⟩ := h
    exact ⟨B,hB,w.toSubgraph_reverse.symm ▸ hW⟩
  let confined (a b : V) := a ∈ E.support ∧ b ∈ E.support
  let mark ⦃a b c d : V⦄ (p : G.Walk a c) (q : G.Walk b d) :=
    clean p ∧ clean q ∧ carried p ∧ carried q ∧ (confined a c ∨ confined b d)
  have shift ⦃a b c d : V⦄ (p : G.Walk a c) (q : G.Walk b d) : mark p q → mark q.reverse p := by
    rintro ⟨hp,hq,hB,hD,h⟩
    exact ⟨revClean q hq,hp,revCarried q hD,hB,h.elim Or.inr (fun h => Or.inl h.symm)⟩
  have flip ⦃a b c d : V⦄ (p : G.Walk a c) (q : G.Walk b d) : mark p q → mark p q.reverse := by
    rintro ⟨hp,hq,hB,hD,h⟩
    exact ⟨hp,revClean q hq,hB,revCarried q hD,h.imp id And.symm⟩
  obtain ⟨x',k',y',l',P,Q,hPQ,hPS,hQS,⟨B',hB',hPB⟩,⟨D',hD',hQD⟩,hFeet⟩ :=
    hcyc.marked_cross_on_cycle R hR hRC p q hCross.2.1.1 hCross.2.2.1.1
      (fun t ht h => hpS t ht (hCS.1 h)) (fun t ht h => hqS t ht (hCS.1 h)) hCross.2.2.2
      mark shift flip ⟨hpS,hqS,⟨B,hB,hpB⟩,⟨D,hD,hqD⟩,hbad⟩
  obtain ⟨i,j,m,n,hij,hjm,hmn,hi,hj,hm,hn⟩ := hPQ.1
  have atIndex {n : ℕ} {t : V} (ht : R.support.dropLast[n]? = some t) :=
    cycle_initial_path_index E L hR hab ht
  have hBound : m ≤ E.length := hFeet.elim (fun h => (atIndex hm).1.mp h.2)
    (fun h => hmn.le.trans ((atIndex hn).1.mp h.2))
  have hX := (atIndex hi).2 (hij.le.trans (hjm.le.trans hBound))
  have hK := (atIndex hj).2 (hjm.le.trans hBound)
  have hY := (atIndex hm).2 hBound
  have hxy := (hRC ▸ cyclicFour_of_cross_on_cycle_walk R hR P Q hPQ :
    CyclicFour (M.image C) x' k' y' l').corner_facts.2.2.1
  have hkl := (hRC ▸ cyclicFour_of_cross_on_cycle_walk R hR P Q hPQ :
    CyclicFour (M.image C) x' k' y' l').corner_facts.2.2.2.2.2.1
  have hFaceB : B'.val.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts := hB' ▸ hAssign B'
  have hFaceD : D'.val.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts := hD' ▸ hAssign D'
  by_cases hL : n ≤ E.length
  · obtain ⟨S₀,S₁,S₂,S₃,S₄,hSeg⟩ := walk_factor_four_ordered E (M.isPath (C.adj_sub e))
      hij hjm hmn hL hX hK hY ((atIndex hn).2 hL)
    exact M.normalise_cross_with_four_feet_on_segment hc hdeg R hR hRC e S₀ S₁ S₂ S₃ S₄ hSeg
      P Q hPQ hxy hkl hPS hQS (hrigid _ B'.property) (hrigid _ D'.property) hFaceB hFaceD hPB hQD
      (fun _ _ hij _ _ hx hy h => (atIndex hx).1.mpr (hij.trans ((atIndex hy).1.mp h)))
  · obtain ⟨S₀,S₁,S₂,S₃,hSeg⟩ := walk_factor_three_ordered E (M.isPath (C.adj_sub e))
      hij hjm hBound hX hK hY
    exact M.normalise_cross_at_segment hc hdeg R hR hRC e S₀ S₁ S₂ S₃ hSeg
      P Q hPQ hxy (fun h => hL ((atIndex hn).1.mp h)) hPS hQS (hrigid _ B'.property) D'.property hFaceB hPB hQD
      (fun _ _ _ hy _ _ _ hmy ht => (atIndex ht).1.mpr (hmy.trans ((atIndex hy).1.mp ((atIndex hm).1.mpr hBound))))

end Paper2.Surfaces.HegdeThomas.Subdivision
