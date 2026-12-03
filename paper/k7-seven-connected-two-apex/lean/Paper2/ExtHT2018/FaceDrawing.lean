module

public import Paper2.Surfaces.LocallyPlanar
public import GraphMinor.HP25.Embedding
public import GraphMinor.HP25.Gap43Rural

/-! Turning a drawing inside a closed Jordan domain into a local face drawing. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set GraphMinor Surface

variable {V : Type} {G : SimpleGraph V}

private theorem jordanCurve_eq_of_subset {R S : Set ℂ} (hR : IsJordanParts R) (hS : IsJordanParts S)
    (hsub : R ⊆ S) : R = S := by
  apply hsub.antisymm
  intro z hz
  by_contra hn
  let A := inner S ∪ (S \ R)
  let B := outer S ∪ (S \ R)
  have hA : IsPreconnected A := hS.isConnected_inner.isPreconnected.subset_closure
    subset_union_left (hS.closure_inner.symm ▸ union_subset_union_right _ sdiff_subset)
  have hB : IsPreconnected B := hS.isConnected_outer.isPreconnected.subset_closure
    subset_union_left (hS.closure_outer.symm ▸ union_subset_union_right _ sdiff_subset)
  have hzs : z ∈ S \ R := ⟨hz, hn⟩
  have hc : IsPreconnected (A ∪ B) := hA.union z (Or.inr hzs) (Or.inr hzs) hB
  have he : A ∪ B = Rᶜ := by
    ext w
    have hparts : (w ∈ inner S ∨ w ∈ outer S) ↔ w ∉ S := by
      change w ∈ inner S ∪ outer S ↔ w ∈ Sᶜ
      rw [hS.union_eq]
    have hRs : w ∈ R → w ∈ S := fun hw => hsub hw
    simp only [A, B, mem_union, mem_sdiff, mem_compl_iff]
    tauto
  rw [he] at hc
  obtain ⟨x, hx⟩ := hR.isConnected_inner.nonempty
  obtain ⟨y, hy⟩ := hR.isConnected_outer.nonempty
  have ho := hR.subset_outer hc disjoint_compl_left ⟨y, hy.1, hy⟩
  exact Set.disjoint_left.mp hR.disjoint hx (ho hx.1)

theorem boundsUnboundedFace_of_closedDomain {C K : G.Subgraph} (hCK : C ≤ K)
    (P : HP25.PlaneEmbedding K.spanningCoe K.verts)
    {R : Set ℂ} (hR : R = ⋃ x, ⋃ y, ⋃ (_ : C.Adj x y), P.line x y)
    (hrim : Nonempty (Circle ≃ₜ R)) (hU : P.U ⊆ inner R ∪ R) :
    BoundsUnboundedFace C K := by
  obtain ⟨circle⟩ := hrim
  have J : IsJordanParts R := isJordanParts circle
  have hRU : R ⊆ P.U := by
    intro p hp
    obtain ⟨x, y, h, hp⟩ : ∃ x y, ∃ h : C.Adj x y, p ∈ P.line x y := by
      simpa only [hR, mem_iUnion] using hp
    have hK := hCK.2 h
    exact Or.inr (mem_iUnion₂.mpr ⟨x, hK.fst_mem,
      mem_iUnion₂.mpr ⟨y, hK.snd_mem, mem_iUnion.mpr ⟨hK, hp⟩⟩⟩)
  have hout : outer R ⊆ univ \ P.U := by
    intro z hz
    refine ⟨mem_univ _, fun hzU => ?_⟩
    rcases hU hzU with h | h
    · exact Set.disjoint_left.mp J.disjoint h hz
    · exact hz.1 h
  obtain ⟨z, hz⟩ := J.isConnected_outer.nonempty
  have hzU := hout hz
  have he : connectedComponentIn (univ \ P.U) z = outer R := by
    apply subset_antisymm ?_ (J.isConnected_outer.isPreconnected.subset_connectedComponentIn hz hout)
    apply J.subset_outer isPreconnected_connectedComponentIn
    · rw [Set.disjoint_left]
      exact fun _ hx hr => (connectedComponentIn_subset _ _ hx).2 (hRU hr)
    · exact ⟨z, mem_connectedComponentIn hzU, hz⟩
  exact ⟨P, outer R, ⟨z, hzU, he⟩, J.not_isBounded_outer, J.frontier_outer.trans hR⟩

/-- A rural drawing of a graph with its boundary cycle in the society's
cyclic order realises that cycle as the boundary of the unbounded face. -/
theorem boundsUnboundedFace_of_ruralSociety {β : Type} {C K : G.Subgraph}
    (hCK : C ≤ K) (S : GM09.Society V β) (hr : S.IsRuralSociety)
    (hs : GM09.IsSimpleGraph S.G) (hv : S.G.vertexSet = K.verts)
    (hadj : ∀ u v, K.Adj u v → S.G.Adj u v)
    (hsize : 3 ≤ S.Ω.bar.ncard) {T : List V}
    (hT : HP25.IsCycleList K.spanningCoe T) (hTV : ∀ v ∈ T, v ∈ K.verts)
    (hTC : ∀ u v, C.Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v))
    (horder : ∀ e ∈ T.zip (T.rotate 1), HP25.IsConsec S.Ω e.1 e.2) :
    BoundsUnboundedFace C K := by
  obtain ⟨Ω₀, h₀, _, hrural⟩ := hr
  obtain ⟨P, R, hrim, hP, -, hlines, -⟩ := HP25.exists_planeEmbedding hrural hs hsize
    K.spanningCoe (fun u v h => hadj u v h)
  revert P
  rw [hv]
  intro P hP hlines
  have hu : P.cycleImage T ⊆ R := iUnion₂_subset (fun e he => hlines e.1 e.2 (horder e he))
  have hcycle := P.isOArc_cycleImage hT hTV
  have he := jordanCurve_eq_of_subset (isJordanParts hcycle.some) (isJordanParts hrim.some) hu
  apply boundsUnboundedFace_of_closedDomain hCK P ?_ hrim hP
  rw [← he]
  ext z
  constructor
  · intro hz
    obtain ⟨e, he, hz'⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨e.1, mem_iUnion.mpr ⟨e.2, mem_iUnion.mpr
      ⟨(hTC _ _).mpr ⟨e, he, rfl⟩, hz'⟩⟩⟩
  · intro hz
    obtain ⟨u, v, hu, hz'⟩ : ∃ u v, ∃ hu : C.Adj u v, z ∈ P.line u v := by
      simpa only [mem_iUnion] using hz
    obtain ⟨e, he, heq⟩ := (hTC _ _).mp hu
    apply mem_iUnion₂.mpr
    refine ⟨e, he, ?_⟩
    rcases Sym2.eq_iff.mp heq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂]
    · rwa [h₁, h₂, P.line_comm]

end Paper2.Surfaces.HegdeThomas
