module

public import Paper2.Surfaces.ProjectiveCoreConformality
import GraphMinor.GM17.Section12c

@[expose] public section

namespace Paper2.Integration

open GraphMinor GM10 Surface Surfaces Set SimpleGraph Hypergraph

private theorem separation_meets_bag {V E : Type} {G L R : Hypergraph V E}
    (h : G.IsSeparation L R) {B : Set V} (hB : (G.skeleton.induce B).Connected)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) (hxL : x ∈ L.vertexSet) (hyR : y ∈ R.vertexSet) :
    (B ∩ (L ∩ R).vertexSet).Nonempty := by
  obtain ⟨p⟩ := hB.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have reach {a b : B} (W : (G.skeleton.induce B).Walk a b)
      (ha : a.val ∈ L.vertexSet) (hb : b.val ∈ R.vertexSet) :
      (B ∩ (L ∩ R).vertexSet).Nonempty := by
    induction W with
    | @nil a => exact ⟨_, a.property, ha, hb⟩
    | @cons a c b hadj W ih =>
      by_cases hc : c.val ∈ L.vertexSet
      · exact ih hc hb
      · obtain ⟨_, e, hEa, hEc⟩ := hadj
        have heG := G.edge_mem_of_inc hEa
        have he : e ∈ L.edgeSet ∪ R.edgeSet := h.edgeSet_union.symm ▸ heG
        rcases he with he | he
        · exact (hc (L.vertex_mem_of_inc ((inc_iff_of_le h.left_le he).mpr hEc))).elim
        · exact ⟨_, a.property, ha, R.vertex_mem_of_inc
            ((inc_iff_of_le h.right_le he).mpr hEa)⟩
  exact reach p hxL hyR

/-- Rooted representatives can be replaced while retaining conformality
for separations of less than half the original tangle order. -/
theorem conformalWithHost_of_common_roots {V : Type} [Finite V] {G : SimpleGraph V}
    {A : Set V} {s : SurfaceKind} {D : Drawing s.Space}
    (M N : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A) D)
    (common : ∀ v, (M.bag v ∩ N.bag v).Nonempty)
    {T : HostTangle G} {τ σ : RespectfulTangle D}
    (hM : M.ConformalWithHost T τ)
    (hOrder : 2 * σ.order ≤ τ.order)
    (hSub : σ.orientation ⊆ τ.orientation) :
    N.ConformalWithHost T σ := by
  classical
  intro L R hLR hlt hSig
  obtain ⟨C, F, hCF, hNsig⟩ := hSig
  obtain ⟨X, Y, hXY, hMsig, hXYorder⟩ := M.exists_separation_of_drawing_edge_signature hLR
  have hlt' : separationOrder L R < τ.order := by omega
  rcases τ.tangle.axiom1 hXY (hXYorder.trans_lt hlt') with h | h
  · exact hM L R hLR hlt' ⟨X, Y, h, hMsig⟩
  exfalso
  let K := D.toHypergraph
  let meeting (P : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A) D) :
      Set s.Space :=
    {v | ∃ hv : v ∈ D.V, (P.bag ⟨v, hv⟩ ∩ (L ∩ R).vertexSet).Nonempty}
  have card_meeting (P : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A) D) :
      (meeting P).ncard ≤ separationOrder L R := by
    have hex (v : meeting P) : ∃ w ∈ (L ∩ R).vertexSet,
        w ∈ P.bag ⟨v.val, v.property.1⟩ := by
      obtain ⟨w, hw, hw'⟩ := v.property.2
      exact ⟨w, hw', hw⟩
    choose f hf hB using hex
    have hinj : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      by_contra hne
      have hab : (⟨a.val, a.property.1⟩ : D.V) ≠ ⟨b.val, b.property.1⟩ :=
        fun eq => hne (congrArg (fun v : D.V => v.val) eq)
      exact Set.disjoint_left.mp (P.disjoint hab) (hB a) (he.symm ▸ hB b)
    have hc := ncard_le_ncard_of_injOn (s := (univ : Set (meeting P))) f
      (fun v _ => hf v) hinj.injOn (L ∩ R).vertexSet_finite
    simpa only [ncard_univ, Nat.card_coe_set_eq, separationOrder] using hc
  let bad := meeting M ∪ meeting N
  have hBadV : bad ⊆ K.vertexSet := fun _ hv => hv.elim (fun h => h.1) (fun h => h.1)
  have hBadCard : bad.ncard ≤ 2 * separationOrder L R :=
    (ncard_union_le _ _).trans (by have := card_meeting M; have := card_meeting N; omega)
  have failed (e : D.E) (hC : e.val ∉ C.edgeSet) (hY : e.val ∉ Y.edgeSet) :
      K.ends e.val ⊆ bad := by
    have heXY : e.val ∈ X.edgeSet ∪ Y.edgeSet := hXY.edgeSet_union.symm ▸ e.property
    have heX := heXY.resolve_right hY
    have hML := (hMsig e).mp heX
    have hNLR : N.edge e ∈ L.edgeSet ∪ R.edgeSet := hLR.edgeSet_union.symm ▸ N.mem_edges e
    have hNR := hNLR.resolve_left (fun he => hC ((hNsig e).mpr he))
    intro v hv
    obtain ⟨_, hvV, hve⟩ := hv
    let a : D.V := ⟨v, hvV⟩
    obtain ⟨r, hrM, hrN⟩ := common a
    obtain ⟨x, hx, hxe⟩ := M.incidence e a hve
    obtain ⟨y, hy, hye⟩ := N.incidence e a hve
    have hxl := L.vertex_mem_of_inc ((inc_iff_of_le hLR.left_le hML).mpr hxe)
    have hyr := R.vertex_mem_of_inc ((inc_iff_of_le hLR.right_le hNR).mpr hye)
    rcases (show r ∈ L.vertexSet ∪ R.vertexSet from hLR.vertexSet_union.symm ▸ M.bag_inside a hrM)
      with hrL | hrR
    · exact Or.inr ⟨hvV, separation_meets_bag hLR (N.connected a) hrN hy hrL hyr⟩
    · exact Or.inl ⟨hvV, separation_meets_bag hLR (M.connected a) hx hrM hxl hrR⟩
  let P := K.deleteVertices badᶜ
  let Q := K.deleteEdges P.edgeSet
  have hSep : K.IsSeparation P Q :=
    GM17.isSeparation_deleteEdges (deleteVertices_le _ _) le_rfl
      (union_eq_right.mpr (deleteVertices_le K badᶜ).vertexSet_subset)
      (union_eq_right.mpr (deleteVertices_le K badᶜ).edgeSet_subset)
  have hPO : separationOrder P Q < τ.order := by
    have hPV : P.vertexSet = bad := by
      change K.vertexSet \ badᶜ = bad
      rw [Set.sdiff_compl, inter_eq_right.mpr hBadV]
    change (P.vertexSet ∩ K.vertexSet).ncard < τ.order
    rw [inter_eq_left.mpr (deleteVertices_le K badᶜ).vertexSet_subset, hPV]
    exact hBadCard.trans_lt (by omega)
  have hP : (P, Q) ∈ τ.orientation :=
    (τ.tangle.axiom1 hSep hPO).resolve_right (fun hQ => τ.tangle.axiom3 hQ rfl)
  have hTwo : 2 ≤ τ.order := by have := σ.tangle.one_le; omega
  apply theorem_2_3_proof τ.tangle hTwo (hSub hCF) h hP
  refine subset_antisymm ((union_le (union_le (τ.tangle.isSeparation (hSub hCF)).left_le
    hXY.right_le) hSep.left_le).edgeSet_subset) ?_
  intro e he
  change e ∈ (C.edgeSet ∪ Y.edgeSet) ∪ P.edgeSet
  by_cases hC : e ∈ C.edgeSet
  · exact Or.inl (Or.inl hC)
  by_cases hY : e ∈ Y.edgeSet
  · exact Or.inl (Or.inr hY)
  exact Or.inr ⟨he, fun v hv hv' => hv (failed ⟨e, he⟩ hC hY hv')⟩

end Paper2.Integration
