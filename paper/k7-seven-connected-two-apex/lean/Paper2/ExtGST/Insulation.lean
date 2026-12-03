module

public import GraphMinor.GM22.Section2Basic
public import GraphMinor.GM06.Section3Induce

@[expose] public section

namespace Paper2.ExtGST

open Set Graph GraphMinor Surface GM06 GM09 GM22

variable {S : Type} [TopologicalSpace S]

/-- Moving the insulation boundaries to a larger drawing and shrinking the
attachment set preserve insulation. -/
private theorem insulation_mono {B D : Drawing S} {Y Y' : Set S} {h : ℕ} {v : S}
    (hv : IsInsulated B Y h v) (hBD : B.U ⊆ D.U) (hY : Y' ⊆ Y) :
    IsInsulated D Y' h v := by
  obtain ⟨Δ, hdisc, hnest, hends⟩ := hv
  exact ⟨Δ, fun i => ⟨(hdisc i).1, (hdisc i).2.1, (hdisc i).2.2.trans hBD⟩,
    hnest, fun ht => ⟨(hends ht).1, (hends ht).2.mono_left hY⟩⟩

variable [T2Space S]

private theorem embedded_delete {α β : Type} (D : Drawing S)
    (ιV : S ↪ α) (ιE : Set S ↪ β) (T : Set S) :
    (induceDrawing D (D.V \ T)).toEmbeddedGraph ιV ιE =
      (D.toEmbeddedGraph ιV ιE).deleteVerts (ιV '' T) := by
  refine Graph.ext ?_ fun e x y => ?_
  · rw [vertexSet_deleteVerts]
    change ιV '' (induceDrawing D (D.V \ T)).V = ιV '' D.V \ ιV '' T
    rw [induceDrawing_V D sdiff_subset, image_sdiff ιV.injective]
  · change (∃ f u v, (induceDrawing D (D.V \ T)).toGraph.IsLink f u v ∧
        ιE f = e ∧ ιV u = x ∧ ιV v = y) ↔ _
    simp only [induceDrawing_toGraph_deleteVerts, deleteVerts_isLink]
    constructor
    · rintro ⟨f, u, v, ⟨hl, hu, hv⟩, rfl, rfl, rfl⟩
      exact ⟨⟨f, u, v, hl, rfl, rfl, rfl⟩,
        fun h => hu (ιV.injective.mem_set_image.1 h),
        fun h => hv (ιV.injective.mem_set_image.1 h)⟩
    · rintro ⟨⟨f, u, v, hl, rfl, rfl, rfl⟩, hu, hv⟩
      exact ⟨f, u, v, ⟨hl, fun h => hu (mem_image_of_mem ιV h),
        fun h => hv (mem_image_of_mem ιV h)⟩, rfl, rfl, rfl⟩

/-- The single vertex deletion conclusion of GM XXII (3.1), at a fixed
terminal and insulation bound. -/
def DeleteInsulatedVertex (k h : ℕ) : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S], IsSurface S →
    ∀ {α β : Type} (G Γ K L : Graph α β), V(G).Finite → E(G).Finite →
      Γ ≤ G → K ≤ G → V(G) = V(Γ) ∪ V(K) → E(G) = E(Γ) ∪ E(K) →
      ∀ (D : Drawing S) (ιV : S ↪ α) (ιE : Set S ↪ β), Γ = D.toEmbeddedGraph ιV ιE →
      ∀ v ∈ D.V, IsInsulated D (ιV ⁻¹' (V(Γ) ∩ V(K))) h v →
      ∀ Z ⊆ V(K), Z.ncard ≤ k → L ≤ G →
      ∃ L' ≤ G.deleteVerts {ιV v},
        HasSameEffectOn L' L Z ∧ subgraphInter G L' K ≤ L

/-- Single vertex deletion can be applied repeatedly when one fixed
subdrawing supplies insulation for every deleted vertex. -/
theorem delete_insulated_set {k h : ℕ} (deleteOne : DeleteInsulatedVertex k h) :
    ∀ {S : Type} [TopologicalSpace S] [T2Space S], IsSurface S →
      ∀ {α β : Type} (ιV : S ↪ α) (ιE : Set S ↪ β) (D B : Drawing S)
        (G K L : Graph α β) (F : Set S) (Z : Set α),
        let Γ := D.toEmbeddedGraph ιV ιE
        V(G).Finite → E(G).Finite → Γ ≤ G → K ≤ G →
        V(G) = V(Γ) ∪ V(K) → E(G) = E(Γ) ∪ E(K) →
        L ≤ G → Z ⊆ V(K) → Z.ncard ≤ k →
        B.IsSubdrawing D → F ⊆ D.V → Disjoint F B.V →
        Disjoint (ιV '' F) V(K) →
        (∀ v ∈ F, IsInsulated B (ιV ⁻¹' (V(Γ) ∩ V(K))) h v) →
        ∃ L' ≤ G.deleteVerts (ιV '' F),
          HasSameEffectOn L' L Z ∧ subgraphInter G L' K ≤ L := by
  intro S _ _ hS α β ιV ιE D B G K L F Z Γ hVG hEG hΓG hKG hVG_eq hEG_eq
    hLG hZ hZk hBD hFD hFB hFK hIns
  classical
  have hFin := D.finite_V.subset hFD
  revert hFD hFB hFK hIns
  refine Set.Finite.induction_on F hFin ?_ ?_
  · intro _ _ _ _
    simpa only [image_empty, deleteVerts_empty] using
      (show ∃ L' ≤ G, HasSameEffectOn L' L Z ∧ subgraphInter G L' K ≤ L from
        ⟨L, hLG, rfl, subgraphInter_le_left hLG hKG⟩)
  · intro v T hvT _ ih hiD hiB hiK hiIns
    have hTi : T ⊆ insert v T := subset_insert v T
    have hTD : T ⊆ D.V := hTi.trans hiD
    have hTB : Disjoint T B.V := hiB.mono_left hTi
    have hTK : Disjoint (ιV '' T) V(K) := hiK.mono_left (image_mono hTi)
    obtain ⟨M, hM, hMeff, hMout⟩ := ih hTD hTB hTK (fun w hw => hiIns w (hTi hw))
    let D' := induceDrawing D (D.V \ T)
    let G' := G.deleteVerts (ιV '' T)
    let Γ' := D'.toEmbeddedGraph ιV ιE
    have hΓ' : Γ' = Γ.deleteVerts (ιV '' T) := embedded_delete D ιV ιE T
    have hG'G : G' ≤ G := deleteVerts_le
    have hΓ'Γ : Γ' ≤ Γ := hΓ'.symm ▸ deleteVerts_le
    have hΓ'G' : Γ' ≤ G' := by
      rw [hΓ']
      refine ⟨?_, fun e x y hxy => ?_⟩
      · intro w hw
        rw [vertexSet_deleteVerts] at hw
        change w ∈ V(G.deleteVerts _)
        rw [vertexSet_deleteVerts]
        exact ⟨hΓG.vertexSet_mono hw.1, hw.2⟩
      · rw [deleteVerts_isLink] at hxy
        exact (deleteVerts_isLink G _).2 ⟨hΓG.isLink_mono hxy.1, hxy.2⟩
    have hKoff : ∀ x ∈ V(K), x ∉ ιV '' T := disjoint_left.1 hTK.symm
    have hKG' : K ≤ G' := by
      refine ⟨?_, fun e x y hxy => ?_⟩
      · intro w hw
        change w ∈ V(G.deleteVerts _)
        rw [vertexSet_deleteVerts]
        exact ⟨hKG.vertexSet_mono hw, hKoff w hw⟩
      · exact (deleteVerts_isLink G _).2
          ⟨hKG.isLink_mono hxy, hKoff x hxy.left_mem, hKoff y hxy.right_mem⟩
    have hV' : V(G') = V(Γ') ∪ V(K) := by
      rw [hΓ', vertexSet_deleteVerts, hVG_eq, vertexSet_deleteVerts]
      ext w
      exact ⟨fun ⟨hw, hn⟩ => hw.imp (fun hz => ⟨hz, hn⟩) id,
        fun hw => hw.elim (fun ⟨hz, hn⟩ => ⟨Or.inl hz, hn⟩)
          (fun hz => ⟨Or.inr hz, (disjoint_left.1 hTK.symm) hz⟩)⟩
    have hE' : E(G') = E(Γ') ∪ E(K) := by
      ext e
      constructor
      · intro he
        obtain ⟨x, y, hl⟩ := G'.exists_isLink_of_mem_edgeSet he
        obtain ⟨hlG, hx, hy⟩ := (deleteVerts_isLink G _).1 hl
        have heG := hlG.edge_mem
        rw [hEG_eq] at heG
        rcases heG with heΓ | heK
        · have hlΓ := (hΓG.isLink_iff heΓ).2 hlG
          exact Or.inl (hΓ' ▸ ((deleteVerts_isLink Γ _).2 ⟨hlΓ, hx, hy⟩).edge_mem)
        · exact Or.inr heK
      · intro he
        exact union_subset hΓ'G'.edgeSet_mono hKG'.edgeSet_mono he
    have hBD' : B.IsSubdrawing D' := by
      refine ⟨?_, ?_⟩
      · rw [induceDrawing_V D sdiff_subset]
        exact fun w hw => ⟨hBD.1 hw, disjoint_left.1 hTB.symm hw⟩
      · intro e he
        rw [induceDrawing_E]
        refine ⟨hBD.2 he, fun w hw => ⟨hw.2, ?_⟩⟩
        rw [← hBD.closure_inter_V he] at hw
        exact disjoint_left.1 hTB.symm hw.2
    have hvD' : v ∈ D'.V := by
      rw [induceDrawing_V D sdiff_subset]
      exact ⟨hiD (mem_insert v T), hvT⟩
    have hvIns := insulation_mono (hiIns v (mem_insert v T)) hBD'.U_subset
      (preimage_mono (inter_subset_inter_left _ hΓ'Γ.vertexSet_mono))
    obtain ⟨N, hN, hNeff, hNout⟩ := deleteOne hS G' Γ' K M
      (hVG.subset hG'G.vertexSet_mono) (hEG.subset hG'G.edgeSet_mono)
      hΓ'G' hKG' hV' hE' D' ιV ιE rfl v hvD' hvIns Z hZ hZk hM
    have hN' : N ≤ G' := hN.trans deleteVerts_le
    have hN'' : N ≤ G := hN'.trans hG'G
    refine ⟨N, ?_, hNeff.trans hMeff, ?_⟩
    · have hdd : G'.deleteVerts {ιV v} = G.deleteVerts (ιV '' insert v T) := by
        refine Graph.ext ?_ fun e x y => ?_
        · simp only [G', vertexSet_deleteVerts, image_insert_eq]
          ext w
          simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
          tauto
        · simp only [G', deleteVerts_isLink, image_insert_eq, mem_singleton_iff, mem_insert_iff]
          tauto
      exact hdd ▸ hN
    · have heq : subgraphInter G N K = subgraphInter G' N K := by
        refine Graph.ext rfl fun e x y => ?_
        rw [subgraphInter_isLink hN'' hKG, subgraphInter_isLink hN' hKG']
      rw [heq]
      exact le_trans (le_subgraphInter (hM.trans hG'G) hKG hNout
        (subgraphInter_le_right hN' hKG')) hMout

end Paper2.ExtGST
