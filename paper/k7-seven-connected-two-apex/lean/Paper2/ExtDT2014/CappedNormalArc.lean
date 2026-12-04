module

public import Paper2.ExtDT2014.CuffedDiscs
public import Paper2.ExtDT2014.PortrayalDiscs
import GraphMinor.GM11.RadialChord
import GraphMinor.GM11.Section6
import GraphMinor.GM17.ArcDisc
import GraphMinor.GM17.CellPartitionFace
import GraphMinor.GM17.PasteCuff
import GraphMinor.Surface.DiscArcs
import GraphMinor.Surface.PlaneDisc

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

private theorem split_disc_along_chord {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {D I J L : Set Z} {u v : Z} (hZ : IsClosedSurface Z) (hD : IsClosedDisc D)
    (hI : IsLineWithEnds I u v) (hJ : IsLineWithEnds J u v)
    (hu : I ∪ J = discBd D) (hi : I ∩ J = {u, v})
    (hL : IsLineWithEnds L u v) (hLD : L ⊆ D) (hLb : L ∩ discBd D = {u, v}) :
    ∃ B ⊆ D, IsClosedDisc B ∧ discBd B = I ∪ L ∧ B ∩ discBd D = I := by
  let P := ({u, v} : Set Z)
  have hp : componentsIn (discBd D \ P) = {I \ P, J \ P} := by
    rw [← hu, union_sdiff_distrib]
    refine componentsIn_union_eq_pair
      (isPathConnected_sdiff_pair hI).isConnected.isPreconnected
      (isPathConnected_sdiff_pair hJ).isConnected.isPreconnected
      (isPathConnected_sdiff_pair hI).nonempty (isPathConnected_sdiff_pair hJ).nonempty ?_ ?_
    · rw [show P = {u, v} from rfl, closure_sdiff_pair hI]
      exact disjoint_left.mpr fun z hzi hzj => hzj.2 (hi ▸ ⟨hzi, hzj.1⟩)
    · rw [show P = {u, v} from rfl, closure_sdiff_pair hJ]
      exact disjoint_left.mpr fun z hzi hzj => hzi.2 (hi ▸ ⟨hzi.1, hzj⟩)
  obtain ⟨A₁, A₂, B₁, B₂, _, hc, hB₁, hB₂, hBU, _, h₁, h₂, _⟩ :=
    disc_iArc D L u v hD hLD hL.ne' hL hLb
  have hI' : I \ P ∈ componentsIn (discBd D \ P) := hp.symm ▸ mem_insert _ _
  rw [hc] at hI'
  have hB (B : Set Z) (hBD : B ⊆ D) (hB : IsClosedDisc B) (hbd : discBd B = (I \ P) ∪ L) :
      IsClosedDisc B ∧ discBd B = I ∪ L ∧ B ∩ discBd D = I := by
    have hbd' : discBd B = I ∪ L := by
      rw [hbd]
      ext z
      have hP : z ∈ P → z ∈ L := fun hz => pair_subset hL.left_mem hL.right_mem hz
      simp only [mem_union, mem_sdiff]
      tauto
    refine ⟨hB, hbd', subset_antisymm ?_ ?_⟩
    · rintro z ⟨hzB, hzD⟩
      have hz : z ∈ discBd B := by
        by_contra hn
        have hOpen := hB.isOpen_discInt hZ.isSurface.2.2
        have hzInt := interior_maximal ((discInt_subset B).trans hBD) hOpen
          (show z ∈ discInt B from ⟨hzB, hn⟩)
        exact ((IsClosedDisc.frontier_eq_discBd hZ hD).symm ▸ hzD : z ∈ frontier D).2 hzInt
      rcases (hbd' ▸ hz : z ∈ I ∪ L) with h | h
      · exact h
      · exact (pair_subset hI.left_mem hI.right_mem) (hLb ▸ ⟨h, hzD⟩)
    · intro z hz
      exact ⟨Surface.discBd_subset _ (hbd'.symm ▸ Or.inl hz), hu ▸ Or.inl hz⟩
  rcases hI' with h | h
  · exact ⟨B₁, hBU ▸ subset_union_left, hB B₁ (hBU ▸ subset_union_left) hB₁ (h.symm ▸ h₁)⟩
  · exact ⟨B₂, hBU ▸ subset_union_right, hB B₂ (hBU ▸ subset_union_right) hB₂
      ((mem_singleton_iff.mp h).symm ▸ h₂)⟩

/-- Complete the small disc cut off by a short normal arc using a chord
in the corresponding cap. The resulting disc has the same trace on the
portrayal surface, and avoids every other open cap. -/
theorem exists_small_disc_across_cap {V E : Type} {G : Hypergraph V E}
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : GM10.IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    {Z : Type} [TopologicalSpace Z] (cap : GM19.IsCappedSurface π.S Z)
    {F Θ : Set π.S} {u v : π.S} (hΘ : Θ ∈ cuffs π.S) (hu : u ∈ Θ)
    (hF : IsLineWithEnds F u v) (hFb : F ∩ bd π.S = {u, v}) (hFn : π.Γ.IsNormal F)
    (hcount : (F ∩ π.Γ.N).ncard ≤ r)
    {L : Set Z} (hL : IsLineWithEnds L (cap.emb u) (cap.emb v))
    (hLD : L ⊆ closure (cap.cuffDisc Θ)) (hLb : L ∩ (cap.emb '' Θ) = {cap.emb u, cap.emb v}) :
    ∃ Δ : Set Z, IsClosedDisc Δ ∧ discBd Δ = cap.emb '' F ∪ L ∧
      IsSmallWrt T (π.areaGraph (cap.emb ⁻¹' Δ)) ∧
      ∀ Ψ ∈ cuffs π.S, Ψ ≠ Θ → Disjoint Δ (cap.cuffDisc Ψ) := by
  let : T2Space π.S := π.isSurface.2.1
  let : T2Space Z := cap.isSurface.2.1
  obtain ⟨B, _, hB, hFB, hBF, hsmall, _, _, _⟩ :=
    (smallDiscs_of_redundant_portrayal hT π htrue hw hred).2 F u v hF hFb hFn hcount
  obtain ⟨I, J, Θ', hΘ', hI, hJ, hU, hIJ, hFI, hFi, hBbd, _⟩ :=
    arc_disc_data π.isSurface hF hFb hB hFB hBF
  have he := GM17.cuff_eq hΘ' hΘ (hU ▸ Or.inl hI.left_mem) hu
  rw [he] at hU
  let D := closure (cap.cuffDisc Θ)
  have hDb : discBd D = cap.emb '' Θ := cap.cuffDisc_bd Θ hΘ
  obtain ⟨K, hKD, hK, hKb, hKi⟩ := split_disc_along_chord cap.isClosedSurface
    (cap.cuffDisc_closedDisc Θ hΘ)
    (hI.map_of_embedding cap.isEmbedding) (hJ.map_of_embedding cap.isEmbedding)
    (by rw [hDb, ← image_union, hU])
    (by rw [← image_inter cap.isEmbedding.injective, hIJ, image_pair])
    hL hLD (hDb.symm ▸ hLb)
  have hBim : IsClosedDisc (cap.emb '' B) := image_emb_disc cap.isEmbedding hB
  have hImBd : discBd (cap.emb '' B) = cap.emb '' F ∪ cap.emb '' I := by
    rw [discBd_image cap.isEmbedding, ← hFI, image_union]
  have hKi' : K ∩ range cap.emb = cap.emb '' I := by
    calc
      K ∩ range cap.emb = K ∩ (D ∩ range cap.emb) := by
        rw [← inter_assoc, inter_eq_left.mpr hKD]
      _ = cap.emb '' I := by rw [cuffClosure_inter_range π.isSurface cap hΘ, ← hDb, hKi]
  have hmeet : cap.emb '' B ∩ K = cap.emb '' I := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hzB, hzK⟩
      exact hKi' ▸ ⟨hzK, image_subset_range _ _ hzB⟩
    · rintro z hz
      have hzK : z ∈ K := (hKi'.symm ▸ hz : z ∈ K ∩ range cap.emb).1
      apply mem_inter
      · exact image_mono (fun x hx => Surface.discBd_subset _ (hFI ▸ Or.inr hx)) hz
      · exact hzK
  obtain ⟨hΔ, hΔb⟩ := disc_union _ _ _ _ _ hBim hK
    (hI.map_of_embedding cap.isEmbedding) hmeet
    (hImBd.symm ▸ subset_union_right) (hKb.symm ▸ subset_union_left)
  refine ⟨cap.emb '' B ∪ K, hΔ, ?_, ?_, ?_⟩
  · rw [hΔb, hImBd, hKb]
    ext z
    have hxF : z ∈ cap.emb '' F → z ∉ (cap.emb '' I) \ {cap.emb u, cap.emb v} := by
      rintro hFz ⟨hIz, hn⟩
      apply hn
      rw [← image_pair, ← hFi, image_inter cap.isEmbedding.injective]
      exact ⟨hFz, hIz⟩
    have hxL : z ∈ L → z ∉ (cap.emb '' I) \ {cap.emb u, cap.emb v} := by
      rintro hLz ⟨⟨w, hw, rfl⟩, hn⟩
      exact hn (hLb ▸ ⟨hLz, mem_image_of_mem _ (hU ▸ Or.inl hw)⟩)
    have hends : z ∈ ({cap.emb u, cap.emb v} : Set Z) → z ∈ L :=
      fun hz => pair_subset hL.left_mem hL.right_mem hz
    simp only [mem_union, mem_sdiff] at hxF hxL ⊢
    tauto
  · have he : cap.emb ⁻¹' (cap.emb '' B ∪ K) = B := by
      ext z
      constructor
      · rintro (hz | hz)
        · exact cap.isEmbedding.injective.mem_set_image.mp hz
        · have hzI : cap.emb z ∈ cap.emb '' I := hKi' ▸ ⟨hz, mem_range_self z⟩
          exact Surface.discBd_subset _ (hFI ▸ Or.inr (cap.isEmbedding.injective.mem_set_image.mp hzI))
      · exact fun hz => Or.inl (mem_image_of_mem _ hz)
    rwa [he]
  · intro Ψ hΨ hne
    refine disjoint_left.mpr ?_
    rintro z (hz | hz) hzΨ
    · exact cap.notMem_range hΨ hzΨ (image_subset_range _ _ hz)
    · exact disjoint_left.mp (cap.cuffDisc_disjoint Θ hΘ Ψ hΨ hne.symm)
        (hKD hz) (subset_closure hzΨ)

end Paper2.ExtDT2014
