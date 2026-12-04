module

public import Paper2.ExtDT2014.CappedCircuitDiscs
public import Paper2.ExtDT2014.CuffThetaDisc
import GraphMinor.GM17.CellPartitionFace
import GraphMinor.GM11.RadialChord
import GraphMinor.Surface.ArcTools
import GraphMinor.Surface.Fan

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

private theorem branch_off_chord {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (hZ : IsClosedSurface Z) {D L : Set Z} {u v w q : Z} (hD : IsClosedDisc D)
    (hL : IsLineWithEnds L u v) (hLD : L ⊆ D) (hLb : L ∩ discBd D = {u, v})
    (hw : w ∈ L) (hq : q ∈ discBd D) (hqL : q ∉ L) :
    ∃ Q, IsLineWithEnds Q w q ∧ Q ⊆ D ∧ Q ∩ L = {w} ∧ Q ∩ discBd D ⊆ {w, q} := by
  obtain ⟨A₀, A₁, D₀, D₁, _, hcomp, hD₀, hD₁, hUnion, _, hb₀, hb₁, _⟩ :=
    disc_iArc D L u v hD hLD hL.ne' hL hLb
  have hq' : q ∈ discBd D \ ({u, v} : Set Z) :=
    ⟨hq, fun h => hqL (pair_subset hL.left_mem hL.right_mem h)⟩
  have hq₀ : q ∈ A₀ ∨ q ∈ A₁ := by
    let A := connectedComponentIn (discBd D \ ({u, v} : Set Z)) q
    have hA : A ∈ componentsIn (discBd D \ ({u, v} : Set Z)) :=
      ⟨q, hq', rfl⟩
    have hqA : q ∈ A := mem_connectedComponentIn hq'
    rw [hcomp] at hA
    exact hA.elim (fun h => Or.inl (h ▸ hqA)) (fun h => Or.inr (h ▸ hqA))
  have make {B A : Set Z} (hB : IsClosedDisc B) (hBA : B ⊆ D)
      (hb : discBd B = A ∪ L) (hqA : q ∈ A) :
      ∃ Q, IsLineWithEnds Q w q ∧ Q ⊆ D ∧ Q ∩ L = {w} ∧ Q ∩ discBd D ⊆ {w, q} := by
    have hwB : w ∈ discBd B := hb.symm ▸ Or.inr hw
    have hqB : q ∈ discBd B := hb.symm ▸ Or.inl hqA
    obtain ⟨Q, hQ, hQB, hQbd⟩ := Surface.exists_chord hB hwB hqB
      (fun h => hqL (h ▸ hw))
    refine ⟨Q, hQ, hQB.trans hBA, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hQ.left_mem, hw⟩), ?_⟩
    · intro z hz
      rcases (hQbd ▸ ⟨hz.1, hb.symm ▸ Or.inr hz.2⟩ : z ∈ ({w, q} : Set Z)) with h | h
      · exact h
      · exact (hqL (h ▸ hz.2)).elim
    · intro z hz
      apply hQbd.subset
      refine ⟨hz.1, ?_⟩
      by_contra hn
      have hzi : z ∈ interior D :=
        interior_maximal ((discInt_subset B).trans hBA)
          (hB.isOpen_discInt hZ.isSurface.2.2) ⟨hQB hz.1, hn⟩
      exact ((IsClosedDisc.frontier_eq_discBd hZ hD).symm ▸ hz.2 : z ∈ frontier D).2 hzi
  rcases hq₀ with h | h
  · exact make hD₀ (hUnion ▸ subset_union_left) hb₀ h
  · exact make hD₁ (hUnion ▸ subset_union_right) hb₁ h

/-- A short normal line may touch its cuff between its ends. Splitting
at those contacts gives a small disc for its union with a cap chord,
while every other open cap stays outside. -/
theorem exists_small_disc_across_cap_with_contacts
    {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z] [T2Space Z]
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (cap : GM19.IsCappedSurface π.S Z)
    {Θ : Set π.S} (hΘ : Θ ∈ cuffs π.S)
    (point : Set π.S → π.S) (hpoint : ∀ c ∈ π.Γ.C, point c ∈ c)
    (hm : m ≤ r) (hbudget : m + m * p < θ)
    {F : Set π.S} {u v : π.S} (hu : u ∈ Θ) (hv : v ∈ Θ)
    (hF : IsLineWithEnds F u v) (hFb : F ∩ bd π.S ⊆ Θ) (hn : π.Γ.IsNormal F)
    (hcount : (F ∩ π.Γ.N).ncard ≤ m)
    {L : Set Z} (hL : IsLineWithEnds L (cap.emb u) (cap.emb v))
    (hLD : L ⊆ closure (cap.cuffDisc Θ))
    (hLb : L ∩ (cap.emb '' Θ) = {cap.emb u, cap.emb v}) :
    ∃ Δ : Set Z, IsClosedDisc Δ ∧ discBd Δ = cap.emb '' F ∪ L ∧
      IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) Δ) ∧
      ∀ Ψ ∈ cuffs π.S, Ψ ≠ Θ → Disjoint Δ (cap.cuffDisc Ψ) := by
  let : T2Space π.S := π.isSurface.2.1
  let D := closure (cap.cuffDisc Θ)
  have hDb : discBd D = cap.emb '' Θ := cap.cuffDisc_bd Θ hΘ
  have hDR : D ∩ range cap.emb = cap.emb '' Θ := cuffClosure_inter_range π.isSurface cap hΘ
  have hExtra : ∀ (n : ℕ) (F : Set π.S) (u v : π.S), (F ∩ π.Γ.N).ncard = n →
      u ∈ Θ → v ∈ Θ → IsLineWithEnds F u v → F ∩ bd π.S ⊆ Θ →
      π.Γ.IsNormal F → n ≤ m →
      ∀ L : Set Z, IsLineWithEnds L (cap.emb u) (cap.emb v) →
        L ⊆ D → L ∩ (cap.emb '' Θ) = {cap.emb u, cap.emb v} →
        ∃ Δ : Set Z, IsClosedDisc Δ ∧ discBd Δ = cap.emb '' F ∪ L ∧
          IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) Δ) ∧
          ∀ Ψ ∈ cuffs π.S, Ψ ≠ Θ → Disjoint Δ (cap.cuffDisc Ψ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F u v hnCard hu hv hF hFb hn hnBound L hL hLD hLb
      have hfN {x : π.S} (hx : x ∈ F ∩ bd π.S) : x ∈ π.Γ.N :=
        hn ⟨hx.1, π.Γ.bd_subset hx.2⟩
      have hEnds : ({u, v} : Set π.S) ⊆ F ∩ bd π.S :=
        pair_subset ⟨hF.left_mem, cuff_subset hΘ hu⟩ ⟨hF.right_mem, cuff_subset hΘ hv⟩
      by_cases hProper : F ∩ bd π.S = {u, v}
      · let e := Homeomorph.refl Z
        obtain ⟨Δ, hd, hb, hs, ha⟩ := exists_small_capped_disc_of_normal_arc_and_chord
          hT π htrue hw hred cap point hpoint e (U := cap.emb '' F ∪ L) hΘ hu hF hProper hn
          (hnCard.symm ▸ hnBound.trans hm) hL hLD hLb (by simp [e])
          (X := F ∩ π.Γ.N) inter_subset_right Subset.rfl
          ((Nat.add_le_add (hnCard.symm ▸ hnBound) (Nat.mul_le_mul_right p (hnCard.symm ▸ hnBound))).trans_lt hbudget)
          (by simp [e])
        exact ⟨Δ, hd, hb, hs, by simpa only [e, Homeomorph.refl_apply, Homeomorph.coe_refl, preimage_id] using ha⟩
      obtain ⟨q, hq, hqne⟩ := not_subset.mp (fun h => hProper (h.antisymm hEnds))
      have hqu : q ≠ u := fun h => hqne (Or.inl h)
      have hqv : q ≠ v := fun h => hqne (Or.inr h)
      have hqΘ := hFb hq
      obtain ⟨F₀, F₁, hF₀, hF₁, hFF, hFI⟩ := hF.split hq.1 hqu hqv
      have hF₀F : F₀ ⊆ F := hFF ▸ subset_union_left
      have hF₁F : F₁ ⊆ F := hFF ▸ subset_union_right
      have hNoU : u ∉ F₁ := fun h => hqu.symm (mem_singleton_iff.mp (hFI ▸ ⟨hF₀.left_mem, h⟩))
      have hNoV : v ∉ F₀ := fun h => hqv.symm (mem_singleton_iff.mp (hFI ▸ ⟨h, hF₁.right_mem⟩))
      have hSmall₀ : (F₀ ∩ π.Γ.N).ncard < n := by
        rw [← hnCard]
        apply ncard_lt_ncard (ssubset_of_subset_not_subset (inter_subset_inter_left _ hF₀F) _)
          (π.Γ.finite_N.inter_of_right _)
        exact fun h => hNoV (h ⟨hF.right_mem, hfN (hEnds (Or.inr rfl))⟩).1
      have hSmall₁ : (F₁ ∩ π.Γ.N).ncard < n := by
        rw [← hnCard]
        apply ncard_lt_ncard (ssubset_of_subset_not_subset (inter_subset_inter_left _ hF₁F) _)
          (π.Γ.finite_N.inter_of_right _)
        exact fun h => hNoU (h ⟨hF.left_mem, hfN (hEnds (Or.inl rfl))⟩).1
      obtain ⟨w, hwL, hwEnds⟩ := line_inner_nonempty hL
      have hwR : w ∉ range cap.emb := fun h => hwEnds (hLb ▸ ⟨hwL, hDR ▸ ⟨hLD hwL, h⟩⟩)
      have hqL : cap.emb q ∉ L := fun h =>
        hqne (by simpa only [← image_pair, cap.isEmbedding.injective.mem_set_image] using
          (hLb ▸ ⟨h, mem_image_of_mem _ hqΘ⟩ : cap.emb q ∈ ({cap.emb u, cap.emb v} : Set Z)))
      obtain ⟨Q, hQ, hQD, hQL, hQb⟩ := branch_off_chord cap.isClosedSurface
        (cap.cuffDisc_closedDisc Θ hΘ) hL hLD (hDb.symm ▸ hLb) hwL
        (hDb.symm ▸ mem_image_of_mem _ hqΘ) hqL
      obtain ⟨L₀, L₁, hL₀, hL₁, hLL, hLI⟩ := hL.split hwL
        (fun h => hwEnds (Or.inl h)) (fun h => hwEnds (Or.inr h))
      have hL₀L : L₀ ⊆ L := hLL ▸ subset_union_left
      have hL₁L : L₁ ⊆ L := hLL ▸ subset_union_right
      have hL₀R : L₀ ∩ range cap.emb ⊆ {cap.emb u} := by
        rintro x ⟨h₀, hx⟩
        rcases (hLb ▸ ⟨hL₀L h₀, hDR ▸ ⟨hLD (hL₀L h₀), hx⟩⟩ :
            x ∈ ({cap.emb u, cap.emb v} : Set Z)) with h | h
        · exact h
        · have hvw : cap.emb v ∈ ({w} : Set Z) := hLI ▸
            (show cap.emb v ∈ L₀ ∩ L₁ from ⟨h ▸ h₀, hL₁.right_mem⟩)
          exact (hwR ((mem_singleton_iff.mp hvw) ▸ mem_range_self _)).elim
      have hL₁R : L₁ ∩ range cap.emb ⊆ {cap.emb v} := by
        rintro x ⟨h₁, hx⟩
        rcases (hLb ▸ ⟨hL₁L h₁, hDR ▸ ⟨hLD (hL₁L h₁), hx⟩⟩ :
            x ∈ ({cap.emb u, cap.emb v} : Set Z)) with h | h
        · have huw : cap.emb u ∈ ({w} : Set Z) := hLI ▸
            (show cap.emb u ∈ L₀ ∩ L₁ from ⟨hL₀.left_mem, h ▸ h₁⟩)
          exact (hwR ((mem_singleton_iff.mp huw) ▸ mem_range_self _)).elim
        · exact h
      have hQR : Q ∩ range cap.emb ⊆ {cap.emb q} := by
        rintro x ⟨hx, hxR⟩
        rcases hQb ⟨hx, hDb.symm ▸ hDR ▸ ⟨hQD hx, hxR⟩⟩ with h | h
        · exact (hwR (h ▸ hxR)).elim
        · exact h
      have hLine₀ : IsLineWithEnds (L₀ ∪ Q) (cap.emb u) (cap.emb q) :=
        Surface.IsLineWithEnds.union hL₀ hQ (subset_antisymm
          (fun x hx => hQL ▸ ⟨hx.2, hL₀L hx.1⟩) (singleton_subset_iff.mpr ⟨hL₀.right_mem, hQ.left_mem⟩))
      have hLine₁ : IsLineWithEnds (Q ∪ L₁) (cap.emb q) (cap.emb v) :=
        Surface.IsLineWithEnds.union hQ.symm hL₁ (subset_antisymm
          (fun x hx => hQL ▸ ⟨hx.1, hL₁L hx.2⟩) (singleton_subset_iff.mpr ⟨hQ.left_mem, hL₁.left_mem⟩))
      have hEnd₀ : (L₀ ∪ Q) ∩ cap.emb '' Θ = {cap.emb u, cap.emb q} := by
        refine subset_antisymm (fun x hx => hx.1.elim
          (fun h => Or.inl (hL₀R ⟨h, image_subset_range _ _ hx.2⟩))
          (fun h => Or.inr (hQR ⟨h, image_subset_range _ _ hx.2⟩))) ?_
        exact pair_subset ⟨Or.inl hL₀.left_mem, mem_image_of_mem _ hu⟩
          ⟨Or.inr hQ.right_mem, mem_image_of_mem _ hqΘ⟩
      have hEnd₁ : (Q ∪ L₁) ∩ cap.emb '' Θ = {cap.emb q, cap.emb v} := by
        refine subset_antisymm (fun x hx => hx.1.elim
          (fun h => Or.inl (hQR ⟨h, image_subset_range _ _ hx.2⟩))
          (fun h => Or.inr (hL₁R ⟨h, image_subset_range _ _ hx.2⟩))) ?_
        exact pair_subset ⟨Or.inl hQ.right_mem, mem_image_of_mem _ hqΘ⟩
          ⟨Or.inr hL₁.right_mem, mem_image_of_mem _ hv⟩
      obtain ⟨Δ₀, hΔ₀, hb₀, hs₀, hc₀⟩ := ih _ hSmall₀ F₀ u q rfl hu hqΘ hF₀
        (fun _ hx => hFb ⟨hF₀F hx.1, hx.2⟩) (fun _ hx => hn ⟨hF₀F hx.1, hx.2⟩)
        (hSmall₀.le.trans hnBound) _ hLine₀ (union_subset (hL₀L.trans hLD) hQD) hEnd₀
      obtain ⟨Δ₁, hΔ₁, hb₁, hs₁, hc₁⟩ := ih _ hSmall₁ F₁ q v rfl hqΘ hv hF₁
        (fun _ hx => hFb ⟨hF₁F hx.1, hx.2⟩) (fun _ hx => hn ⟨hF₁F hx.1, hx.2⟩)
        (hSmall₁.le.trans hnBound) _ hLine₁ (union_subset hQD (hL₁L.trans hLD)) hEnd₁
      let B := L₀ ∪ cap.emb '' F₀
      let C := L₁ ∪ cap.emb '' F₁
      have hB : IsLineWithEnds B w (cap.emb q) :=
        Surface.IsLineWithEnds.union hL₀.symm (hF₀.map_of_embedding cap.isEmbedding)
          (subset_antisymm (fun _ hx => hL₀R ⟨hx.1, image_subset_range _ _ hx.2⟩)
            (singleton_subset_iff.mpr ⟨hL₀.left_mem, mem_image_of_mem _ hF₀.left_mem⟩))
      have hC : IsLineWithEnds C w (cap.emb q) :=
        Surface.IsLineWithEnds.union hL₁ (hF₁.symm.map_of_embedding cap.isEmbedding)
          (subset_antisymm (fun _ hx => hL₁R ⟨hx.1, image_subset_range _ _ hx.2⟩)
            (singleton_subset_iff.mpr ⟨hL₁.right_mem, mem_image_of_mem _ hF₁.right_mem⟩))
      have hQB : Q ∩ B ⊆ {w, cap.emb q} := by
        rintro x ⟨hx, h | h⟩
        · exact Or.inl (mem_singleton_iff.mp (hQL ▸ ⟨hx, hL₀L h⟩))
        · exact Or.inr (hQR ⟨hx, image_subset_range _ _ h⟩)
      have hCQ : C ∩ Q ⊆ {w, cap.emb q} := by
        rintro x ⟨h | h, hx⟩
        · exact Or.inl (mem_singleton_iff.mp (hQL ▸ ⟨hx, hL₁L h⟩))
        · exact Or.inr (hQR ⟨hx, image_subset_range _ _ h⟩)
      have hBC : B ∩ C ⊆ {w, cap.emb q} := by
        rintro x ⟨h₀ | h₀, h₁ | h₁⟩
        · exact Or.inl (mem_singleton_iff.mp (hLI ▸ ⟨h₀, h₁⟩))
        · have hx : x = cap.emb u := hL₀R ⟨h₀, image_subset_range _ _ h₁⟩
          exact (hNoU (cap.isEmbedding.injective.mem_set_image.mp (hx ▸ h₁))).elim
        · have hx : x = cap.emb v := hL₁R ⟨h₁, image_subset_range _ _ h₀⟩
          exact (hNoV (cap.isEmbedding.injective.mem_set_image.mp (hx ▸ h₀))).elim
        · apply Or.inr
          have h : x ∈ cap.emb '' (F₀ ∩ F₁) :=
            (image_inter cap.isEmbedding.injective).symm ▸ ⟨h₀, h₁⟩
          rwa [hFI, image_singleton] at h
      have hb : B ∪ C = cap.emb '' F ∪ L := by
        rw [← hFF, ← hLL, image_union]
        unfold B C
        ac_rfl
      have hNorm (c : Set π.S) (hc : c ∈ π.Γ.C) : Disjoint (cap.emb '' c) (B ∪ C) := by
        rw [hb]
        refine disjoint_left.mpr ?_
        rintro z ⟨x, hx, rfl⟩ (h | h)
        · exact (π.Γ.cell_subset_diff hc hx).2 (hn ⟨cap.isEmbedding.injective.mem_set_image.mp h,
            π.Γ.cell_subset_U hc hx⟩)
        · have hxΘ : cap.emb x ∈ cap.emb '' Θ := hDR ▸ ⟨hLD h, mem_range_self x⟩
          have he : x ∈ ({u, v} : Set π.S) := by
            rw [← image_pair] at hLb
            exact cap.isEmbedding.injective.mem_set_image.mp (hLb ▸ ⟨h, hxΘ⟩)
          exact (π.Γ.cell_subset_diff hc hx).2 (hfN (hEnds he))
      have hCut (x : π.S) (hx : x ∈ π.Γ.N) (hz : cap.emb x ∈ B ∪ C) : x ∈ F ∩ π.Γ.N := by
        refine ⟨?_, hx⟩
        rcases (hb ▸ hz : cap.emb x ∈ cap.emb '' F ∪ L) with h | h
        · exact cap.isEmbedding.injective.mem_set_image.mp h
        · have hxΘ : cap.emb x ∈ cap.emb '' Θ := hDR ▸ ⟨hLD h, mem_range_self x⟩
          rw [← image_pair] at hLb
          exact (hEnds (cap.isEmbedding.injective.mem_set_image.mp (hLb ▸ ⟨h, hxΘ⟩))).1
      obtain ⟨Δ, hΔsub, hΔ, hbΔ, hs⟩ := exists_small_disc_in_union_of_theta_discs π cap hT hw
        point hpoint hQ hB hC hQB hBC hCQ hΔ₀ hΔ₁
        (hb₀.trans (by unfold B; ac_rfl)) (hb₁.trans (by unfold C; ac_rfl))
        hs₀ hs₁ hNorm inter_subset_right hCut (by
          rw [hnCard]
          exact (Nat.add_le_add hnBound (Nat.mul_le_mul_right p hnBound)).trans_lt hbudget)
      exact ⟨Δ, hΔ, hbΔ.trans hb, hs, fun Ψ hΨ hne =>
        ((hc₀ Ψ hΨ hne).union_left (hc₁ Ψ hΨ hne)).mono_left hΔsub⟩
  exact hExtra _ F u v rfl hu hv hF hFb hn hcount L hL hLD hLb

end Paper2.ExtDT2014
