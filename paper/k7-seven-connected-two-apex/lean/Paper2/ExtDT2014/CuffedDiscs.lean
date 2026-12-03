module

public import GraphMinor.GM17.Basic
public import GraphMinor.GM19.Perimeter
import GraphMinor.Surface.DiscUnion
import GraphMinor.Surface.EdgeLens
import GraphMinor.Surface.SurfacePull

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set

/-- A cap meets the original surface precisely in its cuff. -/
theorem cuffClosure_inter_range {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (hS : IsSurface S) (cap : IsCappedSurface S T) {Θ : Set S} (hΘ : Θ ∈ cuffs S) :
    closure (cap.cuffDisc Θ) ∩ range cap.emb = cap.emb '' Θ := by
  let : T2Space S := hS.2.1
  have hbd := cap.cuffDisc_bd Θ hΘ
  refine subset_antisymm ?_ ?_
  · rintro x ⟨hx, hxR⟩
    apply hbd ▸ (show x ∈ discBd (closure (cap.cuffDisc Θ)) from ?_)
    by_contra hxB
    have hxcap : x ∈ cap.cuffDisc Θ := (cap.cuffDisc_eq_discInt hS hΘ).symm ▸
      (show x ∈ discInt (closure (cap.cuffDisc Θ)) from ⟨hx, hxB⟩)
    exact cap.notMem_range hΘ hxcap hxR
  · intro x hx
    exact ⟨discBd_subset _ (hbd.symm ▸ hx), image_subset_range _ _ hx⟩

private theorem glue_discs_along_boundary_segments {T I : Type} [TopologicalSpace T]
    [T2Space T] {D : Set T} (hD : IsClosedDisc D) (indices : Finset I)
    (E L : I → Set T) (a b : I → T)
    (hE : ∀ i ∈ indices, IsClosedDisc (E i))
    (hL : ∀ i ∈ indices, IsLineWithEnds (L i) (a i) (b i))
    (hinter : ∀ i ∈ indices, D ∩ E i = L i)
    (hseam : ∀ i ∈ indices, L i ⊆ discBd D ∩ discBd (E i))
    (hpair : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → E i ∩ E j ⊆ {a i, b i}) :
    IsClosedDisc (D ∪ ⋃ i ∈ indices, E i) ∧
    ∀ x ∈ discBd D, (∀ i ∈ indices, x ∉ L i \ {a i, b i}) →
      x ∈ discBd (D ∪ ⋃ i ∈ indices, E i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [hD]
  | insert i s hi ih =>
    have hi' : i ∈ insert i s := Finset.mem_insert_self _ _
    have hsub : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    let X := D ∪ ⋃ j ∈ s, E j
    obtain ⟨hX, hbdX⟩ := ih
      (fun j hj => hE j (hsub j hj)) (fun j hj => hL j (hsub j hj))
      (fun j hj => hinter j (hsub j hj)) (fun j hj => hseam j (hsub j hj))
      (fun j hj k hk hne => hpair j (hsub j hj) k (hsub k hk) hne)
    have hLi : L i ⊆ discBd X := by
      intro x hx
      apply hbdX x (hseam i hi' hx).1
      intro j hj hcut
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have hxi : x ∈ E i := discBd_subset _ (hseam i hi' hx).2
      have hxj : x ∈ E j := discBd_subset _ (hseam j (hsub j hj) hcut.1).2
      exact hcut.2 (hpair j (hsub j hj) i hi' hji ⟨hxj, hxi⟩)
    have hXi : X ∩ E i = L i := by
      apply Subset.antisymm
      · rintro x ⟨hx, hxi⟩
        rcases hx with hx | hx
        · exact hinter i hi' ▸ ⟨hx, hxi⟩
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
          have hp := hpair i hi' j (hsub j hj) hij ⟨hxi, hxj⟩
          rcases hp with rfl | rfl
          · exact (hL i hi').left_mem
          · exact (hL i hi').right_mem
      · intro x hx
        have hp : x ∈ D ∩ E i := (hinter i hi').symm ▸ hx
        exact ⟨Or.inl hp.1, hp.2⟩
    obtain ⟨hdisc, hbd⟩ := disc_union X (E i) (L i) (a i) (b i)
      hX (hE i hi') (hL i hi') hXi hLi (fun x hx => (hseam i hi' hx).2)
    have hX' : D ∪ ⋃ j ∈ insert i s, E j = X ∪ E i := by
      rw [Finset.set_biUnion_insert, show X = D ∪ ⋃ j ∈ s, E j from rfl]
      ac_rfl
    rw [hX', hbd]
    refine ⟨hdisc, fun x hx havoid => ⟨Or.inl (hbdX x hx (fun j hj => havoid j (hsub j hj))), havoid i hi'⟩⟩

/-- The cap on a cuff, together with all the border cells of that cuff,
is a closed disc. Cuff nodes remain on the boundary of the enlarged disc. -/
theorem cuff_with_borderCells_isClosedDisc {S T : Type} [TopologicalSpace S]
    [TopologicalSpace T] [T2Space S] (hS : IsSurface S) (cap : IsCappedSurface S T)
    (Γ : GM17.Painting S) {Θ : Set S} (hΘ : Θ ∈ cuffs S) :
    let D := closure (cap.cuffDisc Θ) ∪
      ⋃ c ∈ {c ∈ Γ.C | (c ∩ Θ).Nonempty}, cap.emb '' closure c
    IsClosedDisc D ∧ cap.emb '' (Γ.N ∩ Θ) ⊆ discBd D := by
  classical
  let : T2Space T := cap.isSurface.2.1
  let X := closure (cap.cuffDisc Θ)
  let C := {c ∈ Γ.C | (c ∩ Θ).Nonempty}
  let : Fintype C := (Γ.finite_cells.subset (sep_subset _ _)).fintype
  let E (c : C) := cap.emb '' closure c.val
  let L (c : C) := cap.emb '' (closure c.val ∩ Θ)
  have hline (c : C) :
      ∃ a b : S, tilde c.val = {a, b} ∧ IsLineWithEnds (closure c.val ∩ Θ) a b := by
    have hEq := (Γ.border_cell_subset_cuff c.2.1 hΘ c.2.2).2
    obtain ⟨a, b, _, hb, hl, _⟩ :=
      Γ.border_cell_exists_ends c.2.1 (hEq.1 ▸ c.2.2)
    exact ⟨a, b, hb, hEq.2.1 ▸ hl⟩
  choose a b hab hl using hline
  have hIm (c : C) := (Γ.isClosedDisc_closure_cell c.2.1).image_injOn
    cap.isEmbedding.continuous.continuousOn cap.isEmbedding.injective.injOn
  have hXb : discBd X = cap.emb '' Θ := cap.cuffDisc_bd Θ hΘ
  have hXR : X ∩ range cap.emb = cap.emb '' Θ := cuffClosure_inter_range hS cap hΘ
  have hinter (c : C) : X ∩ E c = L c := by
    have hER : E c ⊆ range cap.emb := image_subset_range _ _
    calc
      X ∩ E c = (X ∩ range cap.emb) ∩ E c := by rw [inter_assoc, inter_eq_right.mpr hER]
      _ = L c := by rw [hXR, show E c = _ from rfl, ← image_inter cap.isEmbedding.injective, inter_comm]
  have hseam (c : C) : L c ⊆ discBd X ∩ discBd (E c) := by
    rw [hXb, (hIm c).2]
    refine subset_inter (image_mono inter_subset_right) (image_mono ?_)
    rintro x ⟨hx, hxΘ⟩
    by_contra hxB
    have hxBd : x ∈ bd S := by
      obtain ⟨y, _, rfl⟩ := hΘ
      exact connectedComponentIn_subset _ _ hxΘ
    exact hxBd (isInteriorPoint_of_mem_discInt hS.2.2
      (Γ.isClosedDisc_closure_cell c.2.1) ⟨hx, hxB⟩)
  have hmeet (c d : C) (hne : c ≠ d) : E c ∩ E d ⊆ {cap.emb (a c), cap.emb (b c)} := by
    change (cap.emb '' closure c.val) ∩ (cap.emb '' closure d.val) ⊆ _
    rw [← image_inter cap.isEmbedding.injective,
      Γ.closure_cell_inter_closure_cell c.2.1 d.2.1 (fun h => hne (Subtype.ext h)),
      ← image_pair, ← hab c]
    exact image_mono inter_subset_left
  obtain ⟨hdisc, hbd⟩ := glue_discs_along_boundary_segments (cap.cuffDisc_closedDisc Θ hΘ)
    (Finset.univ : Finset C) E L (fun c => cap.emb (a c)) (fun c => cap.emb (b c))
    (fun c _ => (hIm c).1)
    (fun c _ => IsLineWithEnds.map_of_embedding cap.isEmbedding (hl c))
    (fun c _ => hinter c) (fun c _ => hseam c) (fun c _ d _ hne => hmeet c d hne)
  have hEq : (⋃ c ∈ (Finset.univ : Finset C), E c) = ⋃ c ∈ C, cap.emb '' closure c := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨fun ⟨c, hc⟩ => ⟨c.val, c.2, hc⟩, fun ⟨c, hc, hx⟩ => ⟨⟨c, hc⟩, hx⟩⟩
  rw [hEq] at hdisc hbd
  refine ⟨hdisc, ?_⟩
  rintro x ⟨n, hn, rfl⟩
  apply hbd (cap.emb n) (hXb.symm ▸ mem_image_of_mem _ hn.2)
  intro c _ hcut
  obtain ⟨y, hy, he⟩ := hcut.1
  have hyn : y = n := cap.isEmbedding.injective he
  have hyt : y ∈ tilde c.val := (Γ.closure_cell_inter_N c.2.1) ▸ ⟨hy.1, hyn.symm ▸ hn.1⟩
  have hnT : n ∈ tilde c.val := hyn ▸ hyt
  exact hcut.2 (by rw [← image_pair, ← hab c]; exact mem_image_of_mem _ hnT)

end Paper2.ExtDT2014
