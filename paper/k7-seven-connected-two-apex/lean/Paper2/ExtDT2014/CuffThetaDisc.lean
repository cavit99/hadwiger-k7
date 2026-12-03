module

public import Paper2.ExtDT2014.CellDiscSlope
import GraphMinor.GM11.CircuitRegions
import GraphMinor.GM11.RadialBasics
import GraphMinor.GM11.RadialChord
public import GraphMinor.GM19.Defs2
import GraphMinor.GM17.Section4
import GraphMinor.GM19.Sides
import GraphMinor.Surface.DiscArcs
import GraphMinor.Surface.DiscUnion

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {Z : Type} [TopologicalSpace Z]

private theorem disjoint_arm_of_not_subset {a b : Z} {P D : Set Z}
    (hP : IsLineWithEnds P a b) (hPD : P ∩ frontier D ⊆ {a, b})
    (hD : IsClosed D) (hends : ({a, b} : Set Z) ⊆ D) (hn : ¬ P ⊆ D) :
    Disjoint (P \ {a, b}) D := by
  refine (subset_or_disjoint_of_frontier hD (isPathConnected_sdiff_pair hP).isConnected.isPreconnected ?_).resolve_left ?_
  · exact disjoint_left.mpr fun _ hx hxf => hx.2 (hPD ⟨hx.1, hxf⟩)
  · intro h
    apply hn
    intro x hx
    by_cases he : x ∈ ({a, b} : Set Z)
    · exact hends he
    · exact h ⟨hx, he⟩

/-- Among three internally disjoint lines with the same ends, discs for two
of the three circles contain a disc for the third in their union. -/
theorem exists_disc_in_union_of_theta_discs (hZ : IsClosedSurface Z)
    {a b : Z} {A B C D₀ D₁ : Set Z}
    (hA : IsLineWithEnds A a b) (hB : IsLineWithEnds B a b) (hC : IsLineWithEnds C a b)
    (hAB : A ∩ B ⊆ {a, b}) (hBC : B ∩ C ⊆ {a, b}) (hCA : C ∩ A ⊆ {a, b})
    (h₀ : IsClosedDisc D₀) (h₁ : IsClosedDisc D₁)
    (hb₀ : discBd D₀ = A ∪ B) (hb₁ : discBd D₁ = A ∪ C) :
    ∃ D ⊆ D₀ ∪ D₁, IsClosedDisc D ∧ discBd D = B ∪ C := by
  let : T2Space Z := hZ.2.1
  have hf₀ := (IsClosedDisc.frontier_eq_discBd hZ h₀).trans hb₀
  have hf₁ := (IsClosedDisc.frontier_eq_discBd hZ h₁).trans hb₁
  have hsub₀ : A ∪ B ⊆ D₀ := hb₀ ▸ Surface.discBd_subset D₀
  have hsub₁ : A ∪ C ⊆ D₁ := hb₁ ▸ Surface.discBd_subset D₁
  have hn₀ := subset_union_left.trans hsub₀
  have hn₁ := subset_union_left.trans hsub₁
  have hends : ({a, b} : Set Z) ⊆ A := pair_subset hA.left_mem hA.right_mem
  have hcircle : IsOArc (B ∪ C) := GM11.isOArc_union hB hC hBC
  by_cases hC₀ : C ⊆ D₀
  · obtain ⟨D, ⟨hsub, hd, hb, _⟩, _⟩ := disc_oArc D₀ (B ∪ C) h₀
      (union_subset (subset_union_right.trans hsub₀) hC₀) hcircle
    exact ⟨D, hsub.trans subset_union_left, hd, hb⟩
  by_cases hB₁ : B ⊆ D₁
  · obtain ⟨D, ⟨hsub, hd, hb, _⟩, _⟩ := disc_oArc D₁ (B ∪ C) h₁
      (union_subset hB₁ (subset_union_right.trans hsub₁)) hcircle
    exact ⟨D, hsub.trans subset_union_right, hd, hb⟩
  have hCout : Disjoint (C \ {a, b}) D₀ := by
    refine disjoint_arm_of_not_subset hC ?_ h₀.isClosed (hends.trans hn₀) hC₀
    rw [hf₀]
    rintro x ⟨hx, hxA | hxB⟩
    · exact hCA ⟨hx, hxA⟩
    · exact hBC ⟨hxB, hx⟩
  have hBout : Disjoint (B \ {a, b}) D₁ := by
    refine disjoint_arm_of_not_subset hB ?_ h₁.isClosed (hends.trans hn₁) hB₁
    rw [hf₁]
    rintro x ⟨hx, hxA | hxC⟩
    · exact hAB ⟨hxA, hx⟩
    · exact hBC ⟨hx, hxC⟩
  have hint : Disjoint (D₁ \ frontier D₁) D₀ := by
    refine (subset_or_disjoint_of_frontier h₀.isClosed
      (IsClosedDisc.isPreconnected_diff_frontier hZ h₁) ?_).resolve_left ?_
    · rw [hf₀, disjoint_left]
      rintro x ⟨hxD, hxF⟩ (hxA | hxB)
      · exact hxF (hf₁ ▸ Or.inl hxA)
      · by_cases he : x ∈ ({a, b} : Set Z)
        · exact hxF (hf₁ ▸ Or.inl (hends he))
        · exact disjoint_left.mp hBout ⟨hxB, he⟩ hxD
    · intro h
      exact hC₀ (subset_union_right.trans (hsub₁.trans
        ((IsClosedDisc.subset_closure_diff_frontier hZ h₁).trans
          (closure_minimal h h₀.isClosed))))
  have hmeet : D₀ ∩ D₁ = A := by
    refine subset_antisymm ?_ (subset_inter hn₀ hn₁)
    rintro x ⟨hx₀, hx₁⟩
    have hxF : x ∈ frontier D₁ := by
      by_contra hn
      exact disjoint_left.mp hint ⟨hx₁, hn⟩ hx₀
    rcases (hf₁ ▸ hxF : x ∈ A ∪ C) with hxA | hxC
    · exact hxA
    · by_cases he : x ∈ ({a, b} : Set Z)
      · exact hends he
      · exact (disjoint_left.mp hCout ⟨hxC, he⟩ hx₀).elim
  obtain ⟨hD, hbD⟩ := disc_union D₀ D₁ A a b h₀ h₁ hA hmeet
    (hb₀.symm ▸ subset_union_left) (hb₁.symm ▸ subset_union_left)
  refine ⟨D₀ ∪ D₁, subset_rfl, hD, ?_⟩
  rw [hbD, hb₀, hb₁]
  ext x
  have hBE : x ∈ ({a, b} : Set Z) → x ∈ B := fun h => pair_subset hB.left_mem hB.right_mem h
  have hBA : x ∈ B → x ∈ A → x ∈ ({a, b} : Set Z) := fun h h' => hAB ⟨h', h⟩
  have hAC : x ∈ A → x ∈ C → x ∈ ({a, b} : Set Z) := fun h h' => hCA ⟨h', h⟩
  simp only [mem_sdiff, mem_union]
  tauto

/-- A capped disc disjoint from the cells on its boundary induces a small
attachment set whenever its boundary meets few portrayal nodes. -/
theorem portrayalGraphAt_attachments_le_of_normal_disc
    {V E : Type} {G : Hypergraph V E} (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    {p : ℕ} (hw : π.warp ≤ p)
    (point : Set π.S → π.S) (hpoint : ∀ c ∈ π.Γ.C, point c ∈ c)
    {D : Set Z} (hD : IsClosedDisc D)
    (hfree : ∀ c ∈ π.Γ.C, Disjoint (cap.emb '' c) (discBd D))
    {X : Set π.S} (hX : X ⊆ π.Γ.N) (hcut : ∀ n ∈ π.Γ.N, cap.emb n ∈ discBd D → n ∈ X) :
    (attachments G (portrayalGraphAt π (cap.emb ∘ point) D)).ncard ≤ X.ncard + X.ncard * p := by
  let : T2Space Z := cap.isSurface.2.1
  let : T2Space π.S := π.isSurface.2.1
  let I := {c ∈ π.Γ.C | cap.emb (point c) ∈ D}
  have hf c hc := subset_or_disjoint_of_frontier hD.isClosed
    ((π.Γ.cell_isPathConnected hc).isConnected.isPreconnected.image cap.emb
      cap.isEmbedding.continuous.continuousOn)
    ((IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hD).symm ▸ hfree c hc)
  have hcross (c : Set π.S) (hc : c ∈ I) (d : Set π.S) (hd : d ∈ π.Γ.C \ I) :
      tilde c ∩ tilde d ⊆ X := by
    intro n hn
    have hnc := map_mem_closure cap.isEmbedding.continuous hn.1.1 (fun x hx => mem_image_of_mem _ hx)
    have hnd := map_mem_closure cap.isEmbedding.continuous hn.2.1 (fun x hx => mem_image_of_mem _ hx)
    have hcD := (hf c hc.1).resolve_right fun h =>
      disjoint_left.mp h (mem_image_of_mem _ (hpoint c hc.1)) hc.2
    have hdD := (hf d hd.1).resolve_left fun h =>
      hd.2 ⟨hd.1, h (mem_image_of_mem _ (hpoint d hd.1))⟩
    have hni := closure_minimal hcD hD.isClosed hnc
    have hno : cap.emb n ∈ closure Dᶜ :=
      closure_mono (fun _ hx hm => disjoint_left.mp hdD hx hm) hnd
    apply hcut n (π.Γ.tilde_subset_N hc.1 hn.1)
    rw [← IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hD,
      frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hni, hno⟩
  have hI : I ⊆ π.Γ.C := sep_subset _ _
  obtain ⟨hsep, hcard⟩ := cellPartition_separation_order π hw (union_sdiff_cancel hI)
    disjoint_sdiff_self_right (π.Γ.finite_N.subset hX) hcross
    (Y := X ∩ bd π.S) (inter_subset_inter_left _ hX) (fun c hc d hd hcB _ n hn => by
      obtain ⟨a, b, _, hends, _, _, ha, hb⟩ := π.Γ.border_cell_exists_ends (hI hc) hcB
      exact ⟨hcross c hc d hd hn, pair_subset ha.2 hb.2 (hends ▸ hn.1)⟩)
  exact (ncard_attachments_le_separationOrder hsep).trans (hcard.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right p
      (ncard_le_ncard inter_subset_left (π.Γ.finite_N.subset hX))) _))

/-- Splitting a normal boundary along a third arc permits the small discs
for the two resulting circles to be combined. The order bound needed for
the tangle axiom is on the final boundary alone. -/
theorem exists_small_disc_in_union_of_theta_discs
    {V E : Type} {G : Hypergraph V E} (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p : ℕ} (hT : IsTangle G θ T) (hw : π.warp ≤ p)
    (point : Set π.S → π.S) (hpoint : ∀ c ∈ π.Γ.C, point c ∈ c)
    {a b : Z} {A B C D₀ D₁ : Set Z}
    (hA : IsLineWithEnds A a b) (hB : IsLineWithEnds B a b) (hC : IsLineWithEnds C a b)
    (hAB : A ∩ B ⊆ {a, b}) (hBC : B ∩ C ⊆ {a, b}) (hCA : C ∩ A ⊆ {a, b})
    (h₀ : IsClosedDisc D₀) (h₁ : IsClosedDisc D₁)
    (hb₀ : discBd D₀ = A ∪ B) (hb₁ : discBd D₁ = A ∪ C)
    (hs₀ : IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) D₀))
    (hs₁ : IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) D₁))
    (hnormal : ∀ c ∈ π.Γ.C, Disjoint (cap.emb '' c) (B ∪ C))
    {X : Set π.S} (hX : X ⊆ π.Γ.N) (hcut : ∀ n ∈ π.Γ.N, cap.emb n ∈ B ∪ C → n ∈ X)
    (hbudget : X.ncard + X.ncard * p < θ) :
    ∃ D ⊆ D₀ ∪ D₁, IsClosedDisc D ∧ discBd D = B ∪ C ∧
      IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) D) := by
  let : T2Space π.S := π.isSurface.2.1
  obtain ⟨D, hsub, hD, hb⟩ := exists_disc_in_union_of_theta_discs cap.isClosedSurface
    hA hB hC hAB hBC hCA h₀ h₁ hb₀ hb₁
  have hatt := portrayalGraphAt_attachments_le_of_normal_disc π cap hw point hpoint hD
    (hb.symm ▸ hnormal) hX (fun n hn h => hcut n hn (hb ▸ h))
  refine ⟨D, hsub, hD, hb, theorem_4_1_ii hT hs₀ hs₁ ?_ (hatt.trans_lt hbudget)⟩
  let I := fun (A : Set Z) => {c ∈ π.Γ.C | cap.emb (point c) ∈ A}
  change π.cellsUnion (I D) ≤ π.cellsUnion (I D₀) ∪ π.cellsUnion (I D₁)
  rw [← π.cellsUnion_union]
  have hi : I D ⊆ I D₀ ∪ I D₁ := by
    rintro c ⟨hc, hm⟩
    exact (hsub hm).elim (fun h => Or.inl ⟨hc, h⟩) (fun h => Or.inr ⟨hc, h⟩)
  have hu : I D ∪ (I D₀ ∪ I D₁) = I D₀ ∪ I D₁ := union_eq_right.mpr hi
  calc
    π.cellsUnion (I D) ≤ π.cellsUnion (I D) ∪ π.cellsUnion (I D₀ ∪ I D₁) :=
      GM10.le_union_left (π.cellsUnion_le _) (π.cellsUnion_le _)
    _ = π.cellsUnion (I D₀ ∪ I D₁) := by rw [← π.cellsUnion_union, hu]

end Paper2.ExtDT2014
