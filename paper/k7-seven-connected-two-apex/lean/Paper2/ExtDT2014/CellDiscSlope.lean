module

public import Paper2.ExtDT2014.PortrayalSeparation
public import GraphMinor.GM11.Defs
import GraphMinor.GM11.Section6

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z]

/-- The graph represented by cells whose chosen points lie in `X`. -/
def portrayalGraphAt (π : Portrayal G) (point : Set π.S → Z) (X : Set Z) : Hypergraph V E :=
  π.cellsUnion {c ∈ π.Γ.C | point c ∈ X}

omit [TopologicalSpace Z] in
private theorem small_cell_discs_do_not_cover (π : Portrayal G) (point : Set π.S → Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ : ℕ} (hT : IsTangle G θ T)
    {X Y W : Set Z} (hX : IsSmallWrt T (portrayalGraphAt π point X))
    (hY : IsSmallWrt T (portrayalGraphAt π point Y))
    (hW : IsSmallWrt T (portrayalGraphAt π point W)) : X ∪ Y ∪ W ≠ univ := by
  intro hcover
  obtain ⟨A, hA⟩ := hX
  obtain ⟨B, hB⟩ := hY
  obtain ⟨C, hC⟩ := hW
  apply hT.axiom2 hA hB hC
  unfold portrayalGraphAt
  rw [← π.cellsUnion_union, ← π.cellsUnion_union]
  refine (congrArg π.cellsUnion ?_).trans π.cellsUnion_C
  ext c
  have hp : point c ∈ X ∪ Y ∪ W := hcover ▸ mem_univ _
  simp only [mem_union, mem_ofPred_eq] at hp ⊢
  tauto

/-- Representing each cell by the same point in all disc comparisons lets the host
tangle select at most one disc with a given boundary, including on the sphere. -/
theorem eq_small_cell_discs [ConnectedSpace Z] (hZ : IsClosedSurface Z)
    (π : Portrayal G) (point : Set π.S → Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ : ℕ} (hT : IsTangle G θ T)
    {X Y : Set Z} (hX : IsClosedDisc X) (hY : IsClosedDisc Y) (hbd : discBd X = discBd Y)
    (hXs : IsSmallWrt T (portrayalGraphAt π point X))
    (hYs : IsSmallWrt T (portrayalGraphAt π point Y)) : X = Y := by
  let : T2Space Z := hZ.2.1
  by_contra hne
  apply small_cell_discs_do_not_cover π point hT hXs hYs hYs
  rw [Set.union_assoc, Set.union_self, cover_of_discBd_eq hZ hX hY hbd hne]

/-- Discs selected by one host tangle via fixed cell points satisfy both slope axioms. -/
theorem isSlope_of_small_cell_discs [T2Space Z] [ConnectedSpace Z] (hZ : IsClosedSurface Z)
    (π : Portrayal G) (point : Set π.S → Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ k : ℕ} (hT : IsTangle G θ T)
    {K : Drawing Z} {ins : Drawing Z → Set Z} (hk : 2 ≤ k)
    (hdisc : ∀ C : Drawing Z, C.IsCircuit → C.IsSubdrawing K → C.length < k →
      IsClosedDisc (ins C) ∧ discBd (ins C) = C.U ∧
        IsSmallWrt T (portrayalGraphAt π point (ins C))) : IsSlope K k ins := by
  refine isSlope_of_mono hZ hk (fun C hc hs hl => ?_) ?_ ?_
  · obtain ⟨hd, hb, _⟩ := hdisc C hc hs hl
    exact ⟨hd, (subBd_eq_frontier _).trans ((IsClosedDisc.frontier_eq_discBd hZ hd).trans hb)⟩
  · intro C₁ C₂ h₁ hs₁ hl₁ h₂ hs₂ hl₂ hsub
    obtain ⟨hd₁, hb₁, hsmall₁⟩ := hdisc C₁ h₁ hs₁ hl₁
    obtain ⟨hd₂, _, hsmall₂⟩ := hdisc C₂ h₂ hs₂ hl₂
    obtain ⟨B, ⟨hBsub, hB, hbB, _⟩, _⟩ :=
      disc_oArc (ins C₂) (discBd (ins C₁)) hd₂ (hb₁.symm ▸ hsub) hd₁.isOArc_discBd
    by_cases he : ins C₁ = B
    · exact he ▸ hBsub
    · exfalso
      apply small_cell_discs_do_not_cover π point hT hsmall₁ hsmall₂ hsmall₂
      apply eq_univ_of_univ_subset
      rw [← cover_of_discBd_eq hZ hd₁ hB hbB.symm he]
      exact union_subset (subset_union_left.trans subset_union_left)
        (hBsub.trans subset_union_right)
  · intro _ C₀ h₀ hs₀ hl₀ C₁ h₁ hs₁ hl₁ C₂ h₂ hs₂ hl₂
    exact small_cell_discs_do_not_cover π point hT (hdisc C₀ h₀ hs₀ hl₀).2.2
      (hdisc C₁ h₁ hs₁ hl₁).2.2 (hdisc C₂ h₂ hs₂ hl₂).2.2

/-- A short radial face bounded by a circuit is captured whenever its closure is a
small disc. This uses the same cell points as the circuit choices. -/
theorem captures_radial_face_of_small_closure [ConnectedSpace Z] (hZ : IsClosedSurface Z)
    (π : Portrayal G) (point : Set π.S → Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ k : ℕ} (hT : IsTangle G θ T)
    {K C : Drawing Z} {ins : Drawing Z → Set Z} {R : Set Z}
    (hc : C.IsCircuit) (hsub : C.IsSubdrawing K) (hlen : C.length < k)
    (hC : IsClosedDisc (ins C)) (hbC : discBd (ins C) = C.U)
    (hsC : IsSmallWrt T (portrayalGraphAt π point (ins C)))
    (hR : IsClosedDisc (closure R)) (hbR : discBd (closure R) = C.U)
    (hsR : IsSmallWrt T (portrayalGraphAt π point (closure R))) : Captures ins k K R := by
  have he := eq_small_cell_discs hZ π point hT hR hC (hbR.trans hbC.symm) hsR hsC
  exact ⟨C, hc, hsub, hlen, he ▸ subset_closure⟩

end Paper2.ExtDT2014
