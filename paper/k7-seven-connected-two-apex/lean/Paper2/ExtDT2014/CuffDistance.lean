module

public import Paper2.ExtDT2014.PortrayalDiscs
import GraphMinor.GM11.Restraints
import GraphMinor.GM17.CellPartitionFace
import GraphMinor.GM17.RegionTools
import GraphMinor.Surface.ArcTools
import GraphMinor.Surface.Fan

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface

variable {V E : Type} {G : Hypergraph V E}

/-- A normal path whose support contains at most the redundancy threshold's
allowed number of nodes cannot join two distinct cuffs. The path may visit
other boundary nodes: minimise the boundary visits of a joining line and
split it at any extra visit before applying Graph Minors XVII (6.3). -/
theorem no_short_normal_path_between_cuffs
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    {Y : Set π.S} (hnormal : π.Γ.IsNormal Y) (hcount : (Y ∩ π.Γ.N).ncard ≤ r)
    {Θ Ψ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S) (hneq : Θ ≠ Ψ)
    {x y : π.S} (hx : x ∈ Θ) (hy : y ∈ Ψ) :
    ¬ JoinedIn Y x y := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  intro hj
  let P (n : ℕ) := ∃ (F : Set π.S) (u v : π.S) (C D : Set π.S),
    IsLineWithEnds F u v ∧ F ⊆ Y ∧ C ∈ cuffs π.S ∧ D ∈ cuffs π.S ∧ C ≠ D ∧
      u ∈ C ∧ v ∈ D ∧ (F ∩ bd π.S).ncard = n
  have hxy : x ≠ y := fun h => hneq (GM17.cuff_eq hΘ hΨ hx (h.symm ▸ hy))
  obtain ⟨f, hf, hfi, hf0, hf1, hsub⟩ := Surface.exists_arc_of_path hj.somePath.continuous
    (by simpa using hxy)
  have hline : IsLineWithEnds (range f) x y := by
    have h := (show IsArcMap f from ⟨hf, hfi⟩).isLineWithEnds
    rw [hf0, hf1] at h
    simpa using h
  have hFY : range f ⊆ Y := hsub.trans (range_subset_iff.mpr hj.somePath_mem)
  have hex : ∃ n, P n := ⟨_, _, x, y, Θ, Ψ, hline, hFY, hΘ, hΨ, hneq, hx, hy, rfl⟩
  obtain ⟨F, u, v, C, D, hF, hFY, hC, hD, hCD, hu, hv, hmin⟩ := Nat.find_spec hex
  have huB := GM17.cuff_subset hC hu
  have hvB := GM17.cuff_subset hD hv
  have hFbd : F ∩ bd π.S = {u, v} := by
    refine subset_antisymm ?_ (pair_subset ⟨hF.left_mem, huB⟩ ⟨hF.right_mem, hvB⟩)
    rintro z ⟨hzF, hzB⟩
    by_contra h
    have hzu : z ≠ u := fun he => h (Or.inl he)
    have hzv : z ≠ v := fun he => h (Or.inr he)
    obtain ⟨F₁, F₂, h₁, h₂, huF, hiF⟩ := hF.split hzF hzu hzv
    have hs₁ : F₁ ⊆ F := huF ▸ subset_union_left
    have hs₂ : F₂ ⊆ F := huF ▸ subset_union_right
    have hfin : (F ∩ bd π.S).Finite := π.Γ.finite_N.subset fun w hw =>
      hnormal ⟨hFY hw.1, π.Γ.bd_subset hw.2⟩
    have hlt₁ : (F₁ ∩ bd π.S).ncard < Nat.find hex := by
      rw [← hmin]
      refine ncard_lt_ncard (ssubset_of_subset_not_subset (inter_subset_inter_left _ hs₁) ?_) hfin
      exact fun he => hzv.symm (mem_singleton_iff.mp
        (hiF ▸ ⟨(he ⟨hF.right_mem, hvB⟩).1, h₂.right_mem⟩))
    have hlt₂ : (F₂ ∩ bd π.S).ncard < Nat.find hex := by
      rw [← hmin]
      refine ncard_lt_ncard (ssubset_of_subset_not_subset (inter_subset_inter_left _ hs₂) ?_) hfin
      exact fun he => hzu.symm (mem_singleton_iff.mp
        (hiF ▸ ⟨h₁.left_mem, (he ⟨hF.left_mem, huB⟩).1⟩))
    let Q := connectedComponentIn (bd π.S) z
    have hQ : Q ∈ cuffs π.S := ⟨z, hzB, rfl⟩
    have hzQ : z ∈ Q := mem_connectedComponentIn hzB
    by_cases he : C = Q
    · exact Nat.find_min hex hlt₂
        ⟨F₂, z, v, Q, D, h₂, hs₂.trans hFY, hQ, hD, he ▸ hCD, hzQ, hv, rfl⟩
    · exact Nat.find_min hex hlt₁
        ⟨F₁, u, z, C, Q, h₁, hs₁.trans hFY, hC, hQ, he, hu, hzQ, rfl⟩
  have hFN : (F ∩ π.Γ.N).ncard ≤ r :=
    (ncard_le_ncard (inter_subset_inter_left _ hFY) (π.Γ.finite_N.inter_of_right _)).trans hcount
  have hnF : π.Γ.IsNormal F := fun _ hw => hnormal ⟨hFY hw.1, hw.2⟩
  obtain ⟨_, Q, _, _, _, _, hQ, huQ, hvQ⟩ :=
    (smallDiscs_of_redundant_portrayal hT π htrue hw hred).2 F u v hF hFbd hnF hFN
  exact hCD ((GM17.cuff_eq hC hQ hu huQ).trans (GM17.cuff_eq hQ hD hvQ hv))

/-- A bounded set of nodes cannot trace a walk from one cuff to another
using consecutive pairs on original region frontiers. Repeated nodes and
regions are allowed. -/
theorem no_short_region_walk_between_cuffs
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hreg : ∀ q ∈ π.Γ.regions, IsOpenDisc q ∧ IsOArc (closure q \ q))
    {W : Set π.S} (hW : W ⊆ π.Γ.N) (hWcard : W.ncard ≤ r)
    {Θ Ψ : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hΨ : Ψ ∈ cuffs π.S) (hneq : Θ ≠ Ψ)
    {x y : π.S} (hx : x ∈ Θ) (hy : y ∈ Ψ) (hxW : x ∈ W) :
    ¬ Relation.ReflTransGen
      (fun u v => u ∈ W ∧ v ∈ W ∧ ∃ q ∈ π.Γ.regions,
        u ∈ closure q \ q ∧ v ∈ closure q \ q) x y := by
  let : T2Space π.S := π.isSurface.2.1
  let : CompactSpace π.S := π.isSurface.1
  let : ConnectedSpace π.S := π.connected
  let Y := W ∪ π.Γ.Uᶜ
  have hnorm : π.Γ.IsNormal Y := fun z hz => (hz.1.resolve_right (fun h => h hz.2)) |> hW
  have hcount : (Y ∩ π.Γ.N).ncard ≤ r := by
    have hs : Y ∩ π.Γ.N ⊆ W :=
      fun z hz => hz.1.resolve_right fun h => h (π.Γ.N_subset hz.2)
    exact (ncard_le_ncard hs (π.Γ.finite_N.subset hW)).trans hWcard
  have hstep {u v : π.S} (hu : u ∈ W) (hv : v ∈ W) {q : Set π.S}
      (hq : q ∈ π.Γ.regions) (huq : u ∈ closure q \ q) (hvq : v ∈ closure q \ q) :
      JoinedIn Y u v := by
    by_cases he : u = v
    · exact he ▸ JoinedIn.refl (Or.inl hu)
    obtain ⟨hΔ, hbd⟩ := region_disc π.isSurface (fun q hq => (hreg q hq).1) hq (hreg q hq).2
    obtain ⟨L, hL, hLΔ, hLbd⟩ := Surface.exists_chord hΔ (hbd.symm ▸ huq) (hbd.symm ▸ hvq) he
    have hsub : L ⊆ Y := by
      intro z hz
      by_cases hz' : z ∈ ({u, v} : Set π.S)
      · exact Or.inl (hz'.elim (fun h => h.symm ▸ hu) (fun h => h.symm ▸ hv))
      · have hzq : z ∈ q := by
          by_contra hzq
          exact hz' (hLbd ▸ ⟨hz, hbd.symm ▸ ⟨hLΔ hz, hzq⟩⟩)
        exact Or.inr (π.Γ.region_subset hq hzq)
    obtain ⟨f, hf, hfr, hf0, hf1⟩ := hL.exists_arc
    refine ⟨(⟨⟨f, hf.1⟩, hf0, hf1⟩ : Path u v), fun t => ?_⟩
    exact hsub (hfr ▸ mem_range_self t)
  have hjoin {z : π.S} (h : Relation.ReflTransGen
      (fun u v => u ∈ W ∧ v ∈ W ∧ ∃ q ∈ π.Γ.regions,
        u ∈ closure q \ q ∧ v ∈ closure q \ q) x z) : JoinedIn Y x z := by
    induction h with
    | refl => exact JoinedIn.refl (Or.inl hxW)
    | tail _ h ih =>
      obtain ⟨hu, hv, q, hq, huq, hvq⟩ := h
      exact ih.trans (hstep hu hv hq huq hvq)
  exact fun h => no_short_normal_path_between_cuffs hT π htrue hw hred hnorm hcount
    hΘ hΨ hneq hx hy (hjoin h)

end Paper2.ExtDT2014
