module

public import Paper2.ExtDT2014.CuffedDiscs
public import Paper2.ExtDT2014.PortrayalCells
import GraphMinor.GM19.CapModel
import GraphMinor.Surface.DrawCarry
import GraphMinor.Surface.EdgeLens

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.GM17 GraphMinor.Surface Set

universe u v

variable {V : Type u} {E : Type v} {G : Hypergraph V E}

/-- Capping the cuffs preserves the exclusion of a finite graph drawing. -/
theorem exists_cappedPortrayal (π : Portrayal G) {W F : Type} {H : Hypergraph W F}
    (hH : H.IsGraph) (hno : ¬ CanBeDrawn π.S H) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : GM19.IsCappedSurface π.S S),
      ¬ CanBeDrawn S H := by
  obtain ⟨S, _, ⟨cap⟩⟩ := GM19.exists_cappedSurface (cuffs π.S).ncard π.S π.isSurface π.connected rfl
  obtain ⟨a, b, c, ⟨e⟩⟩ := classification π.S π.isSurface π.connected
  obtain ⟨g⟩ := GM19.capModel a b c S (cap.ofHomeo e.symm)
  refine ⟨S, inferInstance, cap, fun h => hno ?_⟩
  exact GM20.Draw.CanBeDrawn.map e.symm
    (canBeDrawn_of_le hH le_rfl le_rfl (GM20.Draw.CanBeDrawn.map g h))

def portrayalPartCap (π : Portrayal G) {S : Type} [TopologicalSpace S]
    (cap : GM19.IsCappedSurface π.S S) (i : PortrayalPart π) : Set S :=
  match i with
  | .inl _ => ∅
  | .inr Θ => closure (cap.cuffDisc Θ.val)

/-- The disc of an internal cell, or the cap together with the cells
bordering its cuff. -/
def portrayalPartDisc (π : Portrayal G) {S : Type} [TopologicalSpace S]
    (cap : GM19.IsCappedSurface π.S S) (i : PortrayalPart π) : Set S :=
  portrayalPartCap π cap i ∪ ⋃ c ∈ portrayalPartCells π i, cap.emb '' closure c

/-- Each part occupies a closed disc with precisely its own nodes in
the disc, all on the boundary. -/
theorem portrayalPartDisc_isClosedDisc (π : Portrayal G) {S : Type} [TopologicalSpace S]
    (cap : GM19.IsCappedSurface π.S S) (i : PortrayalPart π) :
    IsClosedDisc (portrayalPartDisc π cap i) ∧
      portrayalPartDisc π cap i ∩ (cap.emb '' π.Γ.N) = cap.emb '' portrayalPartNodes π i ∧
      cap.emb '' portrayalPartNodes π i ⊆ discBd (portrayalPartDisc π cap i) := by
  let : T2Space π.S := π.isSurface.2.1
  let : T2Space S := cap.isSurface.2.1
  cases i with
  | inl c =>
    have he : portrayalPartDisc π cap (.inl c) = cap.emb '' closure c.val := by
      simp [portrayalPartDisc, portrayalPartCap, portrayalPartCells]
    rw [he, ← image_inter cap.isEmbedding.injective, π.Γ.closure_cell_inter_N c.2.1]
    have hD := (π.Γ.isClosedDisc_closure_cell c.2.1).image_injOn
      cap.isEmbedding.continuous.continuousOn cap.isEmbedding.injective.injOn
    exact ⟨hD.1, rfl, hD.2 ▸ image_mono (π.Γ.tilde_subset_discBd c.2.1)⟩
  | inr Θ =>
    obtain ⟨hD, hb⟩ := cuff_with_borderCells_isClosedDisc π.isSurface cap π.Γ Θ.2
    refine ⟨hD, ?_, hb⟩
    apply subset_antisymm
    · rintro x ⟨hx, n, hn, rfl⟩
      refine ⟨n, ⟨hn, ?_⟩, rfl⟩
      rcases hx with hx | hx
      · have hp := (cuffClosure_inter_range π.isSurface cap Θ.2) ▸
          (show cap.emb n ∈ closure (cap.cuffDisc Θ.val) ∩ range cap.emb from ⟨hx, mem_range_self n⟩)
        exact (cap.isEmbedding.injective.mem_set_image.mp hp)
      · obtain ⟨c, hc, z, hz, he⟩ := mem_iUnion₂.mp hx
        have hzN : z ∈ π.Γ.N := (cap.isEmbedding.injective he).symm ▸ hn
        have ht : z ∈ tilde c := π.Γ.closure_cell_inter_N hc.1 ▸ ⟨hz, hzN⟩
        exact cap.isEmbedding.injective he ▸
          ((π.Γ.border_cell_subset_cuff hc.1 Θ.2 hc.2).2.2.2.1 ht).2
    · rintro x ⟨n, hn, rfl⟩
      exact ⟨discBd_subset _ (hb ⟨n, hn, rfl⟩), ⟨n, hn.1, rfl⟩⟩

private theorem partCap_inter_cell_subset (π : Portrayal G) {S : Type} [TopologicalSpace S]
    (cap : GM19.IsCappedSurface π.S S) {i j : PortrayalPart π} (hij : i ≠ j)
    {c : Set π.S} (hc : c ∈ portrayalPartCells π j) :
    portrayalPartCap π cap i ∩ (cap.emb '' closure c) ⊆ cap.emb '' π.Γ.N := by
  let : T2Space π.S := π.isSurface.2.1
  cases i with
  | inl _ => simp [portrayalPartCap]
  | inr Θ =>
    rintro x ⟨hx, n, hn, rfl⟩
    have hp := (cuffClosure_inter_range π.isSurface cap Θ.2) ▸
        (show cap.emb n ∈ closure (cap.cuffDisc Θ.val) ∩ range cap.emb from ⟨hx, mem_range_self n⟩)
    have hnΘ := cap.isEmbedding.injective.mem_set_image.mp hp
    have hcC := portrayalPartCells_subset π j hc
    refine ⟨n, ?_, rfl⟩
    by_contra hnN
    have hnc : n ∈ c := by
      by_contra h
      exact hnN (π.Γ.tilde_subset_N hcC ⟨hn, h⟩)
    exact Set.disjoint_left.mp (portrayalPartCells_disjoint π hij) ⟨hcC, n, hnc, hnΘ⟩ hc

/-- The closed discs of distinct parts meet exactly in their common nodes,
which are also common boundary points. -/
theorem portrayalPartDisc_inter (π : Portrayal G) {S : Type} [TopologicalSpace S]
    (cap : GM19.IsCappedSurface π.S S) {i j : PortrayalPart π} (hij : i ≠ j) :
    portrayalPartDisc π cap i ∩ portrayalPartDisc π cap j =
      cap.emb '' (portrayalPartNodes π i ∩ portrayalPartNodes π j) := by
  let : T2Space π.S := π.isSurface.2.1
  have hcap : Disjoint (portrayalPartCap π cap i) (portrayalPartCap π cap j) := by
    cases i with
    | inl _ => simp [portrayalPartCap]
    | inr Θ =>
      cases j with
      | inl _ => simp [portrayalPartCap]
      | inr Ψ =>
        exact cap.cuffDisc_disjoint Θ.val Θ.2 Ψ.val Ψ.2
          (fun he => hij (congrArg Sum.inr (Subtype.ext he)))
  have hi := (portrayalPartDisc_isClosedDisc π cap i).2.1
  have hj := (portrayalPartDisc_isClosedDisc π cap j).2.1
  have hnodes : portrayalPartDisc π cap i ∩ portrayalPartDisc π cap j ⊆ cap.emb '' π.Γ.N := by
    rintro x ⟨hx, hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (Set.disjoint_left.mp hcap hx hy).elim
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hy
      exact partCap_inter_cell_subset π cap hij hc ⟨hx, hxc⟩
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      exact partCap_inter_cell_subset π cap hij.symm hc ⟨hy, hxc⟩
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hy
      have hne : c ≠ d := fun he => Set.disjoint_left.mp (portrayalPartCells_disjoint π hij) hc (he.symm ▸ hd)
      have hmeet := π.Γ.closure_cell_inter_closure_cell
        (portrayalPartCells_subset π i hc) (portrayalPartCells_subset π j hd) hne
      have hx : x ∈ (cap.emb '' closure c) ∩ (cap.emb '' closure d) := ⟨hxc, hxd⟩
      rw [← image_inter cap.isEmbedding.injective, hmeet] at hx
      exact image_mono (inter_subset_left.trans
        (π.Γ.tilde_subset_N (portrayalPartCells_subset π i hc))) hx
  calc
    portrayalPartDisc π cap i ∩ portrayalPartDisc π cap j =
      (portrayalPartDisc π cap i ∩ (cap.emb '' π.Γ.N)) ∩
        (portrayalPartDisc π cap j ∩ (cap.emb '' π.Γ.N)) :=
      subset_antisymm (fun _ hx => ⟨⟨hx.1, hnodes hx⟩, ⟨hx.2, hnodes hx⟩⟩)
        (fun _ hx => ⟨hx.1.1, hx.2.1⟩)
    _ = _ := by rw [hi, hj, ← image_inter cap.isEmbedding.injective]

end Paper2.ExtDT2014
