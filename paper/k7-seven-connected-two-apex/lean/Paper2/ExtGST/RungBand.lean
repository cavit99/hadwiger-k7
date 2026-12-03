module

public import Paper2.ExtGST.SectorLocation

@[expose] public section

namespace Paper2.ExtGST

open Set SimpleGraph GraphMinor Surface HighTangle

/-- The restrictions of a disjoint family of rails to a band between
two rims. -/
structure RungBand {α : Type} (L : α → Set ℂ) (F I : Set ℂ) where
  outer_jordan : IsOArc F
  inner_jordan : IsOArc I
  nested : closedInner I ⊆ Surface.inner F
  arc : α → Set ℂ
  outerEnd : α → ℂ
  innerEnd : α → ℂ
  arc_subset : ∀ r, arc r ⊆ L r
  outer_mem : ∀ r, outerEnd r ∈ F
  inner_mem : ∀ r, innerEnd r ∈ I
  line : ∀ r, IsLineWithEnds (arc r) (outerEnd r) (innerEnd r)
  outer_inter : ∀ r, arc r ∩ F = {outerEnd r}
  inner_inter : ∀ r, arc r ∩ I = {innerEnd r}
  proper : ∀ r, arc r \ {outerEnd r, innerEnd r} ⊆ Surface.inner F \ closedInner I
  covers : ∀ r, L r ∩ (Surface.inner F \ closedInner I) ⊆ arc r
  disjoint : Pairwise fun r s => Disjoint (L r) (L s)
  outer_connected : ∀ r, IsPreconnected (L r ∩ F)
  inner_connected : ∀ r, IsPreconnected (L r ∩ I)

namespace RungBand

variable {α : Type} {L : α → Set ℂ} {F I : Set ℂ} (B : RungBand L F I)

def openRung (r : α) : Set ℂ := B.arc r \ {B.outerEnd r, B.innerEnd r}

theorem openRung_nonempty (r : α) : (B.openRung r).Nonempty :=
  IsLineWithEnds.openArc_nonempty (B.line r)

theorem openRung_eq (r : α) : B.openRung r = L r ∩ (Surface.inner F \ closedInner I) := by
  refine subset_antisymm (fun _ hz => ⟨B.arc_subset r hz.1, B.proper r hz⟩) ?_
  rintro z hz
  refine ⟨B.covers r hz, ?_⟩
  rintro (he | he)
  · exact hz.2.1.1 (he.symm ▸ B.outer_mem r)
  · exact hz.2.2 (Or.inr (he.symm ▸ B.inner_mem r))

theorem outerEnd_injective : Function.Injective B.outerEnd := by
  intro a b hab
  by_contra hn
  exact disjoint_left.1 (B.disjoint hn)
    (B.arc_subset a (B.line a).left_mem) (hab ▸ B.arc_subset b (B.line b).left_mem)

abbrev Partition (r s : α) :=
  AnnularSectorPartition F I (B.arc r) (B.arc s)
    (B.outerEnd r) (B.outerEnd s) (B.innerEnd r) (B.innerEnd s)

theorem partition_nonempty {r s : α} (hrs : r ≠ s) : Nonempty (B.Partition r s) := by
  have hIn (t : α) : B.arc t \ {B.outerEnd t} ⊆ Surface.inner F := by
    rintro z ⟨hz, hn⟩
    by_cases he : z = B.innerEnd t
    · exact B.nested (Or.inr (he.symm ▸ B.inner_mem t))
    · exact (B.proper t ⟨hz, fun h => h.elim hn he⟩).1
  exact exists_annular_sector_partition B.outer_jordan B.inner_jordan (B.outer_mem r)
    (B.outer_mem s) (B.line r) (B.line s) (B.inner_mem r) (B.inner_mem s) B.nested
    (B.inner_inter r) (B.inner_inter s)
    ((B.disjoint hrs).mono (B.arc_subset r) (B.arc_subset s)) (hIn r) (hIn s)

theorem rung_sector {r s t : α} (K : B.Partition r s) (htr : t ≠ r) (hts : t ≠ s) :
    ∃ k, B.openRung t ⊆ Surface.inner (K.boundary k) ∧
      B.outerEnd t ∈ K.outerArc k ∧ B.innerEnd t ∈ K.innerArc k := by
  obtain ⟨k, hk, hcl⟩ := K.rung_lies_in_sector (B.line t) (B.proper t)
    ((B.disjoint htr).mono (B.arc_subset t) (B.arc_subset r))
    ((B.disjoint hts).mono (B.arc_subset t) (B.arc_subset s))
  have hI : I ⊆ Surface.inner F := fun _ h => B.nested (Or.inr h)
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← K.inter_outer k hI (B.outer_inter r) (B.outer_inter s)]
    exact ⟨hcl (B.line t).left_mem, B.outer_mem t⟩
  · rw [← K.inter_inner k hI (B.inner_inter r) (B.inner_inter s)]
    exact ⟨hcl (B.line t).right_mem, B.inner_mem t⟩

end RungBand

/-- Between any two internal rims of a railed annulus, the open rungs
are exactly the corresponding portions of the original rails. -/
theorem exists_rungBand {V : Type} {G : SimpleGraph V} {p q : ℕ}
    (A : RailedAnnulus G p q) (i j : Fin p) (hi : 0 < i.val)
    (hij : i < j) (hj : j.val + 1 < p) :
    Nonempty (RungBand (fun r => A.image (A.rail r).toSubgraph)
      (A.drawing.cycleImage (A.ring i).support.dropLast)
      (A.drawing.cycleImage (A.ring j).support.dropLast)) := by
  let m : Fin p := ⟨0, by have := A.rings_ge; omega⟩
  let n : Fin p := ⟨p - 1, by have := A.rings_ge; omega⟩
  have hn : j < n := by change j.val < p - 1; omega
  obtain ⟨P, a, b, h, _⟩ := exists_proper_rungs A i j hi hij hj
  refine ⟨⟨ring_image_jordan A i, ring_image_jordan A j, A.nested i j hij,
    P, a, b, fun r => (h r).1, fun r => (h r).2.1, fun r => (h r).2.2.1,
    fun r => (h r).2.2.2.1, fun r => (h r).2.2.2.2.1, fun r => (h r).2.2.2.2.2.1,
    fun r => (h r).2.2.2.2.2.2, ?_, rail_images_disjoint A,
    rail_ring_contact_preconnected A i, rail_ring_contact_preconnected A j⟩⟩
  intro r
  obtain ⟨x, hx, hxI⟩ := rail_meets_ring A n r
  obtain ⟨y, hy, hyF⟩ := rail_meets_ring A m r
  obtain ⟨hP, ha, hb, hl, _, _, hp⟩ := h r
  exact proper_rung_covers_open_annulus (ring_image_jordan A i) (ring_image_jordan A j)
    (A.nested i j hij) (rail_image_line A r) (rail_ring_contact_preconnected A i r)
    (rail_ring_contact_preconnected A j r) hx (A.nested j n hn (Or.inr hxI)) hy
    (fun hz => (A.nested m i hi hz).1 hyF) hP hl ha hb hp

end Paper2.ExtGST
