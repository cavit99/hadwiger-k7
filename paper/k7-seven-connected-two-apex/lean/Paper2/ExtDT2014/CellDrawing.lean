module

public import GraphMinor.GM17.Basic
import GraphMinor.GM17.Sides
import GraphMinor.GM16.FiniteLineDrawing

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] [T2Space S]

private theorem exists_arc_of_pair {C N : Set S} (hC : IsOArc C) (hN : N.Finite)
    (hcard : N.ncard ≤ 3) (hNC : N ⊆ C) {x y : S} (hx : x ∈ N) (hy : y ∈ N)
    (hxy : x ≠ y) :
    ∃ L, IsLineWithEnds L x y ∧ L ⊆ C ∧ L ∩ N = {x, y} := by
  obtain ⟨L, M, hL, hM, hcover, hmeet⟩ := hC.lines (hNC hx) (hNC hy) hxy
  have hLsub : L ⊆ C := hcover ▸ subset_union_left
  have hMsub : M ⊆ C := hcover ▸ subset_union_right
  have hpair : ({x, y} : Set S) ⊆ N := pair_subset hx hy
  have hLpair : ({x, y} : Set S) ⊆ L ∩ N :=
    subset_inter (pair_subset hL.left_mem hL.right_mem) hpair
  have hMpair : ({x, y} : Set S) ⊆ M ∩ N :=
    subset_inter (pair_subset hM.left_mem hM.right_mem) hpair
  by_cases hLends : L ∩ N ⊆ {x, y}
  · exact ⟨L, hL, hLsub, hLends.antisymm hLpair⟩
  refine ⟨M, hM, hMsub, Subset.antisymm ?_ hMpair⟩
  obtain ⟨z, hz, hzpair⟩ := Set.not_subset.mp hLends
  have hsub : (N \ {x, y}).Subsingleton := by
    let : Finite ↥(N \ {x, y}) := (hN.subset sdiff_subset).to_subtype
    rw [← Set.ncard_le_one_iff_subsingleton]
    have := ncard_sdiff_add_ncard_of_subset hpair hN
    rw [ncard_pair hxy] at this
    omega
  intro w hw
  by_contra! hwpair
  have heq := hsub ⟨hw.2, hwpair⟩ ⟨hz.2, hzpair⟩
  exact hwpair (hmeet ▸ ⟨heq.symm ▸ hz.1, hw.1⟩)

/-- One edge for each pair of boundary nodes of each internal cell. In
particular, occurrences of a pair in different cells remain distinct. -/
def innerCellEdges (Γ : GM17.Painting S) : Set (Set S × Set S) :=
  {i | i.1 ∈ Γ.C ∧ ¬ (i.1 ∩ bd S).Nonempty ∧ i.2 ⊆ tilde i.1 ∧ i.2.ncard = 2}

/-- Draw the internal-cell edges on the boundaries of their cells, keeping
the individual edge occurrences and all painting nodes. -/
theorem exists_internalCellDrawing (Γ : GM17.Painting S) :
    ∃ D : Drawing S, D.V = Γ.N ∧ ∃ e : innerCellEdges Γ ≃ D.E,
      ∀ i, closure (e i).val ⊆ closure i.val.1 ∧ closure (e i).val ∩ D.V = i.val.2 := by
  classical
  let I := innerCellEdges Γ
  have hI : I.Finite := (Γ.finite_cells.prod Γ.finite_N.powerset).subset
    fun i hi => ⟨hi.1, hi.2.2.1.trans (Γ.tilde_subset_N hi.1)⟩
  have hline (i : I) :
      ∃ x y : S, x ≠ y ∧ ({x, y} : Set S) = i.val.2 ∧ ∃ L,
        IsLineWithEnds L x y ∧ L ⊆ discBd (closure i.val.1) ∧ L ∩ tilde i.val.1 = i.val.2 := by
    obtain ⟨x, y, hxy, hpair⟩ := Set.ncard_eq_two.mp i.2.2.2.2
    have hsub : ({x, y} : Set S) ⊆ tilde i.val.1 := hpair ▸ i.2.2.2.1
    have hc := i.2.1
    obtain ⟨L, hL, hLC, hLN⟩ := exists_arc_of_pair
      (Γ.isClosedDisc_closure_cell hc).isOArc_discBd (Γ.finite_tilde_cell hc)
      (Γ.ncard_tilde_cell_le hc) (Γ.tilde_subset_discBd hc)
      (hsub (mem_insert _ _)) (hsub (mem_insert_of_mem _ rfl)) hxy
    exact ⟨x, y, hxy, hpair.symm, L, hL, hLC, hLN.trans hpair.symm⟩
  choose a b hn hp L hl hL hends using hline
  have hLcell (i : I) : L i ⊆ closure i.val.1 :=
    (hL i).trans (discBd_subset _)
  have hZ (i : I) : L i ∩ Γ.N = {a i, b i} := by
    rw [hp i, ← hends i, ← Γ.closure_cell_inter_N i.2.1, ← inter_assoc,
      inter_eq_left.mpr (hLcell i)]
  have hgap (i : I) : Γ.IsGap i.val.1 (L i) (a i) (b i) :=
    ⟨i.2.1, hl i, hL i, hZ i⟩
  have hmeet (i j : I) (hij : i ≠ j) : L i ∩ L j ⊆ Γ.N := by
    rintro z ⟨hi, hj⟩
    by_contra hz
    obtain ⟨hc, he⟩ := (hgap i).unique (hgap j) hi hj hz
    have hp' : i.val.2 = j.val.2 := by rw [← hp i, ← hp j, ← hZ i, ← hZ j, he]
    exact hij (Subtype.ext (Prod.ext hc hp'))
  let : Finite I := hI.to_subtype
  obtain ⟨D, _, hV, hE⟩ := GM16.exists_drawing_of_finite_lines
    (Set.finite_univ : (Set.univ : Set I).Finite) Γ.finite_N a b L
    (fun i _ => hl i) (fun i _ => hn i) (fun i _ => hZ i) (fun i _ j _ => hmeet i j)
  let repr (i : I) : Set S := L i \ {a i, b i}
  let edge (i : I) : D.E := ⟨repr i, hE ▸ mem_image_of_mem _ (mem_univ i)⟩
  have hinj : Function.Injective edge := by
    intro i j he
    by_contra hij
    obtain ⟨z, hz, hza, hzb, hzN⟩ := GM17.Painting.exists_inner (hl i) Γ.finite_N
    have heq : repr i = repr j := congrArg Subtype.val he
    have hj : z ∈ repr j := heq ▸
      (show z ∈ repr i from ⟨hz, fun h => h.elim hza hzb⟩)
    exact hzN (hmeet i j hij ⟨hz, hj.1⟩)
  have hsurj : Function.Surjective edge := by
    intro e
    have he : e.val ∈ repr '' (univ : Set I) := by
      rw [show repr '' (univ : Set I) = D.E from hE.symm]
      exact e.2
    obtain ⟨i, _, hi⟩ := he
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨D, hV, Equiv.ofBijective edge ⟨hinj, hsurj⟩, ?_⟩
  intro i
  change closure (repr i) ⊆ _ ∧ closure (repr i) ∩ D.V = _
  have heq : closure (repr i) = L i :=
    (closure_minimal sdiff_subset (hl i).isCompact.isClosed).antisymm (hl i).subset_closure_diff
  rw [heq, hV, hZ i, hp i]
  exact ⟨hLcell i, rfl⟩

end Paper2.ExtDT2014
