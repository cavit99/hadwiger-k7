module

public import Paper2.ExtTW2022.GroundedBlockPaths
public import Paper2.ExtTW2022.RimCross
import GraphMinor.GM07.MatchDiscs
import GraphMinor.GM07.Section5b
import GraphMinor.GM14.Section6c

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem exists_cell_of_edge {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (D : TWDecomposition S G) (e : G.edgeSet) :
    ∃ Γ ∈ D.cells, e ∈ D.cellEdges Γ := by
  obtain ⟨Γ, hΓ, hIn⟩ := D.edges_in_cells e
  refine ⟨Γ, hΓ, ?_⟩
  obtain ⟨⟨x, y⟩, he⟩ := Sym2.mk_surjective e.val
  apply GM07.line_subset_of_inner (D.drawing.ends e he.symm) (D.closedDisc Γ hΓ).isClosed
  rintro p ⟨hp, hOff⟩
  refine discInt_subset Γ (hIn ⟨hp, ?_⟩)
  rintro ⟨v, rfl⟩
  have hv := (D.drawing.line_vertices e v).mp hp
  rw [← he] at hv
  exact hOff ((Sym2.mem_iff.mp hv).imp (congrArg D.drawing.point) (congrArg D.drawing.point))

/-- A path between nodes that uses a cell edge contains an entire
section in that cell, with distinct contact vertices as its ends. -/
theorem exists_cell_section_of_path_using_cell {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} (D : TWDecomposition S G) (hS : IsClosedSurface S)
    {Γ : Set S} (hΓ : Γ ∈ D.cells) {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (hx : x ∈ D.nodes) (hy : y ∈ D.nodes) {e : G.edgeSet}
    (he : e ∈ D.cellEdges Γ) (heP : e.val ∈ p.edges) :
    ∃ a ∈ D.boundary Γ, ∃ b ∈ D.boundary Γ, a ≠ b ∧ ∃ q : G.Walk a b,
      q.IsPath ∧ 0 < q.length ∧ twWalkVertices q ⊆ twWalkVertices p ∧
      ∀ f : G.edgeSet, f.val ∈ q.edges → f ∈ D.cellEdges Γ := by
  classical
  let step (i : ℕ) (hi : i < p.length) : G.edgeSet :=
    ⟨s(p.getVert i, p.getVert (i + 1)), G.mem_edgeSet.mpr (p.adj_getVert_succ hi)⟩
  have hIndex (f : G.edgeSet) (hf : f.val ∈ p.edges) : ∃ i, ∃ hi, step i hi = f := by
    obtain ⟨⟨a, b⟩, heq⟩ := Sym2.mk_surjective f.val
    obtain ⟨i, hi, hij⟩ := p.mk_mem_edges_iff_exists.mp (heq.symm ▸ hf)
    exact ⟨i, hi, Subtype.ext (hij.trans heq)⟩
  let On (i : ℕ) := ∃ hi, step i hi ∈ D.cellEdges Γ
  obtain ⟨i, hi, heq⟩ := hIndex e heP
  have hiOn : On i := ⟨hi, heq.symm ▸ he⟩
  have hLeft : ∃ j : ℕ, j ≤ i ∧ ∀ k, j ≤ k → k ≤ i → On k :=
    ⟨i, le_rfl, fun k hk hk' => hk.antisymm hk' ▸ hiOn⟩
  let l := Nat.find hLeft
  have hl : l ≤ i ∧ ∀ k, l ≤ k → k ≤ i → On k := Nat.find_spec hLeft
  have hlOff (h : 0 < l) : ¬ On (l - 1) := by
    intro hPrev
    refine (Nat.find_min hLeft (by omega : l - 1 < l)) ⟨by omega, fun k hk hki => ?_⟩
    by_cases hkl : k = l - 1
    · exact hkl.symm ▸ hPrev
    · exact hl.2 k (by omega) hki
  have hRight : ∃ j : ℕ, i < j ∧ ¬ On j :=
    ⟨p.length, hi, fun ⟨h, _⟩ => h.false⟩
  let r := Nat.find hRight
  have hr : i < r ∧ ¬ On r := Nat.find_spec hRight
  have hrLe : r ≤ p.length := Nat.find_min' hRight ⟨hi, fun ⟨h, _⟩ => h.false⟩
  have hRange (k : ℕ) (hlk : l ≤ k) (hkr : k < r) : On k := by
    by_cases h : k ≤ i
    · exact hl.2 k hlk h
    · by_contra hOff
      exact Nat.find_min hRight hkr ⟨lt_of_not_ge h, hOff⟩
  have hStepL (k : ℕ) {hk : k < p.length} : D.drawing.point (p.getVert k) ∈ D.drawing.line (step k hk) :=
    (D.drawing.line_vertices _ _).mpr (Sym2.mem_iff.mpr (Or.inl rfl))
  have hStepR (k : ℕ) {hk : k < p.length} : D.drawing.point (p.getVert (k + 1)) ∈ D.drawing.line (step k hk) :=
    (D.drawing.line_vertices _ _).mpr (Sym2.mem_iff.mpr (Or.inr rfl))
  have hNode {k : ℕ} (hk : k < p.length) {v : V}
      (hV : D.drawing.point v ∈ Γ) (hEdge : D.drawing.point v ∈ D.drawing.line (step k hk))
      (hOff : ¬ On k) : v ∈ D.nodes := by
    obtain ⟨B, hB, hBEdge⟩ := exists_cell_of_edge D (step k hk)
    have hNe : Γ ≠ B := fun he => hOff ⟨hk, he.symm ▸ hBEdge⟩
    exact D.shared_cell_vertices hS hΓ hB hNe ⟨hV, hBEdge hEdge⟩
  have hLΓ : D.drawing.point (p.getVert l) ∈ Γ := by
    obtain ⟨hlp, h⟩ := hRange l le_rfl (lt_of_le_of_lt hl.1 hr.1)
    exact h (hStepL l (hk := hlp))
  have hRΓ : D.drawing.point (p.getVert r) ∈ Γ := by
    have hPos : 0 < r := by have := hr.1; omega
    obtain ⟨hrp, h⟩ := hRange (r - 1) (by have := hl.1; have := hr.1; omega) (by omega)
    have heq' : r - 1 + 1 = r := by omega
    exact heq' ▸ h (hStepR (r - 1) (hk := hrp))
  have hLNode : p.getVert l ∈ D.nodes := by
    by_cases h : l = 0
    · simpa only [h, p.getVert_zero] using hx
    · have hPos : 0 < l := Nat.pos_of_ne_zero h
      have hlp : l - 1 < p.length := by have := hl.1; omega
      refine hNode hlp hLΓ ?_ (hlOff hPos)
      have heq' : l - 1 + 1 = l := by omega
      simpa only [heq'] using hStepR (l - 1) (hk := hlp)
  have hRNode : p.getVert r ∈ D.nodes := by
    by_cases h : r = p.length
    · simpa only [h, p.getVert_length] using hy
    · have hrp : r < p.length := lt_of_le_of_ne hrLe h
      exact hNode hrp hRΓ (hStepL r (hk := hrp)) hr.2
  obtain ⟨q, hQ, hQEdge, hSupport⟩ := exists_path_section hp (hl.1.trans hr.1.le) hrLe
  have hAB : p.getVert l ≠ p.getVert r := fun h =>
    (lt_of_le_of_lt hl.1 hr.1).ne (hp.getVert_injOn (hl.1.trans hi.le) hrLe h)
  have hQL : 0 < q.length := by
    by_contra! h
    have heq : q.length = 0 := by omega
    exact hAB (q.getVert_zero.symm.trans (heq ▸ q.getVert_length))
  have hlBd : p.getVert l ∈ D.boundary Γ := by
    by_contra h
    exact hLNode Γ hΓ ⟨hLΓ, h⟩
  have hrBd : p.getVert r ∈ D.boundary Γ := by
    by_contra h
    exact hRNode Γ hΓ ⟨hRΓ, h⟩
  refine ⟨_, hlBd, _, hrBd, hAB, q, hQ, hQL, ?_, ?_⟩
  · intro v hv
    obtain ⟨k, _, _, rfl⟩ := (hSupport v).mp hv
    exact p.getVert_mem_support k
  · intro f hf
    obtain ⟨k, hk, rfl⟩ := hIndex f (hQEdge _ hf)
    have hEndsL : p.getVert k ∈ q.support :=
      Walk.mem_support_of_mem_edges hf (Sym2.mem_iff.mpr (Or.inl rfl))
    have hEndsR : p.getVert (k + 1) ∈ q.support :=
      Walk.mem_support_of_mem_edges hf (Sym2.mem_iff.mpr (Or.inr rfl))
    obtain ⟨u, hu, hu', hU⟩ := (hSupport (p.getVert k)).mp hEndsL
    obtain ⟨v, _, hv', hV⟩ := (hSupport (p.getVert (k + 1))).mp hEndsR
    have hUk := hp.getVert_injOn (hu'.trans hrLe) hk.le hU
    have hVk := hp.getVert_injOn (hv'.trans hrLe) (by change k + 1 ≤ p.length; omega) hV
    exact (hRange k (by omega) (by omega)).choose_spec

/-- A used third contact can be joined to the interior of its virtual
trace arc, on the same side of a path avoiding the contact and all
edges of the block cell. -/
theorem exists_trace_proxy_of_third_contact {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) (k : Fin C.blocks)
    {w : V} (hw : w ∈ R.rendition.dec.boundary (C.cell k))
    (hwDistinct : w ∉ ({C.junction k, C.junction (C.next k)} : Set V))
    {x y : V} (p : G.Walk x y) (hNil : ¬ p.Nil)
    (hOffW : R.point w ∉ walkDrawing R.rendition.dec.drawing p)
    (hOffCell : ∀ e : G.edgeSet, e.val ∈ p.edges → e ∉ R.rendition.dec.cellEdges (C.cell k)) :
    ∃ A : Set S, IsPreconnected A ∧ A ⊆ R.rendition.disk \ walkDrawing R.rendition.dec.drawing p ∧
      R.point w ∈ A ∧ ∃ z ∈ C.arc k \ {R.point (C.junction k), R.point (C.junction (C.next k))}, z ∈ A := by
  let D := R.rendition.dec
  let Γ := C.cell k
  let a := C.junction k
  let b := C.junction (C.next k)
  let Z : Set S := {R.point a, R.point b}
  let W := walkDrawing D.drawing p
  have hab : a ≠ b := by
    intro h
    have hPath := (grounded_block_path_properties C).1 k
    have hi : 0 = (C.path k).length := hPath.getVert_injOn
      (show 0 ≤ (C.path k).length from Nat.zero_le _)
      (show (C.path k).length ≤ (C.path k).length from le_rfl)
      ((C.path k).getVert_zero.trans (h.trans (C.path k).getVert_length.symm))
    exact (C.path_nonempty k).ne hi
  have hBd : D.boundary Γ = insert w ({a, b} : Set V) := by
    have hSub : insert w ({a, b} : Set V) ⊆ D.boundary Γ :=
      insert_subset hw (grounded_block_ends_in_cell_boundary C k)
    have hCard : (insert w ({a, b} : Set V)).ncard = 3 := by
      rw [ncard_insert_of_notMem hwDistinct, ncard_pair hab]
    have hSmall := C.cell_small k
    change ¬ 4 ≤ (D.boundary Γ).ncard at hSmall
    exact (Set.eq_of_subset_of_ncard_le hSub (by omega)).symm
  have hWalkEdge {p₀ : S} (hp₀ : p₀ ∈ W) :
      ∃ e : G.edgeSet, e.val ∈ p.edges ∧ p₀ ∈ D.drawing.line e := by
    rcases mem_walkDrawing D.drawing p hp₀ with ⟨v, hv, rfl⟩ | h
    · obtain ⟨e, he, hve⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil hNil).mp hv
      exact ⟨⟨e, p.edges_subset_edgeSet he⟩, he, (D.drawing.line_vertices _ _).mpr hve⟩
    · exact h
  have hΓW : Γ ∩ W ⊆ Z := by
    rintro q ⟨hqΓ, hqW⟩
    obtain ⟨e, he, hqe⟩ := hWalkEdge hqW
    obtain ⟨B, hB, heB⟩ := exists_cell_of_edge D e
    have hNe : Γ ≠ B := by
      intro heq
      apply hOffCell e he
      change e ∈ D.cellEdges Γ
      rwa [heq]
    obtain ⟨v, rfl⟩ := D.meet_vertices (C.cell_mem k) hB hNe ⟨hqΓ, heB hqe⟩
    have hvNode := D.shared_cell_vertices hS (C.cell_mem k) hB hNe ⟨hqΓ, heB hqe⟩
    have hvBd : v ∈ D.boundary Γ := by
      by_contra h
      exact hvNode Γ (C.cell_mem k) ⟨hqΓ, h⟩
    rw [hBd] at hvBd
    rcases hvBd with h | h | h
    · exact (hOffW (h ▸ hqW)).elim
    · exact Or.inl (congrArg R.point h)
    · exact Or.inr (congrArg R.point h)
  obtain ⟨T, hT, hTSub, hTB, hTCell, _⟩ := C.shift k
  have hSide : closure (C.side k) ⊆ Γ := by
    obtain ⟨q, _, hq⟩ := C.side_component k
    have hSub : C.side k ⊆ discBd Γ := hq.symm ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
    exact closure_minimal (hSub.trans (discBd_subset Γ)) (D.closedDisc Γ (C.cell_mem k)).isClosed
  have hTW : T ∩ W ⊆ Z := by
    rintro q ⟨hqT, hqW⟩
    obtain ⟨e, _, hqe⟩ := hWalkEdge hqW
    obtain ⟨B, hB, heB⟩ := exists_cell_of_edge D e
    exact hΓW ⟨hSide (hTCell B hB ⟨hqT, heB hqe⟩), hqW⟩
  have hZΓ : Z ⊆ discBd Γ := by
    rintro _ (rfl | rfl)
    · exact grounded_block_ends_in_cell_boundary C k (Or.inl rfl)
    · exact grounded_block_ends_in_cell_boundary C k (Or.inr rfl)
  have hZT : Z ⊆ discBd T := by
    rw [hTB]
    rintro _ (rfl | rfl)
    · exact Or.inr (C.arc_ends k).left_mem
    · exact Or.inr (C.arc_ends k).right_mem
  have hConn {U : Set S} (hU : IsClosedDisc U) (hZU : Z ⊆ discBd U) :
      IsPreconnected (U \ Z) :=
    hU.isPreconnected_discInt.subset_closure (fun q hq => ⟨hq.1, fun hz => hq.2 (hZU hz)⟩)
      (sdiff_subset.trans hU.subset_closure_discInt)
  have hMeet : ((Γ \ Z) ∩ (T \ Z)).Nonempty := by
    obtain ⟨q, hq, hEq⟩ := C.side_component k
    have hqSide : q ∈ C.side k := hEq.symm ▸ mem_connectedComponentIn hq
    have hqT : q ∈ T := discBd_subset T (hTB.symm ▸ Or.inl (subset_closure hqSide))
    exact ⟨q, ⟨discBd_subset Γ hq.1, hq.2⟩, ⟨hqT, hq.2⟩⟩
  let A := (Γ \ Z) ∪ (T \ Z)
  refine ⟨A, IsPreconnected.union' hMeet (hConn (D.closedDisc Γ (C.cell_mem k)) hZΓ) (hConn hT hZT),
    ?_, ?_, ?_⟩
  · rintro q (hq | hq)
    · exact ⟨R.rendition.cells_le Γ (C.cell_mem k) hq.1, fun h => hq.2 (hΓW ⟨hq.1, h⟩)⟩
    · exact ⟨hTSub hq.1, fun h => hq.2 (hTW ⟨hq.1, h⟩)⟩
  · refine Or.inl ⟨discBd_subset Γ hw, ?_⟩
    rintro (he | he)
    · exact hwDistinct (Or.inl (R.point.injective he))
    · exact hwDistinct (Or.inr (R.point.injective he))
  · obtain ⟨q, hq, hqOff⟩ := GM14.IsLineWithEnds.nonempty_sdiff_pair (C.arc_ends k)
    exact ⟨q, ⟨hq, hqOff⟩, Or.inr ⟨discBd_subset T (hTB.symm ▸ Or.inr hq), hqOff⟩⟩

end Paper2.ExtTW2022
