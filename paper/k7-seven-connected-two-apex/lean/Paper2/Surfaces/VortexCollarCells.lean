module

public import Paper2.Surfaces.VortexRimLens
public import GraphMinor.Surface.DiscGrow
import GraphMinor.Surface.SurfaceGraph
import GraphMinor.GM14.DiscSlope
import GraphMinor.Surface.EdgeLens
import GraphMinor.GM16.SmallBoundaryLines

/-! Simultaneous two-contact cells for the edges of a literal collar. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set

/-- Give every literal collar edge a closed cell. Distinct cells meet
only at their common ends. A rim edge stays on the boundary of its cell,
while an edge through the disc interior stays strictly inside its cell
away from its ends. The closed forbidden set can include the original
vortex disc and the collar nodes. -/
theorem exists_vortex_collar_cells {S I : Type} [TopologicalSpace S] [T2Space S]
    [Finite I] (hS : IsClosedSurface S) {Δ F : Set S}
    (hΔ : IsClosedDisc Δ) (hF : IsClosed F) (L : I → Set S) (u v : I → S)
    (hL : ∀ i, IsLineWithEnds (L i) (u i) (v i)) (hEnds : ∀ i, u i ≠ v i)
    (hPosition : ∀ i, L i ⊆ Δ ∧
      (L i ⊆ discBd Δ ∨ L i \ {u i,v i} ⊆ discInt Δ))
    (hAvoid : ∀ i, L i ∩ F ⊆ {u i,v i})
    (hMeet : ∀ ⦃i j⦄, i ≠ j → L i ∩ L j ⊆ {u i,v i} ∩ {u j,v j}) :
    ∃ D R : I → Set S,
      (∀ i, IsClosedDisc (D i) ∧ L i ⊆ D i ∧ D i ⊆ Δ ∧ {u i,v i} ⊆ discBd (D i) ∧
        D i ∩ F ⊆ {u i,v i} ∧
        (L i ⊆ discBd Δ → D i ∩ discBd Δ = L i ∧ L i ⊆ discBd (D i)) ∧
        (¬ L i ⊆ discBd Δ → discBd (D i) ∩ L i ⊆ {u i,v i})) ∧
      (∀ ⦃i j⦄, i ≠ j → D i ∩ D j ⊆ {u i,v i} ∩ {u j,v j}) ∧
      (∀ i, IsLineWithEnds (R i) (u i) (v i) ∧ R i ⊆ D i ∧
        R i ∩ discBd (D i) = {u i,v i} ∧ (¬ L i ⊆ discBd Δ → R i = L i)) := by
  classical
  let ends (i : I) : Set S := {u i,v i}
  have hEndsLine (i : I) : ends i ⊆ L i := by
    rintro p (rfl | rfl)
    · exact (hL i).left_mem
    · exact (hL i).right_mem
  let forbidden (i : I) := F ∪ ⋃ j, ⋃ (_ : j ≠ i), L j
  have hClosed (i : I) : IsClosed (forbidden i) :=
    hF.union (isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => (hL j).isCompact.isClosed)
  have hForbidden (i : I) : L i ∩ forbidden i ⊆ ends i := by
    rintro p ⟨hp,hpF | hpL⟩
    · exact hAvoid i ⟨hp,hpF⟩
    · obtain ⟨j,hji,hpj⟩ := mem_iUnion₂.mp hpL
      exact (hMeet hji.symm ⟨hp,hpj⟩).1
  have hInner : discInt Δ ⊆ interior Δ := by
    intro p hp
    by_contra hn
    have hFront : p ∈ frontier Δ := ⟨subset_closure hp.1,hn⟩
    exact hp.2 ((GM14.IsClosedDisc.frontier_eq_discBd hS hΔ) ▸ hFront)
  let cell (i : I) (C : Set S) : Prop :=
    IsClosedDisc C ∧ L i ⊆ C ∧ C ⊆ Δ ∧ ends i ⊆ discBd C ∧
      C ∩ forbidden i ⊆ ends i ∧
      (L i ⊆ discBd Δ → C ∩ discBd Δ = L i ∧ L i ⊆ discBd C) ∧
      (¬ L i ⊆ discBd Δ → discBd C ∩ L i ⊆ ends i)
  have hFind (i : I) {Z : Set S} (hZ : IsClosed Z) (hAZ : L i ∩ Z ⊆ ends i)
      (hLess : forbidden i ⊆ Z) : ∃ C, cell i C ∧ C ∩ Z ⊆ ends i := by
    by_cases hRim : L i ⊆ discBd Δ
    · obtain ⟨C,hC,hSub,hEq,hBd,hOff⟩ :=
        exists_inside_vortex_rim_lens hS hΔ (hL i) (hEnds i) hRim hZ hAZ
      exact ⟨C,⟨hC,hBd.trans (discBd_subset C),hSub,(hEndsLine i).trans hBd,
        (inter_subset_inter_right C hLess).trans hOff,fun _ => ⟨hEq,hBd⟩,
        fun hn => (hn hRim).elim⟩,hOff⟩
    · have hLout : L i ∩ (Z ∪ (interior Δ)ᶜ) ⊆ ends i := by
        rintro p ⟨hp,hpZ | hpExt⟩
        · exact hAZ ⟨hp,hpZ⟩
        · by_contra hn
          exact hpExt (hInner ((hPosition i).2.resolve_left hRim ⟨hp,hn⟩))
      obtain ⟨C,_,_,hC,hLC,hOff,hu,hv,hCbd,_⟩ :=
        exists_edge_lens_sides hS (hL i) (hEnds i) (hZ.union isOpen_interior.isClosed_compl) hLout
      have hSub : C ⊆ Δ := by
        intro p hp
        by_cases h : p ∈ interior Δ
        · exact interior_subset h
        · exact (hPosition i).1 (hEndsLine i (hOff ⟨hp,Or.inr h⟩))
      have hCZ : C ∩ Z ⊆ ends i := fun _ hp => hOff ⟨hp.1,Or.inl hp.2⟩
      have hBd : ends i ⊆ discBd C := by
        rintro p (rfl | rfl)
        · exact hu
        · exact hv
      exact ⟨C,⟨hC,hLC,hSub,hBd,(inter_subset_inter_right C hLess).trans hCZ,
        fun h => (hRim h).elim,fun _ => hCbd⟩,hCZ⟩
  let : Fintype I := Fintype.ofFinite I
  have hBuild (J : Finset I) : ∃ D : I → Set S,
      (∀ i ∈ J, cell i (D i)) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → D i ∩ D j ⊆ ends i ∩ ends j := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => ∅,fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert k J hk ih =>
      obtain ⟨D,hD,hSep⟩ := ih
      let Z := forbidden k ∪ ⋃ j ∈ J, D j
      have hZ : IsClosed Z :=
        (hClosed k).union (J.finite_toSet.isClosed_biUnion fun j hj => (hD j hj).1.isClosed)
      have hOld {j i : I} (hj : j ∈ J) (hij : i ≠ j) {p : S}
          (hpD : p ∈ D j) (hpL : p ∈ L i) : p ∈ ends j :=
        (hD j hj).2.2.2.2.1 ⟨hpD,Or.inr (mem_iUnion₂.mpr ⟨i,hij,hpL⟩)⟩
      have hAZ : L k ∩ Z ⊆ ends k := by
        rintro p ⟨hp,hpF | hpD⟩
        · exact hForbidden k ⟨hp,hpF⟩
        · obtain ⟨j,hj,hpj⟩ := mem_iUnion₂.mp hpD
          have hkj : k ≠ j := fun h => hk (h.symm ▸ hj)
          exact (hMeet hkj ⟨hp,hEndsLine j (hOld hj hkj hpj hp)⟩).1
      obtain ⟨C,hC,hCZ⟩ := hFind k hZ hAZ subset_union_left
      have hNew (j : I) (hj : j ∈ J) : C ∩ D j ⊆ ends k ∩ ends j := by
        intro p hp
        have hpK := hCZ ⟨hp.1,Or.inr (mem_iUnion₂.mpr ⟨j,hj,hp.2⟩)⟩
        have hkj : k ≠ j := fun h => hk (h.symm ▸ hj)
        exact ⟨hpK,hOld hj hkj hp.2 (hEndsLine k hpK)⟩
      let D' (i : I) := if i = k then C else D i
      refine ⟨D',?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa only [D',ite_eq_left rfl] using hC
        · have hik : i ≠ k := fun h => hk (h ▸ hi)
          simpa only [D',ite_eq_right hik] using hD i hi
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hiEq | hiJ
        · subst i
          have hjJ : j ∈ J := (Finset.mem_insert.mp hj).resolve_left hij.symm
          simpa only [D',ite_eq_left rfl,ite_eq_right hij.symm] using hNew j hjJ
        · have hik : i ≠ k := fun h => hk (h ▸ hiJ)
          rcases Finset.mem_insert.mp hj with hjEq | hjJ
          · subst j
            simpa only [D',ite_eq_left rfl,ite_eq_right hik,inter_comm] using hNew i hiJ
          · have hjk : j ≠ k := fun h => hk (h ▸ hjJ)
            simpa only [D',ite_eq_right hik,ite_eq_right hjk] using hSep i hiJ j hjJ hij
  obtain ⟨D,hD,hSep⟩ := hBuild Finset.univ
  have hDraw (i : I) : ∃ R : Set S, IsLineWithEnds R (u i) (v i) ∧ R ⊆ D i ∧
      R ∩ discBd (D i) = ends i ∧ (¬ L i ⊆ discBd Δ → R = L i) := by
    obtain ⟨hDisc,hLine,_,hBd,_,_,hInt⟩ := hD i (Finset.mem_univ _)
    by_cases hr : L i ⊆ discBd Δ
    · have hCard : (ends i).ncard ≤ 3 := by
        change ({u i,v i} : Set S).ncard ≤ 3
        rw [ncard_pair (hEnds i)]
        decide
      obtain ⟨J,_,_,_,_,_,hJ,_⟩ := GM16.exists_small_boundary_lines hDisc
        ((finite_singleton (v i)).insert (u i)) hCard hBd
        (fun _ : Unit => u i) (fun _ => v i) univ finite_univ
        (fun _ _ => ⟨mem_insert _ _,mem_insert_of_mem _ rfl,hEnds i⟩)
      obtain ⟨hLine',hSub',_,hCap,_⟩ := hJ () (mem_univ ())
      exact ⟨J (),hLine',hSub',hCap,fun h => (h hr).elim⟩
    · exact ⟨L i,hL i,hLine,subset_antisymm (fun _ h => hInt hr ⟨h.2,h.1⟩)
        (fun _ h => ⟨hEndsLine i h,hBd h⟩),fun _ => rfl⟩
  choose R hR using hDraw
  refine ⟨D,R,?_,fun _ _ hij => hSep _ (Finset.mem_univ _) _ (Finset.mem_univ _) hij,hR⟩
  intro i
  obtain ⟨hDisc,hLine,hSub,hRim,hOff,hr,hp⟩ := hD i (Finset.mem_univ _)
  exact ⟨hDisc,hLine,hSub,hRim,(inter_subset_inter_right _ subset_union_left).trans hOff,hr,hp⟩

end Paper2.Surfaces
