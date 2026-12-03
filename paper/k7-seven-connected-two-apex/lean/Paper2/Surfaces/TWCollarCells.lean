module

public import Paper2.Surfaces.TWCollarRim
public import Paper2.Surfaces.VortexCollarCells
import GraphMinor.Surface.SurfaceGraph

/-! Two-contact collar cells with simultaneous prescribed cycle traces. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set

/-- A collar edge has a drawing in a two-contact cell inside its
reserved region. For a prescribed trace, the reserved region also
contains the strip between that trace and the selected cell side. -/
structure TWCollarEdge (S : Type) [TopologicalSpace S] (u v : S) where
  cell : Set S
  region : Set S
  line : Set S
  region_closed : IsClosedDisc region
  cell_closed : IsClosedDisc cell
  cell_in_region : cell ⊆ region
  ends_cell_boundary : {u,v} ⊆ discBd cell
  line_arc : IsLineWithEnds line u v
  line_in_cell : line ⊆ cell
  line_boundary : line ∩ discBd cell = {u,v}

variable {S : Type} [TopologicalSpace S]

/-- The literal arc can be used as a trace of the cell drawing, with
the chosen component on the boundary of the cell. -/
def TWCollarEdge.Traces {u v : S} (E : TWCollarEdge S u v) (L : Set S) : Prop :=
  E.cell ∩ L ⊆ {u,v} ∧ L ⊆ E.region ∧
  ∃ (p : S) (_ : p ∈ discBd E.cell \ {u,v}) (T : Set S),
    IsClosedDisc T ∧ T ⊆ E.region ∧ E.cell ∩ T =
      closure (connectedComponentIn (discBd E.cell \ {u,v}) p) ∧
    discBd T = closure (connectedComponentIn (discBd E.cell \ {u,v}) p) ∪ L

/-- Simultaneously give each literal edge a cell disjoint from the
remaining edge cells, and each chosen cycle edge its original arc as a
trace. A prescribed edge may use the inside of its own cycle, so the
construction applies to inner and outer cycles at the same time. -/
theorem exists_tw_collar_cells [T2Space S] {I : Type} [Finite I]
    (hS : IsClosedSurface S) {Δ F : Set S} (hΔ : IsClosedDisc Δ)
    (hF : IsClosed F) (L : I → Set S) (u v : I → S) (cycleDisk : I → Option (Set S))
    (hL : ∀ i, IsLineWithEnds (L i) (u i) (v i)) (hEnds : ∀ i, u i ≠ v i)
    (hPosition : ∀ i, L i ⊆ Δ ∧
      (L i ⊆ discBd Δ ∨ L i \ {u i,v i} ⊆ discInt Δ))
    (hTrace : ∀ i Γ, cycleDisk i = some Γ →
      IsClosedDisc Γ ∧ Γ ⊆ Δ ∧ L i ⊆ discBd Γ)
    (hAvoid : ∀ i, L i ∩ F ⊆ {u i,v i})
    (hMeet : ∀ ⦃i j⦄, i ≠ j → L i ∩ L j ⊆ {u i,v i} ∩ {u j,v j}) :
    ∃ E : ∀ i, TWCollarEdge S (u i) (v i),
      (∀ i, (E i).region ⊆ Δ ∧ L i ⊆ (E i).region ∧
        (E i).region ∩ F ⊆ {u i,v i}) ∧
      (∀ ⦃i j⦄, i ≠ j →
        (E i).region ∩ (E j).region ⊆ {u i,v i} ∩ {u j,v j}) ∧
      ∀ i Γ, cycleDisk i = some Γ → (E i).Traces (L i) ∧ (E i).region ⊆ Γ := by
  classical
  let forbidden (i : I) := F ∪ ⋃ j, ⋃ (_ : j ≠ i), L j
  have hClosed (i : I) : IsClosed (forbidden i) :=
    hF.union (isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => (hL j).isCompact.isClosed)
  have hForbidden (i : I) : L i ∩ forbidden i ⊆ {u i,v i} := by
    rintro p ⟨hp,hF | hpL⟩
    · exact hAvoid i ⟨hp,hF⟩
    · obtain ⟨j,hji,hpj⟩ := mem_iUnion₂.mp hpL
      exact (hMeet hji.symm ⟨hp,hpj⟩).1
  let good (i : I) (E : TWCollarEdge S (u i) (v i)) :=
    E.region ⊆ Δ ∧ L i ⊆ E.region ∧ E.region ∩ forbidden i ⊆ {u i,v i} ∧
      ∀ Γ, cycleDisk i = some Γ → E.Traces (L i) ∧ E.region ⊆ Γ
  have hOne (i : I) {Z : Set S} (hZ : IsClosed Z) (hAZ : L i ∩ Z ⊆ {u i,v i})
      (hForbid : forbidden i ⊆ Z) :
      ∃ E : TWCollarEdge S (u i) (v i), good i E ∧ E.region ∩ Z ⊆ {u i,v i} := by
    cases h : cycleDisk i with
    | none =>
      obtain ⟨D,R,hD,_,hR⟩ := exists_vortex_collar_cells hS hΔ hZ
        (fun _ : Unit => L i) (fun _ => u i) (fun _ => v i)
        (fun _ => hL i) (fun _ => hEnds i) (fun _ => hPosition i) (fun _ => hAZ)
        (fun x y h => (h (Subsingleton.elim x y)).elim)
      obtain ⟨hC,hLC,hCΔ,hBd,hOff,_,_⟩ := hD ()
      obtain ⟨hl,hRC,hRBd,_⟩ := hR ()
      let E : TWCollarEdge S (u i) (v i) := ⟨D (),D (),R (),hC,hC,subset_rfl,hBd,hl,hRC,hRBd⟩
      exact ⟨E,⟨hCΔ,hLC,(inter_subset_inter_right _ hForbid).trans hOff,
        fun _ he => by rw [h] at he; cases he⟩,hOff⟩
    | some Γ =>
      obtain ⟨hΓ,hΓΔ,hLΓ⟩ := hTrace i Γ h
      obtain ⟨C,T,J,R,hC,hT,hRegion,hUnion,hOff,hRim,hJ,hMeet,hJbd,hTbd,hComp,hR,hRC,hRBd⟩ :=
        exists_trace_rim_edge_cell hS hΓ (hL i) (hEnds i) hLΓ hZ hAZ
      have hLRegion : L i ⊆ C ∪ T := by
        intro p hp
        have hb : p ∈ discBd T := by
          rw [hTbd]
          exact Or.inr hp
        exact Or.inr (discBd_subset T hb)
      have hEndsBd : ({u i,v i} : Set S) ⊆ discBd C := by
        rintro p (rfl | rfl)
        · exact hJbd hJ.left_mem
        · exact hJbd hJ.right_mem
      let E : TWCollarEdge S (u i) (v i) :=
        ⟨C,C ∪ T,R,hRegion,hC,subset_union_left,hEndsBd,hR,hRC,hRBd⟩
      have hShift : E.Traces (L i) := by
        obtain ⟨p,hp,hpEq⟩ := hComp
        refine ⟨?_,hLRegion,p,hp,T,hT,subset_union_right,hMeet.trans hpEq.symm,?_⟩
        · intro p hp
          exact hRim ▸ ⟨hp.1,hLΓ hp.2⟩
        · exact hTbd.trans (congrArg (fun X => X ∪ L i) hpEq.symm)
      refine ⟨E,⟨hUnion.trans hΓΔ,hLRegion,(inter_subset_inter_right _ hForbid).trans hOff,?_⟩,hOff⟩
      intro Γ' h'
      have he := Option.some.inj (h.symm.trans h')
      subst Γ'
      exact ⟨hShift,hUnion⟩
  let init (i : I) := Classical.choose (hOne i (hClosed i) (hForbidden i) subset_rfl)
  let : Fintype I := Fintype.ofFinite I
  have hBuild (K : Finset I) : ∃ E : ∀ i, TWCollarEdge S (u i) (v i),
      (∀ i ∈ K, good i (E i)) ∧
      ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
        (E i).region ∩ (E j).region ⊆ {u i,v i} ∩ {u j,v j} := by
    induction K using Finset.induction_on with
    | empty => exact ⟨init,by simp,by simp⟩
    | @insert k K hk ih =>
      obtain ⟨E,hE,hSep⟩ := ih
      let Z := forbidden k ∪ ⋃ j ∈ K, (E j).region
      have hZ : IsClosed Z := (hClosed k).union
        (K.finite_toSet.isClosed_biUnion fun j _ => (E j).region_closed.isClosed)
      have hOld {j : I} (hj : j ∈ K) {p : S} (hp : p ∈ (E j).region)
          (hq : p ∈ L k) : p ∈ ({u j,v j} : Set S) :=
        (hE j hj).2.2.1 ⟨hp,Or.inr (mem_iUnion₂.mpr ⟨k,fun he => hk (he.symm ▸ hj),hq⟩)⟩
      have hZA : L k ∩ Z ⊆ {u k,v k} := by
        rintro p ⟨hp,hF | hCells⟩
        · exact hForbidden k ⟨hp,hF⟩
        · obtain ⟨j,hj,hpj⟩ := mem_iUnion₂.mp hCells
          have hjk : k ≠ j := fun he => hk (he.symm ▸ hj)
          have hjL : ({u j,v j} : Set S) ⊆ L j := by
            rintro q (rfl | rfl)
            · exact (hL j).left_mem
            · exact (hL j).right_mem
          exact (hMeet hjk ⟨hp,hjL (hOld hj hpj hp)⟩).1
      obtain ⟨C,hCG,hCZ⟩ := hOne k hZ hZA subset_union_left
      have hNew (j : I) (hj : j ∈ K) : C.region ∩ (E j).region ⊆
          {u k,v k} ∩ {u j,v j} := by
        rintro p ⟨hpC,hpE⟩
        have hpK := hCZ ⟨hpC,Or.inr (mem_iUnion₂.mpr ⟨j,hj,hpE⟩)⟩
        have hpL : p ∈ L k := by
          rcases hpK with rfl | rfl
          · exact (hL k).left_mem
          · exact (hL k).right_mem
        exact ⟨hpK,hOld hj hpE hpL⟩
      refine ⟨Function.update E k C,?_,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with hiEq | hiK
        · subst i
          simpa only [Function.update_self] using hCG
        · have hik : i ≠ k := fun h => hk (h ▸ hiK)
          rw [Function.update_of_ne hik]
          exact hE i hiK
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hiEq | hiK
        · subst i
          simp only [Function.update_self,Function.update_of_ne hij.symm]
          exact hNew j ((Finset.mem_insert.mp hj).resolve_left hij.symm)
        · have hik : i ≠ k := fun h => hk (h ▸ hiK)
          rcases Finset.mem_insert.mp hj with hjEq | hjK
          · subst j
            simpa only [Function.update_self,Function.update_of_ne hik,
              inter_comm] using hNew i hiK
          · have hjk : j ≠ k := fun h => hk (h ▸ hjK)
            rw [Function.update_of_ne hik,Function.update_of_ne hjk]
            exact hSep i hiK j hjK hij
  obtain ⟨E,hE,hSep⟩ := hBuild Finset.univ
  refine ⟨E,?_,fun i j h => hSep i (Finset.mem_univ _) j (Finset.mem_univ _) h,?_⟩
  · intro i
    obtain ⟨hΔ,hL,hOff,_⟩ := hE i (Finset.mem_univ _)
    exact ⟨hΔ,hL,(inter_subset_inter_right _ subset_union_left).trans hOff⟩
  · exact fun i Γ he => (hE i (Finset.mem_univ _)).2.2.2 Γ he

end Paper2.Surfaces
