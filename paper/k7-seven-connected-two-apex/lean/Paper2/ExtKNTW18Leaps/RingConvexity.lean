module

public import Paper2.ExtKNTW18
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.EarCompare
import GraphMinor.GM14.FewCircuits
import GraphMinor.GM06.Section4Subarc

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {G : Graph V E}

/-- Choose an inclusion-minimal circuit disc within a given circuit disc
and containing a prescribed inner set. Finiteness is inherited from the
graph, since a given circuit bounds only one closed disc in the plane. -/
theorem exists_innermost_circuit_disc (Γ : GraphDrawing G EuclideanPlane)
    (hV : V(G).Finite) (hE : E(G).Finite)
    {K D : Set EuclideanPlane} {C : Graph V E}
    (hC : IsGraphCircuit G C) (hD : IsClosedDisc D)
    (hbd : discBd D = graphDrawingSubgraphU Γ C) (hKD : K ⊆ D) :
    ∃ (C' : Graph V E) (D' : Set EuclideanPlane),
      IsGraphCircuit G C' ∧ IsClosedDisc D' ∧
      discBd D' = graphDrawingSubgraphU Γ C' ∧ K ⊆ D' ∧ D' ⊆ D ∧
      ∀ (C'' : Graph V E) (D'' : Set EuclideanPlane),
        IsGraphCircuit G C'' → IsClosedDisc D'' →
        discBd D'' = graphDrawingSubgraphU Γ C'' → K ⊆ D'' → D'' ⊆ D' → D'' = D' := by
  classical
  let 𝒟 : Set (Set EuclideanPlane) :=
    {B | IsClosedDisc B ∧ K ⊆ B ∧ B ⊆ D ∧
      ∃ J, IsGraphCircuit G J ∧ discBd B = graphDrawingSubgraphU Γ J}
  have hchoose : ∀ B : 𝒟, ∃ J, IsGraphCircuit G J ∧ discBd B.val = graphDrawingSubgraphU Γ J :=
    fun B => B.property.2.2.2
  choose J hJ hplane using hchoose
  have hfin : 𝒟.Finite := by
    have hsub : range J ⊆ {Q : Graph V E | Q ≤ G} := by
      rintro _ ⟨B, rfl⟩
      exact (hJ B).1
    let _ : Finite (range J) := ((GraphMinor.GM14.finite_subgraphs hV hE).subset hsub).to_subtype
    apply Set.finite_coe_iff.mp
    refine Finite.of_injective (fun B : 𝒟 => (⟨J B, B, rfl⟩ : range J)) ?_
    intro B B' he
    apply Subtype.ext
    exact GraphMinor.GM09.eq_of_discBd_eq B.property.1 B'.property.1
      ((hplane B).trans (congrArg (graphDrawingSubgraphU Γ) (congrArg Subtype.val he) ▸
        (hplane B').symm))
  obtain ⟨B, hB⟩ := hfin.exists_minimal (show 𝒟.Nonempty from ⟨D, hD, hKD, Subset.rfl, C, hC, hbd⟩)
  obtain ⟨hBdisc, hKB, hBD, J', hJ', hBbd⟩ := hB.prop
  refine ⟨J', B, hJ', hBdisc, hBbd, hKB, hBD, ?_⟩
  intro Q A hQ hA hAbd hKA hAB
  exact hAB.antisymm (hB.le_of_le ⟨hA, hKA, hAB.trans hBD, Q, hQ, hAbd⟩ hAB)

/-- A chord of a circuit that lies inside its disc and misses a
preconnected inner set gives a strictly smaller circuit disc enclosing
the same set. Thus such a chord is impossible for an innermost circuit. -/
theorem smaller_circuit_disc_of_internal_chord (Γ : GraphDrawing G EuclideanPlane)
    {K D : Set EuclideanPlane} {C P : Graph V E} {u v : V}
    (hC : IsGraphCircuit G C) (hD : IsClosedDisc D)
    (hbd : discBd D = graphDrawingSubgraphU Γ C)
    (hK : IsPreconnected K) (hKD : K ⊆ D)
    (hP : IsGraphPathWithEnds G P u v) (huv : u ≠ v)
    (hV : V(P) ∩ V(C) = {u, v}) (hE : Disjoint E(P) E(C))
    (hPD : graphDrawingSubgraphU Γ P ⊆ D)
    (hKP : Disjoint K (graphDrawingSubgraphU Γ P)) :
    ∃ (J : Graph V E) (B : Set EuclideanPlane),
      IsGraphCircuit G J ∧ IsClosedDisc B ∧
      discBd B = graphDrawingSubgraphU Γ J ∧ K ⊆ B ∧ B ⊂ D := by
  have huC : u ∈ V(C) := (show u ∈ V(P) ∩ V(C) from hV ▸ mem_insert _ _).2
  have hvC : v ∈ V(C) := (show v ∈ V(P) ∩ V(C) from hV ▸ mem_insert_of_mem _ rfl).2
  let x := (Γ.iso.vertexEquiv ⟨u, hP.le.vertexSet_mono hP.left_mem⟩).1
  let y := (Γ.iso.vertexEquiv ⟨v, hP.le.vertexSet_mono hP.right_mem⟩).1
  let L := graphDrawingSubgraphU Γ P
  have ⟨hL, hxy⟩ : IsLineWithEnds L x y ∧ x ≠ y :=
    isLineWithEnds_graphDrawingSubgraphU Γ hP huv
  have hLbd : L ∩ discBd D = {x, y} := by
    rw [hbd, graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hP.le hC.1 hE, hV,
      biUnion_insert, biUnion_singleton, graphDrawingVertexSet_eq_singleton Γ
        (hP.le.vertexSet_mono hP.left_mem), graphDrawingVertexSet_eq_singleton Γ
        (hP.le.vertexSet_mono hP.right_mem), singleton_union]
  have hx : x ∈ discBd D := (show x ∈ L ∩ discBd D from hLbd ▸ mem_insert _ _).2
  have hy : y ∈ discBd D := (show y ∈ L ∩ discBd D from hLbd ▸ mem_insert_of_mem _ rfl).2
  obtain ⟨A₁, A₂, D₁, D₂, _, hcomp, hD₁, hD₂, hcover, hmeet, hbd₁, hbd₂, _⟩ :=
    disc_iArc D L x y hD hPD hxy hL hLbd
  have hside : K ⊆ D₁ ∨ K ⊆ D₂ := by
    by_contra hn
    obtain ⟨hn₁, hn₂⟩ := not_or.mp hn
    obtain ⟨a, ha, ha₁⟩ := not_subset.mp hn₁
    obtain ⟨b, hb, hb₂⟩ := not_subset.mp hn₂
    have hcov : K ⊆ D₁ᶜ ∪ D₂ᶜ := by
      intro z hz
      by_cases hz₁ : z ∈ D₁
      · exact Or.inr fun hz₂ => disjoint_left.mp hKP hz (show z ∈ L from hmeet ▸ ⟨hz₁, hz₂⟩)
      · exact Or.inl hz₁
    obtain ⟨z, hz, hz₁, hz₂⟩ := hK D₁ᶜ D₂ᶜ hD₁.isClosed.isOpen_compl
      hD₂.isClosed.isOpen_compl hcov ⟨a, ha, ha₁⟩ ⟨b, hb, hb₂⟩
    exact (hcover ▸ hKD hz : z ∈ D₁ ∪ D₂).elim hz₁ hz₂
  obtain ⟨Q₁, Q₂, hQ₁C, hQ₂C, hQ₁, hQ₂, _, _, _, hline₁, hline₂, hmeetQ, hcoverQ⟩ :=
    circuit_two_arcs_drawing Γ hC hD ((subBd_eq_discBd_plane hD).trans hbd) huC hvC huv
  have hbuild {A B : Set EuclideanPlane} (hA : A ∈ componentsIn (discBd D \ {x, y}))
      (hB : IsClosedDisc B) (hbdB : discBd B = A ∪ L) (hBD : B ⊆ D) :
      ∃ J : Graph V E, IsGraphCircuit G J ∧
        discBd B = graphDrawingSubgraphU Γ J ∧ B ⊂ D := by
    have hA_sub : A ⊆ discBd D := by
      obtain ⟨z, _, rfl⟩ := hA
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    have hclosed := closure_minimal hA_sub ((frontier_eq_discBd_plane hD) ▸ isClosed_frontier)
    have hlineA := isLineWithEnds_closure_component_of_oArc hD.isOArc_discBd hx hy hxy hA
    have hbank := line_eq_or_eq_of_subset_union hlineA hline₁ hline₂ hmeetQ (hcoverQ ▸ hclosed)
    have hbd' : discBd B = closure A ∪ L := by
      refine (hbdB ▸ union_subset_union subset_closure Subset.rfl).antisymm ?_
      exact union_subset (closure_minimal (hbdB ▸ subset_union_left)
        ((frontier_eq_discBd_plane hB) ▸ isClosed_frontier)) (hbdB ▸ subset_union_right)
    have hstrict : B ⊂ D := by
      refine lt_of_le_of_ne hBD fun he => ?_
      have hLsub : L ⊆ discBd D := he ▸ (hbdB ▸ subset_union_right)
      have hempty : L \ {x, y} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro z ⟨hz, hn⟩
        exact hn (hLbd ▸ ⟨hz, hLsub hz⟩)
      have hh := hL.subset_closure_diff
      rw [hempty, closure_empty] at hh
      exact hh hL.left_mem
    have hjoin {Q : Graph V E} (hQC : Q ≤ C) (hQ : IsGraphPathWithEnds G Q u v)
        (hbank : closure A = graphDrawingSubgraphU Γ Q) :
        ∃ J : Graph V E, IsGraphCircuit G J ∧ discBd B = graphDrawingSubgraphU Γ J ∧ B ⊂ D := by
      have hV' : V(P) ∩ V(Q) = {u, v} := by
        apply Subset.antisymm
        · rintro z ⟨hzP, hzQ⟩
          have hz : z ∈ V(P) ∩ V(C) := ⟨hzP, hQC.vertexSet_mono hzQ⟩
          rwa [hV] at hz
        · rintro z (rfl | rfl)
          · exact ⟨hP.left_mem, hQ.left_mem⟩
          · exact ⟨hP.right_mem, hQ.right_mem⟩
      refine ⟨subgraphUnion G P Q, isGraphCircuit_subgraphUnion hP hQ huv hV'
        (hE.mono_right hQC.edgeSet_mono), ?_, hstrict⟩
      rw [graphDrawingSubgraphU_subgraphUnion Γ hP.le hQ.le, hbd', hbank, union_comm]
    exact hbank.elim (hjoin hQ₁C hQ₁) (hjoin hQ₂C hQ₂)
  rcases hside with h₁ | h₂
  · obtain ⟨J, hJ, hJbd, hsub⟩ := hbuild (hcomp ▸ mem_insert _ _) hD₁ hbd₁
      (hcover ▸ subset_union_left)
    exact ⟨J, D₁, hJ, hD₁, hJbd, h₁, hsub⟩
  · obtain ⟨J, hJ, hJbd, hsub⟩ := hbuild (hcomp ▸ mem_insert_of_mem _ rfl) hD₂ hbd₂
      (hcover ▸ subset_union_right)
    exact ⟨J, D₂, hJ, hD₂, hJbd, h₂, hsub⟩

end Paper2.ExtKNTW18Leaps
