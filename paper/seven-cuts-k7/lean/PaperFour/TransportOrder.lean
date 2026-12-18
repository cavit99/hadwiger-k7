import PaperFour.TransportExpand
import C21.Linkage

namespace PaperFour.TransportOrder
open C21 C21.Graph Finset
open scoped Classical
theorem transport_order : ∀ (G : Graph) (A E : Finset (Fin G.n)), E ⊆ A → (G.boundary A).card = 7 → (G.boundary E).card = 7 → KConnected 7 G → C21.Linkage.CutBound G.graph ((A \ E) ∪ G.boundary A) (G.boundary A) (G.boundary E) 7 := by
  classical
  intro G A E hEA hA hE hconn L R hcut
  by_contra horder
  have hsmall : (L ∩ R).card < 7 := Nat.lt_of_not_ge horder
  have hcover : (A \ E) ∪ G.boundary A ⊆ L ∪ R := by
    intro x hx
    simpa only [hcut.cover] using hx
  have survives (S P Q : Finset (Fin G.n)) (hS : S.card = 7)
      (hSP : S ⊆ P) (hPQ : (P ∩ Q).card < 7) : (P \ Q).Nonempty := by
    by_contra hn
    have hsub : S ⊆ P ∩ Q := by
      intro x hx
      refine Finset.mem_inter.mpr ⟨hSP hx, ?_⟩
      by_contra hxQ
      exact hn ⟨x, Finset.mem_sdiff.mpr ⟨hSP hx, hxQ⟩⟩
    have hle := Finset.card_le_card hsub
    omega
  let U : Finset (Fin G.n) := (univ \ (A ∪ R)) ∪ (L \ R)
  let V : Finset (Fin G.n) := E ∪ (R \ L)
  have hU : U.Nonempty := by
    obtain ⟨x, hx⟩ := survives (G.boundary A) L R hA hcut.source hsmall
    exact ⟨x, Finset.mem_union.mpr (Or.inr hx)⟩
  have hV : V.Nonempty := by
    have hsmall' : (R ∩ L).card < 7 := by
      simpa only [Finset.inter_comm R L] using hsmall
    obtain ⟨x, hx⟩ := survives (G.boundary E) R L hE hcut.target hsmall'
    exact ⟨x, Finset.mem_union.mpr (Or.inr hx)⟩
  have hsep : G.Separated U V :=
    PaperFour.TransportExpand.transport_expand G A E hEA hA hE L R hcut
  have hremaining (x : Fin G.n) (hxU : x ∉ U) (hxI : x ∉ L ∩ R) : x ∈ V := by
    by_cases hxE : x ∈ E
    · exact Finset.mem_union.mpr (Or.inl hxE)
    have hxR : x ∈ R := by
      by_contra hnR
      have hnL : x ∉ L := fun hxL =>
        hxU (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxL, hnR⟩)))
      have hnA : x ∉ A := by
        intro hxA
        have hxH : x ∈ (A \ E) ∪ G.boundary A :=
          Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxE⟩))
        exact (Finset.mem_union.mp (hcover hxH)).elim hnL hnR
      exact hxU (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, fun h => (Finset.mem_union.mp h).elim hnA hnR⟩)))
    have hnL : x ∉ L := fun hxL => hxI (Finset.mem_inter.mpr ⟨hxL, hxR⟩)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxR, hnL⟩))
  have hboundary : G.boundary U ⊆ L ∩ R := by
    intro x hx
    have hx' : x ∉ U ∧ ∃ u ∈ U, G.graph.Adj u x ∨ G.graph.Adj x u := by
      first
      | first
        | rw [Bundle.boundary_mem_iff] at hx
        | rw [C21.Graph.mem_boundary] at hx
        | rw [C21.Graph.mem_boundary_iff] at hx
        first
        | (aesop; done)
        | simp [C21.Graph.neighbours, C21.Graph.graph, Finset.Nonempty,
            Finset.mem_biUnion] at hx ⊢
          aesop
      | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
          Finset.Nonempty, Finset.mem_biUnion] at hx ⊢
        aesop
    obtain ⟨hnU, u, hu, hadj⟩ := hx'
    by_contra hnI
    have hno := hsep.2 u hu x (hremaining x hnU hnI)
    exact hadj.elim hno (fun h => hno h.symm)
  exact (Nat.not_lt_of_ge
    ((hconn.2 U V hU hV hsep).trans (Finset.card_le_card hboundary))) hsmall

end PaperFour.TransportOrder

#print axioms PaperFour.TransportOrder.transport_order
